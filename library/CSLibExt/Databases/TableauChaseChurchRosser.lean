/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TableauChase
public import Cslib.Foundations.Relation.Confluence

/-!
# The tableau chase is Church-Rosser

This file works with the tableau queries `TableauQuery A V O` and the chase step relation
`ChaseStep F J` of `CSLibExt.Databases.TableauChase` and does not change them. Variables are
linearly ordered and the fd rule keeps the smaller of the two identified variables, as in the
source; a finite chasing sequence is a `Relation.ReflTransGen (ChaseStep F J)` path and its
result is terminal when no step applies (`IsTerminal`). Confluence notions are CSLib's
(`Relation.LocallyConfluent`, `Relation.Confluent`).

* `TableauQuery.ext`: tableau queries with the same rows and summary are equal.
* `chaseStep_locallyConfluent`: two chase steps from one query can be joined, for any finite
  sets of functional and join dependencies (no hypothesis on the join dependencies).
* `chaseStep_confluent`: when every join dependency is over the input schema, the chase step
  relation is confluent.
* `terminal_unique` (Theorem 8.4.18): when every join dependency is over the input schema, the
  results of all terminal chasing sequences from one tableau query are identical: the same
  rows and the same summary, not merely isomorphic.
* `chase` (Definition 8.4.5): the result of some, hence every, terminal chasing sequence, with
  `reflTransGen_chase`, `isTerminal_chase`, `chase_eq_of_isTerminal` and `answers_chase`.

The chase-implication theorem and the lossless-join test are not treated here.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 8.4: Proposition 8.4.2, Lemma 8.4.4, Definition 8.4.5 and Theorem 8.4.18.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

open TableauQuery

/-- **Extensionality for tableau queries.** Two tableau queries with the same rows and the same
summary are equal; the occurrence field is a proposition. -/
theorem TableauQuery.ext {A V O : Type*} [Finite O] {q₁ q₂ : TableauQuery A V O}
    (hr : q₁.rows = q₂.rows) (hs : q₁.summary = q₂.summary) : q₁ = q₂ := by
  cases q₁; cases q₂; cases hr; cases hs; rfl

variable {A V O D : Type*} [Fintype A] [LinearOrder V] [Finite O]
  {F : Finset (FD A)} {J : Finset (JD A)}

/-- Mapping a tableau query twice is mapping the composite substitution. -/
private theorem map_map {q : TableauQuery A V O} {θ σ : V → V} :
    (q.map θ).map σ = q.map (σ ∘ θ) := by
  refine TableauQuery.ext ?_ rfl
  simp only [TableauQuery.map]
  rw [Finset.image_image]
  rfl

/-- Mapping a query with an added row maps the added row as well. -/
private theorem map_addRow {q : TableauQuery A V O} {u : A → V} {θ : V → V} :
    (q.addRow u).map θ = (q.map θ).addRow (θ ∘ u) := by
  refine TableauQuery.ext ?_ rfl
  simp only [TableauQuery.map, TableauQuery.addRow]
  rw [Finset.image_insert]

/-- Adding two rows to a tableau query commutes. -/
private theorem addRow_comm {q : TableauQuery A V O} {u w : A → V} :
    (q.addRow u).addRow w = (q.addRow w).addRow u := by
  refine TableauQuery.ext ?_ rfl
  simp only [TableauQuery.addRow]
  rw [Finset.insert_comm]

/-- Adding a row that is already present changes nothing. -/
private theorem addRow_of_mem {q : TableauQuery A V O} {u : A → V} (h : u ∈ q.rows) :
    q.addRow u = q := by
  refine TableauQuery.ext ?_ rfl
  simp only [TableauQuery.addRow]
  exact Finset.insert_eq_of_mem h

/-- A row different from the added row stays absent after adding. -/
private theorem not_mem_addRow {q : TableauQuery A V O} {u w : A → V} (hne : u ≠ w)
    (hmem : u ∉ q.rows) : u ∉ (q.addRow w).rows := by
  simp only [TableauQuery.addRow, Finset.mem_insert, hmem, hne, or_false, not_false_eq_true]

/-- If the second fd substitution identifies the first step's values, both fd substitutions
coincide. -/
private theorem subst_eq_of_apply_eq {p q r s : V} {θ₁ θ₂ : V → V} (hpq : p ≠ q)
    (hθ₁ : θ₁ = subst (max p q) (min p q))
    (hθ₂ : θ₂ = subst (max r s) (min r s)) (h : θ₂ p = θ₂ q) : θ₁ = θ₂ := by
  subst hθ₁
  subst hθ₂
  funext z
  simp only [subst, max_def, min_def] at *
  grind

/-- If the second fd substitution keeps the first step's values apart, the first substitution
keeps the second step's values apart. -/
private theorem subst_ne_of_apply_ne {p q r s : V} {θ₁ θ₂ : V → V} (hpq : p ≠ q)
    (hrs : r ≠ s) (hθ₁ : θ₁ = subst (max p q) (min p q))
    (hθ₂ : θ₂ = subst (max r s) (min r s)) (h : θ₂ p ≠ θ₂ q) : θ₁ r ≠ θ₁ s := by
  subst hθ₁
  subst hθ₂
  simp only [subst, max_def, min_def] at *
  grind

/-- The joining fd substitutions agree after composition with the steps they follow. -/
private theorem subst_comp_eq_of_apply_ne {p q r s : V} {θ₁ θ₂ : V → V} (hpq : p ≠ q)
    (hrs : r ≠ s) (hθ₁ : θ₁ = subst (max p q) (min p q))
    (hθ₂ : θ₂ = subst (max r s) (min r s)) (h : θ₂ p ≠ θ₂ q) :
    subst (max (θ₁ r) (θ₁ s)) (min (θ₁ r) (θ₁ s)) ∘ θ₁ =
      subst (max (θ₂ p) (θ₂ q)) (min (θ₂ p) (θ₂ q)) ∘ θ₂ := by
  subst hθ₁
  subst hθ₂
  funext z
  simp only [Function.comp_apply, subst, max_def, min_def] at *
  grind

/-- **Joining an fd step with a jd step.** From one tableau query, an fd step identifying two
values and a jd step adding a covered row have a common descendant: chase the jd result by the
same fd step and add the mapped row to the fd result, unless it is already there. -/
private theorem join_fd_jd {q : TableauQuery A V O} {f : FD A} {a : A} {u₀ v₀ : A → V}
    {j : JD A} {u : A → V} (hf : f ∈ F) (ha : a ∈ f.rhs) (hu₀ : u₀ ∈ q.rows)
    (hv₀ : v₀ ∈ q.rows) (hag : ∀ b ∈ f.lhs, u₀ b = v₀ b) (hne : u₀ a ≠ v₀ a)
    (hj : j ∈ J)
    (hcov : ∀ X ∈ j.schemes, ∃ w ∈ q.rows, ∀ b ∈ X, w b = u b) :
    Relation.Join (Relation.ReflTransGen (ChaseStep F J))
      (q.map (subst (max (u₀ a) (v₀ a)) (min (u₀ a) (v₀ a)))) (q.addRow u) := by
  set θ : V → V := subst (max (u₀ a) (v₀ a)) (min (u₀ a) (v₀ a))
  refine ⟨(q.map θ).addRow (θ ∘ u), ?_, ?_⟩
  · by_cases hmem' : (θ ∘ u) ∈ (q.map θ).rows
    · have e : (q.map θ).addRow (θ ∘ u) = q.map θ := addRow_of_mem hmem'
      rw [e]
    · refine Relation.ReflTransGen.single ?_
      refine ChaseStep.jd (j := j) (u := θ ∘ u) hj hmem' ?_
      intro X hX
      obtain ⟨w, hw, hagw⟩ := hcov X hX
      refine ⟨θ ∘ w, Finset.mem_image_of_mem _ hw, ?_⟩
      intro b hb
      exact congrArg θ (hagw b hb)
  · have s : ChaseStep F J (q.addRow u) ((q.addRow u).map θ) :=
      ChaseStep.fd (f := f) (a := a) (u := u₀) (v := v₀) hf ha
        (Finset.mem_insert_of_mem hu₀) (Finset.mem_insert_of_mem hv₀) hag hne
    rw [map_addRow] at s
    exact Relation.ReflTransGen.single s

/-- Let `f ∈ F`, `a ∈ f.rhs`, and let `u, v ∈ q.rows` agree on `f.lhs`. If
`θ (u a) ≠ θ (v a)`, then `q.map θ` takes an fd step that substitutes the larger of
`θ (u a)` and `θ (v a)` by the smaller one. -/
private theorem chaseStep_fd_map {q : TableauQuery A V O} {f : FD A} {a : A} {u v : A → V}
    (θ : V → V) (hf : f ∈ F) (ha : a ∈ f.rhs) (hu : u ∈ q.rows) (hv : v ∈ q.rows)
    (hag : ∀ b ∈ f.lhs, u b = v b) (hne : θ (u a) ≠ θ (v a)) : ChaseStep F J (q.map θ)
      ((q.map θ).map (subst (max (θ (u a)) (θ (v a))) (min (θ (u a)) (θ (v a))))) :=
  ChaseStep.fd (u := θ ∘ u) (v := θ ∘ v) hf ha (Finset.mem_image_of_mem _ hu)
    (Finset.mem_image_of_mem _ hv) (fun b hb => congrArg θ (hag b hb)) hne

/-- Let `j ∈ J`, `u ∉ q.rows` and `u ≠ w`, and suppose every scheme `X` of `j` has a row of
`q` agreeing with `u` on `X`. Then `q.addRow w` takes a jd step that adds `u`. -/
private theorem chaseStep_jd_addRow {q : TableauQuery A V O} {j : JD A} {u w : A → V}
    (hj : j ∈ J) (hne : u ≠ w) (hmem : u ∉ q.rows) (hcov : ∀ X ∈ j.schemes, ∃ v ∈ q.rows,
      ∀ b ∈ X, v b = u b) : ChaseStep F J (q.addRow w) ((q.addRow w).addRow u) :=
  ChaseStep.jd hj (not_mem_addRow hne hmem) fun X hX =>
    let ⟨v, hv, hag⟩ := hcov X hX
    ⟨v, Finset.mem_insert_of_mem hv, hag⟩

/-- **The chase is locally confluent.** For finite sets `F` of functional and `J` of join
dependencies over a finite input attribute type, with linearly ordered variables where the
fd rule replaces the larger of two identified variables by the smaller one, any two chase
steps from one tableau query lead to queries with a common descendant under finitely many
further steps. No schema-coverage hypothesis (`j.IsOver Finset.univ`) on `J` is needed. -/
theorem chaseStep_locallyConfluent :
    Relation.LocallyConfluent (ChaseStep (V := V) (O := O) F J) := by
  intro q b c h₁ h₂
  cases h₁ with
  | @fd f₁ a₁ u₁ v₁ hf₁ ha₁ hu₁ hv₁ hag₁ hne₁ =>
    cases h₂ with
    | @fd f₂ a₂ u₂ v₂ hf₂ ha₂ hu₂ hv₂ hag₂ hne₂ =>
      set θ₁ : V → V := subst (max (u₁ a₁) (v₁ a₁)) (min (u₁ a₁) (v₁ a₁))
      set θ₂ : V → V := subst (max (u₂ a₂) (v₂ a₂)) (min (u₂ a₂) (v₂ a₂))
      by_cases heq : θ₂ (u₁ a₁) = θ₂ (v₁ a₁)
      · have h12 : θ₁ = θ₂ :=
          subst_eq_of_apply_eq (p := u₁ a₁) (q := v₁ a₁) (r := u₂ a₂) (s := v₂ a₂)
            (θ₁ := θ₁) (θ₂ := θ₂) hne₁ rfl rfl heq
        rw [h12]
        exact ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · have hne₁' : θ₁ (u₂ a₂) ≠ θ₁ (v₂ a₂) :=
          subst_ne_of_apply_ne (p := u₁ a₁) (q := v₁ a₁) (r := u₂ a₂) (s := v₂ a₂)
            (θ₁ := θ₁) (θ₂ := θ₂) hne₁ hne₂ rfl rfl heq
        have s₁ := chaseStep_fd_map (q := q) (J := J) θ₁ hf₂ ha₂ hu₂ hv₂ hag₂ hne₁'
        have s₂ := chaseStep_fd_map (q := q) (J := J) θ₂ hf₁ ha₁ hu₁ hv₁ hag₁ heq
        have e :=
          subst_comp_eq_of_apply_ne (p := u₁ a₁) (q := v₁ a₁) (r := u₂ a₂)
            (s := v₂ a₂) (θ₁ := θ₁) (θ₂ := θ₂) hne₁ hne₂ rfl rfl heq
        rw [map_map, e] at s₁
        rw [map_map] at s₂
        exact ⟨_, Relation.ReflTransGen.single s₁, Relation.ReflTransGen.single s₂⟩
    | @jd j₂ u₂ hj₂ hmem₂ hcov₂ =>
      exact join_fd_jd hf₁ ha₁ hu₁ hv₁ hag₁ hne₁ hj₂ hcov₂
  | @jd j₁ u₁ hj₁ hmem₁ hcov₁ =>
    cases h₂ with
    | @fd f₂ a₂ u₂ v₂ hf₂ ha₂ hu₂ hv₂ hag₂ hne₂ =>
      obtain ⟨d, hd₁, hd₂⟩ :=
        join_fd_jd hf₂ ha₂ hu₂ hv₂ hag₂ hne₂ hj₁ hcov₁
      exact ⟨d, hd₂, hd₁⟩
    | @jd j₂ u₂ hj₂ hmem₂ hcov₂ =>
      by_cases heq : u₁ = u₂
      · subst heq
        exact ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · refine ⟨(q.addRow u₁).addRow u₂,
          .single (chaseStep_jd_addRow hj₂ (Ne.symm heq) hmem₂ hcov₂), ?_⟩
        rw [addRow_comm]
        exact .single (chaseStep_jd_addRow hj₁ heq hmem₁ hcov₁)

/-- **The chase is confluent.** For finite sets `F` of functional and `J` of join
dependencies over a finite input attribute type `A`, with linearly ordered variables where
the fd rule keeps the smaller variable, if every `j ∈ J` is over the input schema
(`j.IsOver Finset.univ`) then any two chasing sequences from one tableau query extend to
sequences ending in a common query. -/
theorem chaseStep_confluent [DecidableEq A] (hJ : ∀ j ∈ J, j.IsOver Finset.univ) :
    Relation.Confluent (ChaseStep (V := V) (O := O) F J) := by
  exact Relation.LocallyConfluent.terminating_toConfluent chaseStep_locallyConfluent
    (chaseStep_wellFounded hJ)

/-- **The chase is Church-Rosser** (Theorem 8.4.18). For a finite input attribute type `A`
and finite sets `F` of functional and `J` of join dependencies, if every join dependency of
`J` is over the input schema, the results of any two terminal chasing sequences for `F` and
`J` from the same tableau query `q` are identical: the same rows and the same summary.
Variables are linearly ordered and the fd rule keeps the smaller variable. -/
theorem terminal_unique [DecidableEq A] (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    {q q₁ q₂ : TableauQuery A V O} (h₁ : Relation.ReflTransGen (ChaseStep F J) q q₁)
    (ht₁ : IsTerminal F J q₁) (h₂ : Relation.ReflTransGen (ChaseStep F J) q q₂)
    (ht₂ : IsTerminal F J q₂) : q₁ = q₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := chaseStep_confluent hJ h₁ h₂
  have out_of_terminal : ∀ {x y : TableauQuery A V O},
      Relation.ReflTransGen (ChaseStep F J) x y → IsTerminal F J x → x = y := by
    intro x y h ht
    cases h.cases_head with
    | inl he => exact he
    | inr hex =>
      obtain ⟨z, hz, -⟩ := hex
      exact absurd hz (ht z)
  exact (out_of_terminal hd₁ ht₁).trans (out_of_terminal hd₂ ht₂).symm

/-- **The chase of a tableau query** (Definition 8.4.5). For a finite input attribute type
`A` and finite sets `F` of functional and `J` of join dependencies with every `j ∈ J` over
the input schema (`j.IsOver Finset.univ`), with linearly ordered variables where the fd rule
keeps the smaller variable, `chase F J hJ q` is the result of a terminal chasing sequence of
`q` by `F` and `J`; by `chase_eq_of_isTerminal` it is the result of every such sequence,
which is why all terminal results are equal rather than merely isomorphic. -/
noncomputable def chase [DecidableEq A] (F : Finset (FD A)) (J : Finset (JD A))
    (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V O) : TableauQuery A V O :=
  Classical.choose (exists_terminal (F := F) hJ q)

/-- **The chase is reached by chasing.** For a finite input attribute type `A` and finite
sets `F` of functional and `J` of join dependencies with every `j ∈ J` over the input schema
(`j.IsOver Finset.univ`), with linearly ordered variables where the fd rule keeps the smaller
variable, `chase F J hJ q` is reached from `q` by finitely many chase steps. -/
theorem reflTransGen_chase [DecidableEq A] (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V O) : Relation.ReflTransGen (ChaseStep F J) q (chase F J hJ q) := by
  exact (Classical.choose_spec (exists_terminal (F := F) hJ q)).1

/-- **The chase is terminal.** For a finite input attribute type `A` and finite sets `F` of
functional and `J` of join dependencies with every `j ∈ J` over the input schema
(`j.IsOver Finset.univ`), with linearly ordered variables where the fd rule keeps the smaller
variable, no chase step for `F` and `J` applies to `chase F J hJ q`. -/
theorem isTerminal_chase [DecidableEq A] (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V O) : IsTerminal F J (chase F J hJ q) := by
  exact (Classical.choose_spec (exists_terminal (F := F) hJ q)).2

/-- **Every terminal result is the chase.** For a finite input attribute type `A` and finite
sets `F` of functional and `J` of join dependencies with every `j ∈ J` over the input schema
(`j.IsOver Finset.univ`), with linearly ordered variables where the fd rule keeps the smaller
variable, if `q'` is terminal and reached from `q` by finitely many chase steps, then `q'` is
`chase F J hJ q`: all terminal results are equal rather than merely isomorphic. -/
theorem chase_eq_of_isTerminal [DecidableEq A] (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    {q q' : TableauQuery A V O} (h : Relation.ReflTransGen (ChaseStep F J) q q')
    (ht : IsTerminal F J q') : chase F J hJ q = q' := by
  exact terminal_unique hJ (reflTransGen_chase hJ q) (isTerminal_chase hJ q) h ht

/-- **The chase preserves answers on satisfying relations.** For a finite input attribute
type `A` and finite sets `F` of functional and `J` of join dependencies with every `j ∈ J`
over the input schema (`j.IsOver Finset.univ`), with linearly ordered variables where the fd
rule keeps the smaller variable, on every finite relation `r` over the input schema that
satisfies `F` on `A` and every join dependency of `J`, the answers of `chase F J hJ q` and of
`q` agree. -/
theorem answers_chase [DecidableEq A] [DecidableEq D] (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V O) {r : Finset (Tuple A D)} (hr : IsOver Finset.univ r)
    (hF : SatisfiesOn F Finset.univ r) (hJr : ∀ j ∈ J, j.HoldsIn r) :
    (chase F J hJ q).answers r = q.answers r := by
  exact answers_eq_of_reflTransGen (reflTransGen_chase hJ q) hr hF hJr

end Cslib.Databases.TableauChase
