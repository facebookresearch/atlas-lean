/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.SafeConjunctiveQueries
public import Mathlib.Logic.Function.Iterate

/-!
# Semijoin recurrence along a join tree for Boolean acyclic queries
-/

@[expose] public section

namespace Cslib.Databases.AcyclicSchema

open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

/-- **The conjunctive query on a chosen set of join-tree nodes.** Its head is the selected
node’s variables in scheme order. Its body retains each original atom whose variable set
belongs to a node in the chosen set, without changing constants or repeated arguments.

Source: Arenas et al., [Chapter 19, definitions of the node and subtree queries, p. 160](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=168),
for the local and subtree queries; this definition permits arbitrary node sets. -/
noncomputable def joinTreeQuery {N A : Type*} [DecidableEq A]
    (q : Query) (sch : N → Finset A) (label : A → ℕ) (s : N) (nodes : Set N) : Query := by
  classical
  exact ⟨(sch s).toList.map (fun v => Term.var (label v)),
    q.body.filter (fun a => ∃ t ∈ nodes,
      (a.2.flatMap Term.vars).toFinset = (sch t).image label)⟩

-- Preserve the original parameter of the occurrence-filtering query constructor.
attribute [nolint unusedArguments] joinTreeQuery

/-- **Finite query answers as named rows.** For each `answersFin` output, look up each
attribute label at its first position in `vars.toList.map label`, defaulting to `0` if
that position is missing. The resulting row is undefined off the scheme.

Source: Arenas et al., [Chapter 19, Proposition 19.2, p. 161](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for projecting answers onto the node variables. The conversion to option-valued rows is
specific to this representation. -/
noncomputable def joinTreeAnswers {A : Type*} [Fintype A] [DecidableEq A]
    (D : DB) (q : Query) (vars : Finset A) (label : A → ℕ) : Finset (Tuple A ℕ) := by
  classical
  exact (answersFin D q).image (fun values v =>
    if v ∈ vars then some (extend (vars.toList.map label) values 0 (label v)) else none)

/-- **Every body atom has a unique owner among distinct scopes.** If each atom's variable
set is the labeled scheme of some node, injectivity of the schemes and the attribute labels
makes that node unique. Multiple atoms may still belong to the same node.

Source: Arenas et al., [Chapter 19, Proposition 19.2, p. 161](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for identifying nodes with atom variable sets. Uniqueness for the encoding is proved here. -/
theorem existsUnique_scope_node {N A : Type*} (q : Query) (sch : N → Finset A)
    (label : A → ℕ) (inj : Function.Injective label) (distinct : Function.Injective sch)
    (covers : ∀ a ∈ q.body, ∃ s, (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (a : ℕ × List Term) (ha : a ∈ q.body) :
    ∃! s, (a.2.flatMap Term.vars).toFinset = (sch s).image label := by
  obtain ⟨s, hs⟩ := covers a ha
  exact ⟨s, hs, fun t ht => distinct (Finset.image_injective inj (ht.symm.trans hs))⟩

/-- **Membership in a node query’s named answer relation.** When the selected nodes include
the output node and that node’s scheme occurs as an atom scope, a row is an answer exactly when
it is the restriction of one assignment satisfying all atoms of the selected nodes.
No atom is needed for an unrelated node.

Source: Arenas et al., [Chapter 19, Proposition 19.2, p. 161](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for node and subtree answer sets. The named-row characterization is proved here. -/
theorem mem_joinTreeAnswers_iff {N A : Type*} [Fintype A] [DecidableEq A]
    {q : Query} {D : DB} {sch : N → Finset A} {label : A → ℕ} {s : N} {nodes : Set N}
    (hs : s ∈ nodes) (hNode : ∃ a ∈ q.body,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label) {t : Tuple A ℕ} :
    t ∈ joinTreeAnswers D (joinTreeQuery q sch label s nodes) (sch s) label ↔
      ∃ σ : ConjunctiveQueries.Assign,
        (∀ k ∈ nodes, ∀ a ∈ q.body, (a.2.flatMap Term.vars).toFinset = (sch k).image label →
          a.2.map (Term.eval σ) ∈ D a.1) ∧
        t = fun v => if v ∈ sch s then some (σ (label v)) else none := by
  classical
  let Q := joinTreeQuery q sch label s nodes
  let xs := (sch s).toList.map label
  have hbody (a : ℕ × List Term) : a ∈ Q.body ↔ a ∈ q.body ∧
      ∃ k ∈ nodes, (a.2.flatMap Term.vars).toFinset = (sch k).image label := by
    simp [Q, joinTreeQuery]
  have hsafe : Q.Safe := by
    intro x hx
    obtain ⟨a, ha, heq⟩ := hNode
    apply List.mem_flatMap.mpr ⟨a, (hbody a).2 ⟨ha, s, hs, heq⟩, ?_⟩
    apply List.mem_toFinset.mp
    rw [heq]
    obtain ⟨tm, htm, hxt⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp htm
    have hxv : x = label v := List.mem_singleton.mp hxt
    exact hxv ▸ Finset.mem_image_of_mem label (Finset.mem_toList.mp hv)
  have hfin (values : List ℕ) : values ∈ answersFin D Q ↔ values ∈ answers D Q := by
    rw [← Finset.mem_coe, coe_answersFin hsafe]
  have hhead (σ : ConjunctiveQueries.Assign) : Q.head.map (Term.eval σ) = xs.map σ := by
    simp [Q, xs, joinTreeQuery, List.map_map, Function.comp_def, Term.eval]
  have hrow (σ : ConjunctiveQueries.Assign) :
      (fun v => if v ∈ sch s then some (extend xs (xs.map σ) 0 (label v)) else none) =
        fun v => if v ∈ sch s then some (σ (label v)) else none := by
    funext v
    by_cases hv : v ∈ sch s
    · have hx : label v ∈ xs := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
      simp [hv, extend_map_apply xs σ 0 hx]
    · simp [hv]
  unfold joinTreeAnswers
  rw [Finset.mem_image]
  constructor
  · rintro ⟨values, hvalues, ht⟩
    obtain ⟨σ, hσ, he⟩ := mem_answers.mp ((hfin values).mp hvalues)
    refine ⟨σ, fun k hk a ha heq => hσ a ((hbody a).2 ⟨ha, k, hk, heq⟩), ?_⟩
    rw [hhead] at he
    exact ht.symm.trans (he ▸ hrow σ)
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨xs.map σ, (hfin _).2 (mem_answers.mpr ⟨σ, ?_, hhead σ⟩), hrow σ⟩
    intro a ha
    obtain ⟨haq, k, hk, heq⟩ := (hbody a).1 ha
    exact hσ k hk a haq heq

/-- **Boolean truth is nonemptiness of the root’s subtree answers.** If every atom is
assigned to a node, the root has an atom, and every node reaches the root, then the
empty head tuple is an answer exactly when the root projection has a row.

Source: Arenas et al., [Chapter 19, Algorithm 6, p. 162](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=170),
for the final root test. -/
theorem nil_mem_answers_iff_root_nonempty {N A : Type*} [Fintype A] [DecidableEq A]
    {q : Query} {D : DB} {sch : N → Finset A} {label : A → ℕ} {r : N} {parent : N → N}
    (hBoolean : q.head = []) (hAtoms : ∀ a ∈ q.body, ∃ s,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (hRootNode : ∃ a ∈ q.body, (a.2.flatMap Term.vars).toFinset = (sch r).image label)
    (hRooted : ∀ s, ∃ n : ℕ, parent^[n] s = r) :
    [] ∈ answers D q ↔ (joinTreeAnswers D
      (joinTreeQuery q sch label r {k | ∃ n : ℕ, parent^[n] k = r}) (sch r) label).Nonempty := by
  classical
  let nodes : Set N := {k | ∃ n : ℕ, parent^[n] k = r}
  have hr : r ∈ nodes := hRooted r
  constructor
  · intro h
    obtain ⟨σ, hσ, -⟩ := mem_answers.mp h
    refine ⟨_, (mem_joinTreeAnswers_iff hr hRootNode).2 ⟨σ, ?_, rfl⟩⟩
    exact fun _ _ a ha _ => hσ a ha
  · rintro ⟨t, ht⟩
    obtain ⟨σ, hσ, -⟩ := (mem_joinTreeAnswers_iff hr hRootNode).1 ht
    refine mem_answers.mpr ⟨σ, ?_, by simp [hBoolean]⟩
    intro a ha
    obtain ⟨k, heq⟩ := hAtoms a ha
    exact hσ k (hRooted k) a ha heq

end Cslib.Databases.AcyclicSchema
