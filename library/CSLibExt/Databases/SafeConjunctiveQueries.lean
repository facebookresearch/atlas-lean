/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Set.Finite.Basic

/-!
# Safe conjunctive queries, active domains and head reconstruction

This file works with the conjunctive queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants` (`WithConstants.Query`), their databases `DB`
(a finite set of `ℕ`-tuples for each relation name `r : ℕ`) and their answer sets
`WithConstants.answers`, in which assignments range over all of `ℕ`. It does not change them.

* `Query.Safe`: range restriction, every variable of the head occurs in some body atom.
* `activeDomain D Q`: the values occurring in the facts of the relations named in the body of
  `Q`, together with the constants of `Q`. Unlike the database-wide active domain, it is a
  `Finset`: a database here assigns facts to every relation name in `ℕ`.
* `Query.headOrder`: the fixed order of the distinct head variables. `extend xs vals d` is the
  total assignment that gives the variables `xs` the values `vals` and every other variable the
  chosen default `d`. `Query.reconstruct Q vals` rebuilds the head tuple from values of the head
  variables, repeating the value of a repeated variable and keeping each head constant
  (`Query.reconstruct_map`).
* `answersFin D Q`: the head reconstructions of the satisfying assignments over the active
  domain, a `Finset`. For a safe query it is the answer set (`coe_answersFin`), so safe answer
  sets are finite (`finite_answers`) and lie in the active domain
  (`mem_activeDomain_of_mem_answers`). The answer set under active-domain semantics
  (`answersAdom`) agrees with the answer set for safe queries (`answersAdom_eq_answers`).

Safety is needed: the query with head `[x]` and empty body has, on the empty database, every
one-element tuple as an answer, while its active domain is empty. No arity condition is imposed:
an atom whose arity differs from that of the facts of its relation is never satisfied.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 4.2 (range-restricted rule-based conjunctive queries and the active domain of a
  query result).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The variables occurring in a term: `[v]` for the variable `var v`, `[]` for a constant. -/
def Term.vars : Term → List ℕ
  | .var v => [v]
  | .const _ => []

/-- The variables of the head of `Q`, in head order, with repetitions. -/
def Query.headVars (Q : Query) : List ℕ :=
  Q.head.flatMap Term.vars

/-- The variables of the body of `Q`, atom by atom, with repetitions. -/
def Query.bodyVars (Q : Query) : List ℕ :=
  Q.body.flatMap fun a => a.2.flatMap Term.vars

/-- **Range restriction.** A query `Q` is safe when every variable of its head occurs in some
body atom. Constants impose no condition, and relation arities are not constrained. -/
def Query.Safe (Q : Query) : Prop :=
  ∀ v ∈ Q.headVars, v ∈ Q.bodyVars

/- A query with an empty body is safe exactly when its head has no variable. -/

/-- Safety is decidable. -/
instance Query.decidableSafe (Q : Query) : Decidable Q.Safe :=
  inferInstanceAs (Decidable (∀ v ∈ Q.headVars, v ∈ Q.bodyVars))

/-- Satisfaction of the body is decidable: it is a finite conjunction of fact memberships. -/
instance decidableSatisfies (D : DB) (Q : Query) (σ : Assign) : Decidable (Satisfies D Q σ) :=
  inferInstanceAs (Decidable (∀ a ∈ Q.body, a.2.map (Term.eval σ) ∈ D a.1))

/-- The fixed head-variable order of `Q`: the distinct variables of the head, each listed once.
It is `List.dedup` of `Q.headVars`, which keeps the last occurrence of each variable. -/
def Query.headOrder (Q : Query) : List ℕ :=
  Q.headVars.dedup

/-- The variable order of `Q`: the distinct variables of the head and of the body, each listed
once (`List.dedup` of `Q.headVars ++ Q.bodyVars`). -/
def Query.varOrder (Q : Query) : List ℕ :=
  (Q.headVars ++ Q.bodyVars).dedup

/-- The head-variable order lists no variable twice. -/
theorem Query.nodup_headOrder (Q : Query) : Q.headOrder.Nodup := by
  exact List.nodup_dedup _

/-- On a listed variable, `idxOf?` returns the position `idxOf` computes. -/
private theorem idxOf?_eq_some_idxOf_of_mem {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) :
    xs.idxOf? v = some (xs.idxOf v) := by
  match hj : xs.idxOf? v with
  | none =>
    rw [List.idxOf?_eq_none_iff] at hj
    exact absurd hv hj
  | some j =>
    have h := List.idxOf_eq_getD_idxOf? v xs
    rw [hj, Option.getD_some] at h
    rw [h]

/-- The total assignment extending values `vals` for the variables `xs` by the chosen default
`d`: the variable at position `i` of `xs` takes the value at position `i` of `vals`, and every
other variable, or one whose position is past the end of `vals`, takes `d`. A variable repeated
in `xs` takes the value at its first position. -/
def extend (xs vals : List ℕ) (d : ℕ) : Assign :=
  fun v => match xs.idxOf? v with
    | none => d
    | some i => vals.getD i d

/-- On a listed variable, extending the values `xs.map σ` gives back `σ`, for every default `d`
and with no condition on `xs`. -/
theorem extend_map_apply (xs : List ℕ) (σ : Assign) (d : ℕ) {v : ℕ} (hv : v ∈ xs) :
    extend xs (xs.map σ) d v = σ v := by
  have hlt := List.idxOf_lt_length_of_mem hv
  have hi := idxOf?_eq_some_idxOf_of_mem hv
  simp [extend, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem_idxOf hlt]

/-- For a duplicate-free variable list `xs` and a value list `vals` of the same length, the
extension takes the values `vals` on `xs`, in order, for every default `d`. -/
theorem map_extend {xs vals : List ℕ} (d : ℕ) (hxs : xs.Nodup) (hlen : vals.length = xs.length) :
    xs.map (extend xs vals d) = vals := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have h1' : i < xs.length := by simpa using h1
    have hidx : xs.idxOf? (xs[i]'h1') = some i := by
      rw [idxOf?_eq_some_idxOf_of_mem (List.getElem_mem h1'), hxs.idxOf_getElem i h1']
    have hget : vals.getD i d = vals[i]'h2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp only [List.getElem_map, extend, hidx]
    exact hget

/-- **Head reconstruction.** The head tuple of `Q` rebuilt from values `vals` of the head
variables, listed in the order `Q.headOrder`: a variable term takes the value of its variable,
so a repeated variable repeats its value, and a constant term is kept. A head variable without
a value in `vals` takes the default `0`. -/
def Query.reconstruct (Q : Query) (vals : List ℕ) : List ℕ :=
  Q.head.map (Term.eval (extend Q.headOrder vals 0))

/- The default is never used when `vals` has length `Q.headOrder.length`. -/

/-- Two assignments that agree on every variable of a term list `l` evaluate `l` to the same
tuple. -/
private theorem map_eval_congr {σ τ : Assign} {l : List Term}
    (h : ∀ v ∈ l.flatMap Term.vars, σ v = τ v) : l.map (Term.eval σ) = l.map (Term.eval τ) := by
  apply List.map_congr_left
  intro t ht
  cases t with
  | const c => rfl
  | var v => exact h v (List.mem_flatMap.2 ⟨Term.var v, ht, by simp [Term.vars]⟩)

/-- Reconstructing the head from the head-variable values of an assignment `σ` gives the head
tuple of `σ`, for every query and every assignment, with repeated and constant head terms. -/
theorem Query.reconstruct_map (Q : Query) (σ : Assign) :
    Q.reconstruct (Q.headOrder.map σ) = Q.head.map (Term.eval σ) := by
  unfold Query.reconstruct
  apply map_eval_congr
  intro v hv
  exact extend_map_apply _ σ 0 (List.mem_dedup.2 hv)

/-- The values occurring in the facts of relation `r` of `D`. -/
def relAdom (D : DB) (r : ℕ) : Finset ℕ :=
  (D r).biUnion List.toFinset

/-- **Active domain of `D` for `Q`, with the constants of `Q`.** The values occurring in the
facts of the relations named in the body of `Q`, together with the constants of `Q` in its head
and body. Only the relations named by `Q` contribute, so the set is finite. -/
def activeDomain (D : DB) (Q : Query) : Finset ℕ :=
  (Q.body.map Prod.fst).toFinset.biUnion (relAdom D) ∪ Q.consts.toFinset

/-- Membership in the active domain, unfolded: a value of a fact of a relation named in a body
atom of `Q`, or a constant of `Q`. -/
theorem mem_activeDomain {D : DB} {Q : Query} {x : ℕ} :
    x ∈ activeDomain D Q ↔ (∃ a ∈ Q.body, ∃ t ∈ D a.1, x ∈ t) ∨ x ∈ Q.consts := by
  simp only [activeDomain, relAdom, Finset.mem_union, Finset.mem_biUnion,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, t, ht, hx⟩ | hx)
    · exact Or.inl ⟨a, ha, t, ht, hx⟩
    · exact Or.inr hx
  · rintro (⟨a, ha, t, ht, hx⟩ | hx)
    · exact Or.inl ⟨_, ⟨a, ha, rfl⟩, t, ht, hx⟩
    · exact Or.inr hx

/-- A satisfying assignment sends every body variable into the active domain. No safety
condition is needed. -/
theorem apply_mem_activeDomain_of_mem_bodyVars {D : DB} {Q : Query} {σ : Assign}
    (hσ : Satisfies D Q σ) {v : ℕ} (hv : v ∈ Q.bodyVars) : σ v ∈ activeDomain D Q := by
  rw [mem_activeDomain]
  simp only [Query.bodyVars, List.mem_flatMap] at hv
  obtain ⟨a, ha, hvt⟩ := hv
  obtain ⟨t, ht, hvt⟩ := hvt
  cases t with
  | const c => simp [Term.vars] at hvt
  | var w =>
    simp only [Term.vars, List.mem_singleton] at hvt
    subst hvt
    exact Or.inl ⟨a, ha, _, hσ a ha, List.mem_map.2 ⟨_, ht, rfl⟩⟩

/-- Every variable of the head order lies in the variable order. -/
private theorem mem_varOrder_of_mem_headOrder {Q : Query} {v : ℕ} (hv : v ∈ Q.headOrder) :
    v ∈ Q.varOrder := by
  have h1 : v ∈ Q.headVars := by
    simp only [Query.headOrder, List.mem_dedup] at hv
    exact hv
  simp only [Query.varOrder, List.mem_dedup]
  exact List.mem_append_left _ h1

/-- **Safe answers lie in the active domain.** For a safe query `Q`, every value of every
answer of `Q` on `D` (assignments ranging over all of `ℕ`) is a value of a fact of a relation
named in `Q` or a constant of `Q`. -/
theorem mem_activeDomain_of_mem_answers {D : DB} {Q : Query} (hQ : Q.Safe) {t : List ℕ}
    (ht : t ∈ answers D Q) {x : ℕ} (hx : x ∈ t) : x ∈ activeDomain D Q := by
  obtain ⟨σ, hσ, rfl⟩ := ht
  rw [List.mem_map] at hx
  obtain ⟨tm, htm, hx⟩ := hx
  cases tm with
  | const c =>
    simp only [Term.eval] at hx
    subst hx
    rw [mem_activeDomain]
    apply Or.inr
    unfold Query.consts
    apply List.mem_append_left
    rw [List.mem_flatMap]
    exact ⟨Term.const c, htm, by simp [Term.consts]⟩
  | var v =>
    simp only [Term.eval] at hx
    subst hx
    refine apply_mem_activeDomain_of_mem_bodyVars hσ (hQ v ?_)
    simp only [Query.headVars, List.mem_flatMap]
    exact ⟨Term.var v, htm, by simp [Term.vars]⟩

/-- All lists of length `n` whose entries lie in `s`. -/
def tuples (s : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => s.biUnion fun x => (tuples s n).image (x :: ·)

/-- Membership in `tuples s n`: the lists of length `n` with every entry in `s`. -/
theorem mem_tuples {s : Finset ℕ} {n : ℕ} {l : List ℕ} :
    l ∈ tuples s n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ s := by
  induction n generalizing l with
  | zero =>
    cases l <;> simp [tuples]
  | succ n ih =>
    cases l with
    | nil =>
      simp only [tuples, Finset.mem_biUnion, Finset.mem_image, ih]
      constructor
      · rintro ⟨x, -, tl, -, hcon⟩
        simp at hcon
      · rintro ⟨hlen, -⟩
        simp at hlen
    | cons hd tl =>
      simp only [tuples, Finset.mem_biUnion, Finset.mem_image, ih]
      constructor
      · rintro ⟨x, hxs, tl', ⟨htllen, htladom⟩, hcon⟩
        rw [List.cons_eq_cons] at hcon
        obtain ⟨rfl, rfl⟩ := hcon
        constructor
        · simp [htllen]
        · intro y hy
          simp only [List.mem_cons] at hy
          cases hy with
          | inl heq => rw [heq]; exact hxs
          | inr hmem => exact htladom y hmem
      · rintro ⟨hlen, hadom⟩
        refine ⟨hd, hadom hd (by simp), tl, ⟨?_, ?_⟩, rfl⟩
        · rw [List.length_cons] at hlen
          omega
        · intro y hy
          exact hadom y (List.mem_cons_of_mem hd hy)

/-- The satisfying tuples of `Q` on `D` over the active domain: value lists for the variables
`Q.varOrder`, with entries in `activeDomain D Q`, whose extension by the default `0` satisfies
the body of `Q`. -/
def satisfyingTuples (D : DB) (Q : Query) : Finset (List ℕ) :=
  (tuples (activeDomain D Q) Q.varOrder.length).filter
    fun vals => Satisfies D Q (extend Q.varOrder vals 0)

/-- The head valuations of `Q` on `D` over the active domain: for each satisfying tuple, the
values of the head variables in the order `Q.headOrder`. -/
def headVals (D : DB) (Q : Query) : Finset (List ℕ) :=
  (satisfyingTuples D Q).image fun vals => Q.headOrder.map (extend Q.varOrder vals 0)

/-- The head reconstructions of the head valuations of `Q` on `D` over the active domain, a
`Finset`. For a safe query it is the answer set `answers D Q` (`coe_answersFin`); otherwise it
can be smaller (`answersFin_subset`). -/
def answersFin (D : DB) (Q : Query) : Finset (List ℕ) :=
  (headVals D Q).image Q.reconstruct

/-- Every entry of a list in `headVals D Q` lies in the active domain, for every query. -/
theorem mem_activeDomain_of_mem_headVals {D : DB} {Q : Query} {vals : List ℕ}
    (h : vals ∈ headVals D Q) {x : ℕ} (hx : x ∈ vals) : x ∈ activeDomain D Q := by
  simp only [headVals, Finset.mem_image] at h
  obtain ⟨w, hw, rfl⟩ := h
  simp only [satisfyingTuples, Finset.mem_filter, mem_tuples] at hw
  obtain ⟨⟨hwlen, hwadom⟩, -⟩ := hw
  simp only [List.mem_map] at hx
  obtain ⟨v, hvhead, hx⟩ := hx
  have hvar : v ∈ Q.varOrder := mem_varOrder_of_mem_headOrder hvhead
  have hlt : Q.varOrder.idxOf v < w.length := by
    rw [hwlen]
    exact List.idxOf_lt_length_of_mem hvar
  subst hx
  have hEq : extend Q.varOrder w 0 v = w[Q.varOrder.idxOf v]'hlt := by
    have hi := idxOf?_eq_some_idxOf_of_mem hvar
    simp only [extend, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  rw [hEq]
  exact hwadom _ (List.getElem_mem hlt)

/-- Every tuple of `answersFin D Q` is an answer, for every query. Safety is needed only for the
converse inclusion (`coe_answersFin`). -/
theorem answersFin_subset (D : DB) (Q : Query) :
    (answersFin D Q : Set (List ℕ)) ⊆ answers D Q := by
  intro t ht
  rw [Finset.mem_coe] at ht
  simp only [answersFin, Finset.mem_image] at ht
  obtain ⟨hv, hhead, hrecon⟩ := ht
  simp only [headVals, Finset.mem_image] at hhead
  obtain ⟨w, hsat_tup, hheadval⟩ := hhead
  simp only [satisfyingTuples, Finset.mem_filter] at hsat_tup
  obtain ⟨-, hsat⟩ := hsat_tup
  refine ⟨extend Q.varOrder w 0, hsat, ?_⟩
  rw [← hrecon, ← hheadval, Query.reconstruct_map]

/-- For a safe query `Q`, an assignment satisfying the body of `Q` on `D` sends every variable
of `Q.varOrder` into the active domain. -/
private theorem apply_mem_activeDomain_of_mem_varOrder {D : DB} {Q : Query} (hQ : Q.Safe)
    {σ : Assign} (hσ : Satisfies D Q σ) {v : ℕ} (hv : v ∈ Q.varOrder) :
    σ v ∈ activeDomain D Q := by
  simp only [Query.varOrder, List.mem_dedup, List.mem_append] at hv
  cases hv with
  | inl hh => exact apply_mem_activeDomain_of_mem_bodyVars hσ (hQ v hh)
  | inr hb => exact apply_mem_activeDomain_of_mem_bodyVars hσ hb

/-- **Safe answer sets are the head reconstructions over the active domain.** For a safe query
`Q` and every database `D`, the finite set `answersFin D Q` is the answer set `answers D Q`, in
which assignments range over all of `ℕ`. -/
theorem coe_answersFin {Q : Query} (hQ : Q.Safe) (D : DB) :
    (answersFin D Q : Set (List ℕ)) = answers D Q := by
  ext t
  rw [Finset.mem_coe]
  constructor
  · intro ht
    exact answersFin_subset D Q (Finset.mem_coe.2 ht)
  · rintro ⟨σ, hσ, rfl⟩
    have hagree : ∀ v ∈ Q.varOrder, extend Q.varOrder (Q.varOrder.map σ) 0 v = σ v :=
      fun v hv => extend_map_apply _ σ 0 hv
    have hwitness : Q.varOrder.map σ ∈ satisfyingTuples D Q := by
      simp only [satisfyingTuples, Finset.mem_filter]
      constructor
      · rw [mem_tuples]
        constructor
        · simp
        · intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨v, hv, rfl⟩ := hx
          exact apply_mem_activeDomain_of_mem_varOrder hQ hσ hv
      · intro a ha
        have hmap : a.2.map (Term.eval (extend Q.varOrder (Q.varOrder.map σ) 0))
            = a.2.map (Term.eval σ) := by
          apply map_eval_congr
          intro v hv
          apply hagree
          simp only [Query.varOrder, List.mem_dedup]
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hv⟩)
        rw [hmap]
        exact hσ a ha
    simp only [answersFin, Finset.mem_image]
    refine ⟨Q.headOrder.map σ, ?_, Query.reconstruct_map Q σ⟩
    simp only [headVals, Finset.mem_image]
    refine ⟨Q.varOrder.map σ, hwitness, ?_⟩
    apply List.map_congr_left
    intro v hv
    exact hagree v (mem_varOrder_of_mem_headOrder hv)

/-- For a safe query `Q`, a tuple is an answer exactly when it is the head reconstruction of a
head valuation over the active domain. -/
theorem mem_answers_iff_reconstruct {Q : Query} (hQ : Q.Safe) (D : DB) (t : List ℕ) :
    t ∈ answers D Q ↔ ∃ vals ∈ headVals D Q, Q.reconstruct vals = t := by
  rw [← coe_answersFin hQ D, Finset.mem_coe]
  simp only [answersFin, Finset.mem_image]

/-- **Safe answer sets are finite**: for a safe query `Q`, the answer set `answers D Q` is
finite on every database `D`, although assignments range over all of `ℕ`. -/
theorem finite_answers {Q : Query} (hQ : Q.Safe) (D : DB) : (answers D Q).Finite := by
  rw [← coe_answersFin hQ D]
  exact Finset.finite_toSet _

/-- The answer set under active-domain semantics: the head tuples of the satisfying
assignments that send every variable of `Q` into `activeDomain D Q`. -/
def answersAdom (D : DB) (Q : Query) : Set (List ℕ) :=
  {t | ∃ σ : Assign, Satisfies D Q σ ∧ (∀ v ∈ Q.varOrder, σ v ∈ activeDomain D Q) ∧
    Q.head.map (Term.eval σ) = t}

/-- Active-domain answers are answers, for every query. -/
theorem answersAdom_subset (D : DB) (Q : Query) : answersAdom D Q ⊆ answers D Q := by
  intro t ht
  obtain ⟨σ, hσ, -, rfl⟩ := ht
  exact ⟨σ, hσ, rfl⟩

/-- **The two semantics agree on safe queries.** For a safe query `Q`, the answer set under
active-domain semantics is the answer set with assignments ranging over all of `ℕ`. -/
theorem answersAdom_eq_answers {Q : Query} (hQ : Q.Safe) (D : DB) :
    answersAdom D Q = answers D Q := by
  apply Set.Subset.antisymm
  · exact answersAdom_subset D Q
  · intro t ht
    obtain ⟨σ, hσ, rfl⟩ := ht
    exact ⟨σ, hσ, fun v hv => apply_mem_activeDomain_of_mem_varOrder hQ hσ hv, rfl⟩

/- Safety is needed in `mem_activeDomain_of_mem_answers`, `coe_answersFin`, `finite_answers` and
`answersAdom_eq_answers`: see the boundary query in the module overview. -/

/-- The embedding of a constant-free query is safe exactly when every head variable occurs in
the argument tuple of some body atom. -/
theorem safe_ofCQ_iff (Q : CQ) : (ofCQ Q).Safe ↔ ∀ x ∈ Q.head, ∃ a ∈ Q.body, x ∈ a.2 := by
  have hvars : ∀ l : List ℕ, (l.map Term.var).flatMap Term.vars = l := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [Term.vars, ih]
  have hhead : (ofCQ Q).headVars = Q.head := hvars Q.head
  have hbodyEq : (ofCQ Q).bodyVars = Q.body.flatMap (fun a => a.2) := by
    have h1 : (ofCQ Q).body = Q.body.map (fun a => (a.1, a.2.map Term.var)) := rfl
    simp only [Query.bodyVars, h1, List.flatMap_map]
    congr 1
    funext a
    simpa [List.flatMap_map] using hvars a.2
  have hbody : ∀ v, v ∈ (ofCQ Q).bodyVars ↔ ∃ a ∈ Q.body, v ∈ a.2 := by
    intro v
    rw [hbodyEq]
    exact List.mem_flatMap
  simp only [Query.Safe, hhead]
  constructor
  · intro h x hx
    have hmem := h x hx
    rw [hbody] at hmem
    exact hmem
  · intro h v hv
    rw [hbody]
    exact h v hv

end Cslib.Databases.ConjunctiveQueries.WithConstants
