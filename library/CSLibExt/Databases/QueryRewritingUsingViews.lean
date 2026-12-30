/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.GetD

/-!
# Rewritings of conjunctive queries using views

Levy, Mendelzon, Sagiv and Srivastava consider conjunctive queries that may contain built-in
comparison atoms `=, ≠, <, ≤` (`ComparisonQuery`): a head tuple of terms, relational atoms over a
type `R` of relation names, and comparison atoms, with terms the variables and constants of
`Cslib.Databases.ConjunctiveQueries.WithConstants`. Views `V₁, …, Vₘ` (`V : Fin m → …`) are such
queries over the database relation names `ℕ`. A query over the database relation names and the
view names (`ℕ ⊕ Fin m`) is evaluated on a database by reading each view atom as the view's answer
(`viewInterp`).

* `IsRewriting V Q Q'`: `Q'` is equivalent to `Q` (it has the same answers on every database) and
  contains at least one view atom.
* `IsLocallyMinimal`, `IsGloballyMinimal`, `IsComplete`: no atom of the rewriting can be removed
  while keeping the answers of `Q`; no rewriting has fewer relational atoms (built-in comparison
  atoms are not counted); every relational atom is a view atom.
* `expand V Q'`: the expansion, replacing each view atom by the view's body, the view's head
  variables by the atom's arguments and its other variables by fresh ones.
  `isRewriting_iff_equivalent_expand`: a query with a view atom is a rewriting exactly when its
  expansion is equivalent to `Q`.

Comparisons are interpreted in the domain `ℕ` of the databases, with its usual order. Constants
are domain elements, fixed by every assignment.

## References

* A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using views*,
  Proceedings of the 14th ACM Symposium on Principles of Database Systems (PODS), 1995, pp. 95–104:
  Section 2 (Definition 2.1, Example 2.2, the definitions of local and global minimality with
  footnote 1, and Definition 2.4, p. 96), the expansion in the proof of Lemma 3.3 (Section 3,
  p. 98) and the renaming of view variables before Rule (4) (Section 4, p. 101).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.UsingViews

open WithConstants

/-- **Built-in comparison predicates.** The comparison predicates `=`, `≠`, `<` and `≤`.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2 (p. 96). -/
inductive CompOp where
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | ne
  /-- Strict order `<`. -/
  | lt
  /-- Order `≤`. -/
  | le
  deriving DecidableEq

/-- **Truth of a comparison predicate.** The predicates `=`, `≠`, `<`, `≤` between two domain
elements of `ℕ`, with its usual order. -/
def CompOp.Holds : CompOp → ℕ → ℕ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b

/-- **Built-in comparison atoms.** A comparison atom `s op t` between two terms (variables or
constants), for a comparison predicate `op`.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2 (p. 96). -/
structure Comparison where
  /-- The comparison predicate. -/
  op : CompOp
  /-- The left term. -/
  lhs : Term
  /-- The right term. -/
  rhs : Term

namespace Comparison

/-- **Satisfaction of a comparison atom.** An assignment `σ` satisfies `s op t` when the
values of `s` and `t` under `σ` (constants fixed) are in the relation `op`. -/
def Holds (σ : Assign) (c : Comparison) : Prop :=
  c.op.Holds (c.lhs.eval σ) (c.rhs.eval σ)

/-- Substitution of terms for the variables of a comparison atom, fixing constants. -/
def subst (h : ℕ → Term) (c : Comparison) : Comparison :=
  ⟨c.op, c.lhs.subst h, c.rhs.subst h⟩

/-- A substituted comparison atom holds under `σ` exactly when the atom holds under the composed
assignment `v ↦ (h v).eval σ`. -/
theorem holds_subst (σ : Assign) (h : ℕ → Term) (c : Comparison) :
    (c.subst h).Holds σ ↔ c.Holds (fun v => (h v).eval σ) := by
  simp only [Holds, subst, Term.eval_subst]

end Comparison

/-- **Conjunctive queries with built-in comparison atoms.** A query over relation names of type
`R`: a head tuple of terms, relational atoms `(relation name, argument terms)`, and built-in
comparison atoms. Variables and constants may occur in the head and in every atom.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2 (p. 96). -/
structure ComparisonQuery (R : Type) where
  /-- The head tuple. -/
  head : List Term
  /-- The relational atoms. -/
  atoms : List (R × List Term)
  /-- The built-in comparison atoms. -/
  comparisons : List Comparison

namespace ComparisonQuery

variable {R : Type}

/-- **Satisfaction of a query body.** For an interpretation `I` of the relation names as sets of
tuples, an assignment `σ` satisfies the body of `Q` when every relational atom, with its terms
evaluated by `σ` (constants fixed), lies in the relation it names, and every comparison atom
holds. Assignments range over all of `ℕ`. -/
def Satisfies (I : R → Set (List ℕ)) (Q : ComparisonQuery R) (σ : Assign) : Prop :=
  (∀ a ∈ Q.atoms, a.2.map (Term.eval σ) ∈ I a.1) ∧ ∀ c ∈ Q.comparisons, c.Holds σ

/-- **Answers of a query.** For an interpretation `I` of the relation names, the evaluated head
tuples of the assignments that satisfy the body of `Q`. -/
def answers (I : R → Set (List ℕ)) (Q : ComparisonQuery R) : Set (List ℕ) :=
  {t | ∃ σ : Assign, Q.Satisfies I σ ∧ Q.head.map (Term.eval σ) = t}

/-- The query `Q` with its relational atom at position `i` removed. -/
def eraseAtom (Q : ComparisonQuery R) (i : ℕ) : ComparisonQuery R :=
  { Q with atoms := Q.atoms.eraseIdx i }

/-- The query `Q` with its comparison atom at position `i` removed. -/
def eraseComparison (Q : ComparisonQuery R) (i : ℕ) : ComparisonQuery R :=
  { Q with comparisons := Q.comparisons.eraseIdx i }

/-- A conjunctive query with constants, read as a query with no comparison atoms. -/
def ofQuery (Q : WithConstants.Query) : ComparisonQuery ℕ :=
  ⟨Q.head, Q.body, []⟩

end ComparisonQuery

/-- **Databases as interpretations.** A database interprets each relation name `r` by its
finite set of tuples `D r`. -/
def dbInterp (D : DB) : ℕ → Set (List ℕ) :=
  fun r => ↑(D r)

/-- **Agreement with conjunctive queries with constants.** A conjunctive query with constants,
read as a query with no comparison atoms, has the same answers on every database. -/
theorem answers_ofQuery (D : DB) (Q : WithConstants.Query) :
    (ComparisonQuery.ofQuery Q).answers (dbInterp D) = WithConstants.answers D Q := by
  ext t
  simp [ComparisonQuery.answers, ComparisonQuery.Satisfies, ComparisonQuery.ofQuery,
    WithConstants.answers, WithConstants.Satisfies, dbInterp]

/-- **Equivalence of queries over the database relations.** `Q₁` and `Q₂` produce the same answer
on every database.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Definition 2.1 (p. 96). -/
def Equivalent (Q₁ Q₂ : ComparisonQuery ℕ) : Prop :=
  ∀ D : DB, Q₁.answers (dbInterp D) = Q₂.answers (dbInterp D)

variable {m : ℕ}

/-- **Database relations and views as interpretations.** For views `V : Fin m → ComparisonQuery ℕ`
over the database relations and a database `D`, the interpretation of the database relation
names `Sum.inl r` by `D r` and of the view names `Sum.inr j` by the answer of the view `V j` on
`D`. -/
def viewInterp (V : Fin m → ComparisonQuery ℕ) (D : DB) : ℕ ⊕ Fin m → Set (List ℕ) :=
  Sum.elim (dbInterp D) fun j => (V j).answers (dbInterp D)

/-- **Answering a query using views.** The query `Q'` over the database relation names and the
view names, with each view atom interpreted by the view's answer, returns the same answer as `Q`
on every database. -/
def AnswersAs (V : Fin m → ComparisonQuery ℕ) (Q : ComparisonQuery ℕ)
    (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  ∀ D : DB, Q'.answers (viewInterp V D) = Q.answers (dbInterp D)

/-- **Use of a view.** The query `Q'` contains at least one atom of a view. -/
def UsesView (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  ∃ a ∈ Q'.atoms, ∃ j, a.1 = Sum.inr j

/-- **Rewriting of a conjunctive query using views.** Let `V₁, …, Vₘ` be views, conjunctive
queries with built-in comparison atoms over the database relation names, and `Q` a conjunctive
query with built-in comparison atoms over the database relation names. A conjunctive query `Q'`
with built-in comparison atoms over the database relation names and the view names is a
rewriting of `Q` using the views when `Q'` and `Q` are equivalent (with each view atom
interpreted by the view's answer, `Q'` returns the same answer as `Q` on every database) and `Q'`
contains at least one atom of a view.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2.1, Definition 2.1 (p. 96). -/
def IsRewriting (V : Fin m → ComparisonQuery ℕ) (Q : ComparisonQuery ℕ)
    (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  AnswersAs V Q Q' ∧ UsesView Q'

/-- **Locally minimal rewritings.** A rewriting `Q'` of `Q` using the views is locally minimal
when no atom, relational or built-in, can be removed from `Q'` while keeping equivalence to `Q`.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2.1, after Definition 2.1 (p. 96). -/
def IsLocallyMinimal (V : Fin m → ComparisonQuery ℕ) (Q : ComparisonQuery ℕ)
    (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  IsRewriting V Q Q' ∧ (∀ i < Q'.atoms.length, ¬ AnswersAs V Q (Q'.eraseAtom i)) ∧
    ∀ i < Q'.comparisons.length, ¬ AnswersAs V Q (Q'.eraseComparison i)

/-- **Globally minimal rewritings.** A rewriting `Q'` of `Q` using the views is globally minimal
when no rewriting of `Q` using the views has fewer atoms, where built-in comparison atoms are not
counted: `Q'` has at most as many relational atoms as every rewriting.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2.1, after Definition 2.1, with footnote 1 (p. 96). -/
def IsGloballyMinimal (V : Fin m → ComparisonQuery ℕ) (Q : ComparisonQuery ℕ)
    (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  IsRewriting V Q Q' ∧
    ∀ Q'' : ComparisonQuery (ℕ ⊕ Fin m), IsRewriting V Q Q'' → Q'.atoms.length ≤ Q''.atoms.length

/-- **Complete rewritings.** A rewriting `Q'` of `Q` using the views is complete when it contains
only view atoms and built-in atoms: every relational atom of `Q'` is a view atom.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 2.1, Definition 2.4 (p. 96). -/
def IsComplete (V : Fin m → ComparisonQuery ℕ) (Q : ComparisonQuery ℕ)
    (Q' : ComparisonQuery (ℕ ⊕ Fin m)) : Prop :=
  IsRewriting V Q Q' ∧ ∀ a ∈ Q'.atoms, ∃ j, a.1 = Sum.inr j

/-! ### Expansions -/

/-- A bound above the index of a variable term (`0` for a constant). -/
def termBound : Term → ℕ
  | .var v => v + 1
  | .const _ => 0

/-- A bound above the indices of the variables of a list of terms. -/
def termsBound (ts : List Term) : ℕ :=
  ts.foldr (fun t n => max (termBound t) n) 0

/-- A bound above the indices of all variables of a query. -/
def queryBound {R : Type} (Q : ComparisonQuery R) : ℕ :=
  max (termsBound Q.head) (max (Q.atoms.foldr (fun a n => max (termsBound a.2) n) 0)
    (Q.comparisons.foldr (fun c n => max (max (termBound c.lhs) (termBound c.rhs)) n) 0))

/-- The fresh variable `N + ⟨k, v⟩` that renames the variable `v` of the view in the atom at
position `k`; for `N` above every variable of the query, these are distinct from the query's
variables and from each other. -/
def freshVar (N k v : ℕ) : Term :=
  .var (N + Nat.pair k v)

/-- The renaming of the variables of a view with head `H` used for a view atom with arguments
`ts` at position `k`: a head variable, at its first position `i` in `H`, goes to the argument
`ts[i]`; every other variable goes to a fresh variable. -/
def headSubst (N k : ℕ) (H ts : List Term) (v : ℕ) : Term :=
  if H.idxOf (.var v) < H.length then ts.getD (H.idxOf (.var v)) (freshVar N k v)
  else freshVar N k v

/-- Whether the position `i` of the head `H` is the first occurrence of a variable. -/
def firstVarOcc (H : List Term) (i : ℕ) : Bool :=
  match H[i]? with
  | some (.var v) => H.idxOf (.var v) == i
  | _ => false

/-- The equalities a view atom with arguments `ts` imposes at the positions of the view head `H`
that are not the first occurrence of a variable (a constant, or a repeated variable): the renamed
head term equals the argument. -/
def headEqualities (N k : ℕ) (H ts : List Term) : List Comparison :=
  ((List.range H.length).filter fun i => !firstVarOcc H i).map fun i =>
    ⟨.eq, (H.getD i (.const 0)).subst (headSubst N k H ts), ts.getD i (.const 0)⟩

/-- An unsatisfiable comparison `0 < 0` when the number of arguments of a view atom differs from
the length of the view head, and nothing otherwise. -/
def arityGuard (H ts : List Term) : List Comparison :=
  if ts.length = H.length then [] else [⟨.lt, .const 0, .const 0⟩]

/-- The expansion of one atom, at position `k`, of a query over the database relations and the
views: a database atom is kept, and a view atom `v(ts)` becomes the body of the view, its head
variables replaced by the arguments `ts` and its other variables by fresh ones, with the
equalities and the arity guard of the view head. -/
def expandAtom (V : Fin m → ComparisonQuery ℕ) (N k : ℕ) :
    (ℕ ⊕ Fin m) × List Term → List (ℕ × List Term) × List Comparison
  | (.inl r, ts) => ([(r, ts)], [])
  | (.inr j, ts) =>
    ((V j).atoms.map fun a => (a.1, a.2.map (Term.subst (headSubst N k (V j).head ts))),
      (V j).comparisons.map (Comparison.subst (headSubst N k (V j).head ts)) ++
        headEqualities N k (V j).head ts ++ arityGuard (V j).head ts)

/-- **Expansion of a query using views.** For views `V` and a query `Q'` over the database
relation names and the view names, the query over the database relation names obtained from `Q'`
by replacing each view atom `v(t₁, …, tₙ)` by the body of the view `v`, with the view's head
variables replaced by the arguments and its other (existential) variables by fresh variables,
distinct for each view atom and from the variables of `Q'`. A constant or a repeated variable in
the view head contributes an equality between the renamed head term and the argument, and a view
atom whose number of arguments differs from the length of the view head an unsatisfiable
comparison; for a view whose head is a list of distinct variables, of the atom's length, the
expansion of the atom is the renamed body alone.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 3, proof of Lemma 3.3 (p. 98: the expansion of `Q'` obtained by
replacing every occurrence of a view by the body of the view, with suitable variable renamings),
and Section 4, before Rule (4) (p. 101: the variables of the view head are renamed to the
arguments of the view atom, and every other variable of the view to a new variable). -/
def expand (V : Fin m → ComparisonQuery ℕ) (Q' : ComparisonQuery (ℕ ⊕ Fin m)) :
    ComparisonQuery ℕ where
  head := Q'.head
  atoms := (List.finRange Q'.atoms.length).flatMap fun (k : Fin Q'.atoms.length) =>
    (expandAtom V (queryBound Q') k Q'.atoms[k]).1
  comparisons := Q'.comparisons ++
    (List.finRange Q'.atoms.length).flatMap fun (k : Fin Q'.atoms.length) =>
      (expandAtom V (queryBound Q') k Q'.atoms[k]).2

/-! ### Bounds on variables -/

private theorem termBound_le_termsBound {t : Term} {ts : List Term} (h : t ∈ ts) :
    termBound t ≤ termsBound ts := by
  induction ts with
  | nil => simp at h
  | cons s ts ih =>
    simp only [termsBound, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem le_foldr_max {α : Type*} (f : α → ℕ) {a : α} {l : List α} (h : a ∈ l) :
    f a ≤ l.foldr (fun b n => max (f b) n) 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem eval_eq_of_termBound_le {t : Term} {N : ℕ} (ht : termBound t ≤ N) {σ σ' : Assign}
    (h : ∀ v < N, σ' v = σ v) : t.eval σ' = t.eval σ := by
  cases t with
  | var v => exact h v (by simp only [termBound] at ht; omega)
  | const c => rfl

private theorem map_eval_eq_of_termsBound_le {ts : List Term} {N : ℕ} (hts : termsBound ts ≤ N)
    {σ σ' : Assign} (h : ∀ v < N, σ' v = σ v) : ts.map (Term.eval σ') = ts.map (Term.eval σ) :=
  List.map_congr_left fun _ ht =>
    eval_eq_of_termBound_le ((termBound_le_termsBound ht).trans hts) h

/-! ### The answers of an expansion -/

private theorem eval_headSubst_first {N k : ℕ} {H ts : List Term} (hlen : ts.length = H.length)
    {i : ℕ} (hi : i < H.length) (hfirst : firstVarOcc H i = true) (σ : Assign) :
    ((H[i]).subst (headSubst N k H ts)).eval σ = (ts[i]'(hlen ▸ hi)).eval σ := by
  unfold firstVarOcc at hfirst
  rw [List.getElem?_eq_getElem hi] at hfirst
  split at hfirst
  · rename_i v hv
    have hHi : H[i] = .var v := Option.some.inj hv
    have hidx : H.idxOf (Term.var v) = i := by simpa using hfirst
    rw [hHi]
    simp only [Term.subst, headSubst, hidx, hi, ite_true]
    rw [List.getD_eq_getElem]
  · simp at hfirst

/-- **The answers of an expansion.** On every database `D`, the expansion of `Q'` has the same
answers as `Q'` with each view atom interpreted by the view's answer on `D`. -/
theorem answers_expand (V : Fin m → ComparisonQuery ℕ) (Q' : ComparisonQuery (ℕ ⊕ Fin m))
    (D : DB) : (expand V Q').answers (dbInterp D) = Q'.answers (viewInterp V D) := by
  have hhead : termsBound Q'.head ≤ queryBound Q' := le_max_left _ _
  have hatom : ∀ a ∈ Q'.atoms, termsBound a.2 ≤ queryBound Q' := fun a ha =>
    (le_foldr_max (fun a : (ℕ ⊕ Fin m) × List Term => termsBound a.2) ha).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hcomp : ∀ c ∈ Q'.comparisons,
      termBound c.lhs ≤ queryBound Q' ∧ termBound c.rhs ≤ queryBound Q' := by
    intro c hc
    have h : max (termBound c.lhs) (termBound c.rhs) ≤ queryBound Q' :=
      (le_foldr_max (fun c : Comparison => max (termBound c.lhs) (termBound c.rhs)) hc).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  set N := queryBound Q' with hN
  have hmemA : ∀ (k : ℕ) (hk : k < Q'.atoms.length) x,
      x ∈ (expandAtom V N k Q'.atoms[k]).1 → x ∈ (expand V Q').atoms := by
    intro k hk x hx
    simp only [expand, List.mem_flatMap]
    exact ⟨⟨k, hk⟩, List.mem_finRange _, by simpa [Fin.getElem_fin, ← hN] using hx⟩
  have hmemC : ∀ (k : ℕ) (hk : k < Q'.atoms.length) x,
      x ∈ (expandAtom V N k Q'.atoms[k]).2 → x ∈ (expand V Q').comparisons := by
    intro k hk x hx
    simp only [expand, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨⟨k, hk⟩, List.mem_finRange _, by simpa [Fin.getElem_fin, ← hN] using hx⟩
  ext t
  constructor
  · -- An assignment of the expansion gives one of `Q'`.
    rintro ⟨σ, ⟨hσa, hσc⟩, rfl⟩
    refine ⟨σ, ⟨fun a ha => ?_, fun c hc => hσc c (List.mem_append_left _ hc)⟩, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rcases hQk : Q'.atoms[k] with ⟨r | j, ts⟩
    · exact hσa (r, ts) (hmemA k hk (r, ts) (by rw [hQk]; simp [expandAtom]))
    · set ρ := headSubst N k (V j).head ts with hρ
      have hexpc : ∀ x ∈ (expandAtom V N k (Sum.inr j, ts)).2,
          x ∈ (expand V Q').comparisons := fun x hx => hmemC k hk x (by rw [hQk]; exact hx)
      have hlen : ts.length = (V j).head.length := by
        by_contra hne
        have := hσc ⟨.lt, .const 0, .const 0⟩ (hexpc _ (by
          simp [expandAtom, arityGuard, hne]))
        simp [Comparison.Holds, CompOp.Holds, Term.eval] at this
      refine ⟨fun v => (ρ v).eval σ, ⟨fun b hb => ?_, fun c hc => ?_⟩, ?_⟩
      · have := hσa (b.1, b.2.map (Term.subst ρ)) (hmemA k hk _ (by
          rw [hQk]
          simp only [expandAtom, List.mem_map]
          exact ⟨b, hb, rfl⟩))
        simpa [List.map_map, Function.comp_def, Term.eval_subst] using this
      · exact (Comparison.holds_subst σ ρ c).mp (hexpc _ (by
          simp only [expandAtom, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl ⟨c, hc, rfl⟩)) |> hσc _)
      · change (V j).head.map (Term.eval fun v => (ρ v).eval σ) = ts.map (Term.eval σ)
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        rw [List.length_map] at hi
        simp only [List.getElem_map]
        rw [← Term.eval_subst]
        by_cases hfirst : firstVarOcc (V j).head i = true
        · exact eval_headSubst_first hlen hi hfirst σ
        · have hc := hσc _ (hexpc _ (by
            simp only [expandAtom, headEqualities, List.mem_append, List.mem_map,
              List.mem_filter, List.mem_range]
            exact Or.inl (Or.inr ⟨i, ⟨hi, by simpa using hfirst⟩, rfl⟩)))
          simpa [Comparison.Holds, CompOp.Holds, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem (hlen ▸ hi)] using hc
  · -- An assignment of `Q'` gives one of the expansion.
    rintro ⟨σ, ⟨hσa, hσc⟩, rfl⟩
    -- A witness of the view answer for each view atom.
    have hwit : ∀ k : Fin Q'.atoms.length, ∃ τ : Assign, ∀ j ts,
        Q'.atoms[k] = (Sum.inr j, ts) →
          (V j).Satisfies (dbInterp D) τ ∧ (V j).head.map (Term.eval τ) = ts.map (Term.eval σ) := by
      intro k
      rcases hQk : Q'.atoms[k] with ⟨r | j, ts⟩
      · exact ⟨fun _ => 0, fun j ts h => by simp at h⟩
      · obtain ⟨τ, hτ, hτh⟩ := hσa _ (hQk ▸ List.getElem_mem k.isLt)
        refine ⟨τ, fun j' ts' h => ?_⟩
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hτ, hτh⟩
    choose τF hτF using hwit
    let τN : ℕ → Assign := fun k =>
      if hk : k < Q'.atoms.length then τF ⟨k, hk⟩ else fun _ => 0
    let σ' : Assign := fun w =>
      if w < N then σ w else τN (Nat.unpair (w - N)).1 (Nat.unpair (w - N)).2
    have hagree : ∀ v < N, σ' v = σ v := fun v hv => by simp only [σ', hv, ↓reduceIte]
    have hfresh : ∀ (k : Fin Q'.atoms.length) v, (freshVar N k v).eval σ' = τF k v := by
      intro k v
      simp only [freshVar, Term.eval, σ', τN, show ¬ N + Nat.pair k v < N by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, Nat.unpair_pair, k.isLt, ↓reduceDIte]
    -- The renaming of a view atom's view, composed with `σ'`, is the witness.
    have hview : ∀ (k : Fin Q'.atoms.length) j ts, Q'.atoms[k] = (Sum.inr j, ts) →
        ts.length = (V j).head.length ∧
          ∀ v, (headSubst N k (V j).head ts v).eval σ' = τF k v := by
      intro k j ts hQk
      obtain ⟨-, hτh⟩ := hτF k j ts hQk
      have hmem : (Sum.inr j, ts) ∈ Q'.atoms := hQk ▸ List.getElem_mem k.isLt
      have hlen : ts.length = (V j).head.length := by
        simpa using (congrArg List.length hτh).symm
      refine ⟨hlen, fun v => ?_⟩
      unfold headSubst
      split_ifs with hv
      · rw [List.getD_eq_getElem _ _ (hlen ▸ hv), eval_eq_of_termBound_le
          ((termBound_le_termsBound (List.getElem_mem _)).trans (hatom _ hmem)) hagree]
        have h1 := List.getElem_of_eq hτh (by simpa using hv)
        simp only [List.getElem_map, List.getElem_idxOf hv, Term.eval] at h1
        exact h1.symm
      · exact hfresh k v
    refine ⟨σ', ⟨fun b hb => ?_, fun c hc => ?_⟩, map_eval_eq_of_termsBound_le hhead hagree⟩
    · simp only [expand, ← hN, List.mem_flatMap] at hb
      obtain ⟨k, -, hb⟩ := hb
      rcases hQk : Q'.atoms[k] with ⟨r | j, ts⟩
      · rw [hQk] at hb
        simp only [expandAtom, List.mem_singleton] at hb
        subst hb
        have hmem : (Sum.inl r, ts) ∈ Q'.atoms := hQk ▸ List.getElem_mem k.isLt
        rw [map_eval_eq_of_termsBound_le (hatom _ hmem) hagree]
        exact hσa _ hmem
      · rw [hQk] at hb
        obtain ⟨hτ, -⟩ := hτF k j ts hQk
        obtain ⟨-, hC⟩ := hview k j ts hQk
        simp only [expandAtom, List.mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have := hτ.1 a ha
        simpa [List.map_map, Function.comp_def, Term.eval_subst, hC] using this
    · simp only [expand, ← hN, List.mem_append, List.mem_flatMap] at hc
      rcases hc with hc | ⟨k, -, hc⟩
      · have h := hσc c hc
        simpa only [Comparison.Holds, eval_eq_of_termBound_le (hcomp c hc).1 hagree,
          eval_eq_of_termBound_le (hcomp c hc).2 hagree] using h
      · rcases hQk : Q'.atoms[k] with ⟨r | j, ts⟩
        · rw [hQk] at hc
          simp [expandAtom] at hc
        · rw [hQk] at hc
          obtain ⟨hτ, hτh⟩ := hτF k j ts hQk
          obtain ⟨hlen, hC⟩ := hview k j ts hQk
          have hmem : (Sum.inr j, ts) ∈ Q'.atoms := hQk ▸ List.getElem_mem k.isLt
          have hσ'τ : (fun v => (headSubst N k (V j).head ts v).eval σ') = τF k := funext hC
          simp only [expandAtom, arityGuard, hlen, ↓reduceIte, List.append_nil, List.mem_append,
            List.mem_map, headEqualities, List.mem_filter, List.mem_range] at hc
          rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩
          · rw [Comparison.holds_subst, hσ'τ]
            exact hτ.2 c₀ hc₀
          · simp only [Comparison.Holds, CompOp.Holds, Term.eval_subst, hσ'τ,
              List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi)]
            rw [eval_eq_of_termBound_le
              ((termBound_le_termsBound (List.getElem_mem _)).trans (hatom _ hmem)) hagree]
            have h1 := List.getElem_of_eq hτh (by simpa using hi)
            simpa only [List.getElem_map] using h1

/-- **Rewritings and expansions.** A query `Q'` over the database relation names and the view names
that contains at least one view atom is a rewriting of `Q` using the views exactly when its
expansion `expand V Q'` is equivalent to `Q`.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Section 3, proof of Lemma 3.3 (p. 98), where the expansion of a rewriting is
equivalent to the query. -/
theorem isRewriting_iff_equivalent_expand (V : Fin m → ComparisonQuery ℕ)
    (Q : ComparisonQuery ℕ) {Q' : ComparisonQuery (ℕ ⊕ Fin m)} (hQ' : UsesView Q') :
    IsRewriting V Q Q' ↔ Equivalent (expand V Q') Q := by
  simp only [IsRewriting, hQ', and_true, AnswersAs, Equivalent, answers_expand]

end Cslib.Databases.ConjunctiveQueries.UsingViews
