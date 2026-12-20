/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# Directed reachability under independent vertex failures

A survival mask is counted once, not once per successful path. When a vertex survives, add the
shortcuts through it to the current reachability table. When it fails, leave that table alone.
Require both endpoints to survive, including for a path of length zero.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. We use
the node-failure model in the first sentence, consistent with the denominator $2^n$.
-/

public section

namespace ComplexityTheory.VertexReliability

open Finset Relation

variable {V : Type*} [DecidableEq V]

/-- **A surviving directed path.**
For an adjacency table on vertices $V$, a set $S$ of surviving vertices and endpoints $a,b$,
both endpoints must belong to $S$ and a directed walk from $a$ to $b$ must stay in $S$.
The graph need not be symmetric. A surviving vertex reaches itself using no edges.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The example introduces fair node failures. Here the surviving subgraph is induced by the
retained vertex mask, and both endpoints must be retained. -/
@[expose] def Survives (edge : V → V → Bool) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ edge x y = true) a b

private inductive Via (edge : V → V → Bool) (A : Finset V) : V → V → Prop where
  | same (v) : Via edge A v v
  | step {u v} : edge u v = true → Via edge A u v
  | join {u v w} : v ∈ A → Via edge A u v → Via edge A v w → Via edge A u w

omit [DecidableEq V] in
private theorem monoVia {e : V → V → Bool} {A B : Finset V} (h : A ⊆ B) {u w}
    (p : Via e A u w) : Via e B u w := by
  induction p with
  | same => exact .same _
  | step he => exact .step he
  | join hi _ _ hp hq => exact .join (h hi) hp hq

private theorem via_insert (e : V → V → Bool) (A : Finset V) (v u w : V) :
    Via e (insert v A) u w ↔ Via e A u w ∨ (Via e A u v ∧ Via e A v w) := by
  constructor
  · intro h; induction h with
    | same => exact .inl (.same _)
    | step he => exact .inl (.step he)
    | @join a i b hi _ _ h1 h2 =>
      rcases mem_insert.mp hi with rfl | hi
      · exact .inr ⟨h1.elim id And.left, h2.elim id And.right⟩
      · rcases h1 with l | ⟨l,l'⟩ <;> rcases h2 with r | ⟨r,r'⟩
        · exact .inl (.join hi l r)
        · exact .inr ⟨.join hi l r,r'⟩
        · exact .inr ⟨l,.join hi l' r⟩
        · exact .inr ⟨l,r'⟩
  · have up {x y} := @monoVia V e A (insert v A) (subset_insert v A) x y
    rintro (h | ⟨l,r⟩)
    · exact up h
    · exact .join (mem_insert_self ..) (up l) (up r)

omit [DecidableEq V] in
private theorem survival_iff (e : V → V → Bool) (S : Finset V) (a b : V) :
    Survives e S a b ↔ a ∈ S ∧ b ∈ S ∧ Via e S a b := by
  constructor
  · rintro ⟨ha,hb,h⟩; refine ⟨ha,hb,?_⟩
    induction h with
    | refl => exact .same _
    | tail _ he ih => exact .join he.1 (ih he.1) (.step he.2.2)
  · rintro ⟨ha,hb,h⟩; refine ⟨ha,hb,?_⟩
    induction h with
    | same => exact .refl
    | step he => exact .single ⟨ha,hb,he⟩
    | join hi _ _ ih1 ih2 => exact (ih1 ha hi).trans (ih2 hi hb)

private def shortcut (D : V → V → Bool) (v a b : V) := D a b || (D a v && D v b)

private def enumerate (a b : V) (todo : List V) (D : V → V → Bool) (need : Finset V) : ℕ :=
  match todo with
  | [] => if need = ∅ ∧ D a b then 1 else 0
  | v :: vs => enumerate a b vs D need + enumerate a b vs (shortcut D v) (need.erase v)

/-- **Counting successful survival masks by including or skipping vertices.**
Given a directed Boolean adjacency table, endpoints $a,b$, and an enumeration of vertices,
count the branches on which both endpoints survive and a surviving path connects them. An
included vertex supplies shortcuts for subsequent vertices; a skipped vertex supplies none.
A list containing each vertex once represents independent fair keep/fail decisions.

Source: Arora and Barak, 8 January 2007 draft, Example 9.1, p. 171,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source identifies the favorable
subgraph count. The executable shortcut recursion, which does not count paths, is given here. -/
def count (e : V → V → Bool) (a b : V) (vs : List V) : ℕ :=
  enumerate a b vs (fun x y ↦ decide (x = y) || e x y) {a,b}

open scoped Classical in
private theorem enumerate_eq (e : V → V → Bool) (a b : V) (vs : List V) (D : V → V → Bool)
    (need A : Finset V) (hd : ∀ x y, D x y = true ↔ Via e A x y) (hn : vs.Nodup) :
    enumerate a b vs D need = ∑ S ∈ vs.toFinset.powerset,
      (if need ⊆ S ∧ Via e (A ∪ S) a b then 1 else 0 : ℕ) := by
  classical
  induction vs generalizing D need A with
  | nil => simp only [enumerate, List.toFinset_nil, powerset_empty, sum_singleton, union_empty,
        subset_empty, hd]
  | cons v vs ih =>
    rw [List.nodup_cons] at hn
    have hv : v ∉ vs.toFinset := by simpa using hn.1
    simp only [enumerate, List.toFinset_cons, sum_powerset_insert hv]
    rw [ih D need A hd hn.2, ih (shortcut D v) (need.erase v) (insert v A) (by
      intro x y; simp [shortcut, hd, via_insert]) hn.2]
    congr 1; apply sum_congr rfl; intro S _
    have hs : need.erase v ⊆ S ↔ need ⊆ insert v S := by
      simp [subset_iff]; grind
    simp only [hs, insert_union, union_insert]

open scoped Classical in
/-- **The enumeration counts masks with an actual surviving directed path.**
Given a finite directed graph, endpoints $a,b$, and a list enumerating the vertices exactly
once, the number returned by the shortcut recursion equals the number of vertex subsets on
which both endpoints survive and $a$ reaches $b$ in the induced graph. Multiple paths in one
mask do not give extra multiplicity; a repeated endpoint requires just one surviving vertex.

Source: Arora and Barak, 8 January 2007 draft, Example 9.1, p. 171,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source counts favorable subgraphs
under fair failures. Here the count is indexed by surviving vertices, including isolated ones. -/
theorem count_eq [Fintype V] (e : V → V → Bool) (a b : V) (vs : List V)
    (hn : vs.Nodup) (hall : vs.toFinset = univ) :
    count e a b vs = (univ.filter fun S : Finset V ↦ Survives e S a b).card := by
  classical
  have hd (x y) : (decide (x = y) || e x y) = true ↔ Via e ∅ x y := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; constructor
    · rintro (rfl | h)
      · exact .same _
      · exact .step h
    · intro h; cases h with
      | same => exact .inl rfl
      | step h => exact .inr h
      | join hi _ _ => simp at hi
  rw [count, enumerate_eq e a b vs _ _ ∅ hd hn, hall, powerset_univ, sum_boole]
  simp [survival_iff, Finset.insert_subset_iff, and_assoc]

/-- **Fair vertex-reachability probability as an exact count.**
On a finite directed graph with $n$ vertices, each vertex independently survives with probability
$1/2$, equivalently the surviving vertex set is uniform over all $2^n$ masks. For any endpoints
and any repetition-free vertex enumeration, their connection probability equals the shortcut
count divided by $2^n$. Two masks inducing the same edges remain separate outcomes.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The example specifies fair node failures and a factor of $2^{-n}$ multiplying the favorable
count. Here the masks index vertices; both endpoints of a surviving path must be present. -/
theorem fair_probability [Fintype V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] (e : V → V → Bool) (a b : V) (vs : List V)
    (hn : vs.Nodup) (hall : vs.toFinset = univ) :
    MeasureTheory.Measure.uniformOfFinset (univ : Finset (Finset V)) {S | Survives e S a b} =
      (count e a b vs : ENNReal) / 2 ^ Fintype.card V := by
  classical
  rw [MeasureTheory.Measure.uniformOfFinset_apply, count_eq e a b vs hn hall]
  simp

end ComplexityTheory.VertexReliability
