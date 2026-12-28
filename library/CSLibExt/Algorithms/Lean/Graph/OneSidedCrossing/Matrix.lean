/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Contributions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import MathlibExt.Combinatorics.Graph.TwoLayerSegmentCrossing
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# From edge pairs to the crossing matrix

Filter pairs of edge occurrences by strict order of their fixed endpoints. A surviving
pair contributes exactly when its two movable endpoints occur in reverse order. Count
these contributions in an array of arrays before solving over subsets.
-/

public section

namespace Cslib.Algorithms.Lean.OneSidedCrossing

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma pair_mem {l : List β} (distinct : l.Nodup) (a b : β) :
    (a,b) ∈ pairs l ↔ a ∈ l ∧ b ∈ l ∧ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp [pairs]
  | cons z l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    by_cases za : z = a <;> by_cases zb : z = b
    · subst a; subst b; simp [pairs,ih nd,fresh]
    · subst a; simp [pairs,ih nd,fresh,List.idxOf_cons_ne _ zb,Ne.symm zb]
    · subst b; simp [pairs,ih nd,fresh,List.idxOf_cons_ne _ za,za]
    · simp [pairs,ih nd,List.idxOf_cons_ne _ za,List.idxOf_cons_ne _ zb,za,Ne.symm za,Ne.symm zb]

omit [DecidableEq β] in
private lemma pairs_nodup {l : List β} (nd : l.Nodup) : (pairs l).Nodup := by
  classical
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨tail.map (fun _ _ eq => congrArg Prod.snd eq),ih tail,?_⟩
    intro a ma b mb h; obtain ⟨y,_,rfl⟩ := List.mem_map.mp ma; subst b
    exact fresh ((pair_mem tail x y).mp mb).1

private lemma count_matrix {γ : Type*} [DecidableEq γ] (order items : List γ) (nd : order.Nodup) :
    (order.map (fun x => items.count x)).sum = items.countP (fun x => decide (x ∈ order)) := by
  induction items with
  | nil => simp
  | cons y ys ih =>
    have cnt : ∀ x, (y::ys).count x = ys.count x + (if x = y then 1 else 0) := by
      intro x; by_cases h : x = y <;> simp [h,Ne.symm]
    simp_rw [cnt]; rw [← List.sum_toFinset _ nd,Finset.sum_add_distrib,List.sum_toFinset _ nd,ih]
    by_cases h : y ∈ order <;> simp [h]

private def records (U : List α) (E : List (α × β)) : List (β × β) :=
  (((E.product E).filter fun p => decide (U.idxOf p.1.1 < U.idxOf p.2.1)).map
    fun p => (p.2.2,p.1.2))

/-- **Directed cost of placing one free vertex before another.** For `a` before `b`,
count incident edge pairs whose fixed endpoint at `b` is strictly earlier than the one at
`a`. Parallel entries are occurrences, not a deduplicated set. Diagonal entries are never
used by an order of distinct free vertices.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3, Eq. (2), p.
5](https://arxiv.org/pdf/2409.01942v1#page=5), for the constant crossing contribution between
two ordered blocks. -/
def pairCost (U : List α) (E : List (α × β)) (a b : β) := (records U E).count (a,b)

/-- **Exact original crossing count.** The matrix score equals the literal strict-rank
inversion count over ordered pairs of edge-list entries. Each crossing pair is counted
once, and sharing either endpoint makes both orientations fail. Isolated free vertices
may occur anywhere. Membership of the fixed endpoints is only needed to interpret their
indices as vertex positions, not for this counting identity.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [§1, p. 2 and Lemma 3, p.
5](https://arxiv.org/pdf/2409.01942v1#page=5). The identity for the explicit edge-list count is
proved here. -/
theorem score_eq_edge_pairs (U : List α) (E : List (α × β)) (l : List β) (nd : l.Nodup)
    (ends : ∀ e ∈ E, e.2 ∈ l) : value (pairCost U E) l = (E.product E).countP (fun p =>
      decide (U.idxOf p.1.1 < U.idxOf p.2.1 ∧ l.idxOf p.2.2 < l.idxOf p.1.2)) := by
  unfold value pairCost; rw [count_matrix _ _ (pairs_nodup nd)]
  simp only [records,List.countP_map,List.countP_filter,Function.comp_apply]
  apply List.countP_congr; intro p m; obtain ⟨h,j⟩ := List.mem_product.mp m
  simp [pair_mem nd,ends _ h,ends _ j,and_comm]

/-- **Edge geometry for fixed increasing starts.** Use integer rank coordinates on two
parallel lines, regarded as rational numbers. If one edge starts earlier, the other ends
earlier exactly when there is a unique common height strictly inside the drawing. This
counts crossing edge pairs rather than distinct intersection points.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [§1, p. 2](https://arxiv.org/pdf/2409.01942v1#page=2),
for the straight-line two-level drawing. -/
theorem rank_crossing (U : List α) (l : List β) (e f : α × β) (h : U.idxOf e.1 < U.idxOf f.1) :
    (∃! t : ℚ, 0 < t ∧ t < 1 ∧ TwoLayerDrawing.position (U.idxOf e.1 : ℚ) (l.idxOf e.2 : ℚ) t =
      TwoLayerDrawing.position (U.idxOf f.1 : ℚ) (l.idxOf f.2 : ℚ) t) ↔
        l.idxOf f.2 < l.idxOf e.2 := by
  exact_mod_cast (TwoLayerDrawing.crossing_iff (b := (l.idxOf e.2 : ℚ)) (d := (l.idxOf f.2 : ℚ))
    (show (U.idxOf e.1 : ℚ) < (U.idxOf f.1 : ℚ) by exact_mod_cast h))

/-- **Materialized crossing-cost matrix.** Translate all fixed-order comparisons to a
list of oriented records once; tabulate their counts for the supplied free labels.
Subsequent subset transitions read stored entries, not the original edge pairs.

Source: classical ordered-pair contribution in S. Caroppo, G. Da Lozzo and G. Di Battista,
*Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3,
p. 5](https://arxiv.org/pdf/2409.01942v1#page=5); the array representation is given here. -/
def matrix (U : List α) (W : List β) (E : List (α × β)) : Array (Array ℕ) :=
  let P := records U E
  (W.map fun a => (W.map fun b => P.count (a,b)).toArray).toArray

/-- **Read an entry by original free labels.** An out-of-bounds array index gives zero.
An absent label has index `W.length`, so it gives zero for the square matrix built from
`W`, but not necessarily for a larger array supplied directly.

Source: matrix interface here for S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum
Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Lemma
3](https://arxiv.org/pdf/2409.01942v1#page=5). -/
@[expose] def lookup (W : List β) (D : Array (Array ℕ)) (a b : β) : ℕ :=
  ((D[W.idxOf a]?.getD #[])[W.idxOf b]?).getD 0

/-- **Reading the matrix recovers the original pair cost.** Free labels need not be
contiguous integers, numbered in input order, or incident to an edge.

Source: verified here for the block contribution of S. Caroppo, G. Da Lozzo and G. Di Battista,
*Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Lemma
3](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem lookup_matrix (U : List α) (W : List β) (E : List (α × β)) {a b : β} (ha : a ∈ W)
    (hb : b ∈ W) : lookup W (matrix U W E) a b = pairCost U E a b := by
  simp [lookup,matrix,pairCost,List.getElem?_idxOf ha,List.getElem?_idxOf hb]

end Cslib.Algorithms.Lean.OneSidedCrossing
