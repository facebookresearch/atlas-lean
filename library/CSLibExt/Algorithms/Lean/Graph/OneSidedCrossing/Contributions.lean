/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Tauto

/-!
# Ordered crossing contributions

For a pair-cost matrix, sum one directed entry for each pair of free vertices in their
chosen order. Concatenation separates the two internal costs from a term independent
of how either block is ordered. Appending one vertex gives the subset recurrence.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.OneSidedCrossing

variable {α : Type*}

/-- **Free-vertex pairs in their left-to-right order.** Each occurrence contributes a
pair with each later occurrence. For a list without duplicates no ordered pair is repeated.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3, p.
5](https://arxiv.org/pdf/2409.01942v1#page=5), for crossings contributed by ordered blocks. -/
def pairs : List α → List (α × α)
  | [] => []
  | a::xs => xs.map (Prod.mk a) ++ pairs xs

/-- **Score of a free-layer order.** Sum the directed pair costs, once per pair in
left-to-right order. A cost for `a` before `b` need not equal that for `b` before `a`.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3 and Eq.
(2)](https://arxiv.org/pdf/2409.01942v1#page=5). -/
def value (c : α → α → ℕ) (l : List α) : ℕ := ((pairs l).map (fun p => c p.1 p.2)).sum

private theorem cons_value (c : α → α → ℕ) (a : α) (xs : List α) :
    value c (a::xs) = (xs.map (c a)).sum + value c xs := by
  simp [value,pairs,List.map_map,Function.comp_def]

/-- **Crossing cost between consecutive blocks.** When all of `L` precedes all of `R`,
their contribution sums `c a b` for `a` in `L`, `b` in `R` independently of the two
internal orders.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3, Eq. (2), p.
5](https://arxiv.org/pdf/2409.01942v1#page=5). -/
def between (c : α → α → ℕ) (L R : List α) := (L.map (fun a => (R.map (c a)).sum)).sum

/-- **Two-block decomposition.** The cost of a concatenation is the two internal costs
plus the crossings between the blocks. The identity also holds for repeated list entries.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3, Eq. (2), p.
5](https://arxiv.org/pdf/2409.01942v1#page=5), specialized here to an explicit pair matrix. -/
theorem value_append (c : α → α → ℕ) (L R : List α) :
    value c (L ++ R) = value c L + value c R + between c L R := by
  induction L with
  | nil => simp [value,pairs,between]
  | cons a L ih => simp only [List.cons_append,cons_value,ih,List.map_append,List.sum_append,
      between,List.map_cons,List.sum_cons] at *; omega

/-- **Appending a last vertex.** The new cost depends only on the preceding vertex
multiset and on the new last vertex, not the order used to achieve the prefix optimum.

Source: singleton split of S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for
One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Eq. (3), p.
6](https://arxiv.org/pdf/2409.01942v1#page=6). -/
theorem value_snoc (c : α → α → ℕ) (l : List α) (x : α) :
    value c (l ++ [x]) = value c l + (l.map (fun a => c a x)).sum := by
  rw [value_append]; simp [between,value,pairs]

/-- **Adjacent exchange.** Swapping neighbors changes only their mutual contribution.
The equality is written additively so that neither orientation loses information to
truncated natural subtraction.

Source: derived here from the ordered-block decomposition of S. Caroppo, G. Da Lozzo and G. Di
Battista, *Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024),
[Lemma 3](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem swap_cost (c : α → α → ℕ) (L R : List α) (a b : α) :
    value c (L ++ a::b::R) + c b a = value c (L ++ b::a::R) + c a b := by
  have eq : between c L (a::b::R) = between c L (b::a::R) := by
    unfold between; congr 1; apply List.map_congr_left; intro _ _; simp [Nat.add_left_comm]
  rw [value_append,value_append,eq]; simp only [cons_value,List.map_cons,List.sum_cons]; omega

private theorem symm_perm (c : α → α → ℕ) (sym : ∀ x y, c x y = c y x) {L R : List α}
    (perm : L.Perm R) : value c L = value c R := by
  induction perm with
  | nil => rfl
  | cons a p ih => rw [cons_value,cons_value,ih,(p.map (c a)).sum_eq]
  | swap a b l => have := swap_cost c [] l b a; simp only [List.nil_append,sym a b] at this; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- **Order-independent pair lower bound.** Choosing the cheaper direction separately
for every pair gives a lower bound on every permutation. These choices can form a cycle,
so equality is not automatic.

Source: derived here from the pair decomposition of S. Caroppo, G. Da Lozzo and G. Di Battista,
*Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Lemma
3](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem pair_lower_bound (c : α → α → ℕ) {L R : List α} (perm : L.Perm R) :
    value (fun a b => min (c a b) (c b a)) L ≤ value c R := by
  rw [symm_perm _ (fun _ _ => min_comm ..) perm]
  unfold value; induction pairs R with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (min_le_left ..) ih

/-- **Cost above the independent-pair bound.** The excess is exactly the total penalty
for orienting pairs in the more expensive direction. Equal-cost pairs never contribute.
This equality accounts for the fact that pair choices must fit a single permutation.

Source: derived here from the additive block costs of S. Caroppo, G. Da Lozzo and G. Di
Battista, *Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024),
[Lemma 3, p. 5](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem excess_eq (c : α → α → ℕ) {W q : List α} (perm : q.Perm W) :
    value c q = value (fun a b => min (c a b) (c b a)) W +
      value (fun a b => c a b - c b a) q := by
  rw [symm_perm _ (fun _ _ => min_comm ..) perm.symm]; unfold value
  induction pairs q with
  | nil => rfl
  | cons x xs ih =>
    have unitCost (a b : ℕ) : a = min a b + (a-b) := by omega
    simp only [List.map_cons,List.sum_cons] at ih ⊢; have := unitCost (c x.1 x.2) (c x.2 x.1); omega

/-- **When the pair bound is exact for a given order.** It is exact precisely when
every earlier-later pair of free vertices is oriented in a cheapest direction. Thus a
cycle of strict preferences prevents attainment even though each pair can be optimized alone.

Source: criterion derived here from the pair decomposition of S. Caroppo, G. Da Lozzo and G. Di
Battista, *Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024),
[Lemma 3](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem hits_bound_iff (c : α → α → ℕ) {W q : List α} (perm : q.Perm W) :
    value c q = value (fun a b => min (c a b) (c b a)) W ↔
      q.Pairwise (fun a b => c a b ≤ c b a) := by
  rw [excess_eq c perm,Nat.add_eq_left]; clear perm W
  induction q with
  | nil => simp [value,pairs]
  | cons x q ih =>
    rw [cons_value,Nat.add_eq_zero_iff,List.pairwise_cons,ih]
    apply and_congr_left; intro ordered; clear ih ordered
    induction q with
    | nil => simp
    | cons a q jh =>
      simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le,
        List.forall_mem_cons]; exact and_congr_right (fun _ => jh)

end Cslib.Algorithms.Lean.OneSidedCrossing
