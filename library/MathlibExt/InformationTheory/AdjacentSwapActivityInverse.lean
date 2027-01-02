/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inverse activities for a disjoint adjacent-swap channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption models, pp. 132–134. Vadhan considers corruption of words. The
hard-exclusion swap channel and recovery from edge marginals are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AdjacentSwapActivityInverse

/-- **Partition sum for disjoint swaps along one side of a marked edge.** A list gives
edge activities, nearest edge first. The sum of products over every legal pattern splits
according as the first edge is unused or used: using it excludes the next edge. Empty
patterns carry weight one, also when a side of the marked edge is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption models, pp. 132–134. Vadhan describes corrupted words. This
weighted channel for nonoverlapping adjacent transpositions is defined here. -/
def partition : List ℝ → ℝ
  | [] => 1
  | a::L => partition L+a*partition L.tail
termination_by L => L.length

/-- **The empty path and the first-edge decomposition of the partition sum.** A used
first edge excludes its neighbor. Thus the used branch counts patterns on the tail of
the remaining list, while the unused branch retains that whole list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption models, pp. 132–134. The adjacent-swap channel decomposition is
derived here. -/
theorem splitFirst : partition []=1 ∧ ∀ a L,partition (a::L)=partition L+a*partition L.tail := by
  constructor
  · rw [partition]
  · intro a L; rw [partition]

private theorem positive (L : List ℝ) (ok : ∀ x ∈ L, 0 ≤ x) : 0 < partition L := by
  induction L using List.twoStepInduction with
  | nil => simp [partition]
  | singleton a => have h := ok a (by simp); simp [partition]; linarith
  | cons_cons a b L ih jh =>
    rw [partition]; apply add_pos_of_pos_of_nonneg
    · exact jh b (fun x hx ↦ ok x (List.mem_cons_of_mem _ hx))
    · exact mul_nonneg (ok a (by simp)) (ih (fun x hx ↦ ok x (by simp [hx]))).le

/-- **Three adjacent edge marginals give the activity of the middle swap.** Take a
marked edge with nonnegative activity and a finite path of nonnegative activities extending
on each side, listed outward from the edge. Let $p$ be its occupation probability and $l,r$ the
occupations of its immediate neighbors, using zero for a missing neighbor. Its activity
is $p(1-p)/((1-p-l)(1-p-r))$, with both denominator factors positive. The formula does
not require the activities, lengths or partition sums farther from the edge as inputs
once those marginals are known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption models, pp. 132–134. Vadhan studies errors affecting word
coordinates. The inverse for a path of weighted adjacent exchanges is derived here. -/
theorem recover (L R : List ℝ) (a : ℝ) (pa : 0 ≤ a) (pl : ∀ x ∈ L, 0 ≤ x)
    (pr : ∀ x ∈ R, 0 ≤ x) :
    let Z := partition L*partition R+a*partition L.tail*partition R.tail
    let p := a*partition L.tail*partition R.tail/Z
    let l := (partition L-partition L.tail)*partition R/Z
    let r := partition L*(partition R-partition R.tail)/Z
    0 < 1-p-l ∧ 0 < 1-p-r ∧ p*(1-p)/((1-p-l)*(1-p-r))=a := by
  intro Z p l r
  have tl : 0 < partition L.tail := positive _ (fun x hx ↦ pl x (List.mem_of_mem_tail hx))
  have tr : 0 < partition R.tail := positive _ (fun x hx ↦ pr x (List.mem_of_mem_tail hx))
  have A := positive L pl; have B := positive R pr
  have zp : 0 < Z := add_pos_of_pos_of_nonneg (mul_pos A B) (mul_nonneg (mul_nonneg pa tl.le) tr.le)
  have lp : (1-p-l)*Z=partition L.tail*partition R := by
    dsimp only [p,l]; field_simp [zp.ne']; dsimp [Z]; ring
  have rp : (1-p-r)*Z=partition L*partition R.tail := by
    dsimp only [p,r]; field_simp [zp.ne']; dsimp [Z]; ring
  have cp : (1-p)*Z=partition L*partition R := by
    dsimp only [p]; field_simp [zp.ne']; dsimp [Z]; ring
  have pp : p*Z=a*partition L.tail*partition R.tail := div_mul_cancel₀ _ zp.ne'
  have u := (mul_pos_iff_of_pos_right zp).mp (lp ▸ mul_pos tl B)
  have v := (mul_pos_iff_of_pos_right zp).mp (rp ▸ mul_pos A tr)
  refine ⟨u,v,(div_eq_iff (mul_pos u v).ne').mpr ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 zp.ne'); calc
    p*(1-p)*Z^2=(p*Z)*((1-p)*Z) := by ring
    _=a*((1-p-l)*Z)*((1-p-r)*Z) := by rw [pp,cp,lp,rp]; ring
    _=a*((1-p-l)*(1-p-r))*Z^2 := by ring

end MathlibExt.InformationTheory.AdjacentSwapActivityInverse
