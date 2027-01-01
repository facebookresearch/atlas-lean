/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Flexible capacity and joint bucket loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, keys at hash addresses, pp. 66–67; §3.6, frequency moments, pp. 75–76. Vadhan discusses
hash addresses and frequency moments. The shared-spare readout and its dependence characterization
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SharedSpareOverflowDependence
open Finset

/-- **Advantage of postponing assignment of one spare slot.** In terms of the
two individual overflow chances and the chance of simultaneous overflow, adaptive assignment
saves the probability of their union. The best fixed assignment saves the larger marginal
chance, counting one saved overflow item whenever the assigned bin overflows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, keys at hash addresses, pp. 66–67; §3.6, frequency moments, pp. 75–76. Vadhan models keys
stored at hash addresses. This two-bin reserve-slot experiment is defined here. -/
def gain (a b c : ℝ) := a+b-c-max a b

/-- **Marginal overflow curves and the spare premium recover the joint loads.**
Each scenario of two finite integer loads has positive mass. A threshold is tested by asking
whether the load exceeds it. Here thresholds are indexed by the first overflowing load, so
zero tests every scenario. The premium equals the smaller marginal tail minus the joint tail;
four consecutive joint tails give the exact cell mass. All premiums vanish precisely when no
two scenarios have their two loads in strictly opposite orders. Summing the tail deficits
gives the gap between the upper product-moment bound and the actual product moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, keys at hash addresses, pp. 66–67; §3.6, frequency moments, pp. 75–76. Vadhan considers
hash addresses and frequency moments. The spare value, its finite inversion and its equality
cases are proved here. -/
theorem recover {I : Type*} [Fintype I] (w : I → ℝ) (pos : ∀ i, 0 < w i) (X Y : I → ℕ)
    (N : ℕ) (cap : ∀ i, X i ≤ N ∧ Y i ≤ N) :
    let tail := fun (P : I → Bool) ↦ ∑ i,if P i then w i else 0
    let A := fun a ↦ tail (fun i ↦ decide (a ≤ X i));
    let B := fun b ↦ tail (fun i ↦ decide (b ≤ Y i))
    let J := fun a b ↦ tail (fun i ↦ decide (a ≤ X i ∧ b ≤ Y i))
    let G := fun a b ↦ gain (A a) (B b) (J a b)
    let T := fun a b ↦ min (A a) (B b)-G a b
    (∀ a b,T a b=J a b) ∧
      (∀ a b,T a b-T (a+1) b-T a (b+1)+T (a+1) (b+1)=
        tail (fun i ↦ decide (X i=a ∧ Y i=b))) ∧
      ((∀ a b,G a b=0) ↔ ∀ i j,X i < X j → Y j ≤ Y i → Y i=Y j) ∧
      (∑ a ∈ range N,∑ b ∈ range N,G (a+1) (b+1))=
        (∑ a ∈ range N,∑ b ∈ range N,min (A (a+1)) (B (b+1)))-∑ i,w i*(X i)*(Y i) := by
  classical
  intro tail A B J G T
  have formula a b : G a b=min (A a) (B b)-J a b := by dsimp [G,gain]; grind
  have table a b : T a b=J a b := by dsimp [T]; rw [formula]; ring
  have exclusive a b : A a-J a b=∑ i,if a ≤ X i ∧ Y i < b then w i else 0 := by
    dsimp [A,J,tail]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> grind
  have other a b : B b-J a b=∑ i,if b ≤ Y i ∧ X i < a then w i else 0 := by
    dsimp [B,J,tail]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> grind
  have empty (P : I → Prop) [DecidablePred P] : (∑ i,if P i then w i else 0)=0 ↔ ∀ i,¬P i := by
    constructor
    · intro e i yes; have non j (_ : j∈(univ : Finset I)) : 0 ≤ (if P j then w j else 0) := by
                        split_ifs <;> first | exact (pos j).le | exact le_rfl
      have z := (sum_eq_zero_iff_of_nonneg non).mp e i (mem_univ i); simp [yes,(pos i).ne'] at z
    · intro h; simp [h]
  have zeros a b : G a b=0 ↔ (∀ i,¬(a ≤ X i ∧ Y i < b)) ∨ (∀ i,¬(b ≤ Y i ∧ X i < a)) := by
    rw [← empty,← empty,← exclusive,← other,formula]
    have p : 0 ≤ A a-J a b := by
      rw [exclusive]; exact sum_nonneg (fun i _ ↦ by split_ifs <;> first | exact (pos i).le | rfl)
    have q : 0 ≤ B b-J a b := by
      rw [other]; exact sum_nonneg (fun i _ ↦ by split_ifs <;> first | exact (pos i).le | rfl)
    grind
  refine ⟨table,?_,⟨?_,?_⟩,?_⟩
  · intro a b; simp_rw [table]; dsimp [J,tail]
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _; simp only [decide_eq_true_eq]; split_ifs <;> grind
  · intro z i j ord rev; rcases (zeros (X j) (Y i)).mp (z _ _) with h|h
    · by_contra ne; exact h j ⟨le_rfl,by omega⟩
    · exact (h i ⟨le_rfl,ord⟩).elim
  · intro chain a b; apply (zeros a b).mpr; by_contra! bad
    obtain ⟨⟨i,hi,yi⟩,j,yj,xj⟩ := bad; have e := chain j i (by omega) (by omega); omega
  · simp_rw [formula,sum_sub_distrib]; congr 1
    dsimp [J,tail]; rw [sum_comm]; apply Eq.trans (sum_congr rfl (fun b _ ↦ sum_comm))
    rw [sum_comm]; apply sum_congr rfl; intro i _
    have inside a b : (if decide (a+1 ≤ X i ∧ b+1 ≤ Y i) then w i else 0)=
        (if a < X i then (if b < Y i then w i else 0) else 0) := by split_ifs <;> grind
    simp_rw [inside]; have count (v : ℕ) (le : v ≤ N) (c : ℝ) :
        (∑ j ∈ range N,if j < v then c else 0)=v*c := by
      rw [← sum_filter]; have h : (range N).filter (fun j ↦ j < v)=range v := by ext j; simp; omega
      rw [h,sum_const,card_range,nsmul_eq_mul]
    simp_rw [count _ (cap i).1]; rw [← mul_sum,count _ (cap i).2]; ring

end MathlibExt.Combinatorics.SharedSpareOverflowDependence
