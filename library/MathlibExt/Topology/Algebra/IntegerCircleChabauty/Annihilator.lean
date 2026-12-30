/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Circle
import Mathlib.Tactic

/-!
# Integer and circle annihilators as marked subgroups
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted
local notation "S(" A ")" =>
  {H : Subgroup (Multiplicative A) // IsClosed (H : Set (Multiplicative A))}
attribute [local instance] chabautyTopology

@[expose]
def dual : S(ℤ) ≃ₜ S(UnitAddCircle) := integerChart.symm.trans circleChart

lemma dual_read (n : ℕ) : dual (multiples n) = roots n := by
  rw [← integer_read n]
  exact (congrArg circleChart (integerChart.symm_apply_apply _)).trans (circle_read n)

lemma kills {x : UnitAddCircle} {n : ℕ} : x ∈ group (roots n) ↔
    ∀ k ∈ group (multiples n), k • x = 0 := by
  constructor
  · intro hx k hk; obtain ⟨j, rfl⟩ := (imem ..).mp hk
    rw [mul_comm, mul_smul, natCast_zsmul, (rmem ..).mp hx, smul_zero]
  · intro h; simpa using h (n : ℤ) (AddSubgroup.mem_zmultiples _)

lemma roots_le {a b : ℕ} : group (roots a) ≤ group (roots b) ↔ a ∣ b := by
  cases a with
  | zero =>
    constructor
    · intro h; by_contra no
      have bp : 0 < b := Nat.pos_of_ne_zero (by simpa using no)
      let x : UnitAddCircle := (((1 : ℝ)/(b+1 : ℕ) : ℝ) : UnitAddCircle)
      have hx := (rmem ..).mp (h (show x ∈ group (roots 0) from (rmem ..).mpr (zero_nsmul _)))
      have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
      change addOrderOf (((1 : ℝ)/(b+1 : ℕ) : ℝ) : UnitAddCircle) ∣ b at dv
      rw [AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.succ_pos _)] at dv
      have := Nat.le_of_dvd bp dv; omega
    · rintro ⟨k, rfl⟩; simp
  | succ a =>
    rw [roots_grid (Nat.succ_pos a), AddSubgroup.zmultiples_le, rmem,
      ← addOrderOf_dvd_iff_nsmul_eq_zero,
      AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.succ_pos _)]

/-- **Integer and circle annihilators give an inclusion-reversing Chabauty homeomorphism.**
For the pairing $(k, x)\mapsto kx$ of the discrete integers with the additive circle, the
closed integer subgroups are homeomorphic to the closed circle subgroups by annihilator.
It reverses and reflects inclusion, and sends $n\mathbb Z$ to the kernel of multiplication
by $n$, including the zero label.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, only for the identification of $\mathbb R/\mathbb Z$ with the
multiplicative unit circle. The statement, written for $\mathbb R/\mathbb Z$, is derived here. -/
theorem annihilator_model : (∀ H x, x ∈ group (dual H) ↔ ∀ k ∈ group H, k • x = 0) ∧
    (∀ H K, group (dual H) ≤ group (dual K) ↔ group K ≤ group H) ∧
    ∀ n, dual (multiples n) = roots n := by
  refine ⟨?_, ?_, dual_read⟩
  · intro H x; obtain ⟨n, rfl⟩ := integer_labels.surjective H; rw [dual_read]; exact kills
  · intro H K; obtain ⟨a, rfl⟩ := integer_labels.surjective H
    obtain ⟨b, rfl⟩ := integer_labels.surjective K
    rw [dual_read, dual_read, roots_le]
    exact Int.natCast_dvd_natCast.symm.trans Int.zmultiples_le_zmultiples_iff.symm

end Topology.IntegerCircleChabauty
