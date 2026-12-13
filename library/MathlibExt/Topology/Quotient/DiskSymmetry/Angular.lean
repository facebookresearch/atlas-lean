/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Angular powers on the complex plane
-/

public noncomputable section
open Set Metric NormedSpace Filter Topology Complex
namespace Topology.DiskSymmetry

-- The radius is not raised to the nth power. In particular the map extends through the axis.
@[expose]
def angular (n : ℕ) (z : ℂ) : ℂ := ‖z‖ • NormedSpace.normalize (z ^ n)

lemma norm_angular (n : ℕ) (z : ℂ) : ‖angular n z‖ = ‖z‖ := by
  by_cases h : z = 0
  · subst z; simp [angular]
  · simp [angular, -Complex.real_smul, norm_smul, norm_normalize (pow_ne_zero n h)]

lemma angular_one (z : ℂ) : angular 1 z = z := by simp [angular]

lemma continuous_angular (n : ℕ) : Continuous (angular n) := by
  apply continuous_iff_continuousAt.mpr; intro z; by_cases h : z = 0
  · subst z; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [show angular n 0 = 0 by simp [angular], dist_zero_right, norm_angular]
    simpa using hx
  · have f : ContinuousAt (fun x : ℂ => x ^ n) z := continuousAt_id.pow n
    exact continuousAt_id.norm.smul <| (f.norm.inv₀ (norm_ne_zero_iff.mpr (pow_ne_zero n h))).smul f

private lemma read_power {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ‖angular n z‖ ^ n • NormedSpace.normalize (angular n z) = z ^ n := by
  rw [norm_angular]; by_cases h : z = 0
  · subst z; simp [angular, hn]
  · rw [angular, normalize_smul_of_pos (norm_pos_iff.mpr h), normalize_normalize,
      ← norm_pow, norm_smul_normalize]

lemma angular_eq {n : ℕ} (hn : n ≠ 0) (z w : ℂ) : angular n z = angular n w ↔ z ^ n = w ^ n := by
  constructor
  · intro h; rw [← read_power hn z, h, read_power hn w]
  · intro h; have H := congrArg norm h; simp only [norm_pow] at H
    simp [angular, h, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp H]

lemma angular_onto {n : ℕ} (hn : n ≠ 0) : Function.Surjective (angular n) := by
  intro z; by_cases hz : z = 0
  · exact ⟨0, by simp [angular, hz]⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (NormedSpace.normalize z) (Nat.pos_of_ne_zero hn)
  have hpow : ‖u‖ ^ n = 1 ^ n := by rw [← norm_pow, hu, norm_normalize hz, one_pow]
  have hunit := (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp hpow
  refine ⟨‖z‖ • u, ?_⟩
  have eq : (‖z‖ • u) ^ n = ‖z‖ ^ n • NormedSpace.normalize z := by
    simp [Complex.real_smul, mul_pow, hu]
  rw [angular, eq, normalize_smul_of_pos (pow_pos (norm_pos_iff.mpr hz) n), normalize_normalize,
    norm_smul, Real.norm_of_nonneg (norm_nonneg _), hunit, mul_one, norm_smul_normalize]

/-- **Fibers of the radius-preserving angular power are exactly the finite rotation orbits.**
Fix $n\ge1$ and a primitive complex $n$th root $\zeta$. The angular power keeps the radius and
multiplies the argument by $n$, fixing the origin. Two points have the same image precisely when
one is $\zeta^j$ times the other for some $0\le j<n$.

Source: Derived here for the half-turn and quarter-turn posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1, 3), printed p. 121. -/
theorem angular_fiber {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (z w : ℂ) :
    angular n z = angular n w ↔ ∃ j < n, w = ζ ^ j * z := by
  rw [angular_eq hn]; have : NeZero n := ⟨hn⟩
  constructor
  · intro e; by_cases hz : z = 0
    · subst z; simp [hn] at e; exact ⟨0, Nat.pos_of_ne_zero hn, by simpa [hn] using e.symm⟩
    · have hr : (w / z) ^ n = 1 := by rw [div_pow, ← e, div_self (pow_ne_zero _ hz)]
      obtain ⟨j, hj, he⟩ := hζ.eq_pow_of_pow_eq_one hr
      exact ⟨j, hj, by rw [he, div_mul_cancel₀ _ hz]⟩
  · rintro ⟨j, _, rfl⟩; rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one]; simp

end Topology.DiskSymmetry
