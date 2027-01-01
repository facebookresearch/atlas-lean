/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.LinearSystemBackwardError

/-!
# Growth of inverse norms inside the invertibility radius

On a segment to a singular perturbation of norm $1/\lVert A^{-1}\rVert$, the inverse norm
attains the perturbation bound
at every interior radius. Consequently the inverse norms on the entire open ball are unbounded.
-/

public section

open Set MathlibExt.Analysis.Normed.Operator.LinearSystemPerturbation
open MathlibExt.Analysis.InnerProductSpace.LinearSystemBackwardError

namespace InverseNormRadius

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [Nontrivial R]

omit [NormedAlgebra ℝ R] in
private theorem bound_on_ball (A : Rˣ) {t : ℝ} (ht : t < 1) (B : Rˣ)
    (hB : ‖(A : R) - B‖ ≤ t * ‖(↑A⁻¹ : R)‖⁻¹) : ‖(↑B⁻¹ : R)‖ ≤ ‖(↑A⁻¹ : R)‖ / (1 - t) := by
  let z := ‖(↑A⁻¹ : R)‖
  have hz : 0 < z := Units.norm_pos A⁻¹
  have hmul : ‖(A : R) - B‖ * z ≤ t := by
    change ‖(A : R) - B‖ ≤ t * z⁻¹ at hB
    simpa [mul_assoc, hz.ne'] using mul_le_mul_of_nonneg_right hB hz.le
  have H := norm_inverse_sub_le A ((A : R) - B) (hmul.trans_lt ht)
  rw [sub_sub_cancel, Ring.inverse_unit] at H
  exact H.trans (div_le_div_of_nonneg_left hz.le (by linarith) (by linarith))

/-- **Inverse norms along a segment to a singular perturbation.**
Let $A$ be invertible in a nontrivial unital real Banach algebra. Suppose $A-D$ is not invertible
and $\|D\|=1/\|A^{-1}\|$. For $0\leq t<1$, $A-tD$ is invertible, and its inverse norm equals
$\|A^{-1}\|/(1-t)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.16(a,b), p. 33, poses attainment of the singular radius and unbounded inverse norms for
Euclidean operators. The exact interpolation formula under a singular-witness hypothesis in a
real Banach algebra is derived here. -/
theorem along_singular_segment (A : Rˣ) {D : R} (hs : ¬ IsUnit ((A : R) - D))
    (hD : ‖D‖ = ‖(↑A⁻¹ : R)‖⁻¹) {t : ℝ} (ht : 0 ≤ t) (hlt : t < 1) :
    ∃ B : Rˣ, (B : R) = (A : R) - t • D ∧ ‖(↑B⁻¹ : R)‖ = ‖(↑A⁻¹ : R)‖ / (1 - t) := by
  let z := ‖(↑A⁻¹ : R)‖
  have hz : 0 < z := Units.norm_pos A⁻¹
  have hnorm : ‖t • D‖ = t * z⁻¹ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hD]
  obtain ⟨B, hB⟩ := isUnit_sub A (t • D) (by simpa [hnorm, mul_assoc, hz.ne', z] using hlt)
  refine ⟨B, hB, le_antisymm (bound_on_ball A hlt B (by rw [hB, sub_sub_cancel, hnorm])) ?_⟩
  have htail : ¬ IsUnit ((B : R) - (1 - t) • D) := by
    rw [hB, sub_smul, one_smul, sub_sub_sub_cancel_right]; exact hs
  have hbot : 1 ≤ ‖(1 - t) • D‖ * ‖(↑B⁻¹ : R)‖ := le_of_not_gt (htail ∘ isUnit_sub B _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), hD] at hbot
  change 1 ≤ (1 - t) * z⁻¹ * ‖(↑B⁻¹ : R)‖ at hbot
  change z / (1 - t) ≤ _
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  field_simp [hz.ne'] at hbot
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

local notation "L" => E →L[ℝ] E

/-- **Largest inverse norm on a closed ball below the singular radius.**
Let $A$ be an invertible operator on a nonzero finite-dimensional real inner product space and
$0\leq t<1$. On the operator-norm ball $\|B-A\|\leq t/\|A^{-1}\|$, the largest inverse norm
among invertible $B$ is exactly $\|A^{-1}\|/(1-t)$ and is attained.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.16(b), p. 33, asks for unboundedness on the full open ball. This attained maximum on each
smaller closed ball is derived here, using the nearest singular perturbation of part (a). -/
theorem isGreatest_inverse_norm (A : Lˣ) {t : ℝ} (ht : 0 ≤ t) (hlt : t < 1) :
    IsGreatest {v : ℝ | ∃ B : Lˣ, ‖(A : L) - B‖ ≤ t * ‖(↑A⁻¹ : L)‖⁻¹ ∧ ‖(↑B⁻¹ : L)‖ = v}
      (‖(↑A⁻¹ : L)‖ / (1 - t)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨D, hsing, hD⟩ := (isLeast_norm_of_not_isUnit_sub A).1
  obtain ⟨B, hB, hv⟩ := along_singular_segment A hsing hD ht hlt
  refine ⟨⟨B, ?_, hv⟩, ?_⟩
  · rw [hB, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hD]
  · rintro _ ⟨U, hU, rfl⟩; exact bound_on_ball A hlt U hU

/-- **Unbounded inverse norms on the full open ball of invertibility.**
For an invertible operator $A$ on a nonzero finite-dimensional real inner product space, every
operator in the open ball of radius $1/\|A^{-1}\|$ about $A$ is invertible. Their inverse norms
have no finite upper bound.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.2, Exercise 8.2.16(b), p. 33, for Euclidean space. The formulation for nonzero
finite-dimensional real inner product spaces is derived here. -/
theorem unbounded_inverse_norm (A : Lˣ) :
    (∀ B : L, ‖(A : L) - B‖ < ‖(↑A⁻¹ : L)‖⁻¹ → IsUnit B) ∧
    ¬ BddAbove {v : ℝ | ∃ B : Lˣ, ‖(A : L) - B‖ < ‖(↑A⁻¹ : L)‖⁻¹ ∧ ‖(↑B⁻¹ : L)‖ = v} := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let z := ‖(↑A⁻¹ : L)‖
  have hz : 0 < z := Units.norm_pos A⁻¹
  constructor
  · intro B hB
    have H := isUnit_sub A ((A : L) - B) (by
      calc ‖(A : L) - B‖ * z < z⁻¹ * z := mul_lt_mul_of_pos_right hB hz
           _ = 1 := inv_mul_cancel₀ hz.ne')
    rwa [sub_sub_cancel] at H
  · apply not_bddAbove_iff.mpr; intro M
    let q := max 1 (M / z + 1)
    have hq : 1 ≤ q := le_max_left ..
    have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have ht : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)
    have hlt : 1 - q⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr hqp)
    obtain ⟨B, hB, hv⟩ := (isGreatest_inverse_norm A ht hlt).1
    refine ⟨_, ⟨B, hB.trans_lt ?_, hv⟩, ?_⟩
    · change (1 - q⁻¹) * z⁻¹ < z⁻¹
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (inv_pos.mpr hz)
    · change M < z / (1 - (1 - q⁻¹))
      rw [sub_sub_cancel, div_inv_eq_mul]
      have H : M / z < q := (lt_add_one _).trans_le (le_max_right ..)
      simpa [mul_comm] using (div_lt_iff₀ hz).mp H

end InverseNormRadius
