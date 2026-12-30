/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.CoupledLimitCycleSynchronization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for synchronization of coupled limit cycles

Two oscillators interact through their difference. The local coupling is either the identity
or the projection that drops the first coordinate. In the latter case the stability condition
is tested on the first coordinate axis.
-/

namespace DomainsTest.Biology.Neuroscience.CoupledLimitCycleSynchronization

open WantedExt.Biology.CoupledLimitCycleSynchronizationWanted
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

private noncomputable def twoOscillators : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

private noncomputable def twoOscillatorsReduced : Matrix (Fin 1) (Fin 1) ℝ := !![-2]

private theorem twoOscillators_kernel :
    LinearMap.ker (toLin' twoOscillators) = Submodule.span ℝ {fun _ : Fin 2 => (1 : ℝ)} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h := congrFun hx 0
    have he : x 1 = x 0 := by
      simp [toLin'_apply, twoOscillators, mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [he]
  · rintro ⟨r, rfl⟩
    funext i
    fin_cases i <;> simp [toLin'_apply, twoOscillators, dotProduct, Fin.sum_univ_two]

private theorem twoOscillators_reduction :
    firstDifference 1 * twoOscillators = twoOscillatorsReduced * firstDifference 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i
  fin_cases j <;>
    norm_num [firstDifference, twoOscillators, twoOscillatorsReduced]

private theorem twoOscillators_dissipative (y : Fin 1 → ℝ) (hy : y ≠ 0) :
    y ⬝ᵥ (twoOscillatorsReduced *ᵥ y) < 0 := by
  have h : y 0 ≠ 0 := by
    intro h
    apply hy
    funext i
    fin_cases i
    exact h
  simp [twoOscillatorsReduced, dotProduct, mulVec]
  nlinarith [sq_pos_of_ne_zero h]

private noncomputable def projection (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal fun i => if i = 0 then 0 else 1

private noncomputable def firstAxis (n : ℕ) : Matrix (Fin (n + 1)) (Fin 1) ℝ :=
  fun i _ => if i = 0 then 1 else 0

private theorem projection_psd (n : ℕ) : (projection n).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  by_cases hi : i = 0 <;> simp [hi]

private theorem firstAxis_orthonormal (n : ℕ) :
    Orthonormal ℝ (fun j => (WithLp.toLp 2 (fun i => firstAxis n i j) : State (n + 1))) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp [firstAxis]

private theorem projection_kernel (n : ℕ) :
    LinearMap.range (toLin' (firstAxis n)) = LinearMap.ker (toLin' (projection n)) := by
  have haxis (v : Fin 1 → ℝ) (i : Fin (n + 1)) :
      toLin' (firstAxis n) v i = if i = 0 then v 0 else 0 := by
    simp [toLin'_apply, firstAxis, mulVec, dotProduct]
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    funext i
    rw [toLin'_apply, projection, mulVec_diagonal, haxis]
    split <;> simp
  · intro hx
    refine ⟨fun _ => x 0, ?_⟩
    funext i
    rw [haxis]
    by_cases hi : i = 0
    · simp [hi]
    · simpa [hi, toLin'_apply, projection, mulVec_diagonal] using (congrFun hx i).symm

section

variable {n : ℕ} (hn : 0 < n)
  (f : State (n + 1) → State (n + 1)) (hf : ContDiff ℝ 2 f)
  (u : ℝ → State (n + 1)) (hu : IsIntegralCurve u (fun _ => f))
  (huPeriod : Function.Periodic u 1) (huRegular : ∀ t, f (u t) ≠ 0)
  (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  (hO : ContDiff ℝ 1 O) (hOPeriod : Function.Periodic O 1)
  (hFrame : ∀ t, Orthonormal ℝ
    (fun j => (WithLp.toLp 2 (fun i => O t i j) : State (n + 1))))
  (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
  (μ : ℝ) (hμ : 0 < μ)
  (hLocalIntegrable : IntervalIntegrable
    (fun t => largestSymmetricEigenvalue hn (transverseLinearization f u O t)) volume 0 1)
  (hLocalStability : (∫ t in (0 : ℝ)..1,
    largestSymmetricEigenvalue hn (transverseLinearization f u O t)) = -μ)

include hf hu huPeriod huRegular hO hOPeriod hFrame hTangent hμ
  hLocalIntegrable hLocalStability

example : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g > g₀,
    ExponentiallyStableCycle (coupledField f twoOscillators 1 g) (synchronousOrbit u) :=
  exists_exponentiallyStable_synchronousCycle hn Nat.one_pos f hf u hu huPeriod huRegular O hO
    hOPeriod hFrame hTangent μ hμ hLocalIntegrable hLocalStability twoOscillators
    twoOscillators_kernel twoOscillatorsReduced twoOscillators_reduction
    twoOscillators_dissipative 1 Matrix.PosSemidef.one (.inl Matrix.PosDef.one)

example
    (hIntegrable : IntervalIntegrable
      (fun t => largestSymmetricEigenvalue Nat.one_pos
        (kernelStabilityMatrix f u O (firstAxis n) t)) volume 0 1)
    (hAverage : (∫ t in (0 : ℝ)..1, largestSymmetricEigenvalue Nat.one_pos
      (kernelStabilityMatrix f u O (firstAxis n) t)) < 0) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g > g₀,
      ExponentiallyStableCycle (coupledField f twoOscillators (projection n) g)
        (synchronousOrbit u) :=
  exists_exponentiallyStable_synchronousCycle hn Nat.one_pos f hf u hu huPeriod huRegular O hO
    hOPeriod hFrame hTangent μ hμ hLocalIntegrable hLocalStability twoOscillators
    twoOscillators_kernel twoOscillatorsReduced twoOscillators_reduction
    twoOscillators_dissipative (projection n) (projection_psd n)
    (.inr ⟨1, Nat.one_pos, firstAxis n, firstAxis_orthonormal n, projection_kernel n,
      hIntegrable, hAverage⟩)

end

end DomainsTest.Biology.Neuroscience.CoupledLimitCycleSynchronization
