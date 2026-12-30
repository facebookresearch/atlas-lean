/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Privacy.TardosFingerprintCode

/-!
# Tests for Tardos's fingerprint code

With two users, one angle `π / 4` and nonnegative threshold `Z`, a column of ones can produce
two accusations on the word `1` when `Z < 1`, but none at equality. For all positive integers
`n` and `c` and real `0 < ε < 1`, any pair accusing a user on the zero word has mass zero.
-/

namespace CSLibExtTest.Privacy.TardosFingerprintCodeTests

open CSLibExt.Privacy.Fingerprinting MeasureTheory Real

example (Z : ℝ) (hZ : 0 ≤ Z) :
    ((fun _ _ => true), fun y => {_j : Fin 2 | y 0 = true ∧ Z < 1}) ∈
      (tardosGivenAngles (n := 2) Z (fun _ : Fin 1 => π / 4)).support := by
  have hp : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tardosGivenAngles, PMF.mem_support_map_iff]
  refine ⟨fun _ _ => true, ?_, Prod.ext rfl ?_⟩
  · rw [PMF.mem_support_iff, biasCodebookPMF_apply]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact (ENNReal.ofReal_pos.mpr (show 0 < sin (π / 4) ^ 2 by rw [hp]; norm_num)).ne'
  · funext y
    ext j
    simp only [Set.mem_ofPred_eq, TardosAccuses, tardosScore, Fin.sum_univ_one, hp,
      tardosWeight_true]
    cases y 0 <;> norm_num [not_lt.mpr hZ]

example (n c : ℕ+) (ε : Set.Ioo (0 : ℝ) 1) :
    let m := 100 * (c : ℕ) ^ 2 * ⌈log (1 / ε.val)⌉₊
    ∀ (X : Codebook n m) (σ : Word m → Set (Fin n)) (j : Fin n),
      j ∈ σ (fun _ => false) → tardosFingerprintCode n c ε (X, σ) = 0 := by
  intro m X σ j hj
  let Z := 20 * (c : ℝ) * ⌈log (1 / ε.val)⌉₊
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hzero (r : Fin m → ℝ) : tardosGivenAngles Z r (X, σ) = 0 := by
    apply (PMF.apply_eq_zero_iff _ _).mpr
    rw [tardosGivenAngles, PMF.mem_support_map_iff]
    rintro ⟨C, _, hC⟩
    have heq := congrArg Prod.snd hC
    dsimp only at heq
    rw [← heq] at hj
    simp [TardosAccuses, tardosScore, not_lt.mpr hZ] at hj
  let a := arcsin (√(1 / (300 * (c : ℝ))))
  let μ := ProbabilityTheory.cond volume (Set.Icc a (π / 2 - a))
  change (∫⁻ r, tardosGivenAngles Z r (X, σ) ∂Measure.pi (fun _ : Fin m => μ)) = 0
  simp only [hzero, lintegral_zero]

end CSLibExtTest.Privacy.TardosFingerprintCodeTests
