/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplittingLaplace
public import MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting

/-!
# Tests for the Laplace transform of the linear replication limit

The tests run on the coordinate array of the product of uniform laws on `[0, 1]`.

* `integral_pow_process`: after one cycle from one individual with `v = 1/2`, the generating
  function at `2` is `(1/2) 2 + (1/2) 2 ^ 2 = 3`.
* `integral_linearLimit`: with `v = 1/2` the limit from three individuals has mean `3`.
* `laplace_linearLimit` with `v = 1/2` gives `φ (3 s / 2) = (φ s + φ s ^ 2) / 2`. With `v = 1`
  its uniqueness clause, applied to the point mass at `1`, gives `φ s = exp (-s)`. The point
  mass at `2` also solves the functional equation for `v = 1`, with right derivative `-2` at `0`,
  and its Laplace transform differs from `φ` at `1`, so the uniqueness clause needs its right
  derivative condition.
-/

@[expose] public section

namespace MathlibExtTest.Probability.BranchingProcess.SizeDependentSplittingLaplace

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.SizeDependentSplitting
open MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting
open WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

/-- The coordinate array `U n j ω = ω (n, j)`. -/
abbrev coordArray : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun n j ω => ω (n, j)

/-- The product of uniform laws on `[0, 1]` indexed by `ℕ × ℕ`. -/
noncomputable abbrev unifProd : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ => unif

/-- `isUniformArray_coordinates`, stated with `coordArray` and `unifProd`. -/
theorem isUniformArray_coordArray : IsUniformArray coordArray unifProd :=
  isUniformArray_coordinates

/-- After one cycle from one individual with `v = 1/2`, the generating function at `2` is
`(1/2) 2 + (1/2) 2 ^ 2 = 3`: the individual stays alone or splits in two, with probability
`1/2` each. -/
theorem integral_two_pow_process_one :
    ∫ ω, (2 : ℂ) ^ process (fun _ => 1 / 2) coordArray 1 1 ω ∂unifProd = 3 := by
  rw [integral_pow_process (v := 1 / 2) isUniformArray_coordArray ⟨by norm_num, by norm_num⟩]
  norm_num

/-- With `v = 1/2` the limit from three individuals has mean `3`. -/
theorem integral_linearLimit_three : ∫ ω, linearLimit (1 / 2) coordArray 3 ω ∂unifProd = 3 := by
  rw [integral_linearLimit (v := 1 / 2) isUniformArray_coordArray (by norm_num) (by norm_num)]
  norm_num

/-- With `v = 1/2` the functional equation reads `φ (3 s / 2) = (φ s + φ s ^ 2) / 2`. -/
theorem laplace_half (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(3 / 2 * s) * linearLimit (1 / 2) coordArray 1 ω) ∂unifProd =
      ((∫ ω, Real.exp (-s * linearLimit (1 / 2) coordArray 1 ω) ∂unifProd) +
        (∫ ω, Real.exp (-s * linearLimit (1 / 2) coordArray 1 ω) ∂unifProd) ^ 2) / 2 := by
  have h := (laplace_linearLimit (v := 1 / 2) isUniformArray_coordArray (by norm_num)
    (by norm_num)).1 s hs
  rw [show (1 + 1 / 2 : ℝ) * s = 3 / 2 * s by ring] at h
  rw [h]
  ring

private lemma integral_dirac_exp (a t : ℝ) :
    ∫ x, Real.exp (-t * x) ∂(Measure.dirac a) = Real.exp (-t * a) :=
  integral_dirac _ a

/-- For `v = 1` the uniqueness clause, applied to the point mass at `1`, gives
`φ s = exp (-s)`, the Laplace transform of that point mass. -/
theorem laplace_one (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit 1 coordArray 1 ω) ∂unifProd = Real.exp (-s) := by
  obtain ⟨-, -, huniq⟩ := laplace_linearLimit isUniformArray_coordArray one_pos le_rfl
  rw [← huniq (Measure.dirac 1) inferInstance ?_ ?_ ?_ s hs, integral_dirac_exp, mul_one]
  · simp
  · intro t _
    simp only [integral_dirac_exp, mul_one]
    rw [sq, ← Real.exp_add]
    ring_nf
  · have hd : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    simpa only [integral_dirac_exp, mul_one] using hd.hasDerivWithinAt

/-- The point mass at `2` solves the functional equation for `v = 1` and has right derivative
`-2` at `0`, and its Laplace transform `exp (-2 s)` differs from `φ s = exp (-s)` at `s = 1`: the
uniqueness clause needs its right derivative condition. -/
theorem laplace_dirac_two :
    (∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-((1 + 1) * s) * x) ∂(Measure.dirac (2 : ℝ)) =
      (1 - 1) * ∫ x, Real.exp (-s * x) ∂(Measure.dirac (2 : ℝ)) +
        1 * (∫ x, Real.exp (-s * x) ∂(Measure.dirac (2 : ℝ))) ^ 2) ∧
      HasDerivWithinAt (fun s : ℝ => ∫ x, Real.exp (-s * x) ∂(Measure.dirac (2 : ℝ))) (-2)
        (Ici 0) 0 ∧
      ∫ x, Real.exp (-1 * x) ∂(Measure.dirac (2 : ℝ)) ≠
        ∫ ω, Real.exp (-1 * linearLimit 1 coordArray 1 ω) ∂unifProd := by
  refine ⟨fun s _ => ?_, ?_, ?_⟩
  · simp only [integral_dirac_exp]
    rw [sq, ← Real.exp_add]
    ring_nf
  · have hd : HasDerivAt (fun s : ℝ => Real.exp (-s * 2)) (-2) 0 := by
      simpa using ((hasDerivAt_neg (0 : ℝ)).mul_const 2).exp
    simpa only [integral_dirac_exp] using hd.hasDerivWithinAt
  · rw [integral_dirac_exp, laplace_one 1 zero_le_one]
    intro h
    have h' := Real.exp_injective h
    norm_num at h'

end MathlibExtTest.Probability.BranchingProcess.SizeDependentSplittingLaplace
