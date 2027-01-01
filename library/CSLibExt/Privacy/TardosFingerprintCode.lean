/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.FingerprintingCode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Tardos's fingerprint code

For positive integers `n`, `c` and real `0 < ε < 1`, `tardosFingerprintCode` draws a binary
codebook for `n` users together with a rule returning a **set** of users for each word. The
angles are continuous, but the pair takes only finitely many values. Its mass function averages
`tardosGivenAngles` over independent uniform angles. This differs from `genFromIIDBiasDist`,
which takes a discrete bias law, and from `FingerprintingCode.trace`, which returns at most
one user per draw.
-/

@[expose] public section

namespace CSLibExt.Privacy.Fingerprinting

open MeasureTheory Real

/-- For a positive integer `c`, the lower angle cutoff is `arcsin √(1 / (300 c))`.

Source: ATLAS roadmap, *Tardos's fingerprint code*, step 1. -/
noncomputable def tardosCutoffAngle (c : ℕ+) : ℝ :=
  arcsin (√(1 / (300 * (c : ℝ))))

/-- For every positive integer `c`, the cutoff lies strictly between zero and `π / 4` and its
squared sine is `1 / (300 c)`.

Source: ATLAS roadmap, *Tardos's fingerprint code*, step 1. -/
theorem tardosCutoffAngle_spec (c : ℕ+) :
    0 < tardosCutoffAngle c ∧ tardosCutoffAngle c < π / 4 ∧
      sin (tardosCutoffAngle c) ^ 2 = 1 / (300 * (c : ℝ)) := by
  have hc : 1 ≤ (c : ℝ) := by exact_mod_cast c.pos
  have hpos : 0 < 1 / (300 * (c : ℝ)) := by positivity
  have hlt : 1 / (300 * (c : ℝ)) < 1 / 2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith
  unfold tardosCutoffAngle
  refine ⟨arcsin_pos.mpr (sqrt_pos.mpr hpos), ?_, ?_⟩
  · rw [← not_le, pi_div_four_le_arcsin, not_le, sqrt_lt hpos.le (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]
    linarith
  · rw [sin_arcsin (by linarith [sqrt_nonneg (1 / (300 * (c : ℝ)))])
      (sqrt_le_one.mpr (by linarith)), Real.sq_sqrt hpos.le]

/-- For a positive integer `c`, let `a = tardosCutoffAngle c` and `t = 1 / (300 c)`. If the
real angle `r` belongs to `[a, π / 2 - a]`, then its bias `sin² r` belongs to `[t, 1 - t]`.

Source: ATLAS roadmap, *Tardos's fingerprint code*, step 1. -/
theorem tardosBias_mem_Icc (c : ℕ+) {r : ℝ}
    (hr : r ∈ Set.Icc (tardosCutoffAngle c) (π / 2 - tardosCutoffAngle c)) :
    sin r ^ 2 ∈ Set.Icc (1 / (300 * (c : ℝ))) (1 - 1 / (300 * (c : ℝ))) := by
  obtain ⟨ha, _, hs⟩ := tardosCutoffAngle_spec c
  obtain ⟨hl, hu⟩ := hr
  have hmono : MonotoneOn (fun x => sin x ^ 2) (Set.Icc 0 (π / 2)) := by
    intro x hx y hy hxy
    exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos]))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) hy.2 hxy) 2
  have hr' : r ∈ Set.Icc 0 (π / 2) := ⟨ha.le.trans hl, by linarith⟩
  have hlow := hmono ⟨ha.le, hl.trans hr'.2⟩ hr' hl
  have hupp := hmono hr' ⟨hr'.1.trans hu, by linarith⟩ hu
  dsimp only at hlow hupp
  rw [sin_pi_div_two_sub, cos_sq', hs] at hupp
  exact ⟨hs ▸ hlow, hupp⟩

/-- For `n` users, length `m` (both natural numbers, possibly zero), real threshold `Z` and
`m` real angles `r`, draw the codebook with independent entries of column biases `sin² (r i)`.
Pair it with the rule giving, for each word, all users whose Tardos score exceeds `Z` strictly.
At biases zero or one the weights are zero, as in `tardosWeight`.

Source: ATLAS roadmap, *Tardos's fingerprint code*, steps 2 and 3, here with arbitrary angles
and threshold. -/
noncomputable def tardosGivenAngles {n m : ℕ} (Z : ℝ) (r : Fin m → ℝ) :
    PMF (Codebook n m × (Word m → Set (Fin n))) :=
  let p : Fin m → unitInterval := fun i => ⟨sin (r i) ^ 2, sq_nonneg _, sin_sq_le_one _⟩
  (biasCodebookPMF p).map fun X => (X, fun y => {j | TardosAccuses (fun i => p i) Z X y j})

/-- For `n` users, length `m`, any real threshold `Z` and any fixed codebook–rule pair `x`,
its conditional mass is measurable as a function of the `m` real angles. -/
theorem measurable_tardosGivenAngles {n m : ℕ} (Z : ℝ)
    (x : Codebook n m × (Word m → Set (Fin n))) :
    Measurable fun r : Fin m → ℝ => tardosGivenAngles Z r x := by
  classical
  simp only [tardosGivenAngles, PMF.map_apply, tsum_fintype]
  refine Finset.measurable_fun_sum _ fun X _ => Measurable.ite ?_ ?_ measurable_const
  · apply measurableSet_setOfPred.mpr
    apply Measurable.const_eq
    refine measurable_const.prodMk ?_
    refine measurable_pi_iff.mpr fun y => measurable_set_iff.mpr fun i => ?_
    change Measurable fun r : Fin m → ℝ => Z < tardosScore (fun j => sin (r j) ^ 2) X y i
    apply measurableSet_setOfPred.mp
    refine measurableSet_lt measurable_const ?_
    simp only [tardosScore, tardosWeight]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs <;> fun_prop
  · simp only [biasCodebookPMF_apply, bernoulliMass, unitInterval.coe_symm_eq]
    refine Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun j _ => ?_
    split_ifs <;> fun_prop

/-- **Tardos's fingerprint code.** For positive integers `n` and `c` and real `0 < ε < 1`, set
`k = ⌈log (1 / ε)⌉` with natural logarithm and `m = 100 c² k`. Independently sample `m` angles
uniformly on `[a, π / 2 - a]`, where `0 < a < π / 4` and `sin² a = t = 1 / (300 c)`. Given the
biases `pᵢ = sin² rᵢ ∈ [t, 1 - t]`, sample all entries of the `n × m` binary codebook `X`
independently, with probability `pᵢ` of a one in column `i`. Return `X` and the rule mapping
each word `y` to all users whose Tardos weights for their bits in the columns with `yᵢ = 1`
sum to strictly more than `20 c k`. At bias `p` the weight is `√((1 - p) / p)` for a one
and `-√(p / (1 - p))` for a zero.

Source: ATLAS roadmap, *Tardos's fingerprint code*, steps 1–3, which credits G. Tardos,
*Optimal probabilistic fingerprint codes*, J. ACM 55(2), 2008, Definition 1.1 and
Section 2.1 (not read; unverified). -/
noncomputable def tardosFingerprintCode (n c : ℕ+) (ε : Set.Ioo (0 : ℝ) 1) :
    let m := 100 * (c : ℕ) ^ 2 * ⌈log (1 / ε.val)⌉₊
    PMF (Codebook n m × (Word m → Set (Fin n))) := by
  let k := ⌈log (1 / ε.val)⌉₊
  let m := 100 * (c : ℕ) ^ 2 * k
  let Z := 20 * (c : ℝ) * k
  let a := tardosCutoffAngle c
  let μ := ProbabilityTheory.cond volume (Set.Icc a (π / 2 - a))
  have hμ : IsProbabilityMeasure μ := by
    have ha : a < π / 4 := (tardosCutoffAngle_spec c).2.1
    apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
  let ν := Measure.pi (fun _ : Fin m => μ)
  refine ⟨fun x => ∫⁻ r, tardosGivenAngles Z r x ∂ν, CompleteLattice.summable.hasSum_iff.mpr ?_⟩
  rw [← lintegral_tsum (μ := ν) (fun x =>
    (measurable_tardosGivenAngles (n := n) (m := m) Z x).aemeasurable)]
  simp only [PMF.tsum_coe, lintegral_const, measure_univ, mul_one]

end CSLibExt.Privacy.Fingerprinting
