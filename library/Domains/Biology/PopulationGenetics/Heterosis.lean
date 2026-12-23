/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterosis between populations

We compare one generation of offspring under within-population and cross-population
sampling at a biallelic locus. Alleles `A` and `a` have indices `0` and `1` respectively.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Selection

namespace Domains.Biology.PopulationGenetics

private lemma integral_viability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (s h : ℝ) :
    (∫ ω, 1 - h * s * (X ω + Y ω) - s * (1 - 2 * h) * (X ω * Y ω) ∂P) =
      1 - h * s * ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) - s * (1 - 2 * h) * ∫ ω, (X * Y) ω ∂P := by
  have h₁ := hX.integrable one_le_two
  have h₂ := hY.integrable one_le_two
  have hsum : Integrable (fun ω => h * s * (X ω + Y ω)) P := (h₁.add h₂).const_mul _
  have hprod : Integrable (fun ω => s * (1 - 2 * h) * (X ω * Y ω)) P :=
    (hX.integrable_mul hY).const_mul _
  rw [integral_sub ((integrable_const (1 : ℝ)).sub' hsum) hprod,
    integral_sub (integrable_const _) hsum, integral_const, integral_const_mul,
    integral_add h₁ h₂, integral_const_mul]
  simp

/-- Let `Q` be the frequency of allele `a` in a random population, in `[0,1]` almost surely.
On another probability space let `Q₁` and `Q₂` be independent copies of `Q`. For `s,h ∈ [0,1]`
the viabilities of `AA`, `Aa` (either order) and `aa` are `1`, `1 - hs` and `1 - s`.
The bounds on `s,h` describe the viability model and are not needed for the algebra.

The expected viability of a zygote from independent gametes drawn one from each of these two
populations, minus that from two independent gametes of a single sampled population, is
`s(1 - 2h) Var(Q)`. For `s > 0` the difference is positive iff `h < 1/2` and `Var(Q) > 0`,
zero if `h = 1/2` or `Var(Q) = 0`, and negative if `h > 1/2` and `Var(Q) > 0`.
The identity and sign conclusions are derived here.

Source: [M. C. Whitlock, P. K. Ingvarsson and T. Hatfield, *Local drift load and the heterosis
of interconnected populations* (abstract) (not read; unverified)][whitlock2000heterosis]
for background on heterosis. -/
public theorem heterosis_eq_variance {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Q : Ω → ℝ} {Q₁ Q₂ : Ω' → ℝ} (hQ : ∀ᵐ ω ∂P, Q ω ∈ Set.Icc 0 1)
    (h₁ : IdentDistrib Q Q₁ P P') (h₂ : IdentDistrib Q Q₂ P P') (hi : IndepFun Q₁ Q₂ P')
    {s h : ℝ} (_hs : s ∈ Set.Icc 0 1) (_hh : h ∈ Set.Icc 0 1) :
    let p := fun q : ℝ => ![1 - q, q]
    let w := ![![1, 1 - h * s], ![1 - h * s, 1 - s]]
    let cross := ∫ ω, ∑ i, ∑ j, p (Q₁ ω) i * p (Q₂ ω) j * w i j ∂P'
    let within := ∫ ω, diploidMeanFitness (p (Q ω)) w ∂P
    let D := cross - within
    D = s * (1 - 2 * h) * variance Q P ∧
      (0 < s → (0 < D ↔ h < 1 / 2 ∧ 0 < variance Q P) ∧
        (h = 1 / 2 ∨ variance Q P = 0 → D = 0) ∧
        (1 / 2 < h ∧ 0 < variance Q P → D < 0)) := by
  intro p w cross within D
  have hL := memLp_of_bounded hQ h₁.aemeasurable_fst.aestronglyMeasurable 2
  have hfit (x y : ℝ) : (∑ i, ∑ j, p x i * p y j * w i j) =
      1 - h * s * (x + y) - s * (1 - 2 * h) * (x * y) := by
    simp [p, w, Fin.sum_univ_two]
    ring
  have hd : D = s * (1 - 2 * h) * variance Q P := by
    dsimp only [D, cross, within, diploidMeanFitness]
    simp_rw [hfit]
    rw [integral_viability (h₁.memLp_snd hL) (h₂.memLp_snd hL), integral_viability hL hL,
      hi.integral_mul_eq_mul_integral h₁.aemeasurable_snd.aestronglyMeasurable
        h₂.aemeasurable_snd.aestronglyMeasurable, ← h₁.integral_eq, ← h₂.integral_eq,
      variance_eq_sub hL, pow_two Q]
    ring
  refine ⟨hd, fun hs => ?_⟩
  rw [hd, mul_assoc, mul_pos_iff_of_pos_left hs]
  refine ⟨⟨fun hp => ?_, fun ⟨hh, hv⟩ => mul_pos (by linarith) hv⟩, ?_, ?_⟩
  · have hh := pos_of_mul_pos_left hp (variance_nonneg Q P)
    exact ⟨by linarith, pos_of_mul_pos_right hp hh.le⟩
  · rintro (rfl | hv)
    · ring
    · rw [hv, mul_zero, mul_zero]
  · rintro ⟨hh, hv⟩
    exact mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos (by linarith) hv)

end Domains.Biology.PopulationGenetics
