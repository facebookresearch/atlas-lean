/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion

/-!
# Tests for neutral multitype Feller diffusions

The generator on coordinates (the mean drift, which fixes the direction of the type changes) and on
constants; for one type and no type changes, the generator and the branching mechanism of Feller's
branching diffusion; the Laplace transform given a positive total mass, which discards the mass of
the extinct population; and solutions of the Kolmogorov forward equation: the point mass at `0` for
every number of types, and the laws of Feller's branching diffusion for one type.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.MultitypeFellerDiffusion

open MathlibExt.Probability.MultitypeFellerDiffusion
open MathlibExt.Probability.FellerBranchingDiffusion (transitionKernel)

/-! ### The generator -/

/-- For every `b`, `r`, `γ`, `k` and `x`, the generator sends the coordinate `y ↦ y_k` to the mean
drift `r x_k + ∑ⱼ γⱼₖ xⱼ` of type `k`: mass of type `j` turns into type `k` at rate `γⱼₖ`. -/
theorem generator_coord {d : ℕ} (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (k : Fin d)
    (x : Fin d → ℝ) :
    generator b r γ (fun y => y k) x = r * x k + ∑ j, γ j k * x j := by
  have h1 : ∀ (i : Fin d) (y : Fin d → ℝ),
      lineDeriv ℝ (fun z : Fin d → ℝ => z k) y (Pi.single i 1) = if k = i then 1 else 0 := by
    intro i y
    have h : HasDerivAt (fun t : ℝ => (y + t • (Pi.single i 1 : Fin d → ℝ)) k)
        ((Pi.single i 1 : Fin d → ℝ) k) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
        ((Pi.single i 1 : Fin d → ℝ) k)).const_add (y k)
    rw [lineDeriv, h.deriv, Pi.single_apply]
  have h2 : ∀ (c : ℝ) (y v : Fin d → ℝ), lineDeriv ℝ (fun _ : Fin d → ℝ => c) y v = 0 :=
    fun c y v => by simp [lineDeriv]
  simp only [generator, h1, h2, mul_zero, Finset.sum_const_zero, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, zero_add]
  rw [Finset.sum_comm]
  simp

/-- For every `b`, `r`, `γ`, `c` and `x`, the generator sends the constant `c` to `0`. -/
theorem generator_const {d : ℕ} (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    generator b r γ (fun _ => c) x = 0 := by
  simp [generator, lineDeriv]

/-- For one type and no type changes, for every `b`, `r`, `u` and `x`, the generator acts on
`y ↦ e^{-u y}` as that of Feller's branching diffusion with diffusion coefficient `b` and growth
rate `r`: it gives `x ψ(u) e^{-u x}`, `ψ(u) = b u² - r u` (compare
`MathlibExt.Probability.FellerBranchingDiffusion.hasPointwiseGenerator_exp_neg_mul`). -/
theorem generator_laplaceTest_one (b r u : ℝ) (x : Fin 1 → ℝ) :
    generator b r 0 (laplaceTest fun _ => u) x =
      x 0 * (b * u ^ 2 - r * u) * Real.exp (-(u * x 0)) := by
  rw [generator_laplaceTest]
  simp only [laplaceTest, branchingMechanism, dotProduct, Fin.sum_univ_one, mulVec,
    Matrix.zero_apply, zero_mul, sub_zero]

/-- For one type and no type changes, the branching mechanism is Feller's, `ψ(u) = b u² - r u`. -/
example (b r u : ℝ) : branchingMechanism b r (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => u) 0 =
    b * u ^ 2 - r * u := by
  simp [branchingMechanism]

/-- With two types, `b = 1/2`, `r = 0` and `γ = !![-1, 1; 1, -1]`, the branching mechanism at
`φ = (1, 0)` has first coordinate `½ - (-1) = 3/2`. -/
example : branchingMechanism (1 / 2) 0 !![-1, 1; 1, -1] ![1, 0] 0 = 3 / 2 := by
  simp [branchingMechanism, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-! ### Conditioning on a positive total mass -/

/-- For every `φ` and every state `y` with `∑ᵢ yᵢ > 0`, the Laplace transform at `φ` of the point
mass at `y` conditioned on a positive total mass is `e^{-φ·y}`. -/
theorem survivalLaplace_dirac {d : ℕ} {y : Fin d → ℝ} (hy : 0 < ∑ i, y i) (φ : Fin d → ℝ) :
    survivalLaplace (Measure.dirac y) φ = laplaceTest φ y := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hy' : y ∈ {x : Fin d → ℝ | 0 < ∑ i, x i} := hy
  rw [survivalLaplace, ProbabilityTheory.cond, restrict_dirac' hs]
  simp only [hy', ↓reduceIte, Measure.dirac_apply' _ hs, Set.indicator_of_mem hy', Pi.one_apply,
    inv_one, one_smul, integral_dirac]

/-- The mass of extinct populations is discarded: for `p, q ∈ [0, ∞]` with `0 < q < ∞`, every `φ`
and every state `y` with `∑ᵢ yᵢ > 0`, the Laplace transform at `φ` of `p δ₀ + q δ_y` conditioned on
a positive total mass is `e^{-φ·y}`. -/
theorem survivalLaplace_add_dirac_zero {d : ℕ} (p : ℝ≥0∞) {q : ℝ≥0∞} (hq₀ : q ≠ 0)
    (hq : q ≠ ∞) {y : Fin d → ℝ} (hy : 0 < ∑ i, y i) (φ : Fin d → ℝ) :
    survivalLaplace (p • Measure.dirac 0 + q • Measure.dirac y) φ = laplaceTest φ y := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hy' : y ∈ {x : Fin d → ℝ | 0 < ∑ i, x i} := hy
  have h0 : (0 : Fin d → ℝ) ∉ {x : Fin d → ℝ | 0 < ∑ i, x i} := by simp
  have hcond : (p • Measure.dirac (0 : Fin d → ℝ) + q • Measure.dirac y)[|{x | 0 < ∑ i, x i}] =
      Measure.dirac y := by
    have hmass : (p • Measure.dirac (0 : Fin d → ℝ) + q • Measure.dirac y)
        {x | 0 < ∑ i, x i} = q := by
      simp [Measure.dirac_apply' _ hs, Set.indicator_of_mem hy']
    rw [ProbabilityTheory.cond, hmass, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_smul, restrict_dirac' hs, restrict_dirac' hs]
    simp only [h0, hy', ↓reduceIte, smul_zero, zero_add, smul_smul,
      ENNReal.inv_mul_cancel hq₀ hq, one_smul]
  rw [survivalLaplace, hcond, integral_dirac]

/-- For every `φ`, with no positive total mass the conditioned measure is `0`, and so is the
Laplace transform: `survivalLaplace δ₀ φ = 0`. -/
theorem survivalLaplace_dirac_zero {d : ℕ} (φ : Fin d → ℝ) :
    survivalLaplace (Measure.dirac 0) φ = 0 := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h0 : (0 : Fin d → ℝ) ∉ {x : Fin d → ℝ | 0 < ∑ i, x i} := by simp
  rw [survivalLaplace, ProbabilityTheory.cond, restrict_dirac' hs]
  simp only [h0, ↓reduceIte, smul_zero, integral_zero_measure]

/-! ### Solutions of the forward equation -/

/-- **Witness (extinct population).** For every `b`, `r` and `γ`, the point mass at `0` at all times
solves the forward equation started at `0`. -/
theorem solvesForwardEquation_zero {d : ℕ} (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) :
    SolvesForwardEquation b r γ 0 fun _ => Measure.dirac 0 where
  isProbabilityMeasure _ _ := inferInstance
  ae_nonneg _ _ := by simp
  initial := rfl
  hasDerivWithinAt φ _ t _ := by
    simp only [integral_dirac, generator_laplaceTest, zero_dotProduct, zero_mul]
    exact hasDerivWithinAt_const _ _ _

/-- **Witness (one type).** With `b = 1/2` and `r = -1/2`, the laws of Feller's branching diffusion
started at `1`, read on `ℝ^1`, solve the one-type forward equation with no type changes, started
at `1` (`solvesForwardEquation_transitionKernel`). -/
example : SolvesForwardEquation (1 / 2) (-1 / 2) (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1)
    (fun t => (transitionKernel (1 / 2) (-1 / 2) t 1).map
      fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)) := by
  simpa using solvesForwardEquation_transitionKernel (b := 1 / 2) (by norm_num) (-1 / 2) 1

end MathlibExtTest.Probability.MultitypeFellerDiffusion
