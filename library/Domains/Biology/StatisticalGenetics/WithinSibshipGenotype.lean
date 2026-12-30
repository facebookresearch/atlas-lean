/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Within-sibship genotype decomposition and direct genetic effects -/

@[expose] public section

namespace WantedExt.Biology.WithinSibshipGenotypeWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The mean allele count `(1/n_i) ∑_j g_ij` of sibship `i`. -/
noncomputable def familyMean {I : Type*} (n : I → ℕ)
    (g : (i : I) → Fin (n i) → ℝ) (i : I) : ℝ :=
  (∑ j, g i j) / n i

/-- The deviation `g_ij - (1/n_i) ∑_j g_ij` of sibling `j`'s allele count from the mean of its
sibship. -/
noncomputable def withinDeviation {I : Type*} (n : I → ℕ)
    (g : (i : I) → Fin (n i) → ℝ) (i : I) (j : Fin (n i)) : ℝ :=
  g i j - familyMean n g i

/-- Residual sum of squares, over all sibships and siblings, of the population regression of the
phenotype `x` on the genotype `g` and the `k` covariates `c`:
`∑_i ∑_j (x_ij - β g_ij - ∑_l γ_l c_ijl)²`. -/
noncomputable def populationLoss {I : Type*} [Fintype I] (n : I → ℕ) (k : ℕ)
    (g x : (i : I) → Fin (n i) → ℝ)
    (c : (i : I) → Fin (n i) → Fin k → ℝ) (β : ℝ) (γ : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i j - β * g i j - ∑ l, γ l * c i j l) ^ 2

/-- Residual sum of squares, over all sibships and siblings, of the joint within-sibship
regression of the phenotype `x` on the deviation from the sibship mean, the sibship mean and the
`k` covariates `c`: `∑_i ∑_j (x_ij - β_W (g_ij - ḡ_i) - β_F ḡ_i - ∑_l γ_l c_ijl)²`, where `ḡ_i` is
the sibship mean. -/
noncomputable def withinLoss {I : Type*} [Fintype I] (n : I → ℕ) (k : ℕ)
    (g x : (i : I) → Fin (n i) → ℝ)
    (c : (i : I) → Fin (n i) → Fin k → ℝ)
    (βW βF : ℝ) (γ : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i j - βW * withinDeviation n g i j - βF * familyMean n g i -
    ∑ l, γ l * c i j l) ^ 2

section

variable {I : Type*} {n : I → ℕ}

private lemma sum_deviation (hsize : ∀ i, 2 ≤ n i) (g : (i : I) → Fin (n i) → ℝ) (i : I) :
    ∑ j, withinDeviation n g i j = 0 := by
  have hn : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hsize i; omega)
  simp [withinDeviation, familyMean, Finset.sum_sub_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hn]

-- The change in loss at a fitted coefficient is nonnegative for every perturbation.
-- Its constant term vanishes, so its linear term must vanish as well.
private lemma fitted_slope (loss : ℝ → ℝ) (a v z b : ℝ) (hv : v ≠ 0)
    (hquad : ∀ t, loss t = a + t ^ 2 * v - 2 * t * z)
    (hfit : ∀ t, loss b ≤ loss t) : b = z / v := by
  have h : ∀ t : ℝ, 0 ≤ v * (t * t) + (2 * (b * v - z)) * t + 0 := by
    intro t
    have ht := hfit (b + t)
    rw [hquad, hquad] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  simp only [discrim, mul_zero, sub_zero] at hd
  have hz := (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _)))
  apply (eq_div_iff hv).2
  linarith only [hz]

private lemma expand_residual (y d b : ℝ) :
    (y - b * d) ^ 2 = y ^ 2 + b ^ 2 * d ^ 2 - 2 * b * (d * y) := by ring

private lemma sample_slope [Fintype I] (d x : (i : I) → Fin (n i) → ℝ)
    (hz : ∀ i, ∑ j, d i j = 0) (a : I → ℝ) (b : ℝ)
    (hv : (∑ i, ∑ j, d i j ^ 2) ≠ 0)
    (hfit : ∀ t : ℝ, (∑ i, ∑ j, (x i j - b * d i j - a i) ^ 2) ≤
      ∑ i, ∑ j, (x i j - t * d i j - a i) ^ 2) :
    b = (∑ i, ∑ j, d i j * x i j) / (∑ i, ∑ j, d i j ^ 2) := by
  refine fitted_slope (fun t => ∑ i, ∑ j, (x i j - t * d i j - a i) ^ 2)
    (∑ i, ∑ j, (x i j - a i) ^ 2) _ _ b hv ?_ hfit
  intro t
  simp only [sub_right_comm (x _ _) (t * _) (a _), expand_residual, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, zero_mul, mul_zero, sub_zero]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

-- Only equality of the siblings' conditional means is needed for centering.
private lemma centered_condExp {N : ℕ} (x : Fin N → Ω → ℝ) (m : MeasurableSpace Ω)
    (p : Ω → ℝ) (hx : ∀ j, Integrable (x j) μ) (hp : ∀ j, μ[x j | m] =ᵐ[μ] p)
    (j : Fin N) : μ[(fun ω => x j ω - (∑ l, x l ω) / N) | m] =ᵐ[μ] 0 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos j))
  have heq : (fun ω => x j ω - (∑ l, x l ω) / N) = x j - (N : ℝ)⁻¹ • ∑ l, x l := by
    ext ω
    simp [Finset.sum_apply, div_eq_inv_mul]
  rw [heq]
  have hs := integrable_finsetSum' Finset.univ (fun l _ => hx l)
  refine (condExp_sub (hx j) (hs.smul (N : ℝ)⁻¹) m).trans ?_
  filter_upwards [condExp_smul (N : ℝ)⁻¹ (∑ l, x l) m (μ := μ),
    condExp_finsetSum (s := Finset.univ) (fun l _ => hx l) m, ae_all_iff.mpr hp] with ω h₁ h₂ h₃
  simp [h₁, h₂, Finset.sum_apply, h₃, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

private lemma covariance_of_centered [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ)
    {d f : Ω → ℝ} (hd : MemLp d 2 μ) (hzero : μ[d | m] =ᵐ[μ] 0)
    (hf : Measurable[m] f) (hf₂ : MemLp f 2 μ) : cov[d, f; μ] = 0 := by
  have hdf := condExp_mul_of_stronglyMeasurable_right hf.stronglyMeasurable
    (hd.integrable_mul hf₂) (hd.integrable one_le_two)
  rw [covariance_eq_sub hd hf₂, ← integral_condExp (f := d) hm, integral_congr_ae hzero,
    ← integral_condExp (f := d * f) hm, integral_congr_ae (hdf.trans (hzero.mul (ae_eq_refl f)))]
  simp

variable [Fintype I] {d y : (i : I) → Fin (n i) → Ω → ℝ}

-- Integrate the loss as a quadratic in the within coefficient, holding all other
-- coefficients fixed. The response y already has the fitted nuisance terms removed.
private lemma population_slope (hd : ∀ i j, MemLp (d i j) 2 μ) (hy : ∀ i j, MemLp (y i j) 2 μ)
    (b : ℝ) (hv : (∑ i, ∑ j, ∫ ω, d i j ω ^ 2 ∂μ) ≠ 0)
    (hfit : ∀ t : ℝ, (∫ ω, ∑ i, ∑ j, (y i j ω - b * d i j ω) ^ 2 ∂μ) ≤
      ∫ ω, ∑ i, ∑ j, (y i j ω - t * d i j ω) ^ 2 ∂μ) :
    b = (∑ i, ∑ j, ∫ ω, d i j ω * y i j ω ∂μ) / (∑ i, ∑ j, ∫ ω, d i j ω ^ 2 ∂μ) := by
  refine fitted_slope (fun t => ∫ ω, ∑ i, ∑ j, (y i j ω - t * d i j ω) ^ 2 ∂μ)
    (∑ i, ∑ j, ∫ ω, y i j ω ^ 2 ∂μ) _ _ b hv ?_ hfit
  intro t
  have hr (i : I) (j : Fin (n i)) : Integrable (fun ω => (y i j ω - t * d i j ω) ^ 2) μ :=
    ((hy i j).sub ((hd i j).const_mul t)).integrable_sq
  have hterm (i : I) (j : Fin (n i)) :
      (∫ ω, (y i j ω - t * d i j ω) ^ 2 ∂μ) =
        (∫ ω, y i j ω ^ 2 ∂μ) + t ^ 2 * (∫ ω, d i j ω ^ 2 ∂μ) -
          2 * t * ∫ ω, d i j ω * y i j ω ∂μ := by
    have h₁ := (hy i j).integrable_sq
    have h₂ := (hd i j).integrable_sq.const_mul (t ^ 2)
    have h₃ := ((hd i j).integrable_mul (hy i j)).const_mul (2 * t)
    simp_rw [expand_residual]
    rw [integral_sub, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    · exact h₁.add h₂
    · exact h₃
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hr i j))]
  have hsum (i : I) := integral_finsetSum Finset.univ (fun j _ => hr i j)
  simp_rw [hsum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

-- A common family term has zero score. We will use this both for the structural
-- equation and for the sum of the genotypes of the other siblings.
private lemma score_affine (hd : ∀ i j, MemLp (d i j) 2 μ) (hz : ∀ i ω, ∑ j, d i j ω = 0)
    (b : ℝ) (A : I → Ω → ℝ) (z : (i : I) → Fin (n i) → Ω → ℝ)
    (hA : ∀ i, MemLp (A i) 2 μ) (hz₂ : ∀ i j, MemLp (z i j) 2 μ)
    (heq : ∀ i j, y i j =ᵐ[μ] (fun ω => b * d i j ω + A i ω + z i j ω)) :
    (∑ i, ∑ j, ∫ ω, d i j ω * y i j ω ∂μ) =
      b * (∑ i, ∑ j, ∫ ω, d i j ω ^ 2 ∂μ) + ∑ i, ∑ j, ∫ ω, d i j ω * z i j ω ∂μ := by
  have hterm (i : I) (j : Fin (n i)) : (∫ ω, d i j ω * y i j ω ∂μ) =
      b * (∫ ω, d i j ω ^ 2 ∂μ) + (∫ ω, d i j ω * A i ω ∂μ) +
        ∫ ω, d i j ω * z i j ω ∂μ := by
    have h₁ := (hd i j).integrable_sq.const_mul b
    have h₂ := (hd i j).integrable_mul (hA i)
    have h₃ := (hd i j).integrable_mul (hz₂ i j)
    rw [← integral_const_mul, ← integral_add, ← integral_add]
    · apply integral_congr_ae
      filter_upwards [heq i j] with ω hω
      rw [hω]
      ring
    · exact h₁.add h₂
    · exact h₃
    · exact h₁
    · exact h₂
  have hshared (i : I) : (∑ j, ∫ ω, d i j ω * A i ω ∂μ) = 0 := by
    rw [← integral_finsetSum]
    · simp [← Finset.sum_mul, hz]
    · exact fun j _ => (hd i j).integrable_mul (hA i)
  simp [hterm, Finset.sum_add_distrib, hshared, ← Finset.mul_sum]

-- Pooled orthogonality suffices: no single sibling's covariate score needs to vanish.
private lemma score_adjustment {k : ℕ} (hd : ∀ i j, MemLp (d i j) 2 μ)
    (C : (i : I) → Fin (n i) → Fin k → Ω → ℝ) (γ : Fin k → ℝ)
    (S ε : (i : I) → Fin (n i) → Ω → ℝ)
    (hC : ∀ i j l, MemLp (C i j l) 2 μ) (hS : ∀ i j, MemLp (S i j) 2 μ)
    (hε : ∀ i j, MemLp (ε i j) 2 μ)
    (hc : ∀ l, (∑ i, ∑ j, ∫ ω, d i j ω * C i j l ω ∂μ) = 0)
    (he : (∑ i, ∑ j, ∫ ω, d i j ω * ε i j ω ∂μ) = 0) :
    (∑ i, ∑ j, ∫ ω, d i j ω * (S i j ω + ε i j ω + ∑ l, γ l * C i j l ω) ∂μ) =
      ∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ := by
  have hterm (i : I) (j : Fin (n i)) :
      (∫ ω, d i j ω * (S i j ω + ε i j ω + ∑ l, γ l * C i j l ω) ∂μ) =
        (∫ ω, d i j ω * S i j ω ∂μ) + (∫ ω, d i j ω * ε i j ω ∂μ) +
          ∑ l, γ l * ∫ ω, d i j ω * C i j l ω ∂μ := by
    have h₁ := (hd i j).integrable_mul (hS i j)
    have h₂ := (hd i j).integrable_mul (hε i j)
    have h₃ (l : Fin k) := ((hd i j).integrable_mul (hC i j l)).const_mul (γ l)
    simp_rw [mul_add, Finset.mul_sum, mul_left_comm (d i j _) (γ _)]
    rw [integral_add, integral_add, integral_finsetSum]
    · simp [integral_const_mul]
    · exact fun l _ => h₃ l
    · exact h₁
    · exact h₂
    · exact h₁.add h₂
    · exact integrable_finsetSum _ (fun l _ => h₃ l)
  simp_rw [hterm, Finset.sum_add_distrib, he, add_zero]
  have hfamily (i : I) : (∑ j, ∑ l, γ l * ∫ ω, d i j ω * C i j l ω ∂μ) =
      ∑ l, γ l * ∑ j, ∫ ω, d i j ω * C i j l ω ∂μ := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [hfamily]
  rw [Finset.sum_comm (f := fun i l => γ l * ∑ j, ∫ ω, d i j ω * C i j l ω ∂μ)]
  simp [← Finset.mul_sum, hc]

end

/-- **Within-sibship decomposition and direct genetic effects.** Within-sibship centering,
fixed-effects least-squares identification, and the direct-effect interpretation of
within-sibship regression. Each family contains at least two full siblings,
with allele counts in `Fin 3`. Coefficients minimize squared error; they are not defined by
the asserted ratio. Divided coefficient formulas require nonzero within-family variation.

Mendelian segregation is expressed by the joint conditional Bernoulli law of the paternal and
maternal transmitted alleles of all siblings, given their shared parental genotypes. Its product
form records conditional independence of transmissions. Conditional-expectation identities hold
almost everywhere on an arbitrary probability space. Orthogonality to an arbitrary square-integrable
family-level variable is stated for the pooled sibling score. Individual orthogonality to a
square-integrable family confounder, measurable with respect to pre-segregation family information
containing the parental genotypes, is additionally stated when transmission success probabilities
remain Mendelian conditional on that information. Each deviation is uncorrelated with every
parental-genotype function.

The causal refinement uses an additive potential-phenotype model: changing an individual's
allele count while fixing the other inputs has direct effect `βD` per allele. Finite second
moments and explicit orthogonality of the adjustment covariates and residual error to the
pooled within-sibship score are required for the population regression interpretation.
These regression exogeneity conditions are separate from parental conditional centering.
The same covariates occur in both regression designs.
Population-stratification, assortative-mating, and parental indirect contributions are shared
by siblings and disappear from the within coefficient. A sibling-specific indirect
contribution remains explicitly; if it is `θ` times the sum of the other siblings' allele
counts, the coefficient is `βD - θ`. This is an instance of the general sibling contribution.

Source: L. J. Howe, M. G. Nivard, T. T. Morris, et al., "Within-sibship genome-wide association
analyses decrease bias in estimates of direct genetic effects", Nature Genetics (2022),
https://doi.org/10.1038/s41588-022-01062-7. -/
public theorem withinSibship_decomposition_and_direct_effects
    (I : Type*) [Fintype I] (n : I → ℕ) (hsize : ∀ i, 2 ≤ n i) :
    (∀ (G : (i : I) → Fin (n i) → Fin 3),
      let g : (i : I) → Fin (n i) → ℝ := fun i j => (G i j).val
      (∀ i, ∑ j, withinDeviation n g i j = 0) ∧
      (∀ f : I → ℝ, ∑ i, ∑ j, withinDeviation n g i j * f i = 0) ∧
      (∀ (x : (i : I) → Fin (n i) → ℝ) (βW βF : ℝ)
        (hFit : ∀ bW bF : ℝ,
          withinLoss n 0 g x (fun _ _ _ => 0) βW βF (fun _ => 0) ≤
            withinLoss n 0 g x (fun _ _ _ => 0) bW bF (fun _ => 0))
        (hVariation : (∑ i, ∑ j, withinDeviation n g i j ^ 2) ≠ 0),
        βW = (∑ i, ∑ j, withinDeviation n g i j * x i j) /
          (∑ i, ∑ j, withinDeviation n g i j ^ 2) ∧
        (∀ (βFE : ℝ) (a : I → ℝ)
          (hFixedEffects : ∀ (b : ℝ) (f : I → ℝ),
            (∑ i, ∑ j, (x i j - βFE * g i j - a i) ^ 2) ≤
              ∑ i, ∑ j, (x i j - b * g i j - f i) ^ 2),
          βW = βFE))) ∧
    (∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ]
      (G : (i : I) → Fin (n i) → Ω → Fin 3)
      (GP GM : I → Ω → Fin 3)
      (TP TM : (i : I) → Fin (n i) → Ω → Bool),
      let g : Ω → (i : I) → Fin (n i) → ℝ := fun ω i j => (G i j ω).val
      let d : (i : I) → Fin (n i) → Ω → ℝ :=
        fun i j ω => withinDeviation n (g ω) i j
      let mP : I → MeasurableSpace Ω := fun i =>
        MeasurableSpace.comap (fun ω => (GP i ω, GM i ω)) inferInstance
      ∀ (hG : ∀ i j, Measurable (G i j))
        (hParents : ∀ i, Measurable (GP i) ∧ Measurable (GM i))
        (hTransmission : ∀ i j, Measurable (TP i j) ∧ Measurable (TM i j))
        (hAlleleCount : ∀ i j ω, g ω i j = (if TP i j ω then (1 : ℝ) else 0) +
          (if TM i j ω then (1 : ℝ) else 0))
        (hSegregation : ∀ i (s : Finset (Fin (n i) × Bool))
          (b : Fin (n i) × Bool → Bool),
          μ[(fun ω => if ∀ a ∈ s,
            (if a.2 then TP i a.1 ω else TM i a.1 ω) = b a then (1 : ℝ) else 0) |
            mP i] =ᵐ[μ]
          (fun ω => ∏ a ∈ s,
            let p : ℝ := (if a.2 then GP i ω else GM i ω).val / (2 : ℝ)
            if b a then p else 1 - p)),
      (∀ i j,
        (μ[(fun ω => g ω i j) | mP i] =ᵐ[μ]
          (fun ω => ((GP i ω).val + (GM i ω).val : ℝ) / 2)) ∧
        (μ[d i j | mP i] =ᵐ[μ] 0) ∧
        (∀ f : Fin 3 × Fin 3 → ℝ,
          cov[d i j, (fun ω => f (GP i ω, GM i ω)); μ] = 0)) ∧
      (∀ (f : I → Ω → ℝ) (hMoments : ∀ i, MemLp (f i) 2 μ),
        ∑ i, ∑ j, cov[d i j, f i; μ] = 0) ∧
      (∀ (i : I) (mF : MeasurableSpace Ω)
        (hParentInfo : mP i ≤ mF) (hFamilyInfo : mF ≤ mΩ)
        (hBackgroundSegregation : ∀ j,
          μ[(fun ω => if TP i j ω then (1 : ℝ) else 0) | mF] =ᵐ[μ]
            (fun ω => (GP i ω).val / (2 : ℝ)) ∧
          μ[(fun ω => if TM i j ω then (1 : ℝ) else 0) | mF] =ᵐ[μ]
            (fun ω => (GM i ω).val / (2 : ℝ))),
        (∀ j, μ[d i j | mF] =ᵐ[μ] 0) ∧
        (∀ (j : Fin (n i)) (f : Ω → ℝ)
          (hMeasurable : Measurable[mF] f) (hMoments : MemLp f 2 μ),
          cov[d i j, f; μ] = 0)) ∧
      (∀ (k : ℕ) (C : (i : I) → Fin (n i) → Fin k → Ω → ℝ)
        (X S ε : (i : I) → Fin (n i) → Ω → ℝ)
        (potentialX : (i : I) → Fin (n i) → Fin 3 → Ω → ℝ)
        (stratification assortment parental : I → Ω → ℝ)
        (βD : ℝ) (γD : Fin k → ℝ),
        let V : ℝ := ∑ i, ∑ j, ∫ ω, d i j ω ^ 2 ∂μ
        let L : ℝ → ℝ → (Fin k → ℝ) → ℝ := fun bW bF γ =>
          ∫ ω, withinLoss n k (g ω) (fun i j => X i j ω)
            (fun i j l => C i j l ω) bW bF γ ∂μ
        ∀ (hCovariates : ∀ i j l, MemLp (C i j l) 2 μ)
          (hCovariateExogeneity : ∀ l, (∑ i, ∑ j, ∫ ω, d i j ω * C i j l ω ∂μ) = 0)
          (hMoments : ∀ i j, MemLp (X i j) 2 μ ∧
            MemLp (S i j) 2 μ ∧ MemLp (ε i j) 2 μ)
          (hFamily : ∀ i, MemLp (stratification i) 2 μ ∧
            MemLp (assortment i) 2 μ ∧ MemLp (parental i) 2 μ)
          (hObserved : ∀ i j, X i j =ᵐ[μ] (fun ω => potentialX i j (G i j ω) ω))
          (hStructural : ∀ i j a, potentialX i j a =ᵐ[μ] (fun ω => βD * (a.val : ℝ) +
            (∑ l, γD l * C i j l ω) + stratification i ω + assortment i ω +
            parental i ω + S i j ω + ε i j ω))
          (hError : (∑ i, ∑ j, ∫ ω, d i j ω * ε i j ω ∂μ) = 0),
        (∀ i j a b, (fun ω => potentialX i j a ω - potentialX i j b ω) =ᵐ[μ]
          (fun _ => βD * ((a.val : ℝ) - (b.val : ℝ)))) ∧
        (∀ (βW βF : ℝ) (γ : Fin k → ℝ)
          (hFitPopulation : ∀ (bW bF : ℝ) (c : Fin k → ℝ), L βW βF γ ≤ L bW bF c)
          (hVariance : V ≠ 0),
          βW = βD + (∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ) / V ∧
          ((∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ) = 0 → βW = βD) ∧
          (∀ θ : ℝ,
            (∀ i j, S i j =ᵐ[μ] (fun ω => θ * ((∑ l, g ω i l) - g ω i j))) →
            βW = βD - θ)))) := by
  constructor
  · intro G g
    have hz := sum_deviation hsize g
    refine ⟨hz, ?_, ?_⟩
    · intro f
      simp [← Finset.sum_mul, hz]
    intro x βW βF hFit hVariation
    have hw := sample_slope (withinDeviation n g) x hz (fun i => βF * familyMean n g i)
      βW hVariation (fun t => by simpa [withinLoss] using hFit t βF)
    refine ⟨hw, ?_⟩
    intro βFE a hFixedEffects
    rw [hw]
    symm
    -- Move the family intercept in the opposite direction to the change in mean effect.
    refine sample_slope (withinDeviation n g) x hz (fun i => a i + βFE * familyMean n g i)
      βFE hVariation ?_
    intro t
    have heq (b : ℝ) (i : I) (j : Fin (n i)) :
        x i j - b * withinDeviation n g i j - (a i + βFE * familyMean n g i) =
          x i j - b * g i j - (a i + (βFE - b) * familyMean n g i) := by
      unfold withinDeviation
      ring
    simp only [heq, sub_self, zero_mul, add_zero]
    exact hFixedEffects t _
  intro Ω mΩ μ hμ G GP GM TP TM g d mP hG hParents hTransmission hAlleleCount hSegregation
  have hg (i : I) (j : Fin (n i)) : MemLp (fun ω => g ω i j) 2 μ :=
    MemLp.comp_of_map (g := fun a : Fin 3 => (a.val : ℝ)) .of_discrete (hG i j).aemeasurable
  have hsum (i : I) : MemLp (fun ω => ∑ j, g ω i j) 2 μ :=
    memLp_finsetSum _ (fun j _ => hg i j)
  have hm (i : I) : MemLp (fun ω => familyMean n (g ω) i) 2 μ := by
    simp only [familyMean, div_eq_inv_mul]
    exact (hsum i).const_mul _
  have hd (i : I) (j : Fin (n i)) : MemLp (d i j) 2 μ := (hg i j).sub (hm i)
  have hz (i : I) (ω : Ω) : ∑ j, d i j ω = 0 := sum_deviation hsize (g ω) i
  let p (i : I) (ω : Ω) := ((GP i ω).val + (GM i ω).val : ℝ) / 2
  -- Either information set gives the same conditional genotype mean when the
  -- paternal and maternal success probabilities are unchanged.
  have hmean (i : I) (j : Fin (n i)) (m : MeasurableSpace Ω)
      (hp : μ[(fun ω => if TP i j ω then (1 : ℝ) else 0) | m] =ᵐ[μ]
        (fun ω => (GP i ω).val / (2 : ℝ)))
      (hmat : μ[(fun ω => if TM i j ω then (1 : ℝ) else 0) | m] =ᵐ[μ]
        (fun ω => (GM i ω).val / (2 : ℝ))) :
      μ[(fun ω => g ω i j) | m] =ᵐ[μ] p i := by
    let _ := mΩ
    let B (a : Bool) : ℝ := if a then 1 else 0
    have hB (T : Ω → Bool) (hT : Measurable T) : Integrable (B ∘ T) μ :=
      (MemLp.comp_of_map (μ := μ) (p := 2) (g := B) .of_discrete hT.aemeasurable).integrable
        one_le_two
    have heq : (fun ω => g ω i j) = B ∘ TP i j + B ∘ TM i j := funext (hAlleleCount i j)
    rw [heq]
    refine (condExp_add (hB _ (hTransmission i j).1) (hB _ (hTransmission i j).2) m).trans ?_
    exact (hp.add hmat).trans (ae_of_all _ fun ω => (add_div _ _ _).symm)
  have hcenter (i : I) (m : MeasurableSpace Ω)
      (h : ∀ j, μ[(fun ω => g ω i j) | m] =ᵐ[μ] p i) (j : Fin (n i)) :
      μ[d i j | m] =ᵐ[μ] 0 :=
    centered_condExp (mΩ := mΩ) (fun l ω => g ω i l) m (p i)
      (fun l => (hg i l).integrable one_le_two) h j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h (l : Fin (n i)) : μ[(fun ω => g ω i l) | mP i] =ᵐ[μ] p i := by
      apply hmean
      · simpa using hSegregation i {(l, true)} (fun _ => true)
      · simpa using hSegregation i {(l, false)} (fun _ => true)
    have hc := hcenter i (mP i) h j
    refine ⟨h j, hc, ?_⟩
    intro f
    have hpair := (hParents i).1.prodMk (hParents i).2
    have hmP : mP i ≤ mΩ := measurable_iff_comap_le.mp hpair
    have hgen : Measurable[mP i] (fun ω => (GP i ω, GM i ω)) :=
      measurable_iff_comap_le.mpr le_rfl
    exact covariance_of_centered hmP (hd i j) hc (Measurable.of_discrete.comp hgen)
      (MemLp.comp_of_map (g := f) .of_discrete hpair.aemeasurable)
  · intro f hMoments
    apply Finset.sum_eq_zero
    intro i _
    rw [← covariance_fun_sum_left (hd i) (hMoments i)]
    simp [hz]
  · intro i mF _hParentInfo hFamilyInfo hBackgroundSegregation
    -- With the two transmission means given, no further use of containment is needed.
    have hc := hcenter i mF (fun j => hmean i j mF (hBackgroundSegregation j).1
      (hBackgroundSegregation j).2)
    exact ⟨hc, fun j _ hf hf₂ =>
      covariance_of_centered (mΩ := mΩ) hFamilyInfo (hd i j) (hc j) hf hf₂⟩
  intro k C X S ε potentialX stratification assortment parental βD γD V L
    hCovariates hCovariateExogeneity hMoments hFamily hObserved hStructural hError
  constructor
  · intro i j a b
    filter_upwards [hStructural i j a, hStructural i j b] with ω ha hb
    rw [ha, hb]
    ring
  intro βW βF γ hFitPopulation hVariance
  let y (i : I) (j : Fin (n i)) (ω : Ω) :=
    X i j ω - βF * familyMean n (g ω) i - ∑ l, γ l * C i j l ω
  have hcov (i : I) (j : Fin (n i)) (u : Fin k → ℝ) :
      MemLp (fun ω => ∑ l, u l * C i j l ω) 2 μ :=
    memLp_finsetSum _ (fun l _ => (hCovariates i j l).const_mul _)
  have hy (i : I) (j : Fin (n i)) : MemLp (y i j) 2 μ :=
    (((hMoments i j).1).sub ((hm i).const_mul βF)).sub (hcov i j γ)
  have hL (t : ℝ) : L t βF γ = ∫ ω, ∑ i, ∑ j, (y i j ω - t * d i j ω) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    unfold withinLoss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [y, d]
    ring
  have hβ := population_slope hd hy βW hVariance (fun t => by
    rw [← hL, ← hL]
    exact hFitPopulation t βF γ)
  let A (i : I) (ω : Ω) := (βD - βF) * familyMean n (g ω) i +
    stratification i ω + assortment i ω + parental i ω
  let u (l : Fin k) := γD l - γ l
  let z (i : I) (j : Fin (n i)) (ω : Ω) := S i j ω + ε i j ω + ∑ l, u l * C i j l ω
  have hA (i : I) : MemLp (A i) 2 μ :=
    ((((hm i).const_mul _).add (hFamily i).1).add (hFamily i).2.1).add (hFamily i).2.2
  have hS (i : I) (j : Fin (n i)) := (hMoments i j).2.1
  have hε (i : I) (j : Fin (n i)) := (hMoments i j).2.2
  have hZ (i : I) (j : Fin (n i)) : MemLp (z i j) 2 μ :=
    ((hS i j).add (hε i j)).add (hcov i j u)
  have heq (i : I) (j : Fin (n i)) :
      y i j =ᵐ[μ] (fun ω => βD * d i j ω + A i ω + z i j ω) := by
    -- Take a common full-measure set for all three potential genotypes before
    -- substituting the random observed one.
    filter_upwards [hObserved i j, ae_all_iff.mpr (hStructural i j)] with ω ho hs
    simp only [y, ho, hs (G i j ω), d, withinDeviation, A, z, u, sub_mul, Finset.sum_sub_distrib]
    dsimp only [g]
    ring
  have hscore := score_affine hd hz βD A z hA hZ heq
  have hadj := score_adjustment hd C u S ε hCovariates hS hε hCovariateExogeneity hError
  have hformula : βW = βD + (∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ) / V := by
    rw [hβ, hscore, add_div, mul_div_cancel_right₀ _ hVariance, ← hadj]
  refine ⟨hformula, fun h => by rw [hformula, h, zero_div, add_zero], ?_⟩
  intro θ hs
  let T (i : I) (ω : Ω) := θ * ((∑ l, g ω i l) - familyMean n (g ω) i)
  have hT (i : I) : MemLp (T i) 2 μ := ((hsum i).sub (hm i)).const_mul θ
  have hother (i : I) (j : Fin (n i)) :
      S i j =ᵐ[μ] (fun ω => -θ * d i j ω + T i ω + 0) := by
    filter_upwards [hs i j] with ω h
    rw [h]
    dsimp only [T, d, withinDeviation]
    ring
  have hθ := score_affine hd hz (-θ) T (fun _ _ _ => 0) hT (fun _ _ => memLp_const 0) hother
  simp only [mul_zero, integral_zero, Finset.sum_const_zero, add_zero] at hθ
  rw [hformula, hθ, mul_div_cancel_right₀ _ hVariance, sub_eq_add_neg]

end WantedExt.Biology.WithinSibshipGenotypeWanted
