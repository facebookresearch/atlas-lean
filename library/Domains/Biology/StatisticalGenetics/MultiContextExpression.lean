/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.CochranIndependence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation

/-!
# Between- and within-individual decomposition of multi-context expression

For a complete array of expression measurements, the individual means and their residuals are
orthogonal. The decomposition also separates the genetic effects and noise in the CONTENT model.

## References

* [M. Thompson et al., *Multi-context genetic modeling of transcriptional regulation resolves
  novel disease loci* (Methods, Eqs. (1)–(5))][thompson2022multicontext]
-/

namespace WantedExt.Biology.MultiContextExpressionWanted

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- The context mean for each individual, grouping the complete observation array by individual. -/
noncomputable def shared {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) : I → ℝ :=
  groupMean Prod.fst E

/-- Expression remaining after subtracting the individual's context mean. -/
noncomputable def specific {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) (p : I × C) : ℝ :=
  E p - shared E p.1

/-- Coordinatewise context mean of the context-specific genetic effect vectors. -/
noncomputable def meanEffect {C K : Type*} [Fintype C] (γ : C → K → ℝ) : K → ℝ :=
  fun k => groupMean (fun _ : C => ()) (fun c => γ c k) ()

/-- Expression of individual `i` in context `c` under the shared-effect, context-effect and noise
model, `g_i ⬝ β + g_i ⬝ γ_c + ε_ic`, for one gene and one realization: the shared and
context-specific effect vectors enter through dot products with the genotype vector `g_i`, and the
noise is added. -/
def geneticExpression {I C K : Type*} [Fintype K] (g : I → K → ℝ)
    (β : K → ℝ) (γ : C → K → ℝ) (ε : I × C → ℝ) (p : I × C) : ℝ :=
  dotProduct (g p.1) β + dotProduct (g p.1) (γ p.2) + ε p

end

private lemma shared_eq {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) (i : I) : shared E i = (∑ c, E (i, c)) / Fintype.card C := by
  classical
  have hf : Finset.univ.filter (fun p : I × C => p.1 = i) =
      ({i} : Finset I) ×ˢ (Finset.univ : Finset C) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      true_and, and_true]
  simp [shared, groupMean, hf]

open MathlibExt.Probability.FiniteProbability

variable {I C K : Type*} [Fintype I] [Fintype C] [DecidableEq I]

private lemma sum_sq_split (E : I × C → ℝ) : (∑ p, E p ^ 2) =
    (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) + ∑ p, specific E p ^ 2 := by
  have row (i : I) : (∑ c, E (i, c) ^ 2) =
      Fintype.card C * shared E i ^ 2 + ∑ c, specific E (i, c) ^ 2 := by
    simpa only [sub_zero, specific, shared_eq, sampleMean_eq_sum_div, add_comm] using
      sum_sq_sub_eq_sum_sq_sub_sampleMean_add (fun c => E (i, c)) 0
  simp only [Fintype.sum_prod_type, row, Finset.sum_add_distrib, Finset.mul_sum]

private lemma meanEffect_eq (γ : C → K → ℝ) (k : K) :
    meanEffect γ k = (∑ c, γ c k) / Fintype.card C := by
  simp [meanEffect, groupMean]

variable [Fintype K]

private lemma dotProduct_meanEffect (v : K → ℝ) (γ : C → K → ℝ) :
    dotProduct v (meanEffect γ) = (∑ c, dotProduct v (γ c)) / Fintype.card C := by
  simp only [dotProduct, meanEffect_eq, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma shared_geneticExpression [Nonempty C] (g : I → K → ℝ) (β : K → ℝ)
    (γ : C → K → ℝ) (ε : I × C → ℝ) (i : I) :
    shared (geneticExpression g β γ ε) i = dotProduct (g i) (β + meanEffect γ) + shared ε i := by
  have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [shared_eq, geneticExpression, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, dotProduct_add,
    dotProduct_meanEffect]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- A covariance row consists of a constant background and a correction at the diagonal.
private lemma sum_covariance_row (X : C → Ω → ℝ) {v s : ℝ} (hL2 : ∀ c, MemLp (X c) 2 μ)
    (hv : ∀ c, variance (X c) μ = v) (hs : ∀ c d, c ≠ d → covariance (X c) (X d) μ = s)
    (c : C) : (∑ d, covariance (X c) (X d) μ) = v - s + Fintype.card C * s := by
  classical
  have entry (d : C) : covariance (X c) (X d) μ = (if c = d then v - s else 0) + s := by
    by_cases h : c = d
    · subst d
      simp [covariance_self (hL2 c).aemeasurable, hv]
    · simp [h, hs c d h]
  simp [entry, Finset.sum_add_distrib, nsmul_eq_mul]

-- Each coordinate has the same covariance with the mean, equal to the mean's variance.
private lemma variance_sub_mean [IsFiniteMeasure μ] [Nonempty C] (X : C → Ω → ℝ) {v s : ℝ}
    (hL2 : ∀ c, MemLp (X c) 2 μ) (hv : ∀ c, variance (X c) μ = v)
    (hs : ∀ c d, c ≠ d → covariance (X c) (X d) μ = s) (c : C) :
    variance (fun ω => X c ω - (∑ d, X d ω) / Fintype.card C) μ =
      (v - s) * (1 - 1 / (Fintype.card C : ℝ)) := by
  let n : ℝ := Fintype.card C
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m := fun ω => (∑ d, X d ω) / n
  have hm : MemLp m 2 μ := by
    simpa only [m, div_eq_inv_mul] using
      (memLp_finsetSum Finset.univ fun d _ => hL2 d).const_mul n⁻¹
  have hcov (d : C) : covariance (X d) m μ = (v - s + n * s) / n := by
    dsimp only [m]
    rw [covariance_fun_div_right, covariance_fun_sum_right hL2 (hL2 d),
      sum_covariance_row X hL2 hv hs]
  have hvar : variance m μ = (v - s + n * s) / n := by
    rw [← covariance_self hm.aemeasurable]
    change covariance (fun ω => (∑ d, X d ω) / n) m μ = _
    rw [covariance_fun_div_left, covariance_fun_sum_left hL2 hm]
    simp only [hcov, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  change variance (fun ω => X c ω - m ω) μ = (v - s) * (1 - 1 / n)
  rw [variance_fun_sub (hL2 c) hm, hv, hcov, hvar]
  field_simp
  ring

-- The public statement retains the names of its nested hypotheses.
set_option linter.unusedVariables false in
/-- Fix a gene measured on a complete finite nonempty individual-by-context array. Each
context is centered and scaled over individuals. Then the expression has zero grand mean, and
the context mean and its residual decompose expression, have zero individual residual sums, are
orthogonal as arrays, and split the total sum of squares into between- and within-individual
contributions.

For the generative model `geneticExpression`, with each individual's noise vector independent
of their genotype vector, the shared genetic effect is `β + meanEffect γ`, and the specific
effect is `γ c - meanEffect γ`; the noise is respectively its context mean and its residual.
Shifting `β` by any vector and every `γ c` by its negative preserves the model and these
deviations, so the context-specific label identifies deviations rather than an absolute
allocation between shared and context effects. This does not assert statistical identification
of effect coordinates without assumptions on the genotype design.

For exchangeable within-individual noise with common positive finite variance `σ2` and
off-diagonal Pearson correlation `ρ` (the covariance of two distinct contexts divided by the
product of their standard deviations), the off-diagonal covariance is `σ2 * ρ` and the specific
noise variance is
`σ2 * (1 - ρ) * (1 - 1 / C)`, a nonincreasing function of `ρ`. Square integrability and a
probability measure make variance finite; positive variance is the domain condition for Pearson
correlation. A single context is allowed and gives zero residual variance. Sample normalization
is imposed on the observed array, while the model identities hold for every realization.

Source: M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation
resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods, "An overview of
the CONTENT model", Equations (1)–(3), "Decomposing multilevel data", Equations (4)–(5), and "A
formal description of CONTENT", https://doi.org/10.1038/s41467-022-33212-0. The source does not
print the zero individual residual sums, the sum-of-squares split, the model identities, the
shift statement or the specific-noise variance. -/
public theorem between_within_decomposition
    {I C : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype C] [Nonempty C] (E : I × C → ℝ)
    (hcenter : ∀ c, (∑ i, E (i, c)) / (Fintype.card I : ℝ) = 0)
    (hscale : ∀ c, (∑ i, E (i, c) ^ 2) / (Fintype.card I : ℝ) = 1) :
    (∀ i, shared E i = (∑ c, E (i, c)) / (Fintype.card C : ℝ)) ∧
    (∀ p, E p = shared E p.1 + specific E p) ∧
    (∑ p, E p) / ((Fintype.card I : ℝ) * (Fintype.card C : ℝ)) = 0 ∧
    (∀ i, ∑ c, specific E (i, c) = 0) ∧
    dotProduct (fun p : I × C => shared E p.1) (specific E) = 0 ∧
    (∑ p, E p ^ 2) =
      (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) + (∑ p, specific E p ^ 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Type*) [Fintype K] (g : Ω → I → K → ℝ) (β : K → ℝ)
      (γ : C → K → ℝ) (ε : Ω → I × C → ℝ)
      (hgenotype : ∀ i, AEMeasurable (fun ω => g ω i) μ)
      (hnoise : ∀ i, AEMeasurable (fun ω c => ε ω (i, c)) μ)
      (hindep : ∀ i, IndepFun (fun ω c => ε ω (i, c)) (fun ω => g ω i) μ),
      (∀ k, meanEffect γ k = (∑ c, γ c k) / (Fintype.card C : ℝ)) ∧
      (∀ ω i, shared (geneticExpression (g ω) β γ (ε ω)) i =
        dotProduct (g ω i) (β + meanEffect γ) + shared (ε ω) i) ∧
      (∀ ω i c, specific (geneticExpression (g ω) β γ (ε ω)) (i, c) =
        dotProduct (g ω i) (γ c - meanEffect γ) + specific (ε ω) (i, c)) ∧
      (∀ δ : K → ℝ,
        (∀ ω, geneticExpression (g ω) (β + δ) (fun c => γ c - δ) (ε ω) =
          geneticExpression (g ω) β γ (ε ω)) ∧
        (∀ c, (γ c - δ) - meanEffect (fun c => γ c - δ) = γ c - meanEffect γ)) ∧
      (∀ (σ2 ρ : ℝ) (hvariance_pos : 0 < σ2)
        (hL2 : ∀ i c, MemLp (fun ω => ε ω (i, c)) 2 μ)
        (hexchangeable : ∀ i (π : Equiv.Perm C),
          IdentDistrib (fun ω c => ε ω (i, c)) (fun ω c => ε ω (i, π c)) μ μ)
        (hvariance : ∀ i c, variance (fun ω => ε ω (i, c)) μ = σ2)
        (hcorrelation : ∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ /
            (Real.sqrt (variance (fun ω => ε ω (i, c)) μ) *
              Real.sqrt (variance (fun ω => ε ω (i, c')) μ)) = ρ),
        (∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ = σ2 * ρ) ∧
        (∀ i c, variance (fun ω => specific (ε ω) (i, c)) μ =
          σ2 * (1 - ρ) * (1 - 1 / (Fintype.card C : ℝ))) ∧
        Antitone (fun r : ℝ => σ2 * (1 - r) * (1 - 1 / (Fintype.card C : ℝ))))) := by
  have hres (i : I) : ∑ c, specific E (i, c) = 0 := by
    simpa only [specific, shared_eq, sampleMean_eq_sum_div] using
      sum_sub_sampleMean (fun c => E (i, c))
  refine ⟨shared_eq E, fun p => by simp [specific], ?_, hres, ?_, sum_sq_split E, ?_⟩
  · have hcol (c : C) : ∑ i, E (i, c) = 0 := by
      have hn := (div_ne_zero_iff.mp ((hscale c).trans_ne one_ne_zero)).2
      exact (div_eq_zero_iff.mp (hcenter c)).resolve_right hn
    apply (div_eq_iff (by positivity)).2
    simp [Fintype.sum_prod_type_right, hcol]
  · simp [dotProduct, Fintype.sum_prod_type, ← Finset.mul_sum, hres]
  · intro Ω _ μ _ K _ g β γ ε _ _ _
    refine ⟨meanEffect_eq γ, fun ω => shared_geneticExpression (g ω) β γ (ε ω), ?_, ?_, ?_⟩
    · intro ω i c
      simp only [specific, shared_geneticExpression, geneticExpression, dotProduct_add,
        dotProduct_sub]
      ring
    · intro δ
      constructor
      · intro ω
        funext p
        simp only [geneticExpression, dotProduct_add, dotProduct_sub]
        ring
      · intro c
        funext k
        have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp only [Pi.sub_apply, meanEffect_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn]
        ring
    · intro σ2 ρ hpos hL2 _ hvariance hcorrelation
      have hcov (i : I) (c d : C) (h : c ≠ d) :
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, d)) μ = σ2 * ρ := by
        have hc := hcorrelation i c d h
        rw [hvariance, hvariance, Real.mul_self_sqrt hpos.le, div_eq_iff hpos.ne'] at hc
        exact hc.trans (mul_comm _ _)
      refine ⟨hcov, ?_, ?_⟩
      · intro i c
        simpa only [specific, shared_eq, mul_sub, mul_one] using
          variance_sub_mean (fun d ω => ε ω (i, d)) (hL2 i) (hvariance i) (hcov i) c
      · intro a b hab
        have hn : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
        have hfactor := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)
        simpa only [one_div] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hab 1) hpos.le)
            hfactor

end WantedExt.Biology.MultiContextExpressionWanted
