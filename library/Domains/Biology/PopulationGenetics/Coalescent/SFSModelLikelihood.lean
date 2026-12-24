/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Simulation-based SFS likelihood under a genealogy law

The demographic parameters are fixed. The law `P` describes a genealogy, `t ω i` is its
branch length in segregating class `i`, and `draw` records the simulated genealogies.
`simulationBasedCompositeLikelihood` uses the model probability of no mutation together
with the pooled class fractions of the simulations. `empirical_estimators` identifies both
simulation estimators with their model counterparts under the uniform law on simulation
indices. The class fractions are working weights, not assertions about exact finite-rate
single-mutation probabilities. Rescaling all lengths by a positive constant preserves these
fractions. At a fixed positive rate it strictly decreases the model monomorphic weight as the
scale increases, for measurable nonnegative total length positive with positive probability.
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {z : ℕ}

/-- For a genealogy law `P`, the monomorphic weight $P_0$ at per-site mutation rate `μ` is
$E_P[\exp(-\mu T)]$, where $T$ sums the branch lengths `t ω i` over segregating classes.
The probability interpretation assumes nonnegative rate and measurable nonnegative lengths.
The real integral is zero for a nonintegrable integrand.

Source: [L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, *Robust
Demographic Inference from Genomic and SNP Data*
(Methods, Eqs. (1)–(4))][excoffier2013robust] (not read; unverified). -/
def modelNoMutation (P : Measure Ω) (t : Ω → ι → ℝ) (μ : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(μ * treeLength (t ω))) ∂P

/-- Under a probability law on genealogies with measurable nonnegative class lengths and
nonnegative mutation rate, the probability that all class Poisson counts of a site are zero
is the model monomorphic weight. No moment assumption on the tree length is needed. -/
theorem siteCountLaw_zero (P : Measure Ω) [IsProbabilityMeasure P] (t : Ω → ι → ℝ≥0)
    (ht : Measurable t) (μ : ℝ≥0) :
    (siteCountLaw P t ht μ).real {0} = modelNoMutation P (fun ω i => t ω i) μ := by
  let K := branchMutationKernel μ t ht
  have hs : MeasurableSet ({0} : Set (ι → ℕ)) := measurableSet_singleton _
  change (K ∘ₘ P).real {0} = _
  rw [modelNoMutation, measureReal_def, Measure.bind_apply hs K.aemeasurable,
    ← integral_toReal (K.measurable_coe hs).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [treeLength, mul_sum, ← sum_neg_distrib, Real.exp_sum]
  simp [K, branchMutationKernel, Kernel.comap_apply, piPoissonKernel_apply, Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, poissonMeasure_real_singleton]

/-- Under the uniform law on a nonempty batch of simulated trees, each ratio of mean class
length to mean total length equals its pooled fraction. The model monomorphic weight equals
the mean of the no-mutation weights on those same trees. The identities hold for real rates
and entries, with zero ratios when the pooled length is zero. -/
theorem empirical_estimators (t : Fin (z + 1) → ι → ℝ) (μ : ℝ) :
    expectedFraction (uniformOn Set.univ) t = pooledFraction t ∧
    modelNoMutation (uniformOn Set.univ) t μ = meanNoMutation μ (fun k => treeLength (t k)) := by
  have havg (f : Fin (z + 1) → ℝ) : (∫ k, f k ∂uniformOn Set.univ) = 𝔼 k, f k := by
    simp [uniformOn, ProbabilityTheory.cond, integral_smul_measure,
      Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ENNReal.toReal_add]
  constructor
  · funext i
    rw [expectedFraction, havg, havg, pooledFraction_eq_ratio_of_means]
  · rw [modelNoMutation, havg, meanNoMutation]

/-- For `L` sites, class counts `m` with sum `S ≤ L` and a nonempty batch `draw` of simulated
genealogies, the composite likelihood up to a data-only factor is
$P_0^{L-S}(1-P_0)^S \prod_i \hat p_i^{m_i}$. For class lengths $t_i$ with total $T$, the
working weight $p_i = E_P[t_i]/E_P[T]$ is estimated by the sum of `t (draw k) i` divided by
the pooled total length. The monomorphic weight here is $P_0 = E_P[\exp(-\mu T)]$, not its
simulation estimate, the mean of $\exp(-\mu T)$ over `draw`. The finite classes can be derived
counts $1,\ldots,n-1$ or pairs of counts for two populations excluding both globally
monomorphic corners. The probability interpretation requires a probability law, nonnegative
rate, measurable nonnegative lengths and positive pooled length. The formula uses truncated
subtraction, division by zero equal to zero and $0^0 = 1$.

Source: [L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, *Robust
Demographic Inference from Genomic and SNP Data*
(Methods, Eqs. (1)–(4))][excoffier2013robust] (not read; unverified). -/
def simulationBasedCompositeLikelihood (P : Measure Ω) (t : Ω → ι → ℝ) (μ : ℝ)
    (draw : Fin (z + 1) → Ω) (L : ℕ) (m : ι → ℕ) : ℝ :=
  compositeLikelihood (modelNoMutation P t μ) (t ∘ draw) (fun a => a.elim (L - ∑ i, m i) m)

/-- For any genealogy measure `P`, real class lengths `t`, rate `μ`, nonempty simulation batch
`draw`, `L` sites and counts `m` summing to `S`, the score is the product of the model
monomorphic weight to power `L - S`, its complement to power `S` and each pooled fraction to
its observed count. Subtraction truncates at zero; ratios with zero denominator are zero. -/
theorem simulationBasedCompositeLikelihood_eq (P : Measure Ω) (t : Ω → ι → ℝ) (μ : ℝ)
    (draw : Fin (z + 1) → Ω) (L S : ℕ) (m : ι → ℕ) (hS : ∑ i, m i = S) :
    simulationBasedCompositeLikelihood P t μ draw L m =
      modelNoMutation P t μ ^ (L - S) * (1 - modelNoMutation P t μ) ^ S *
        ∏ i, pooledFraction (t ∘ draw) i ^ m i := by
  subst S
  exact compositeLikelihood_factorization _ _ _

/-- The estimated class probabilities of simulated block histories sum to one when the pooled
sum of lineage counts times holding times is positive. At each level `2 ≤ k ≤ n`, the history
must list `k` positive block sizes totalling `n`. Normalization holds even for signed times. -/
theorem sum_pooledFraction_sfsLength {n : ℕ} (ps : Fin (z + 1) → List (List ℕ))
    (T : Fin (z + 1) → ℕ → ℝ)
    (hpos : ∀ r k, k ∈ Icc 2 n → ∀ x ∈ (ps r).getD (n - k) [], 1 ≤ x)
    (hsum : ∀ r k, k ∈ Icc 2 n → ((ps r).getD (n - k) []).sum = n)
    (hlen : ∀ r k, k ∈ Icc 2 n → ((ps r).getD (n - k) []).length = k)
    (hT : 0 < ∑ r, ∑ k ∈ Icc 2 n, (k : ℝ) * T r k) :
    (∑ i, pooledFraction (fun r (j : ↥(Ico 1 n)) => sfsLength n j (ps r) (T r)) i) = 1 := by
  apply sum_pooledFraction
  simpa only [fun r => treeLength_sfsLength n (ps r) (T r) (hpos r) (hsum r) (hlen r)] using hT

/-- Multiplying every simulated class length by the same nonzero real factor preserves the
pooled fractions, including at zero pooled length. -/
theorem pooledFraction_smul (t : Fin (z + 1) → ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    pooledFraction (fun k i => c * t k i) = pooledFraction t := by
  funext i
  simp only [pooledFraction, treeLength, ← mul_sum, mul_div_mul_left _ _ hc]

/-- At fixed positive rate, the model monomorphic weight strictly decreases with a common
nonnegative scale factor on all class lengths. The total length under the genealogy law must
be measurable, almost surely nonnegative and positive with positive probability. -/
theorem modelNoMutation_strictAntiOn_scale (P : Measure Ω) [IsProbabilityMeasure P]
    (t : Ω → ι → ℝ) (hT : Measurable (fun ω => treeLength (t ω)))
    (hn : ∀ᵐ ω ∂P, 0 ≤ treeLength (t ω)) (hp : ∃ᶠ ω in ae P, 0 < treeLength (t ω))
    {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (fun c : ℝ => modelNoMutation P (fun ω i => c * t ω i) μ) (Set.Ici 0) := by
  let f (c : ℝ) (ω : Ω) := Real.exp (-(μ * (c * treeLength (t ω))))
  have hmodel (c : ℝ) : modelNoMutation P (fun ω i => c * t ω i) μ = ∫ ω, f c ω ∂P := by
    simp only [modelNoMutation, f, treeLength, ← mul_sum]
  have hint {c : ℝ} (hc : 0 ≤ c) : Integrable (f c) P := by
    have hm : Measurable (f c) := (measurable_const.mul (measurable_const.mul hT)).neg.exp
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hn] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ.le (mul_nonneg hc hω)))
  intro a ha b hb hab
  simp only [hmodel]
  have hle : f b ≤ᵐ[P] f a := by
    filter_upwards [hn] with ω hω
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hab.le hω) hμ.le))
  refine lt_of_le_of_ne (integral_mono_ae (hint hb) (hint ha) hle) fun he => ?_
  apply hp
  filter_upwards [(integral_eq_iff_of_ae_le (hint hb) (hint ha) hle).mp he] with ω hω
  intro hpos
  exact (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right hab hpos) hμ))).ne hω

/-- For a probability law `P` with measurable Kingman holding times and an independent
measurable random-joining history from `n` singletons, suppose the integrable real spectrum
entries have conditional means `θ / 2` times the class lengths given the history and times,
with `θ ≠ 0`. The model weight of class `1 ≤ i < n` is $1/(i H_{n-1})$, where $H$ denotes
the harmonic numbers. -/
theorem expectedFraction_kingman {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (K : KingmanTimes P n) (hT : ∀ k, Measurable (K.T k))
    {τ : Ω → List (List ℕ)} (hτ : MeasurableSpace.comap τ ⊤ ≤ mΩ)
    (hlaw : ∀ ps, P.real (τ ⁻¹' {ps}) = randomJoining (n - 1) (List.replicate n 1) ps)
    (hind : Indep (MeasurableSpace.comap τ ⊤)
      (MeasurableSpace.comap (fun ω k => K.T k ω) MeasurableSpace.pi) P)
    {θ : ℝ} (hθ : θ ≠ 0) {ξ : ℕ → Ω → ℝ} (hint : ∀ i, Integrable (ξ i) P)
    (hξ : ∀ i, P[ξ i | MeasurableSpace.comap τ ⊤ ⊔
        MeasurableSpace.comap (fun ω k => K.T k ω) MeasurableSpace.pi] =ᵐ[P]
      fun ω => θ / 2 * sfsLength n i (τ ω) (fun k => K.T k ω)) (i : ↥(Ico 1 n)) :
    expectedFraction P (fun ω (j : ↥(Ico 1 n)) => sfsLength n j (τ ω) (fun k => K.T k ω)) i =
      1 / ((i.val : ℝ) * harmonic (n - 1)) := by
  obtain ⟨hi, hin⟩ := mem_Ico.mp i.property
  have hm := sup_le hτ (measurable_pi_iff.2 hT).comap_le
  have he := integral_sfs K hT hτ hlaw hind hint hξ hi hin
  rw [← integral_condExp hm, integral_congr_ae (hξ i), integral_const_mul] at he
  have hclass : (∫ ω, sfsLength n i (τ ω) (fun k => K.T k ω) ∂P) = 2 / (i.val : ℝ) := by
    apply mul_left_cancel₀ (show θ / 2 ≠ 0 by positivity)
    rw [he]
    ring
  have htotal : (fun ω => treeLength (fun j : ↥(Ico 1 n) =>
      sfsLength n j (τ ω) (fun k => K.T k ω))) =ᵐ[P] K.totalLength := by
    filter_upwards [sum_sfsLength_ae_eq_totalLength K hlaw] with ω hω
    rw [treeLength, sum_coe_sort (Ico 1 n) (fun j => sfsLength n j (τ ω) (fun k => K.T k ω))]
    exact hω
  rw [expectedFraction, hclass, integral_congr_ae htotal, K.integral_totalLength]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
