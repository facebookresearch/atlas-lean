/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import MathlibExt.Probability.RegularConditionalDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Likelihood of allele counts on an absorbing frequency grid

The hidden states are sampled from a finite continuous-time chain at positive time
increments. Each step of the forward recursion includes the binomial probability of
the observation at its destination, including destinations at the two endpoints.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal unitInterval

namespace Domains.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood

noncomputable section

variable {H m : ℕ} (z : Fin H → I) (n y : Fin m → ℕ)

/-- Given the vector of grid indices, the conditional count law is the product of the
binomial laws with sample sizes `n k` and frequencies `z (j k)`. -/
def countKernel : Kernel (Fin m → Fin H) (Fin m → ℕ) where
  toFun j := Measure.pi fun k ↦ Bin(n k, z (j k))
  measurable' := measurable_of_finite _

/-- The conditional mass of the count vector, by `Measure.pi_singleton` and
`binomial_real_singleton`. The formula uses `0 ^ 0 = 1` at loss and fixation. -/
theorem countKernel_real_singleton (j : Fin m → Fin H) :
    (countKernel z n j).real {y} =
      ∏ k, ((n k).choose (y k) : ℝ) * (z (j k) : ℝ) ^ y k *
        (1 - (z (j k) : ℝ)) ^ (n k - y k) := by
  simp only [countKernel, Kernel.coe_mk, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp only [← measureReal_def, binomial_real_singleton]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : Ω → Fin m → Fin H} {Y : Ω → Fin m → ℕ}

private theorem sum_over_indices
    (hc : IsRegularConditionalDistribution (countKernel z n) Y J μ) :
    μ.real (Y ⁻¹' {y}) =
      ∑ j, (μ.map J).real {j} * (countKernel z n j).real {y} := by
  have h := hc.measurable_conditioning
  have he := hc.ae_eq_condExp (measurableSet_singleton y)
  have hm : Measurable fun j ↦ (countKernel z n j).real {y} := measurable_of_finite _
  rw [← integral_condExp_indicator h (hc.measurable_target (measurableSet_singleton y)),
    ← integral_congr_ae he, ← integral_map h.aemeasurable hm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

omit [IsProbabilityMeasure μ] in
private theorem sampled_mass {Q : Matrix (Fin H) (Fin H) ℝ} (hQ : IsRateMatrix Q)
    (i : Fin H) (s : Fin m → ℝ≥0)
    (hJ : μ.map J = (ctmcInputMeasure hQ).map fun ω k ↦
      ctmcPath Q i ω (∑ l ∈ Iic k, s l)) (j : Fin m → Fin H) :
    (μ.map J).real {j} =
      ∏ k, ctmcTransition Q (s k) ((Fin.cons i j : Fin (m + 1) → Fin H) k.castSucc) (j k) := by
  have hm : Measurable (fun ω (k : Fin m) ↦ ctmcPath Q i ω (∑ l ∈ Iic k, s l)) :=
    Measurable.of_eval fun k ↦
      measurable_ctmcPath (Q := Q) i (∑ l ∈ Iic k, s l)
  rw [hJ, map_measureReal_apply hm (measurableSet_singleton j),
    ← hQ.ctmcInputMeasure_real_ctmcPath_fdd i s j]
  congr 1
  ext ω
  exact funext_iff

open MathlibExt.Probability.InhomogeneousPathSums

private theorem sum_forward {P : Fin m → Matrix (Fin H) (Fin H) ℝ}
    {b : Fin m → Fin H → ℝ} (i : Fin H) (v : Fin (m + 1) → Fin H → ℝ)
    (h0 : ∀ j, v 0 j = if j = i then 1 else 0)
    (hv : ∀ k : Fin m, ∀ j, v k.succ j = b k j * ∑ a, v k.castSucc a * P k a j) :
    (∑ j : Fin m → Fin H,
      (∏ k, P k ((Fin.cons i j : Fin (m + 1) → Fin H) k.castSucc) (j k)) *
        ∏ k, b k (j k)) = ∑ j, v (Fin.last m) j := by
  let w := fun a ↦ if a = i then (1 : ℝ) else 0
  let K : ℕ → Fin H → Fin H → ℝ := fun t a j ↦
    if ht : t < m then P ⟨t, ht⟩ a j * b ⟨t, ht⟩ j else 0
  have step (k : Fin (m + 1)) : v k = forwardVec w K k := by
    induction k using Fin.induction with
    | zero => exact funext h0
    | succ k ih =>
      funext j
      rw [hv, ih, Fin.val_succ, Fin.val_castSucc, forwardVec, mul_comm, Finset.sum_mul]
      simp only [K, k.isLt, ↓reduceDIte, Fin.eta, mul_assoc]
  rw [step, Fin.val_last]
  have h := sum_pathWeight_mul w K m (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [← h, ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin H).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, pathWeight, Fin.cons_zero, Fin.cons_succ, w]
  rw [sum_eq_single i]
  · simp [K, prod_mul_distrib]
  · intro a _ ha
    simp [ha]
  · simp

variable (β δ : Fin H → ℝ≥0)

/-- Generator of the absorbing grid chain. The first and last rows vanish. In each
interior row `i`, the entries at the right and left neighbours are `β i` and `δ i`,
the diagonal is minus their sum, and all other entries vanish. -/
def rateMatrix : Matrix (Fin H) (Fin H) ℝ :=
  WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted.rateMatrix fun i j ↦
    if hi : 0 < i.val ∧ i.val + 1 < H then
      (if j = ⟨i.val + 1, hi.2⟩ then (β i : ℝ) else 0) +
      (if j = ⟨i.val - 1, by omega⟩ then (δ i : ℝ) else 0)
    else 0

/-- Entries of the grid generator, including the diagonal and both absorbing rows. -/
theorem rateMatrix_apply (i j : Fin H) :
    rateMatrix β δ i j =
      if 0 < i.val ∧ i.val + 1 < H then
        if i = j then -((β i : ℝ) + δ i)
        else if j.val = i.val + 1 then β i
        else if j.val + 1 = i.val then δ i else 0
      else 0 := by
  unfold rateMatrix WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted.rateMatrix
  by_cases hi : 0 < i.val ∧ i.val + 1 < H
  · by_cases hij : i = j
    · subst j
      simp only [hi, ↓reduceIte, ↓reduceDIte, sum_add_distrib, sum_ite_eq',
        mem_erase, mem_univ, and_true]
      simp [Fin.ext_iff, show i.val - 1 ≠ i.val by omega]
    · simp only [hi, hij, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> first | omega | simp
  · simp [hi]

/-- The grid generator is a rate matrix by
`LaplacianDynamicsMatrixTreeWanted.rate_valid` for the two nonnegative neighbour rates. -/
theorem isRateMatrix_rateMatrix : IsRateMatrix (rateMatrix β δ) := by
  apply WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted.rate_valid
  intro i j
  split
  · exact add_nonneg (by split <;> simp) (by split <;> simp)
  · exact le_rfl

/-- Unconditional likelihood of the counts on a strictly increasing grid from zero to one
with at least three points. The chain starts at interior index `j₀` of frequency `1/(2 Ne)`.
Each `s k` is the elapsed time since the preceding sample (since the origin for the first
sample), in units of `2 Ne` generations. At those cumulative times `J` has the sampled chain's
law. Given `J`, the counts are independent binomials. Their joint probability at `y` is the
sum of the last forward vector over all indices, including loss and fixation.

The grid order and endpoints, interior starting frequency, positive increments, nonempty
sample schedule, positive sizes and count bounds specify the sampling model. The proof uses
only the sampled path law, the conditional count law and the forward equations.

Source: [A.-S. Malaspinas, O. Malaspinas, S. N. Evans and M. Slatkin, *Estimating Allele Age
and Selection Coefficient from Time-Serial Data* (Materials and Methods, Theory, Eqs. (1)–(4),
(6)–(7) and (8) with its surrounding text)][malaspinas2012alleleage] (not read; unverified) -/
theorem likelihood_eq_sum_forward (hH : 3 ≤ H) (_hz : StrictMono z)
    (_hzero : z ⟨0, by omega⟩ = 0) (_hone : z ⟨H - 1, by omega⟩ = 1)
    (j₀ : Fin H) (_hj : 0 < j₀.val ∧ j₀.val + 1 < H)
    (Ne : ℝ) (_hstart : (z j₀ : ℝ) = 1 / (2 * Ne))
    (_hm : 1 ≤ m) (s : Fin m → ℝ≥0) (_hs : ∀ k, 0 < s k)
    (_hn : ∀ k, 0 < n k) (_hy : ∀ k, y k ≤ n k)
    (hJ : μ.map J = (ctmcInputMeasure (isRateMatrix_rateMatrix β δ)).map fun ω k ↦
      ctmcPath (rateMatrix β δ) j₀ ω (∑ l ∈ Iic k, s l))
    (hc : IsRegularConditionalDistribution (countKernel z n) Y J μ)
    (v : Fin (m + 1) → Fin H → ℝ) (h0 : ∀ j, v 0 j = if j = j₀ then 1 else 0)
    (hv : ∀ k : Fin m, ∀ j, v k.succ j =
      ((n k).choose (y k) * (z j : ℝ) ^ y k * (1 - (z j : ℝ)) ^ (n k - y k)) *
        ∑ a, v k.castSucc a * ctmcTransition (rateMatrix β δ) (s k) a j) :
    μ.real (Y ⁻¹' {y}) = ∑ j, v (Fin.last m) j := by
  rw [sum_over_indices z n y hc]
  simp_rw [sampled_mass (isRateMatrix_rateMatrix β δ) j₀ s hJ, countKernel_real_singleton]
  exact sum_forward (P := fun k ↦ ctmcTransition (rateMatrix β δ) (s k))
    (b := fun k j ↦ (n k).choose (y k) * (z j : ℝ) ^ y k *
      (1 - (z j : ℝ)) ^ (n k - y k)) j₀ v h0 hv

end

end Domains.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood
