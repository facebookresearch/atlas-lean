/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ConditionalEntropy
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace WantedExt.Biology.MutualInformationTestScoreWanted

open MeasureTheory
open scoped BigOperators ENNReal

/-- A gene and a lag in `1, …, d`; distinct lags of the same gene are distinct parents. -/
abbrev DelayedGene (n d : ℕ) := Fin n × Fin d

/-- Within-series offsets for which the target and all `d` preceding slices are available. -/
abbrev AlignedSample {m : ℕ} (N : Fin m → ℕ) (d : ℕ) :=
  (l : Fin m) × Fin (N l - d)

/-- The joint alphabet of the parents of gene `i`. -/
abbrev ParentStates {n d : ℕ} (r : Fin n → ℕ)
    (parents : Fin n → Finset (DelayedGene n d)) (i : Fin n) :=
  (p : parents i) → Fin (r p.1.1)

/-- The aligned target is at offset `t + d`, and a parent of lag `δ` is at `t + d - δ`.
Both observations retain the sample's series index. -/
def alignedPair {n m d : ℕ} {r : Fin n → ℕ} {N : Fin m → ℕ}
    (D : (l : Fin m) → Fin (N l) → (i : Fin n) → Fin (r i))
    (parents : Fin n → Finset (DelayedGene n d)) (i : Fin n)
    (sample : AlignedSample N d) : Fin (r i) × ParentStates r parents i :=
  (D sample.1 ⟨sample.2.val + d, by have := sample.2.isLt; omega⟩ i,
    fun p => D sample.1
      ⟨sample.2.val + (d - (p.1.2.val + 1)), by
        have := sample.2.isLt
        have := p.1.2.isLt
        omega⟩ p.1.1)

/-- Empirical joint law obtained by giving each aligned observation equal weight. -/
noncomputable def alignedLaw {n m d : ℕ} {r : Fin n → ℕ} {N : Fin m → ℕ}
    [Nonempty (AlignedSample N d)]
    (D : (l : Fin m) → Fin (N l) → (i : Fin n) → Fin (r i))
    (parents : Fin n → Finset (DelayedGene n d)) (i : Fin n) :
    PMF (Fin (r i) × ParentStates r parents i) :=
  (PMF.ofFintype (fun _ : AlignedSample N d =>
      (Fintype.card (AlignedSample N d) : ℝ≥0∞)⁻¹)
    (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply ENNReal.mul_inv_cancel
      · exact_mod_cast Fintype.card_ne_zero (α := AlignedSample N d)
      · exact ENNReal.natCast_ne_top _)).map (alignedPair D parents i)

/-- Time-delayed empirical mutual information in nats. The repository's mutual information
is in bits, so multiplying by `log 2` gives the likelihood-ratio statistic's units. -/
noncomputable def delayedMutualInformation {n m d : ℕ} {r : Fin n → ℕ} {N : Fin m → ℕ}
    [Nonempty (AlignedSample N d)]
    (D : (l : Fin m) → Fin (N l) → (i : Fin n) → Fin (r i))
    (parents : Fin n → Finset (DelayedGene n d)) (i : Fin n) : ℝ :=
  Real.log 2 * (InformationTheory.measureMutualInformation
    ⟨(alignedLaw D parents i).toMeasure, inferInstance⟩).toReal

/-- The delayed mutual information equals `log 2 * (H(X) + H(Pa) - H(X, Pa))`, where `H` is Shannon
entropy in bits and `X`, `Pa` and `(X, Pa)` have the target marginal, the parent marginal and the
aligned empirical joint law `alignedLaw D parents i`. -/
theorem delayedMutualInformation_eq_entropy {n m d : ℕ} {r : Fin n → ℕ} {N : Fin m → ℕ}
    [Nonempty (AlignedSample N d)]
    (D : (l : Fin m) → Fin (N l) → (i : Fin n) → Fin (r i))
    (parents : Fin n → Finset (DelayedGene n d)) (i : Fin n) :
    delayedMutualInformation D parents i = Real.log 2 *
      (InformationTheory.shannonEntropy ((alignedLaw D parents i).map Prod.fst) +
        InformationTheory.shannonEntropy ((alignedLaw D parents i).map Prod.snd) -
        InformationTheory.shannonEntropy (alignedLaw D parents i)) := by
  rw [delayedMutualInformation, InformationTheory.measureMutualInformation_toMeasure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (InformationTheory.shannonEntropy_le_add (alignedLaw D parents i)))]

/-- Degrees of freedom of the parent at position `j` (counting from `0`) of the enumeration `σ i` of
the parent set of gene `i`: `(r i - 1) * (r g - 1) * ∏_{a < j} r g_a`, where `g` and `g_a` are the
genes of the parents at positions `j` and `a`; at `j = 0` the product is empty. -/
def parentDegrees {n d : ℕ} (r : Fin n → ℕ)
    (parents : Fin n → Finset (DelayedGene n d))
    (σ : (i : Fin n) → Fin (parents i).card ≃ parents i)
    (i : Fin n) (j : Fin (parents i).card) : ℕ :=
  (r i - 1) * (r (σ i j).1.1 - 1) *
    ∏ a ∈ Finset.univ.filter (fun a : Fin (parents i).card => a < j), r (σ i a).1.1

open Classical in
/-- **Mutual information test score for a high-order dynamic Bayesian network.**
Construct the local penalties and MIT score for finite discretized gene-expression time
series and inter-slice parent sets. Every series has at least `d` observations, and at least
one aligned observation remains, as required to normalize the empirical law. The quantile
level lies strictly between zero and one. For positive degrees of freedom `l` use the
chi-square quantile. At `l = 0`, `cdfQuantile (chiSquareMeasure 0) α` is a convention for
the zero measure, not a probability law. Parents are enumerated without repetition in
non-increasing order of state counts. The effective observation count is `∑ N_l - m d`.
The score sums `2 N_e I_s` minus the chi-square penalties over nonempty parent sets, with
`I_s` computed from the aligned empirical law in nats. The first parent's degrees of freedom
use the empty product; subsequent parents include the state counts of all preceding parents.
When every gene has `k` states, each local penalty is
`∑_{j=0}^{s-1} χ_{α,(k-1)^2 k^j}`, so it depends only on the parent count `s`.

Source: N. X. Vinh, M. Chetty, R. Coppel and P. P. Wangikar,
*Gene regulatory network modeling via global optimization of high-order dynamic Bayesian
network*, BMC Bioinformatics 13 (2012), 131, equations (1)–(3) and Proposition 3.
https://doi.org/10.1186/1471-2105-13-131. -/
public def_wanted mitScore {n m d : ℕ} (r : Fin n → ℕ) (N : Fin m → ℕ)
    (hd : 0 < d) (hN : ∀ l, d ≤ N l) [Nonempty (AlignedSample N d)]
    (D : (l : Fin m) → Fin (N l) → (i : Fin n) → Fin (r i))
    (parents : Fin n → Finset (DelayedGene n d)) (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (σ : (i : Fin n) → Fin (parents i).card ≃ parents i)
    (hσ : ∀ i j a, j ≤ a → r (σ i a).1.1 ≤ r (σ i j).1.1) :
    {result : (Fin n → ℝ) × ℝ //
      Fintype.card (AlignedSample N d) = (∑ l, N l) - m * d ∧
      (∀ i, result.1 i = ∑ j, ProbabilityTheory.cdfQuantile
        (ProbabilityTheory.chiSquareMeasure (parentDegrees r parents σ i j)) α) ∧
      result.2 = ∑ i ∈ Finset.univ.filter (fun i => (parents i).Nonempty),
        (2 * (Fintype.card (AlignedSample N d) : ℝ) *
          delayedMutualInformation D parents i - result.1 i) ∧
      (∀ k : ℕ, (∀ i, r i = k) → ∀ i,
        result.1 i = ∑ j ∈ Finset.range (parents i).card,
          ProbabilityTheory.cdfQuantile
            (ProbabilityTheory.chiSquareMeasure ((k - 1) ^ 2 * k ^ j)) α)}

end WantedExt.Biology.MutualInformationTestScoreWanted
