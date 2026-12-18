/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Domains.Biology.Omics.ConsensusNMF
public import MathlibExt.Probability.Statistics.ExactTests.BinomialQuantileCut
public import MathlibExt.Probability.Statistics.ExactTests.BinomialTest
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares

/-!
# Binomial test for infected cells under ambient contamination

A cell's viral transcripts may come from its own RNA or from ambient RNA captured with it. This
file formalizes the per-cell binomial test of Kotliar et al. (2020) that calls a cell infected
only when its viral count exceeds what its ambient contamination explains, and the sensitivity of
the call for an infected cell.

* **Ambient profile.** The barcodes with fewer than `cutoff` transcripts (`cutoff = 50` in the
  source) are empty (`emptyBarcodes`); the proportion of their transcripts assigned to each gene
  is the ambient profile `P` (`ambientProfile`), and `E = ∑_{j ∈ V} Pⱼ` is the share of a set `V`
  of viral genes (`viralShare`).
* **Ambient fraction.** Expression programs `G` with `P` appended, each row divided by its sum,
  give the rows `augmentedPrograms G P`; a nonnegative least-squares fit `u` of a cell's counts on
  them (`IsUsageFit`) gives the ambient fraction `A`, the share of the ambient row `none` in the
  total usage (`ambientFraction`).
* **Test.** Under the null `X ~ Bin(N, p)` with `p = E · A`, the cell is called infected when
  `X > T` for the threshold `T = infectionThreshold N p f` (`IsInfectedCall`); for `p ∈ [0, 1]`
  and `f ≥ 0`, `T` is the least `k` with `P(X > k) ≤ f`, the inverse survival function at `f`.
* **Sensitivity.** For an infected cell whose own transcripts are viral with probability
  `pCell`, the count is `B₁ + B₂` with independent `B₁ ~ Bin(N - ⌈N A⌉₊, pCell)` and
  `B₂ ~ Bin(⌈N A⌉₊, pAmb)`; `sensitivity` is the mass the convolution of the two laws gives to
  the counts above `T`, and `meanSensitivity` averages it over a finite set of cells.

## Main results

* `sum_ambientProfile`, `ambientProfile_le_one`: the profile sums to one when the empty barcodes
  hold a transcript, and every proportion lies in `[0, 1]`.
* `ambientProfile_pos_and_lt_one_iff`: `0 < Pⱼ < 1` exactly when gene `j` and some other gene
  both have ambient transcripts. The source and the page state `0 < Pⱼ < 1` for every gene;
  this condition is derived, since a gene without ambient transcripts has `Pⱼ = 0`.
* `exists_isUsageFit`: every cell has a usage fit; `ambientFraction_nonneg` and
  `ambientFraction_le_one` put the ambient fraction of a nonnegative usage in `[0, 1]`.
* `isLeast_infectionThreshold`: for `p ∈ [0, 1]` and `f ≥ 0` the threshold is the least `k`
  with `P(X > k) ≤ f`.
* `measureReal_isInfectedCall_le`: for a level `f ≥ 0` and a viral count with the null law
  `Bin(N, p)`, `p = E · A ∈ [0, 1]`, a cell is called with probability at most `f`.
* `infectionThreshold_le_of_le`: for `0 ≤ E`, `0 ≤ A ≤ A'` with `E · A' ≤ 1`, `N ≤ N'` and
  `f ≥ 0`, the cell with `N'` transcripts and ambient fraction `A'` has a threshold at least that
  of the cell with `N` and `A`.
* `measureReal_isInfectedCall_add_eq_sensitivity`: for `pAmb = E · A` and independent
  `B₁ ~ Bin(N - ⌈N A⌉₊, pCell)` and `B₂ ~ Bin(⌈N A⌉₊, pAmb)`, the sensitivity is the probability
  that `B₁ + B₂` is called.
* `sensitivity_eq_sum`: the sensitivity as the explicit double sum of the convolution. The
  source prints the convolution with the summation bounds of the distribution function; the
  tail sum here is derived.
* `sensitivity_mono_level`, `meanSensitivity_mono_level`: for levels `0 ≤ f ≤ f'`, the
  sensitivity and its average at `f` are at most those at `f'`, so the average traces a
  receiver operating characteristic in `f`.

## References

* D. J. Kotliar, A. E. Lin, J. Logue et al., *Single-cell profiling of Ebola virus disease in
  vivo reveals viral and host dynamics*, Cell 183 (2020) 1383–1401, STAR Methods, "Detection of
  EBOV infected cells" and "Estimation of the infection receiver operator characteristic",
  https://doi.org/10.1016/j.cell.2020.10.002.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_eq_div
  normalizeWeightsOrZero_nonneg sum_normalizeWeightsOrZero)
open MathlibExt.Biology.CancerGenomics.DetectionPower (binomPmf criticalCount upperTail
  upperTail_criticalCount_le criticalCount_le)
open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)
open scoped unitInterval

namespace Domains.Biology.Omics.AmbientInfectionCalling

/-! ### The ambient profile -/

section Profile

variable {B J : Type*} [Fintype J]

/-- **Empty barcodes.** The barcodes `b ∈ S` whose total count `∑ⱼ X b j` over the genes `J` is
less than `cutoff`; the source takes `cutoff = 50`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
def emptyBarcodes (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) : Finset B :=
  S.filter fun b => ∑ j, X b j < cutoff

/-- **Ambient count of a gene.** The count `∑_{b ∈ emptyBarcodes X S cutoff} X b j` of gene `j`
over the empty barcodes.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
def ambientCount (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (j : J) : ℕ :=
  ∑ b ∈ emptyBarcodes X S cutoff, X b j

/-- **Ambient profile.** The function `j ↦ cⱼ / ∑ₗ cₗ` with `c = ambientCount X S cutoff`: the
proportion of the empty barcodes' transcripts assigned to each gene, and `0` at every gene when
`∑ₗ cₗ = 0`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def ambientProfile (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) : J → ℝ :=
  normalizeWeightsOrZero fun j => (ambientCount X S cutoff j : ℝ)

/-- **Viral share of the ambient RNA.** `E = ∑_{j ∈ V} Pⱼ` for the ambient profile
`P = ambientProfile X S cutoff` and a set `V` of viral genes.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def viralShare (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (V : Finset J) : ℝ :=
  ∑ j ∈ V, ambientProfile X S cutoff j

/-- For counts `X`, barcodes `S`, a cutoff and a gene `j`, the ambient profile at `j` is
`ambientCount X S cutoff j / ∑ₗ ambientCount X S cutoff l` (division by zero is zero). -/
theorem ambientProfile_eq_div (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (j : J) :
    ambientProfile X S cutoff j =
      (ambientCount X S cutoff j : ℝ) / ∑ l, (ambientCount X S cutoff l : ℝ) :=
  normalizeWeightsOrZero_eq_div _ j

/-- For counts `X`, barcodes `S`, a cutoff and a gene `j`, `0 ≤ ambientProfile X S cutoff j`. -/
theorem ambientProfile_nonneg (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (j : J) :
    0 ≤ ambientProfile X S cutoff j :=
  normalizeWeightsOrZero_nonneg (fun _ => Nat.cast_nonneg _) j

/-- For counts `X`, barcodes `S` and a cutoff whose empty barcodes hold a transcript,
`0 < ∑ⱼ ambientCount X S cutoff j`, the ambient profile sums to one:
`∑ⱼ ambientProfile X S cutoff j = 1`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem sum_ambientProfile {X : B → J → ℕ} {S : Finset B} {cutoff : ℕ}
    (h : 0 < ∑ j, ambientCount X S cutoff j) : ∑ j, ambientProfile X S cutoff j = 1 :=
  sum_normalizeWeightsOrZero (by exact_mod_cast h.ne')

/-- For counts `X`, barcodes `S` and a cutoff, `∑ⱼ ambientProfile X S cutoff j ≤ 1`. -/
theorem sum_ambientProfile_le_one (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) :
    ∑ j, ambientProfile X S cutoff j ≤ 1 := by
  by_cases h : ∑ j, (ambientCount X S cutoff j : ℝ) = 0
  · simp [ambientProfile, normalizeWeightsOrZero, h]
  · rw [ambientProfile, sum_normalizeWeightsOrZero h]

/-- For counts `X`, barcodes `S`, a cutoff and a gene `j`, `ambientProfile X S cutoff j ≤ 1`. -/
theorem ambientProfile_le_one (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (j : J) :
    ambientProfile X S cutoff j ≤ 1 :=
  (single_le_sum (fun l _ => ambientProfile_nonneg X S cutoff l) (mem_univ j)).trans
    (sum_ambientProfile_le_one X S cutoff)

/-- **When an ambient proportion lies strictly between `0` and `1`.** For counts `X`, barcodes
`S`, a cutoff and a gene `j`, `0 < Pⱼ < 1` for `P = ambientProfile X S cutoff` exactly when
`0 < cⱼ < ∑ₗ cₗ` for `c = ambientCount X S cutoff`: gene `j` and some other gene both have
transcripts in the empty barcodes. This corrects the source's and the page's unconditional
`0 < Pⱼ < 1` (derived): a gene with no ambient transcripts has `Pⱼ = 0`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem ambientProfile_pos_and_lt_one_iff (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (j : J) :
    (0 < ambientProfile X S cutoff j ∧ ambientProfile X S cutoff j < 1) ↔
      (0 < ambientCount X S cutoff j ∧
        ambientCount X S cutoff j < ∑ l, ambientCount X S cutoff l) := by
  rw [ambientProfile_eq_div]
  have hle : ambientCount X S cutoff j ≤ ∑ l, ambientCount X S cutoff l :=
    single_le_sum (fun l _ => Nat.zero_le _) (mem_univ j)
  rcases Nat.eq_zero_or_pos (∑ l, ambientCount X S cutoff l) with h0 | hpos
  · have hj : ambientCount X S cutoff j = 0 := by omega
    have h0' : ∑ l, (ambientCount X S cutoff l : ℝ) = 0 := by exact_mod_cast h0
    simp [h0', hj]
  · have hpos' : (0 : ℝ) < ∑ l, (ambientCount X S cutoff l : ℝ) := by exact_mod_cast hpos
    rw [div_pos_iff_of_pos_right hpos', div_lt_one hpos', ← Nat.cast_sum]
    exact Iff.and Nat.cast_pos Nat.cast_lt

/-- For counts `X`, barcodes `S`, a cutoff and viral genes `V`, `0 ≤ viralShare X S cutoff V`. -/
theorem viralShare_nonneg (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (V : Finset J) :
    0 ≤ viralShare X S cutoff V :=
  sum_nonneg fun j _ => ambientProfile_nonneg X S cutoff j

/-- For counts `X`, barcodes `S`, a cutoff and viral genes `V`, `viralShare X S cutoff V ≤ 1`. -/
theorem viralShare_le_one (X : B → J → ℕ) (S : Finset B) (cutoff : ℕ) (V : Finset J) :
    viralShare X S cutoff V ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ V) fun j _ _ =>
    ambientProfile_nonneg X S cutoff j).trans (sum_ambientProfile_le_one X S cutoff)

end Profile

/-! ### The ambient fraction of a cell -/

section Fraction

variable {J K : Type*} [Fintype J]

/-- **Programs with the ambient profile appended.** For programs `G : K → J → ℝ` and a profile
`P : J → ℝ`, the family indexed by `Option K` whose row `some k` is
`normalizeWeightsOrZero (G k)` and whose row `none` is `normalizeWeightsOrZero P`: each row
divided by the sum of its entries, and the zero row when that sum is zero.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def augmentedPrograms (G : K → J → ℝ) (P : J → ℝ) : Option K → J → ℝ
  | some k => normalizeWeightsOrZero (G k)
  | none => normalizeWeightsOrZero P

/-- **Usage fit of a cell.** For rows `H : Option K → J → ℝ` and a count vector `x : J → ℝ`, a
usage `u : Option K → ℝ` is a fit when `0 ≤ u` and `u` minimizes
`ConsensusNMF.residual H x u = ∑ⱼ (xⱼ − ∑ₖ uₖ Hₖⱼ)²` over all `u' ≥ 0`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
def IsUsageFit [Fintype K] (H : Option K → J → ℝ) (x : J → ℝ) (u : Option K → ℝ) : Prop :=
  0 ≤ u ∧ IsMinOn (ConsensusNMF.residual H x) (Set.Ici 0) u

/-- **Ambient fraction of a cell.** For a usage `u : Option K → ℝ`, the share
`u none / ∑_{k : Option K} u k` of the ambient row `none`, and `0` when that sum is `0`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def ambientFraction [Fintype K] (u : Option K → ℝ) : ℝ :=
  normalizeWeightsOrZero u none

/-- For programs `G` and a profile `P` with `∑ⱼ Pⱼ = 1`, the appended ambient row is `P`
itself: `augmentedPrograms G P none = P`. -/
theorem augmentedPrograms_none {G : K → J → ℝ} {P : J → ℝ} (hP : ∑ j, P j = 1) :
    augmentedPrograms G P none = P := by
  funext j
  simp [augmentedPrograms, normalizeWeightsOrZero_eq_div, hP]

/-- For programs `G`, a profile `P` and a program `k` with `∑ⱼ G k j ≠ 0`, the normalized row
sums to one: `∑ⱼ augmentedPrograms G P (some k) j = 1`. -/
theorem sum_augmentedPrograms_some {G : K → J → ℝ} (P : J → ℝ) {k : K}
    (h : ∑ j, G k j ≠ 0) : ∑ j, augmentedPrograms G P (some k) j = 1 :=
  sum_normalizeWeightsOrZero h

/-- **A usage fit exists.** For any rows `H : Option K → J → ℝ` and count vector `x : J → ℝ`
there is a usage `u` with `IsUsageFit H x u`; uniqueness is not claimed. -/
theorem exists_isUsageFit [Fintype K] (H : Option K → J → ℝ) (x : J → ℝ) :
    ∃ u, IsUsageFit H x u := by
  let e := (Fintype.equivFin J).symm
  let A : Matrix (Fin (Fintype.card J)) (Option K) ℝ := fun i k => H k (e i)
  have same : Cslib.MachineLearning.LeastSquares.rss A (x ∘ e) = ConsensusNMF.residual H x := by
    funext u
    rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum, ConsensusNMF.residual, ← e.sum_comp
      (fun j => (x j - recon (fun _ : Unit => u) H () j) ^ 2)]
    simp only [A, Function.comp_apply, Matrix.mulVec, dotProduct, recon, mul_comm]
  simpa only [IsUsageFit, same] using Cslib.MachineLearning.LeastSquares.exists_nnls A (x ∘ e)

/-- For a usage `u ≥ 0`, `0 ≤ ambientFraction u`. -/
theorem ambientFraction_nonneg [Fintype K] {u : Option K → ℝ} (hu : 0 ≤ u) :
    0 ≤ ambientFraction u :=
  normalizeWeightsOrZero_nonneg (fun k => hu k) none

/-- For a usage `u ≥ 0`, `ambientFraction u ≤ 1`. -/
theorem ambientFraction_le_one [Fintype K] {u : Option K → ℝ} (hu : 0 ≤ u) :
    ambientFraction u ≤ 1 := by
  rw [ambientFraction, normalizeWeightsOrZero_eq_div]
  exact div_le_one_of_le₀ (single_le_sum (fun k _ => hu k) (mem_univ none))
    (sum_nonneg fun k _ => hu k)

end Fraction

/-! ### The per-cell test -/

/-- For all `n`, `m` and real `p`, `DetectionPower`'s upper tail `upperTail n p m` equals
`binomTail n m p`. -/
private theorem upperTail_eq_binomTail (n m : ℕ) (p : ℝ) : upperTail n p m = binomTail n m p := by
  unfold upperTail binomTail binomPmf
  congr 1

/-- **Infection threshold.** For `N` trials, success probability `p` and level `f`, the number
`criticalCount N p f - 1` (truncated subtraction), where `criticalCount N p f` is the least
`m` with `∑_{m ≤ i ≤ N} C(N, i) pⁱ (1 − p)^(N − i) ≤ f`, and `0` when there is no such `m`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def infectionThreshold (N : ℕ) (p f : ℝ) : ℕ :=
  criticalCount N p f - 1

/-- For `N` trials, `p ∈ [0, 1]` and a level `f ≥ 0`, the tail above the threshold is at most
the level: `P(X > infectionThreshold N p f) = binomTail N (infectionThreshold N p f + 1) p ≤ f`
for `X ~ Bin(N, p)`. -/
theorem binomTail_infectionThreshold_succ_le {N : ℕ} {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf : 0 ≤ f) : binomTail N (infectionThreshold N p f + 1) p ≤ f := by
  have hc := upperTail_criticalCount_le (n := N) (p₀ := p) hf
  rw [upperTail_eq_binomTail] at hc
  rcases Nat.eq_zero_or_pos (criticalCount N p f) with h | h
  · have hT : infectionThreshold N p f = 0 := by simp [infectionThreshold, h]
    rw [h] at hc
    rw [hT]
    exact (binomTail_succ_le N 0 hp0 hp1).trans hc
  · have hT : infectionThreshold N p f + 1 = criticalCount N p f := by
      unfold infectionThreshold
      omega
    rwa [hT]

/-- For `N` trials, any real `p` and `f`, and `k < infectionThreshold N p f`, the tail above `k`
exceeds the level: `f < binomTail N (k + 1) p`. -/
theorem lt_binomTail_of_lt_infectionThreshold {N k : ℕ} {p f : ℝ}
    (hk : k < infectionThreshold N p f) : f < binomTail N (k + 1) p := by
  have hk' : k + 1 < criticalCount N p f := by
    unfold infectionThreshold at hk
    omega
  rw [← upperTail_eq_binomTail]
  exact lt_of_not_ge (Nat.notMem_of_lt_sInf (s := {m | upperTail N p m ≤ f}) hk')

/-- **The threshold is the inverse survival function.** For `N` trials, `p ∈ [0, 1]` and a level
`f ≥ 0`, `infectionThreshold N p f` is the least `k : ℕ` with
`P(X > k) = binomTail N (k + 1) p ≤ f` for `X ~ Bin(N, p)`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem isLeast_infectionThreshold {N : ℕ} {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : 0 ≤ f) :
    IsLeast {k : ℕ | binomTail N (k + 1) p ≤ f} (infectionThreshold N p f) :=
  ⟨binomTail_infectionThreshold_succ_le hp0 hp1 hf, fun _ hk =>
    le_of_not_gt fun h => (lt_binomTail_of_lt_infectionThreshold h).not_ge hk⟩

/-- For `N` trials, any real `p` and a level `f ≥ 0`, `infectionThreshold N p f ≤ N`. -/
theorem infectionThreshold_le (N : ℕ) (p : ℝ) {f : ℝ} (hf : 0 ≤ f) :
    infectionThreshold N p f ≤ N := by
  have := criticalCount_le (n := N) (p₀ := p) hf
  unfold infectionThreshold
  omega

/-- **More transcripts, higher threshold.** For `p ∈ [0, 1]`, a level `f ≥ 0` and `N ≤ M`,
`infectionThreshold N p f ≤ infectionThreshold M p f`. -/
theorem infectionThreshold_mono_trials {N M : ℕ} {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf : 0 ≤ f) (hNM : N ≤ M) : infectionThreshold N p f ≤ infectionThreshold M p f :=
  (isLeast_infectionThreshold hp0 hp1 hf).2
    ((MathlibExt.Probability.Statistics.ExactTests.binomTail_mono_trials ⟨hp0, hp1⟩ hNM).trans
      (binomTail_infectionThreshold_succ_le hp0 hp1 hf))

/-- **Higher null probability, higher threshold.** For `N` trials, `0 ≤ p ≤ q ≤ 1` and a level
`f ≥ 0`, `infectionThreshold N p f ≤ infectionThreshold N q f`. -/
theorem infectionThreshold_mono_prob {N : ℕ} {p q f : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) (hf : 0 ≤ f) : infectionThreshold N p f ≤ infectionThreshold N q f :=
  (isLeast_infectionThreshold hp0 (hpq.trans hq1) hf).2
    ((monotoneOn_binomTail N _ ⟨hp0, hpq.trans hq1⟩ ⟨hp0.trans hpq, hq1⟩ hpq).trans
      (binomTail_infectionThreshold_succ_le (hp0.trans hpq) hq1 hf))

/-- **A higher level, a lower threshold.** For `N` trials, `p ∈ [0, 1]` and levels
`0 ≤ f ≤ f'`, `infectionThreshold N p f' ≤ infectionThreshold N p f`. -/
theorem infectionThreshold_anti_level {N : ℕ} {p f f' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf : 0 ≤ f) (hff' : f ≤ f') : infectionThreshold N p f' ≤ infectionThreshold N p f :=
  (isLeast_infectionThreshold hp0 hp1 (hf.trans hff')).2
    ((binomTail_infectionThreshold_succ_le hp0 hp1 hf).trans hff')

/-- **The false-positive bound.** For `N` trials, `p ∈ [0, 1]`, a level `f ≥ 0` and a count `X`
with law `Bin(N, p)` under `μ`,
`μ {ω | infectionThreshold N p f < X ω} ≤ f`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem measureReal_infectionThreshold_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {N : ℕ} {p : I} {f : ℝ} (hX : HasLaw X (binomial N p) μ) (hf : 0 ≤ f) :
    μ.real {ω | infectionThreshold N p f < X ω} ≤ f := by
  rw [hX.measureReal_eq (p := fun x => infectionThreshold N p f < x) (MeasurableSet.of_discrete)]
  have h := MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial N
    (infectionThreshold N p f + 1) p
  rw [MathlibExt.Probability.Statistics.ExactTests.upperTail] at h
  simp only [Nat.add_one_le_iff] at h
  rw [h]
  exact binomTail_infectionThreshold_succ_le p.2.1 p.2.2 hf

/-! ### Calls for a cell -/

/-- **Infected-cell call.** A cell with `N` transcripts, viral ambient share `E`, ambient
fraction `A` and viral count `x` is called infected at level `f` when
`infectionThreshold N (E * A) f < x`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
def IsInfectedCall (N : ℕ) (E A f : ℝ) (x : ℕ) : Prop :=
  infectionThreshold N (E * A) f < x

/-- **Calls control the false-positive rate of every cell.** For `N` transcripts, `E`, `A`, a
success probability `p ∈ [0, 1]` with `p = E * A`, a level `f ≥ 0` and a viral count `X` with the
null law `Bin(N, p)` under `μ`, `μ {ω | IsInfectedCall N E A f (X ω)} ≤ f`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem measureReal_isInfectedCall_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {N : ℕ} {E A f : ℝ} {p : I} (hp : (p : ℝ) = E * A)
    (hX : HasLaw X (binomial N p) μ) (hf : 0 ≤ f) :
    μ.real {ω | IsInfectedCall N E A f (X ω)} ≤ f := by
  simpa only [IsInfectedCall, ← hp] using measureReal_infectionThreshold_lt_le hX hf

/-- **Deeper or more contaminated cells need more viral transcripts.** For `N ≤ N'`, `0 ≤ E`,
`0 ≤ A ≤ A'` with `E * A' ≤ 1` and a level `f ≥ 0`,
`infectionThreshold N (E * A) f ≤ infectionThreshold N' (E * A') f`. -/
theorem infectionThreshold_le_of_le {N N' : ℕ} {E A A' f : ℝ} (hNN' : N ≤ N') (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hAA' : A ≤ A') (h1 : E * A' ≤ 1) (hf : 0 ≤ f) :
    infectionThreshold N (E * A) f ≤ infectionThreshold N' (E * A') f :=
  (infectionThreshold_mono_prob (mul_nonneg hE hA) (mul_le_mul_of_nonneg_left hAA' hE) h1 hf).trans
    (infectionThreshold_mono_trials (mul_nonneg hE (hA.trans hAA')) h1 hf hNN')

/-! ### Sensitivity -/

/-- **Ambient transcripts of a cell.** For `N` transcripts and ambient fraction `A`, the number
`⌈N · A⌉₊`: `N · A` rounded up, and `0` when `N · A ≤ 0`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def ambientReads (N : ℕ) (A : ℝ) : ℕ :=
  ⌈(N : ℝ) * A⌉₊

/-- For `N` transcripts and an ambient fraction `A ≤ 1`, `ambientReads N A ≤ N`. -/
theorem ambientReads_le (N : ℕ) {A : ℝ} (hA : A ≤ 1) : ambientReads N A ≤ N :=
  Nat.ceil_le.2 (by simpa using mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) N))

/-- **Sensitivity of the call.** For `N` transcripts, ambient fraction `A`, success
probabilities `pCell` for the cell's own transcripts and `pAmb` for its ambient ones, and a
level `f`, the mass that the convolution
`Bin(N - ambientReads N A, pCell) ∗ Bin(ambientReads N A, pAmb)` gives to the counts greater
than `infectionThreshold N pAmb f`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def sensitivity (N : ℕ) (A : ℝ) (pCell pAmb : I) (f : ℝ) : ℝ :=
  (binomial (N - ambientReads N A) pCell ∗ binomial (ambientReads N A) pAmb).real
    {x | infectionThreshold N pAmb f < x}

/-- **The sensitivity is the probability of a call.** For `N`, `A`, `pCell`, `pAmb`, a level `f`
and independent counts `B₁ ~ Bin(N - ambientReads N A, pCell)` and
`B₂ ~ Bin(ambientReads N A, pAmb)` under `μ`,
`μ {ω | infectionThreshold N pAmb f < B₁ ω + B₂ ω} = sensitivity N A pCell pAmb f`. -/
theorem measureReal_lt_add_eq_sensitivity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B₁ B₂ : Ω → ℕ} {N : ℕ} {A f : ℝ} {pCell pAmb : I}
    (h₁ : HasLaw B₁ (binomial (N - ambientReads N A) pCell) μ)
    (h₂ : HasLaw B₂ (binomial (ambientReads N A) pAmb) μ) (h : IndepFun B₁ B₂ μ) :
    μ.real {ω | infectionThreshold N pAmb f < B₁ ω + B₂ ω} = sensitivity N A pCell pAmb f :=
  (h.hasLaw_fun_add h₁ h₂).measureReal_eq (p := fun x => infectionThreshold N pAmb f < x)
    MeasurableSet.of_discrete

/-- **The sensitivity is the probability that the infected cell is called.** For `N`, `E`, `A`,
`pCell` and `pAmb` with `pAmb = E * A`, a level `f` and independent counts
`B₁ ~ Bin(N - ambientReads N A, pCell)` and `B₂ ~ Bin(ambientReads N A, pAmb)` under `μ`,
`μ {ω | IsInfectedCall N E A f (B₁ ω + B₂ ω)} = sensitivity N A pCell pAmb f`.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem measureReal_isInfectedCall_add_eq_sensitivity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B₁ B₂ : Ω → ℕ} {N : ℕ} {E A f : ℝ} {pCell pAmb : I}
    (hp : (pAmb : ℝ) = E * A) (h₁ : HasLaw B₁ (binomial (N - ambientReads N A) pCell) μ)
    (h₂ : HasLaw B₂ (binomial (ambientReads N A) pAmb) μ) (h : IndepFun B₁ B₂ μ) :
    μ.real {ω | IsInfectedCall N E A f (B₁ ω + B₂ ω)} = sensitivity N A pCell pAmb f := by
  simpa only [IsInfectedCall, ← hp] using measureReal_lt_add_eq_sensitivity (f := f) h₁ h₂ h

/-- On a type with measurable singletons, a finite measure `ν` with `x ∈ s` for `ν`-almost every
`x` gives every set `T` the mass `ν T = ∑_{x ∈ s, x ∈ T} ν {x}`. -/
private theorem measureReal_eq_sum_filter {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure α} [IsFiniteMeasure ν] {s : Finset α}
    (hs : ∀ᵐ x ∂ν, x ∈ s) (T : Set α) [DecidablePred (· ∈ T)] :
    ν.real T = ∑ x ∈ s with x ∈ T, ν.real {x} := by
  have hset : T =ᵐ[ν] (↑(s.filter (· ∈ T)) : Set α) := by
    filter_upwards [hs] with x hx
    simp [hx]
  rw [measureReal_congr hset, ← sum_measureReal_singleton]

/-- **The sensitivity as an explicit convolution.** For `N`, `A`, `pCell`, `pAmb` and a level `f`,
with `n₁ = N - ambientReads N A`, `n₂ = ambientReads N A` and `T = infectionThreshold N pAmb f`,
`sensitivity N A pCell pAmb f = ∑_{i ≤ n₁} ∑_{j ≤ n₂} [T < i + j] b(n₁, pCell, i) b(n₂, pAmb, j)`
with `b(n, p, i) = C(n, i) pⁱ (1 − p)^(n − i)`. The source's display of this convolution carries
the summation bounds of the distribution function; this tail formula is derived.

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
theorem sensitivity_eq_sum (N : ℕ) (A : ℝ) (pCell pAmb : I) (f : ℝ) :
    sensitivity N A pCell pAmb f =
      ∑ i ∈ range (N - ambientReads N A + 1), ∑ j ∈ range (ambientReads N A + 1),
        if infectionThreshold N pAmb f < i + j then
          binomPmf (N - ambientReads N A) pCell i * binomPmf (ambientReads N A) pAmb j
        else 0 := by
  classical
  set n₁ := N - ambientReads N A
  set n₂ := ambientReads N A
  set T := infectionThreshold N pAmb f
  have hconv : (binomial n₁ pCell ∗ binomial n₂ pAmb).real {x | T < x} =
      ((binomial n₁ pCell).prod (binomial n₂ pAmb)).real {q : ℕ × ℕ | T < q.1 + q.2} := by
    change (Measure.map (fun q : ℕ × ℕ => q.1 + q.2)
      ((binomial n₁ pCell).prod (binomial n₂ pAmb))).real _ = _
    rw [map_measureReal_apply measurable_add MeasurableSet.of_discrete]
    rfl
  have h₁ : ∀ᵐ i ∂binomial n₁ pCell, i ∈ range (n₁ + 1) :=
    (ae_le_of_hasLaw_binomial HasLaw.id).mono fun i hi => mem_range.2 (Nat.lt_succ_of_le hi)
  have h₂ : ∀ᵐ j ∂binomial n₂ pAmb, j ∈ range (n₂ + 1) :=
    (ae_le_of_hasLaw_binomial HasLaw.id).mono fun j hj => mem_range.2 (Nat.lt_succ_of_le hj)
  have hs : ∀ᵐ q ∂(binomial n₁ pCell).prod (binomial n₂ pAmb),
      q ∈ range (n₁ + 1) ×ˢ range (n₂ + 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂] with q hq1 hq2
    exact mem_product.2 ⟨hq1, hq2⟩
  rw [sensitivity, hconv, measureReal_eq_sum_filter hs, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs with hij
  · rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, binomial_real_singleton, binomial_real_singleton]
    rfl
  · rfl

/-- For `N`, `A`, `pCell`, `pAmb` and a level `f`, `0 ≤ sensitivity N A pCell pAmb f`. -/
theorem sensitivity_nonneg (N : ℕ) (A : ℝ) (pCell pAmb : I) (f : ℝ) :
    0 ≤ sensitivity N A pCell pAmb f :=
  measureReal_nonneg

/-- For `N`, `A`, `pCell`, `pAmb` and a level `f`, `sensitivity N A pCell pAmb f ≤ 1`. -/
theorem sensitivity_le_one (N : ℕ) (A : ℝ) (pCell pAmb : I) (f : ℝ) :
    sensitivity N A pCell pAmb f ≤ 1 :=
  measureReal_le_one

/-- **The sensitivity rises with the level.** For `N`, `A`, `pCell`, `pAmb` and levels
`0 ≤ f ≤ f'`, `sensitivity N A pCell pAmb f ≤ sensitivity N A pCell pAmb f'`. -/
theorem sensitivity_mono_level {N : ℕ} {A f f' : ℝ} {pCell pAmb : I} (hf : 0 ≤ f)
    (hff' : f ≤ f') : sensitivity N A pCell pAmb f ≤ sensitivity N A pCell pAmb f' :=
  measureReal_mono fun _ hx =>
    lt_of_le_of_lt (infectionThreshold_anti_level pAmb.2.1 pAmb.2.2 hf hff') hx

/-- **Average sensitivity over sampled cells.** For a finite set `s` of cells with transcript
counts `N c`, ambient fractions `A c` and ambient success probabilities `pAmb c`, a common
success probability `pCell` of the cells' own transcripts and a level `f`, the average
`(∑_{c ∈ s} sensitivity (N c) (A c) pCell (pAmb c) f) / |s|` (`0` when `s` is empty).

Source: D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods,
"Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
noncomputable def meanSensitivity {ι : Type*} (s : Finset ι) (N : ι → ℕ) (A : ι → ℝ)
    (pCell : I) (pAmb : ι → I) (f : ℝ) : ℝ :=
  (∑ c ∈ s, sensitivity (N c) (A c) pCell (pAmb c) f) / s.card

/-- **The receiver operating characteristic rises with the level.** For cells `s` with `N`, `A`
and `pAmb`, a success probability `pCell` and levels `0 ≤ f ≤ f'`,
`meanSensitivity s N A pCell pAmb f ≤ meanSensitivity s N A pCell pAmb f'`. -/
theorem meanSensitivity_mono_level {ι : Type*} (s : Finset ι) (N : ι → ℕ) (A : ι → ℝ)
    (pCell : I) (pAmb : ι → I) {f f' : ℝ} (hf : 0 ≤ f) (hff' : f ≤ f') :
    meanSensitivity s N A pCell pAmb f ≤ meanSensitivity s N A pCell pAmb f' :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sensitivity_mono_level hf hff')
    (Nat.cast_nonneg _)

end Domains.Biology.Omics.AmbientInfectionCalling
