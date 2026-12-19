/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-programming bounds on the timing of copy-number gains

A clonal copy-number gain region is reached by `K` successive gain events (deletions are not
modelled), which split the somatic timeline from the zygote to the founder cell of the tumour
into stages `k = 0, …, K`. The **timing vector** `t = (t₀, …, t_K)` records the fraction of that
timeline spent in each stage, so it lies in the time simplex `t ≥ 0`, `∑ₖ tₖ = 1`
(`timeSimplex`); `t₀` is the **initiation time** (before the first gain) and `t_K` the **lead
time** (after the last gain).

A clonal point mutation in the region has an allele state `j`, ranging over a finite type `ι`
(for a region with total and minor copy numbers `N_t : N_b`, the states `a_j = j / N_t`,
`j = 1, …, N_t - N_b`). A **history matrix** (`HistoryMatrix`) has natural-number entries
`A_{jk}`, the number of copies present in stage `k` whose point mutations end in allele state `j`
in the founder cell, and positive column sums `s_k = ∑_j A_{jk}`: the copies of stage `k` whose
mutations are carried into the founder (copies whose mutations are later lost are not counted).
When point mutations arise at a constant rate per copy, the probability that a randomly acquired
clonal mutation has allele state `j` is

`q = A t / (sᵀ t)`, equivalently `(A - q sᵀ) t = 0` together with `1 ⬝ t = 1`

(`stateFreq`, `stateFreq_eq_iff`, `mem_feasible_iff`).

## Main results

* `one_le_weightedTime`, `stateFreq_nonneg`, `sum_stateFreq`: on the time simplex `sᵀ t ≥ 1`, and
  `q = A t / (sᵀ t)` is a probability vector.
* `stateFreq_eq_iff`, `mem_feasible_iff`: `q = A t / (sᵀ t)` iff `(A - q sᵀ) t = 0`, so the
  **feasible set** `{t ≥ 0 | (A - q sᵀ) t = 0, 1 ⬝ t = 1}` (`HistoryMatrix.feasible`) is the set
  of timings that produce `q` under `A`.
* `eq_weightedTime_smul_inv_mulVec`, `eq_of_balanced`, `balanced_iff`, `timing_unique`,
  `identifiedTiming_stateFreq`: **identifiability** for a square invertible `A`: `t = c A⁻¹ q`
  with `c = sᵀ t`, and `1 ⬝ t = 1` forces `1 ⬝ A⁻¹ q ≠ 0`, `c = (1 ⬝ A⁻¹ q)⁻¹` and
  `t = (1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q` (`identifiedTiming`); two timings with the same `q` coincide.
* `isUnit_det_gain31`, `isUnit_det_gain20`, `isUnit_det_gain41`, `isUnit_det_gain30`: the
  single- and double-gain histories `3:1`, `2:0`, `4:1`, `3:0` have invertible history matrices;
  `initiation_gain31` and `initiation_gain20` give the closed forms `t₀ = 3 q₂ / (q₁ + 2 q₂)` and
  `t₀ = 2 q₂ / (q₁ + 2 q₂)` (`q₁`, `q₂` the probabilities of one and two mutant copies).
* `isCompact_feasible`, `convex_feasible`: the feasible set is a compact convex polytope.
* `exists_eq_stageBound`, `le_stageBound`, `exists_eq_leadBound`, `le_leadBound`,
  `exists_eq_initiationBound`, `le_initiationBound`: when the feasible set is nonempty, the linear
  programs `max t_K` and `max t₀` over it attain their optimum (`leadBound`, `initiationBound`),
  which bounds the lead and initiation time of every feasible timing.
* `le_familyStageBound`, `exists_eq_familyStageBound`: the maximum of these optima over a finite
  nonempty family of candidate histories bounds every timing feasible for any of them, and is
  attained when one of them is feasible.
* `isUnit_det_gain51a`, `det_gain51b`, `feasible_gain51a`, `feasible_gain51b`,
  `not_identified_gain51b`, `leadBound_gain51b`, `familyLeadBound_gain51`: for the state `5:1`
  reached by three single-copy gains, the two possible histories have an invertible and a
  singular matrix. For `q = (5/7, 3/14, 0, 1/14)` (`q51`), compatible with both, the singular
  history leaves the timing unidentified (a segment of timings) and the lead-time bound over both
  histories is `3/8 < 1`.
* `readPmf`, `detectionProb`, `detectedPmf`, `detectionLogLikelihood`,
  `alleleStateLogLikelihood`: the **detection-conditioned binomial log-likelihood** of read counts
  `∑ᵢ log ((∑_j Binom(mᵢ; dᵢ, a_j) q_j) / (1 - ∑_j (1 - a_j)^{dᵢ} q_j))`;
  `detectionProb_eq_sum` identifies the denominator with the probability of at least one mutant
  read, `sum_detectedPmf` shows that the conditioned law sums to one on `{1, …, d}`,
  `detectedPmf_pos` and `detectionLogLikelihood_nonpos` that every logarithm is taken of a
  number in `(0, 1]`.

## Conventions

* An optimum over an empty feasible set (data incompatible with the history) is `sSup ∅ = 0`;
  the attainment theorems assume a nonempty feasible set.
* On the time simplex `sᵀ t ≥ 1`, so the quotient `A t / (sᵀ t)` never divides by zero.
* The binomial read model uses a success probability per mutation and allele state; the source's
  Eq. (3) is the case where that probability is the allele state `a_j` itself
  (`alleleStateLogLikelihood`).
* The source fits `q` by expectation maximization, absorbs noise in the estimated `q` by slack
  variables on the equality constraints and bootstraps the mutations for confidence intervals;
  these estimation procedures are not modelled here.

Source: Z. Wang, Y. Xia, L. Mills, A. N. Nikolakopoulos, N. Maeser, S. M. Dehm, J. M. Sheltzer,
R. Sun, *Evolving copy number gains promote tumor expansion and bolster mutational
diversification*, Nature Communications 15 (2024), 2025, Methods: "Allele state distribution of
SSNVs in an SCNA" (Eq. (3)) and "Estimating the upper bounds of SCNA timing" (Eqs. (4)–(9) and
the linear program). https://doi.org/10.1038/s41467-024-46414-5 (PMC10918155)
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberGainTiming

open Finset Matrix MathlibExt.Biology.CancerGenomics.DetectionPower

/-! ### The timing model -/

/-- The **time simplex** of a history with `K` gains: the timing vectors `t = (t₀, …, t_K)` with
`tₖ ≥ 0` and `∑ₖ tₖ = 1`, the fractions of the somatic timeline spent in each stage. -/
def timeSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) := {t | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1}

/-- A **history matrix** of a copy-number gain region reached by `K` gains, with allele states
indexed by the finite type `ι`: `copies j k = A_{jk}` is the number of copies present in stage
`k` whose point mutations end in allele state `j` in the founder cell, and every stage has a
positive column sum `s_k = ∑_j A_{jk}`. Any such matrix is admitted; the biologically realizable
ones are those of the gain orderings that reach the region's copy-number state. -/
structure HistoryMatrix (ι : Type*) [Fintype ι] (K : ℕ) where
  /-- `copies j k = A_{jk}`: the copies of stage `k` whose mutations end in allele state `j`. -/
  copies : ι → Fin (K + 1) → ℕ
  /-- Every stage has a copy whose point mutations are carried into the founder cell. -/
  stage_pos : ∀ k, 0 < ∑ j, copies j k

namespace HistoryMatrix

variable {ι : Type*} [Fintype ι] {K : ℕ} (H : HistoryMatrix ι K)

/-- The history matrix `A` as a real matrix. -/
def toMatrix : Matrix ι (Fin (K + 1)) ℝ := Matrix.of fun j k => (H.copies j k : ℝ)

/-- The column sums `s_k = ∑_j A_{jk}`: the copies of stage `k` whose point mutations are carried
into the founder cell. -/
def stageCopies (k : Fin (K + 1)) : ℝ := ∑ j, H.toMatrix j k

/-- The copy-weighted time `c = sᵀ t = ∑ₖ s_k tₖ`, proportional to the expected number of clonal
point mutations at a constant rate per copy. -/
def weightedTime (t : Fin (K + 1) → ℝ) : ℝ := H.stageCopies ⬝ᵥ t

/-- The **allele-state distribution** `q = A t / (sᵀ t)`: the probability that a randomly
acquired clonal point mutation ends in allele state `j`. When `sᵀ t = 0`, which no timing on the
time simplex has (`one_le_weightedTime`), Lean's division gives `0`.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (7) (Eqs. (4)–(5)
for `5:1`),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
noncomputable def stateFreq (t : Fin (K + 1) → ℝ) : ι → ℝ :=
  fun j => (H.toMatrix *ᵥ t) j / H.weightedTime t

/-- The **feasible set** of the linear programs: the timings `t` with `t ≥ 0`, `1 ⬝ t = 1` and
`(A - q sᵀ) t = 0`.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eqs. (8)–(9) and the
linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
def feasible (q : ι → ℝ) : Set (Fin (K + 1) → ℝ) :=
  {t | t ∈ timeSimplex K ∧ (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0}

/-- The entries of `A` are the copy counts. -/
theorem toMatrix_apply (j : ι) (k : Fin (K + 1)) : H.toMatrix j k = H.copies j k := rfl

/-- Every stage carries at least one copy: `s_k ≥ 1`. -/
theorem one_le_stageCopies (k : Fin (K + 1)) : 1 ≤ H.stageCopies k := by
  have h : (1 : ℝ) ≤ ((∑ j, H.copies j k : ℕ) : ℝ) := Nat.one_le_cast.mpr (H.stage_pos k)
  simpa [stageCopies, toMatrix_apply] using h

/-- On the time simplex the copy-weighted time is at least one: `sᵀ t ≥ 1 ⬝ t = 1`. -/
theorem one_le_weightedTime {t : Fin (K + 1) → ℝ} (ht : t ∈ timeSimplex K) :
    1 ≤ H.weightedTime t := by
  calc (1 : ℝ) = ∑ k, t k := ht.2.symm
    _ ≤ ∑ k, H.stageCopies k * t k :=
      sum_le_sum fun k _ => le_mul_of_one_le_left (ht.1 k) (H.one_le_stageCopies k)
    _ = H.weightedTime t := rfl

/-- The column-sum identity `1 ⬝ (A t) = sᵀ t`. -/
theorem sum_mulVec (t : Fin (K + 1) → ℝ) : ∑ j, (H.toMatrix *ᵥ t) j = H.weightedTime t := by
  simp only [mulVec, dotProduct, weightedTime, stageCopies, sum_mul]
  exact sum_comm

/-- The entries of `(A - q sᵀ) t` are `(A t)_j - q_j sᵀ t`. -/
theorem sub_vecMulVec_mulVec_apply (q : ι → ℝ) (t : Fin (K + 1) → ℝ) (j : ι) :
    ((H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t) j =
      (H.toMatrix *ᵥ t) j - q j * H.weightedTime t := by
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.vecMulVec_apply, sub_mul,
    sum_sub_distrib, weightedTime, mul_sum, mul_assoc]

/-- `(A - q sᵀ) t = 0` says `A t = (sᵀ t) q`. -/
theorem mulVec_eq_smul_of_balanced {q : ι → ℝ} {t : Fin (K + 1) → ℝ}
    (hb : (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0) :
    H.toMatrix *ᵥ t = H.weightedTime t • q := by
  funext j
  have h := congrFun hb j
  rw [sub_vecMulVec_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h
  rw [h, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A solution of `(A - q sᵀ) t = 0` with `sᵀ t ≠ 0` forces `∑_j q_j = 1`. -/
theorem sum_eq_one_of_balanced {q : ι → ℝ} {t : Fin (K + 1) → ℝ}
    (hb : (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0) (hc : H.weightedTime t ≠ 0) :
    ∑ j, q j = 1 := by
  have h := congrArg (fun v => ∑ j, v j) (H.mulVec_eq_smul_of_balanced hb)
  simp only [sum_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
  exact (mul_eq_left₀ hc).1 h.symm

/-- **The model as a homogeneous linear system**: on the time simplex, `q = A t / (sᵀ t)` iff
`(A - q sᵀ) t = 0`.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eqs. (7)–(8),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
theorem stateFreq_eq_iff {t : Fin (K + 1) → ℝ} (ht : t ∈ timeSimplex K) (q : ι → ℝ) :
    H.stateFreq t = q ↔ (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0 := by
  have hc : H.weightedTime t ≠ 0 := (one_pos.trans_le (H.one_le_weightedTime ht)).ne'
  simp only [funext_iff, stateFreq, Pi.zero_apply, sub_vecMulVec_mulVec_apply, sub_eq_zero,
    div_eq_iff hc]

/-- The feasible set is the set of timings on the simplex whose allele-state distribution under
`A` is `q`. -/
theorem mem_feasible_iff {q : ι → ℝ} {t : Fin (K + 1) → ℝ} :
    t ∈ H.feasible q ↔ t ∈ timeSimplex K ∧ H.stateFreq t = q :=
  ⟨fun h => ⟨h.1, (H.stateFreq_eq_iff h.1 q).2 h.2⟩,
    fun h => ⟨h.1, (H.stateFreq_eq_iff h.1 q).1 h.2⟩⟩

/-- Membership in the feasible set, written out: `t ≥ 0`, `∑ₖ tₖ = 1` and, for every allele
state `j`, `∑ₖ A_{jk} tₖ = q_j ∑ₖ s_k tₖ`. -/
theorem mem_feasible_iff_forall {q : ι → ℝ} {t : Fin (K + 1) → ℝ} :
    t ∈ H.feasible q ↔ (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 ∧
      ∀ j, ∑ k, (H.copies j k : ℝ) * t k = q j * ∑ k, H.stageCopies k * t k := by
  simp only [feasible, timeSimplex, Set.mem_ofPred_eq, funext_iff, sub_vecMulVec_mulVec_apply,
    Pi.zero_apply, sub_eq_zero, and_assoc]
  rfl

/-- On the time simplex the allele-state distribution is nonnegative. -/
theorem stateFreq_nonneg {t : Fin (K + 1) → ℝ} (ht : t ∈ timeSimplex K) (j : ι) :
    0 ≤ H.stateFreq t j := by
  refine div_nonneg ?_ (zero_le_one.trans (H.one_le_weightedTime ht))
  simp only [mulVec, dotProduct]
  exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (ht.1 k)

/-- On the time simplex the allele-state distribution sums to one. -/
theorem sum_stateFreq {t : Fin (K + 1) → ℝ} (ht : t ∈ timeSimplex K) :
    ∑ j, H.stateFreq t j = 1 := by
  have hc : H.weightedTime t ≠ 0 := (one_pos.trans_le (H.one_le_weightedTime ht)).ne'
  simp only [stateFreq, ← sum_div, sum_mulVec, div_self hc]

/-- Every timing on the simplex is feasible for the distribution it produces. -/
theorem mem_feasible_stateFreq {t : Fin (K + 1) → ℝ} (ht : t ∈ timeSimplex K) :
    t ∈ H.feasible (H.stateFreq t) :=
  H.mem_feasible_iff.2 ⟨ht, rfl⟩

/-- A nonempty feasible set forces `∑_j q_j = 1`. -/
theorem sum_eq_one_of_mem_feasible {q : ι → ℝ} {t : Fin (K + 1) → ℝ} (ht : t ∈ H.feasible q) :
    ∑ j, q j = 1 := by
  obtain ⟨hs, rfl⟩ := H.mem_feasible_iff.1 ht
  exact H.sum_stateFreq hs

/-! ### Identifiability for a square invertible history matrix -/

section Square

variable {K : ℕ} (H : HistoryMatrix (Fin (K + 1)) K)

/-- The timing `(1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q` that a square invertible history matrix assigns to `q`.
When `A` is singular (Mathlib's `A⁻¹` is then `0`) or `1 ⬝ A⁻¹ q = 0` (and `0⁻¹ = 0`), the value is
the zero vector, which is no timing. -/
noncomputable def identifiedTiming (q : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  (∑ k, (H.toMatrix⁻¹ *ᵥ q) k)⁻¹ • (H.toMatrix⁻¹ *ᵥ q)

/-- **Timing from the inverse history matrix**: for an invertible history matrix, a solution of
`(A - q sᵀ) t = 0` is `t = c A⁻¹ q` with `c = sᵀ t`.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (6),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
theorem eq_weightedTime_smul_inv_mulVec (hA : IsUnit H.toMatrix.det) {q t : Fin (K + 1) → ℝ}
    (hb : (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0) :
    t = H.weightedTime t • (H.toMatrix⁻¹ *ᵥ q) := by
  have h := congrArg (fun v => H.toMatrix⁻¹ *ᵥ v) (H.mulVec_eq_smul_of_balanced hb)
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_smul] using h

/-- **Identifiability** (uniqueness): for an invertible history matrix, a solution of
`(A - q sᵀ) t = 0` with `1 ⬝ t = 1` has `1 ⬝ A⁻¹ q ≠ 0`, `c = sᵀ t = (1 ⬝ A⁻¹ q)⁻¹` and
`t = (1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q`. No sign condition on `t` is needed. -/
theorem eq_of_balanced (hA : IsUnit H.toMatrix.det) {q t : Fin (K + 1) → ℝ}
    (hb : (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0) (ht : ∑ k, t k = 1) :
    ∑ k, (H.toMatrix⁻¹ *ᵥ q) k ≠ 0 ∧
      H.weightedTime t = (∑ k, (H.toMatrix⁻¹ *ᵥ q) k)⁻¹ ∧ t = H.identifiedTiming q := by
  have h6 := H.eq_weightedTime_smul_inv_mulVec hA hb
  have hsum : H.weightedTime t * ∑ k, (H.toMatrix⁻¹ *ᵥ q) k = 1 := by
    rw [← ht]
    conv_rhs => rw [h6]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  have hc := eq_inv_of_mul_eq_one_left hsum
  refine ⟨right_ne_zero_of_mul_eq_one hsum, hc, ?_⟩
  rw [identifiedTiming, ← hc]
  exact h6

/-- **Identifiability** (existence): for an invertible history matrix, a vector `q` with
`∑_j q_j = 1` and `1 ⬝ A⁻¹ q ≠ 0` solves `(A - q sᵀ) t = 0`, `1 ⬝ t = 1` at the timing
`t = (1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q`. -/
theorem balanced_identifiedTiming (hA : IsUnit H.toMatrix.det) {q : Fin (K + 1) → ℝ}
    (hq : ∑ j, q j = 1) (hS : ∑ k, (H.toMatrix⁻¹ *ᵥ q) k ≠ 0) :
    (H.toMatrix - vecMulVec q H.stageCopies) *ᵥ H.identifiedTiming q = 0 ∧
      ∑ k, H.identifiedTiming q k = 1 := by
  have hAt : H.toMatrix *ᵥ H.identifiedTiming q = (∑ k, (H.toMatrix⁻¹ *ᵥ q) k)⁻¹ • q := by
    rw [identifiedTiming, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hc : H.weightedTime (H.identifiedTiming q) = (∑ k, (H.toMatrix⁻¹ *ᵥ q) k)⁻¹ := by
    rw [← sum_mulVec, hAt]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hq, mul_one]
  refine ⟨?_, ?_⟩
  · funext j
    rw [sub_vecMulVec_mulVec_apply, hAt, hc, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · simp only [identifiedTiming, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hS]

/-- **Identifiability**: for an invertible history matrix and a vector `q` with `∑_j q_j = 1` and
`1 ⬝ A⁻¹ q ≠ 0`, the timings solving `(A - q sᵀ) t = 0`, `1 ⬝ t = 1` are exactly
`t = (1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q`. -/
theorem balanced_iff (hA : IsUnit H.toMatrix.det) {q : Fin (K + 1) → ℝ} (hq : ∑ j, q j = 1)
    (hS : ∑ k, (H.toMatrix⁻¹ *ᵥ q) k ≠ 0) {t : Fin (K + 1) → ℝ} :
    ((H.toMatrix - vecMulVec q H.stageCopies) *ᵥ t = 0 ∧ ∑ k, t k = 1) ↔
      t = H.identifiedTiming q :=
  ⟨fun h => (H.eq_of_balanced hA h.1 h.2).2.2, fun h => h ▸ H.balanced_identifiedTiming hA hq hS⟩

/-- For data produced by a timing on the simplex, `1 ⬝ A⁻¹ q = (sᵀ t)⁻¹ > 0`. -/
theorem sum_inv_mulVec_stateFreq (hA : IsUnit H.toMatrix.det) {t : Fin (K + 1) → ℝ}
    (ht : t ∈ timeSimplex K) :
    ∑ k, (H.toMatrix⁻¹ *ᵥ H.stateFreq t) k = (H.weightedTime t)⁻¹ := by
  have hb := (H.stateFreq_eq_iff ht (H.stateFreq t)).1 rfl
  rw [(H.eq_of_balanced hA hb ht.2).2.1, inv_inv]

/-- **Exact inversion**: for an invertible history matrix, the timing `t` on the simplex is
recovered from its allele-state distribution, `(1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q = t` for `q = A t / (sᵀ t)`. -/
theorem identifiedTiming_stateFreq (hA : IsUnit H.toMatrix.det) {t : Fin (K + 1) → ℝ}
    (ht : t ∈ timeSimplex K) : H.identifiedTiming (H.stateFreq t) = t :=
  ((H.eq_of_balanced hA ((H.stateFreq_eq_iff ht _).1 rfl) ht.2).2.2).symm

/-- **The timing is identified** by the allele-state distribution when the history matrix is
invertible: two timings on the simplex with the same `q = A t / (sᵀ t)` are equal. -/
theorem timing_unique (hA : IsUnit H.toMatrix.det) {t t' : Fin (K + 1) → ℝ}
    (ht : t ∈ timeSimplex K) (ht' : t' ∈ timeSimplex K) (h : H.stateFreq t = H.stateFreq t') :
    t = t' := by
  have hb := (H.stateFreq_eq_iff ht (H.stateFreq t)).1 rfl
  have hb' := (H.stateFreq_eq_iff ht' (H.stateFreq t)).1 h.symm
  rw [(H.eq_of_balanced hA hb ht.2).2.2, (H.eq_of_balanced hA hb' ht'.2).2.2]

/-- For an invertible history matrix the feasible set has at most one point,
`(1 ⬝ A⁻¹ q)⁻¹ A⁻¹ q`. -/
theorem feasible_subset_singleton (hA : IsUnit H.toMatrix.det) (q : Fin (K + 1) → ℝ) :
    H.feasible q ⊆ {H.identifiedTiming q} :=
  fun _ ht => (H.eq_of_balanced hA ht.2 ht.1.2).2.2

end Square

end HistoryMatrix

/-! ### The feasible polytope and the linear programs -/

section Simplex

variable {K : ℕ}

/-- Every coordinate of a point of the time simplex lies in `[0, 1]`. -/
theorem timeSimplex_subset_pi : timeSimplex K ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
  fun _ ht k _ => ⟨ht.1 k, ht.2 ▸ single_le_sum (fun i _ => ht.1 i) (mem_univ k)⟩

/-- The time simplex is closed. -/
theorem isClosed_timeSimplex : IsClosed (timeSimplex K) := by
  have h1 : IsClosed {t : Fin (K + 1) → ℝ | ∀ k, 0 ≤ t k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
  exact h1.inter (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k)
    continuous_const)

/-- The time simplex is compact. -/
theorem isCompact_timeSimplex : IsCompact (timeSimplex K) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_timeSimplex
    timeSimplex_subset_pi

/-- The time simplex is convex. -/
theorem convex_timeSimplex : Convex ℝ (timeSimplex K) := by
  intro t ht t' ht' a b ha hb hab
  refine ⟨fun k => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (ht.1 k)) (mul_nonneg hb (ht'.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, ht.2, ht'.2,
      mul_one, hab]

end Simplex

namespace HistoryMatrix

variable {ι : Type*} [Fintype ι] {K : ℕ} (H : HistoryMatrix ι K)

/-- Feasible timings lie in the time simplex. -/
theorem feasible_subset_timeSimplex (q : ι → ℝ) : H.feasible q ⊆ timeSimplex K :=
  fun _ ht => ht.1

/-- The feasible set is closed. -/
theorem isClosed_feasible (q : ι → ℝ) : IsClosed (H.feasible q) :=
  isClosed_timeSimplex.inter
    (isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const)

/-- **The feasible set is compact.** -/
theorem isCompact_feasible (q : ι → ℝ) : IsCompact (H.feasible q) :=
  isCompact_timeSimplex.of_isClosed_subset (H.isClosed_feasible q) (H.feasible_subset_timeSimplex q)

/-- **The feasible set is convex.** -/
theorem convex_feasible (q : ι → ℝ) : Convex ℝ (H.feasible q) := by
  intro t ht t' ht' a b ha hb hab
  refine ⟨convex_timeSimplex ht.1 ht'.1 ha hb hab, ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, ht.2, ht'.2, smul_zero, smul_zero, add_zero]

/-- The optimum of the linear program `max tₖ` over the feasible set, as a supremum (`0` when the
feasible set is empty). -/
noncomputable def stageBound (q : ι → ℝ) (k : Fin (K + 1)) : ℝ :=
  sSup ((fun t => t k) '' H.feasible q)

/-- The **lead-time bound**: the optimum of `max t_K` subject to `(A - q sᵀ) t = 0`, `1 ⬝ t = 1`,
`t ≥ 0`. It is `0` when the feasible set is empty (`sSup ∅ = 0`).

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, the linear program after
Eq. (9),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
noncomputable def leadBound (q : ι → ℝ) : ℝ := H.stageBound q (Fin.last K)

/-- The **initiation-time bound**: the optimum of `max t₀` subject to `(A - q sᵀ) t = 0`,
`1 ⬝ t = 1`, `t ≥ 0`. It is `0` when the feasible set is empty (`sSup ∅ = 0`).

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, the linear program after
Eq. (9),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
noncomputable def initiationBound (q : ι → ℝ) : ℝ := H.stageBound q 0

/-- Stage fractions of feasible timings are bounded above by `1`. -/
theorem bddAbove_image_feasible (q : ι → ℝ) (k : Fin (K + 1)) :
    BddAbove ((fun t => t k) '' H.feasible q) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (timeSimplex_subset_pi ht.1 k (Set.mem_univ k)).2

/-- The optimum bounds the stage fraction of every feasible timing. -/
theorem le_stageBound {q : ι → ℝ} {t : Fin (K + 1) → ℝ} (ht : t ∈ H.feasible q)
    (k : Fin (K + 1)) : t k ≤ H.stageBound q k :=
  le_csSup (H.bddAbove_image_feasible q k) ⟨t, ht, rfl⟩

/-- **The linear program attains its optimum** whenever the feasible set is nonempty. -/
theorem exists_eq_stageBound {q : ι → ℝ} (hne : (H.feasible q).Nonempty) (k : Fin (K + 1)) :
    ∃ t ∈ H.feasible q, t k = H.stageBound q k := by
  obtain ⟨t, ht, hmax⟩ := (H.isCompact_feasible q).exists_isMaxOn hne
    (continuous_apply k).continuousOn
  have hg : IsGreatest ((fun t => t k) '' H.feasible q) (t k) := by
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨t', ht', rfl⟩
    exact hmax ht'
  exact ⟨t, ht, hg.csSup_eq.symm⟩

/-- The optimum is the greatest value of the stage fraction over a nonempty feasible set. -/
theorem isGreatest_stageBound {q : ι → ℝ} (hne : (H.feasible q).Nonempty) (k : Fin (K + 1)) :
    IsGreatest ((fun t => t k) '' H.feasible q) (H.stageBound q k) := by
  obtain ⟨t, ht, he⟩ := H.exists_eq_stageBound hne k
  exact ⟨⟨t, ht, he⟩, fun _ ⟨t', ht', h⟩ => h ▸ H.le_stageBound ht' k⟩

/-- The optimum is nonnegative (also for an empty feasible set, where it is `0`). -/
theorem stageBound_nonneg (q : ι → ℝ) (k : Fin (K + 1)) : 0 ≤ H.stageBound q k :=
  Real.sSup_nonneg fun _ ⟨_, ht, h⟩ => h ▸ ht.1.1 k

/-- The optimum is at most `1`. -/
theorem stageBound_le_one (q : ι → ℝ) (k : Fin (K + 1)) : H.stageBound q k ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, ht, h⟩ => h ▸ (timeSimplex_subset_pi ht.1 k (Set.mem_univ k)).2)
    zero_le_one

/-- **Convention**: over an empty feasible set the optimum is `sSup ∅ = 0`. -/
theorem stageBound_of_feasible_eq_empty {q : ι → ℝ} (h : H.feasible q = ∅) (k : Fin (K + 1)) :
    H.stageBound q k = 0 := by
  rw [stageBound, h, Set.image_empty, Real.sSup_empty]

/-- **The lead-time bound**: `t_K ≤ leadBound` for every feasible timing. -/
theorem le_leadBound {q : ι → ℝ} {t : Fin (K + 1) → ℝ} (ht : t ∈ H.feasible q) :
    t (Fin.last K) ≤ H.leadBound q :=
  H.le_stageBound ht _

/-- The lead-time bound is attained by a feasible timing when one exists. -/
theorem exists_eq_leadBound {q : ι → ℝ} (hne : (H.feasible q).Nonempty) :
    ∃ t ∈ H.feasible q, t (Fin.last K) = H.leadBound q :=
  H.exists_eq_stageBound hne _

/-- **The initiation-time bound**: `t₀ ≤ initiationBound` for every feasible timing. -/
theorem le_initiationBound {q : ι → ℝ} {t : Fin (K + 1) → ℝ} (ht : t ∈ H.feasible q) :
    t 0 ≤ H.initiationBound q :=
  H.le_stageBound ht _

/-- The initiation-time bound is attained by a feasible timing when one exists. -/
theorem exists_eq_initiationBound {q : ι → ℝ} (hne : (H.feasible q).Nonempty) :
    ∃ t ∈ H.feasible q, t 0 = H.initiationBound q :=
  H.exists_eq_stageBound hne _

end HistoryMatrix

/-! ### Bounds over a family of candidate histories -/

section Family

variable {ι : Type*} [Fintype ι] {K : ℕ} {α : Type*}

/-- The bound over a finite nonempty family `F` of candidate histories `H a`: the largest
optimum `max tₖ` among them. -/
noncomputable def familyStageBound (F : Finset α) (hF : F.Nonempty)
    (H : α → HistoryMatrix ι K) (q : ι → ℝ) (k : Fin (K + 1)) : ℝ :=
  F.sup' hF fun a => (H a).stageBound q k

/-- **The family bound bounds every compatible timing**: a timing feasible for any history of
the family has `tₖ` at most the family bound. -/
theorem le_familyStageBound {F : Finset α} (hF : F.Nonempty) {H : α → HistoryMatrix ι K}
    {q : ι → ℝ} {a : α} (ha : a ∈ F) {t : Fin (K + 1) → ℝ} (ht : t ∈ (H a).feasible q)
    (k : Fin (K + 1)) : t k ≤ familyStageBound F hF H q k :=
  ((H a).le_stageBound ht k).trans (le_sup' (fun a => (H a).stageBound q k) ha)

/-- The family bound is attained by a timing feasible for some history of the family, when one
of them is feasible. -/
theorem exists_eq_familyStageBound {F : Finset α} (hF : F.Nonempty) {H : α → HistoryMatrix ι K}
    {q : ι → ℝ} (h : ∃ a ∈ F, ((H a).feasible q).Nonempty) (k : Fin (K + 1)) :
    ∃ a ∈ F, ∃ t ∈ (H a).feasible q, t k = familyStageBound F hF H q k := by
  obtain ⟨a₀, ha₀, he⟩ := exists_mem_eq_sup' hF fun a => (H a).stageBound q k
  rw [familyStageBound, he]
  by_cases hne : ((H a₀).feasible q).Nonempty
  · obtain ⟨t, ht, htk⟩ := (H a₀).exists_eq_stageBound hne k
    exact ⟨a₀, ha₀, t, ht, htk⟩
  · obtain ⟨a₁, ha₁, hne₁⟩ := h
    obtain ⟨t, ht, htk⟩ := (H a₁).exists_eq_stageBound hne₁ k
    have h0 : (H a₀).stageBound q k = 0 :=
      (H a₀).stageBound_of_feasible_eq_empty (Set.not_nonempty_iff_eq_empty.1 hne) k
    have hle : (H a₁).stageBound q k ≤ (H a₀).stageBound q k :=
      he ▸ le_sup' (fun a => (H a).stageBound q k) ha₁
    refine ⟨a₁, ha₁, t, ht, ?_⟩
    rw [htk, h0]
    exact le_antisymm (h0 ▸ hle) ((H a₁).stageBound_nonneg q k)

/-- The family bound is at most `1`. -/
theorem familyStageBound_le_one {F : Finset α} (hF : F.Nonempty) (H : α → HistoryMatrix ι K)
    (q : ι → ℝ) (k : Fin (K + 1)) : familyStageBound F hF H q k ≤ 1 :=
  sup'_le hF _ fun a _ => (H a).stageBound_le_one q k

end Family

/-! ### Single and double gains

Allele states are listed by the number of mutant copies, `j = 0` for one copy. A history with
`K` gains has stages `0, …, K`. The copies whose mutations are lost by a deletion are not
counted (so `2:0` and `3:0` start from the one retained parental copy). -/

namespace HistoryMatrix

/-- `3:1`, one gain of the major copy: stage `0` has the minor copy (one mutant copy at the end)
and the major copy (two), stage `1` has three copies of one. `A = [[1, 3], [1, 0]]`. -/
def gain31 : HistoryMatrix (Fin 2) 1 where
  copies := !![1, 3; 1, 0]
  stage_pos := by decide

/-- `2:0`, one gain of the retained copy: `A = [[0, 2], [1, 0]]`, column sums `1, 2`. -/
def gain20 : HistoryMatrix (Fin 2) 1 where
  copies := !![0, 2; 1, 0]
  stage_pos := by decide

/-- `4:1`, two gains of the major copy, the second of a copy made by the first:
`A = [[1, 2, 4], [0, 1, 0], [1, 0, 0]]`, column sums `2, 3, 4`. -/
def gain41 : HistoryMatrix (Fin 3) 2 where
  copies := !![1, 2, 4; 0, 1, 0; 1, 0, 0]
  stage_pos := by decide

/-- `3:0`, two gains of the retained copy: `A = [[0, 1, 3], [0, 1, 0], [1, 0, 0]]`, column sums
`1, 2, 3`. -/
def gain30 : HistoryMatrix (Fin 3) 2 where
  copies := !![0, 1, 3; 0, 1, 0; 1, 0, 0]
  stage_pos := by decide

/-- `det A = -3` for `3:1`. -/
theorem det_gain31 : gain31.toMatrix.det = -3 := by
  simp [det_fin_two, toMatrix, gain31]

/-- `det A = -2` for `2:0`. -/
theorem det_gain20 : gain20.toMatrix.det = -2 := by
  simp [det_fin_two, toMatrix, gain20]

/-- `det A = -4` for `4:1`. -/
theorem det_gain41 : gain41.toMatrix.det = -4 := by
  simp [det_fin_three, toMatrix, gain41]

/-- `det A = -3` for `3:0`. -/
theorem det_gain30 : gain30.toMatrix.det = -3 := by
  simp [det_fin_three, toMatrix, gain30]

/-- The `3:1` history matrix is invertible. -/
theorem isUnit_det_gain31 : IsUnit gain31.toMatrix.det := by
  rw [det_gain31]; norm_num

/-- The `2:0` history matrix is invertible. -/
theorem isUnit_det_gain20 : IsUnit gain20.toMatrix.det := by
  rw [det_gain20]; norm_num

/-- The `4:1` history matrix is invertible. -/
theorem isUnit_det_gain41 : IsUnit gain41.toMatrix.det := by
  rw [det_gain41]; norm_num

/-- The `3:0` history matrix is invertible. -/
theorem isUnit_det_gain30 : IsUnit gain30.toMatrix.det := by
  rw [det_gain30]; norm_num

/-- **Single gain `3:1`**: a feasible timing has initiation time `t₀ = 3 q₂ / (q₁ + 2 q₂)`, where
`q₁ = q 0` and `q₂ = q 1` are the probabilities of one and two mutant copies. -/
theorem initiation_gain31 {q : Fin 2 → ℝ} {t : Fin 2 → ℝ} (ht : t ∈ gain31.feasible q) :
    t 0 = 3 * q 1 / (q 0 + 2 * q 1) := by
  have hq := gain31.sum_eq_one_of_mem_feasible ht
  obtain ⟨-, hs, h⟩ := gain31.mem_feasible_iff_forall.1 ht
  have e := h 1
  simp only [Nat.reduceAdd, gain31, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_one, Fin.sum_univ_succ, cons_val_zero, Nat.cast_one, one_mul, univ_unique,
    Fin.default_eq_zero, cons_val_succ, CharP.cast_eq_zero, zero_mul, sum_const_zero, add_zero,
    stageCopies, toMatrix, sum_const, card_singleton, one_smul, Nat.cast_ofNat, sum_singleton,
    Fin.succ_zero_eq_one] at e hs hq
  have key : t 0 * (q 0 + 2 * q 1) = 3 * q 1 := by
    linear_combination e + t 0 * hq + 3 * q 1 * hs
  have hne : q 0 + 2 * q 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    linarith
  rw [eq_div_iff hne, key]

/-- **Single gain `2:0`**: a feasible timing has initiation time `t₀ = 2 q₂ / (q₁ + 2 q₂)`. -/
theorem initiation_gain20 {q : Fin 2 → ℝ} {t : Fin 2 → ℝ} (ht : t ∈ gain20.feasible q) :
    t 0 = 2 * q 1 / (q 0 + 2 * q 1) := by
  have hq := gain20.sum_eq_one_of_mem_feasible ht
  obtain ⟨-, hs, h⟩ := gain20.mem_feasible_iff_forall.1 ht
  have e := h 1
  simp only [Nat.reduceAdd, gain20, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_one, Fin.sum_univ_succ, cons_val_zero, Nat.cast_one, one_mul, univ_unique,
    Fin.default_eq_zero, cons_val_succ, CharP.cast_eq_zero, zero_mul, sum_const_zero, add_zero,
    stageCopies, toMatrix, sum_const, card_singleton, one_smul, zero_add, Nat.cast_ofNat,
    sum_singleton, Fin.succ_zero_eq_one] at e hs hq
  have key : t 0 * (q 0 + 2 * q 1) = 2 * q 1 := by
    linear_combination e + t 0 * hq + 2 * q 1 * hs
  have hne : q 0 + 2 * q 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    linarith
  rw [eq_div_iff hne, key]

/-! ### The state `5:1`: two histories, one singular

Three single-copy gains of the major copy reach `5:1` (stages with `2, 3, 4, 5` copies) in two
ways: `gain51a` duplicates a copy made by the second gain, `gain51b` the other copy made by the
first gain. -/

/-- `5:1` by nested gains: `A = [[1, 2, 3, 5], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]`. -/
def gain51a : HistoryMatrix (Fin 4) 3 where
  copies := !![1, 2, 3, 5; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  stage_pos := by decide

/-- `5:1` by balanced gains: `A = [[1, 1, 3, 5], [0, 2, 1, 0], [0, 0, 0, 0], [1, 0, 0, 0]]`; no
mutation ends on exactly three copies. -/
def gain51b : HistoryMatrix (Fin 4) 3 where
  copies := !![1, 1, 3, 5; 0, 2, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0]
  stage_pos := by decide

/-- `det A = 5` for the nested `5:1` history. -/
theorem det_gain51a : gain51a.toMatrix.det = 5 := by
  simp (config := {decide := true}) [det_succ_row_zero, Fin.sum_univ_succ, toMatrix, gain51a,
    Fin.succAbove]

/-- The nested `5:1` history matrix is invertible. -/
theorem isUnit_det_gain51a : IsUnit gain51a.toMatrix.det := by
  rw [det_gain51a]; norm_num

/-- The history matrix of `gain51b` is singular. -/
theorem det_gain51b : gain51b.toMatrix.det = 0 :=
  det_eq_zero_of_row_eq_zero 2 fun k => by fin_cases k <;> simp [toMatrix, gain51b]

/-- The allele-state distribution `q = (5/7, 3/14, 0, 1/14)` of one to four mutant copies. -/
noncomputable def q51 : Fin 4 → ℝ := ![5 / 7, 3 / 14, 0, 1 / 14]

/-- The balanced `5:1` history `gain51b` has stage copy numbers `2, 3, 4, 5`. -/
theorem stageCopies_gain51b : gain51b.stageCopies = ![2, 3, 4, 5] := by
  funext k
  fin_cases k <;> norm_num [stageCopies, toMatrix, gain51b, Fin.sum_univ_succ]

/-- The nested `5:1` history `gain51a` has stage copy numbers `2, 3, 4, 5`. -/
theorem stageCopies_gain51a : gain51a.stageCopies = ![2, 3, 4, 5] := by
  funext k
  fin_cases k <;> norm_num [stageCopies, toMatrix, gain51a, Fin.sum_univ_succ]

/-- Equal stage times `(1/4, 1/4, 1/4, 1/4)` under `gain51b` produce `q51`. -/
theorem stateFreq_gain51b : gain51b.stateFreq ![1 / 4, 1 / 4, 1 / 4, 1 / 4] = q51 := by
  funext j
  simp only [stateFreq, weightedTime, stageCopies_gain51b]
  fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain51b, q51]

/-- The timing `(1/4, 0, 3/4, 0)` under `gain51a` also produces `q51`. -/
theorem stateFreq_gain51a : gain51a.stateFreq ![1 / 4, 0, 3 / 4, 0] = q51 := by
  funext j
  simp only [stateFreq, weightedTime, stageCopies_gain51a]
  fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain51a, q51]

/-- Under the invertible history `gain51a` the only timing producing `q51` is
`(1/4, 0, 3/4, 0)`. -/
theorem feasible_gain51a : gain51a.feasible q51 = {![1 / 4, 0, 3 / 4, 0]} := by
  ext t
  rw [mem_feasible_iff_forall, stageCopies_gain51a, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hs, h⟩
    have e0 := h 1
    have e1 := h 2
    have e2 := h 3
    simp only [Nat.reduceAdd, gain51a, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, cons_val_zero, Fin.sum_univ_succ, CharP.cast_eq_zero, zero_mul, cons_val_succ,
      Fin.succ_zero_eq_one, Nat.cast_one, Fin.succ_one_eq_two, one_mul, univ_unique,
      Fin.default_eq_zero, sum_const_zero, add_zero, zero_add, q51, one_div, Nat.succ_eq_add_one,
      sum_singleton, Fin.reduceSucc, Matrix.cons_val] at e0 e1 e2 hs
    funext k
    fin_cases k <;> simp <;> linarith [h0 3]
  · rintro rfl
    refine ⟨fun k => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_succ], fun j => ?_⟩
    fin_cases j <;> norm_num [Fin.sum_univ_succ, gain51a, q51]

/-- Under the singular history `gain51b` the timings producing `q51` form the segment
`(1/4, u, 3/4 - 2u, u)`, `0 ≤ u ≤ 3/8`: the initiation time is identified, the others are not. -/
theorem feasible_gain51b :
    gain51b.feasible q51 =
      {t | ∃ u ∈ Set.Icc (0 : ℝ) (3 / 8), t = ![1 / 4, u, 3 / 4 - 2 * u, u]} := by
  ext t
  rw [mem_feasible_iff_forall, stageCopies_gain51b, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hs, h⟩
    have e1 := h 1
    have e3 := h 3
    simp only [Nat.reduceAdd, gain51b, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, cons_val_zero, Fin.sum_univ_succ, CharP.cast_eq_zero, zero_mul, cons_val_succ,
      Nat.cast_ofNat, Fin.succ_zero_eq_one, Nat.cast_one, Fin.succ_one_eq_two, one_mul,
      univ_unique, Fin.default_eq_zero, sum_const_zero, add_zero, zero_add, q51, one_div,
      Nat.succ_eq_add_one, sum_singleton, Fin.reduceSucc, Matrix.cons_val] at e1 e3 hs
    refine ⟨t 1, ⟨h0 1, by linarith [h0 2]⟩, ?_⟩
    funext k
    fin_cases k <;> simp <;> linarith
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨fun k => ?_, by norm_num [Fin.sum_univ_succ]; ring, fun j => ?_⟩
    · fin_cases k <;> norm_num <;> linarith
    · fin_cases j <;> norm_num [Fin.sum_univ_succ, gain51b, q51] <;> ring

/-- **The timing is not identified** under `gain51b`: two different timings produce `q51`. -/
theorem not_identified_gain51b :
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ∈ gain51b.feasible q51 ∧
      ![1 / 4, 0, 3 / 4, 0] ∈ gain51b.feasible q51 ∧
      (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ≠ ![1 / 4, 0, 3 / 4, 0] := by
  rw [feasible_gain51b]
  refine ⟨⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩, ?_⟩
  · funext k; fin_cases k <;> norm_num
  · funext k; fin_cases k <;> norm_num
  · intro h
    have := congrFun h 1
    norm_num at this

/-- **A nontrivial lead-time bound**: under `gain51b`, `max t₃ = 3/8`. -/
theorem leadBound_gain51b : gain51b.leadBound q51 = 3 / 8 := by
  refine IsGreatest.csSup_eq ⟨⟨![1 / 4, 3 / 8, 0, 3 / 8], ?_, rfl⟩, ?_⟩
  · rw [feasible_gain51b]
    exact ⟨3 / 8, ⟨by norm_num, le_rfl⟩, by funext k; fin_cases k <;> norm_num⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [feasible_gain51b] at ht
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := ht
    exact hu

/-- Under `gain51b` the initiation time is identified: `max t₀ = 1/4`. -/
theorem initiationBound_gain51b : gain51b.initiationBound q51 = 1 / 4 := by
  refine IsGreatest.csSup_eq ⟨⟨![1 / 4, 0, 3 / 4, 0], ?_, rfl⟩, ?_⟩
  · rw [feasible_gain51b]
    exact ⟨0, ⟨le_rfl, by norm_num⟩, by funext k; fin_cases k <;> norm_num⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [feasible_gain51b] at ht
    obtain ⟨u, -, rfl⟩ := ht
    norm_num

/-- Under `gain51a` the lead time is `0`. -/
theorem leadBound_gain51a : gain51a.leadBound q51 = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨![1 / 4, 0, 3 / 4, 0], ?_, rfl⟩, ?_⟩
  · rw [feasible_gain51a]; rfl
  · rintro _ ⟨t, ht, rfl⟩
    rw [feasible_gain51a, Set.mem_singleton_iff] at ht
    subst ht
    norm_num

end HistoryMatrix

/-- The two histories of `5:1`. -/
def gain51 : Fin 2 → HistoryMatrix (Fin 4) 3 := ![HistoryMatrix.gain51a, HistoryMatrix.gain51b]

/-- **The lead-time bound over both histories of `5:1`** is `3/8 < 1`: every timing compatible
with `q51` under either history has lead time at most `3/8`. -/
theorem familyLeadBound_gain51 :
    familyStageBound univ univ_nonempty gain51 HistoryMatrix.q51 (Fin.last 3) = 3 / 8 := by
  have ha : HistoryMatrix.gain51a.stageBound HistoryMatrix.q51 (Fin.last 3) = 0 :=
    HistoryMatrix.leadBound_gain51a
  have hb : HistoryMatrix.gain51b.stageBound HistoryMatrix.q51 (Fin.last 3) = 3 / 8 :=
    HistoryMatrix.leadBound_gain51b
  refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
  · fin_cases a
    · change HistoryMatrix.gain51a.stageBound HistoryMatrix.q51 (Fin.last 3) ≤ 3 / 8
      rw [ha]
      norm_num
    · exact hb.le
  · exact le_sup'_of_le (fun a => (gain51 a).stageBound HistoryMatrix.q51 (Fin.last 3))
      (mem_univ 1) hb.ge

/-! ### The detection-conditioned binomial likelihood -/

section Likelihood

variable {ι : Type*} [Fintype ι]

/-- The read-count law of one clonal mutation covered by `d` reads, whose allele state `j` is
drawn from `q` and whose reads carry the mutant allele independently with probability `p j`:
`P(m) = ∑_j Binom(m; d, p_j) q_j`. -/
def readPmf (p q : ι → ℝ) (d m : ℕ) : ℝ := ∑ j, binomPmf d (p j) m * q j

/-- The **detection probability** `1 - ∑_j (1 - p_j)^d q_j`. -/
def detectionProb (p q : ι → ℝ) (d : ℕ) : ℝ := 1 - ∑ j, (1 - p j) ^ d * q j

/-- The read-count law conditioned on detection, `P(m) / (1 - ∑_j (1 - p_j)^d q_j)`. When the
detection probability is `0`, Lean's division gives `0`. -/
noncomputable def detectedPmf (p q : ι → ℝ) (d m : ℕ) : ℝ :=
  readPmf p q d m / detectionProb p q d

/-- The **detection-conditioned binomial log-likelihood** of `M` clonal mutations with `mᵢ`
mutant reads out of `dᵢ` and read success probabilities `pᵢ j` in allele state `j`:
`∑ᵢ log ((∑_j Binom(mᵢ; dᵢ, pᵢ_j) q_j) / (1 - ∑_j (1 - pᵢ_j)^{dᵢ} q_j))`. A zero denominator
gives the quotient `0`, and `Real.log` takes `log 0 = 0` and `log x = log (-x)` for `x < 0`; such
terms are no log-probabilities (`detectedPmf_pos` gives conditions under which every argument is
positive). -/
noncomputable def detectionLogLikelihood {M : ℕ} (p : Fin M → ι → ℝ) (q : ι → ℝ)
    (d m : Fin M → ℕ) : ℝ :=
  ∑ i, Real.log ((∑ j, binomPmf (d i) (p i j) (m i) * q j) /
    (1 - ∑ j, (1 - p i j) ^ d i * q j))

/-- The allele state `a_j = j / N_t` of a mutation on `j = 1, …, N_t - N_b` copies (indexed from
`0`) in a region with total and minor copy numbers `N_t : N_b`. -/
noncomputable def alleleState (Nt Nb : ℕ) (j : Fin (Nt - Nb)) : ℝ := ((j : ℕ) + 1) / Nt

/-- **Detection-conditioned log-likelihood of allele-state read counts**:
`∑ᵢ log ((∑_{j=1}^{N_t - N_b} Pr(mᵢ | fᵢ = a_j) q_j) / (1 - ∑_j (1 - a_j)^{dᵢ} q_j))` with
binomial read counts of success probability `a_j = j / N_t`. A zero denominator gives the
quotient `0`, and `Real.log` takes `log 0 = 0` and `log x = log (-x)` for `x < 0`; such terms are
no log-probabilities.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (3),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
noncomputable def alleleStateLogLikelihood (Nt Nb : ℕ) {M : ℕ} (q : Fin (Nt - Nb) → ℝ)
    (d m : Fin M → ℕ) : ℝ :=
  detectionLogLikelihood (fun _ => alleleState Nt Nb) q d m

/-- Each term of the log-likelihood is the logarithm of the detection-conditioned law. -/
theorem detectionLogLikelihood_eq {M : ℕ} (p : Fin M → ι → ℝ) (q : ι → ℝ) (d m : Fin M → ℕ) :
    detectionLogLikelihood p q d m = ∑ i, Real.log (detectedPmf (p i) q (d i) (m i)) := rfl

/-- Without mutant reads: `P(0) = ∑_j (1 - p_j)^d q_j`. -/
theorem readPmf_zero (p q : ι → ℝ) (d : ℕ) : readPmf p q d 0 = ∑ j, (1 - p j) ^ d * q j := by
  simp [readPmf, binomPmf]

/-- The read-count law sums to one over `m = 0, …, d` when `q` sums to one. -/
theorem sum_readPmf (p : ι → ℝ) {q : ι → ℝ} (hq : ∑ j, q j = 1) (d : ℕ) :
    ∑ m ∈ range (d + 1), readPmf p q d m = 1 := by
  simp only [readPmf]
  rw [sum_comm]
  simp only [← sum_mul, sum_binomPmf, one_mul, hq]

/-- The read-count law is nonnegative for success probabilities in `[0, 1]` and `q ≥ 0`. -/
theorem readPmf_nonneg {p q : ι → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (hq : ∀ j, 0 ≤ q j)
    (d m : ℕ) : 0 ≤ readPmf p q d m :=
  sum_nonneg fun j _ => mul_nonneg (binomPmf_nonneg (hp j).1 (hp j).2 m) (hq j)

/-- **The denominator is the probability of detection**: for `∑_j q_j = 1`,
`1 - ∑_j (1 - p_j)^d q_j = P(m ≥ 1) = ∑_{m = 1}^{d} P(m)`. -/
theorem detectionProb_eq_sum (p : ι → ℝ) {q : ι → ℝ} (hq : ∑ j, q j = 1) (d : ℕ) :
    detectionProb p q d = ∑ m ∈ Icc 1 d, readPmf p q d m := by
  have h := sum_readPmf p hq d
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1), readPmf_zero, zero_add,
    Ico_add_one_right_eq_Icc] at h
  rw [detectionProb]
  linarith

/-- For success probabilities in `[0, 1]`, `q ≥ 0` with `∑_j q_j = 1` and `d ≥ 1`, detection has
positive probability when some allele state with `q_j > 0` has `p_j > 0`. -/
theorem detectionProb_pos {p q : ι → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∑ j, q j = 1) {d : ℕ} (hd : d ≠ 0) (h : ∃ j, 0 < q j ∧ 0 < p j) :
    0 < detectionProb p q d := by
  obtain ⟨j₀, hq₀, hp₀⟩ := h
  have hlt : ∑ j, (1 - p j) ^ d * q j < ∑ j, q j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨j₀, mem_univ _, ?_⟩
    · exact mul_le_of_le_one_left (hq0 j)
        (pow_le_one₀ (by linarith [(hp j).2]) (by linarith [(hp j).1]))
    · exact mul_lt_of_lt_one_left hq₀
        (pow_lt_one₀ (by linarith [(hp j₀).2]) (by linarith) hd)
  rw [detectionProb]
  linarith

/-- **The detection-conditioned law is a probability law on `{1, …, d}`**: for `∑_j q_j = 1` and
a nonzero detection probability, it sums to one over `m = 1, …, d`. -/
theorem sum_detectedPmf (p : ι → ℝ) {q : ι → ℝ} (hq : ∑ j, q j = 1) {d : ℕ}
    (hD : detectionProb p q d ≠ 0) : ∑ m ∈ Icc 1 d, detectedPmf p q d m = 1 := by
  simp only [detectedPmf, ← sum_div, ← detectionProb_eq_sum p hq d, div_self hD]

/-- For `∑_j q_j = 1`, the detection-conditioned law is the conditional law of the read count
given `m ≥ 1`: `P(m) / ∑_{m' = 1}^{d} P(m')`. -/
theorem detectedPmf_eq (p : ι → ℝ) {q : ι → ℝ} (hq : ∑ j, q j = 1) (d m : ℕ) :
    detectedPmf p q d m = readPmf p q d m / ∑ m' ∈ Icc 1 d, readPmf p q d m' := by
  rw [detectedPmf, detectionProb_eq_sum p hq d]

/-- For success probabilities in `[0, 1]`, `q ≥ 0` and a positive detection probability, the
detection-conditioned law is nonnegative. -/
theorem detectedPmf_nonneg {p q : ι → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (hq0 : ∀ j, 0 ≤ q j)
    {d : ℕ} (hD : 0 < detectionProb p q d) (m : ℕ) : 0 ≤ detectedPmf p q d m :=
  div_nonneg (readPmf_nonneg hp hq0 d m) hD.le

/-- For success probabilities in `[0, 1]`, `q ≥ 0` with `∑_j q_j = 1`, a positive detection
probability and `1 ≤ m ≤ d`, the detection-conditioned law is at most `1`. -/
theorem detectedPmf_le_one {p q : ι → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∑ j, q j = 1) {d m : ℕ} (hm : m ∈ Icc 1 d) (hD : 0 < detectionProb p q d) :
    detectedPmf p q d m ≤ 1 := by
  rw [detectedPmf, div_le_one hD, detectionProb_eq_sum p hq d]
  exact single_le_sum (fun m' _ => readPmf_nonneg hp hq0 d m') hm

/-- **Well-definedness**: for success probabilities in `[0, 1]`, `q ≥ 0` with `∑_j q_j = 1`,
`d ≥ 1` and `m ≤ d`, the conditioned law is positive when some allele state with `q_j > 0` has
`0 < p_j < 1`, so its logarithm is not a junk value. -/
theorem detectedPmf_pos {p q : ι → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∑ j, q j = 1) {d m : ℕ} (hd : d ≠ 0) (hm : m ≤ d)
    (h : ∃ j, 0 < q j ∧ 0 < p j ∧ p j < 1) : 0 < detectedPmf p q d m := by
  obtain ⟨j₀, hq₀, hp₀, hp₁⟩ := h
  have hD := detectionProb_pos hp hq0 hq hd ⟨j₀, hq₀, hp₀⟩
  refine div_pos ?_ hD
  exact sum_pos' (fun j _ => mul_nonneg (binomPmf_nonneg (hp j).1 (hp j).2 m) (hq0 j))
    ⟨j₀, mem_univ _, mul_pos (binomPmf_pos hp₀ hp₁ hm) hq₀⟩

/-- For success probabilities in `[0, 1]`, `q ≥ 0` with `∑_j q_j = 1`, read counts
`1 ≤ mᵢ ≤ dᵢ` and positive detection probabilities, every term of the detection-conditioned
log-likelihood is the logarithm of a number in `[0, 1]`, so the log-likelihood is at most `0`. -/
theorem detectionLogLikelihood_nonpos {M : ℕ} {p : Fin M → ι → ℝ} {q : ι → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Icc 0 1) (hq0 : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    {d m : Fin M → ℕ} (hm : ∀ i, m i ∈ Icc 1 (d i))
    (hD : ∀ i, 0 < detectionProb (p i) q (d i)) : detectionLogLikelihood p q d m ≤ 0 := by
  rw [detectionLogLikelihood_eq]
  exact sum_nonpos fun i _ => Real.log_nonpos (detectedPmf_nonneg (hp i) hq0 (hD i) _)
    (detectedPmf_le_one (hp i) hq0 hq (hm i) (hD i))

/-- Allele states are positive. -/
theorem alleleState_pos {Nt Nb : ℕ} (j : Fin (Nt - Nb)) : 0 < alleleState Nt Nb j := by
  have : 0 < Nt := by have := j.2; omega
  unfold alleleState
  positivity

/-- Allele states are at most `1`. -/
theorem alleleState_le_one {Nt Nb : ℕ} (j : Fin (Nt - Nb)) : alleleState Nt Nb j ≤ 1 := by
  have h : (j : ℕ) + 1 ≤ Nt := by have := j.2; omega
  have hN : (0 : ℝ) < Nt := by exact_mod_cast (show 0 < Nt by omega)
  rw [alleleState, div_le_one hN]
  exact_mod_cast h

/-- Allele states lie in `[0, 1]`. -/
theorem alleleState_mem_Icc {Nt Nb : ℕ} (j : Fin (Nt - Nb)) : alleleState Nt Nb j ∈ Set.Icc 0 1 :=
  ⟨(alleleState_pos j).le, alleleState_le_one j⟩

/-- With allele-state success probabilities every state can produce a mutant read, so detection
has positive probability for every `q ≥ 0` with `∑_j q_j = 1` and depth `d ≥ 1`. -/
theorem detectionProb_alleleState_pos {Nt Nb : ℕ} {q : Fin (Nt - Nb) → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∑ j, q j = 1) {d : ℕ} (hd : d ≠ 0) : 0 < detectionProb (alleleState Nt Nb) q d := by
  refine detectionProb_pos alleleState_mem_Icc hq0 hq hd ?_
  by_contra! h
  have : ∑ j, q j ≤ 0 :=
    sum_nonpos fun j _ => not_lt.1 fun hj => (h j hj).not_gt (alleleState_pos j)
  linarith

/-- **Normalization of the allele-state conditioned read law**: for `q ≥ 0` with
`∑_j q_j = 1` and depth `d ≥ 1`, the detection-conditioned law of the read count with success
probabilities `a_j` sums to one over `m = 1, …, d` (for `d = 0` that range is empty).

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (3),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
theorem sum_detectedPmf_alleleState {Nt Nb : ℕ} {q : Fin (Nt - Nb) → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∑ j, q j = 1) {d : ℕ} (hd : d ≠ 0) :
    ∑ m ∈ Icc 1 d, detectedPmf (alleleState Nt Nb) q d m = 1 :=
  sum_detectedPmf _ hq (detectionProb_alleleState_pos hq0 hq hd).ne'

/-- For `q ≥ 0` with `∑_j q_j = 1` and read counts `1 ≤ mᵢ ≤ dᵢ`, the detection-conditioned
log-likelihood of allele-state read counts is at most `0`.

Source: Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (3),
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). -/
theorem alleleStateLogLikelihood_nonpos {Nt Nb M : ℕ} {q : Fin (Nt - Nb) → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) {d m : Fin M → ℕ} (hm : ∀ i, m i ∈ Icc 1 (d i)) :
    alleleStateLogLikelihood Nt Nb q d m ≤ 0 :=
  detectionLogLikelihood_nonpos (fun _ => alleleState_mem_Icc) hq0 hq hm fun i =>
    detectionProb_alleleState_pos hq0 hq (by have := hm i; simp only [mem_Icc] at this; omega)

end Likelihood

end Domains.Biology.CancerGenomics.CopyNumberGainTiming
