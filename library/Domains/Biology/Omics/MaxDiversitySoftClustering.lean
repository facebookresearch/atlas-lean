/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# Harmony's maximum-diversity soft clustering model

Each cell has one batch label and a column of soft cluster assignments. For nonnegative columns
of sum one, the observed and independence-expected tables have the same margins. Their count-scale
relative entropy is zero exactly when the tables agree. The full objective uses counts computed
from all cells. The single-cell update instead freezes the counts: its optimality does not extend
to a comparison that recomputes the tables for every candidate column.

At positive temperature the frozen update is the softmax minimizer of `Real.entropyRegularizedCost`.
With no diversity penalty, a fixed unit cell vector and fixed unit centroids, the costs are the
squared distances. The fixed-cost softmax limits then give equal mass to the nearest centroids as
`σ → 0⁺`, and to all centroids as `σ → +∞`. The centroid step normalizes a nonzero weighted sum;
if the sum vanishes, every unit centroid gives the same distortion for unit cell vectors.

Source: I. Korsunsky et al., “Fast, sensitive, and accurate integration of single cell data with
Harmony”, *Nature Methods* 16 (2019), 1289–1296, doi:10.1038/s41592-019-0619-0 (PMC6884693).
Online Methods §2, equations (3)–(7) and Algorithm 2. The `+log (O / E)` cost gives the inverse
ratio `(E / O) ^ θ` in the update, as in the log-stationarity equation and §2.6.3, not the forward
ratio printed in equation (8). We use positive frozen counts without pseudocounts; the model does
not implement the block-update schedule or batch-size discounting of `θ`.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.MaxDiversitySoftClustering

open Finset Real
open scoped RealInnerProductSpace

variable {I B K V : Type*} [Fintype I] [Fintype B] [Fintype K] [DecidableEq B]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The model's feasible set: unit cell vectors and centroids, and strictly positive assignment
columns of sum one. -/
structure Feasible (Z : I → V) (Y : K → V) (R : K → I → ℝ) : Prop where
  norm_cell (i : I) : ‖Z i‖ = 1
  norm_centroid (k : K) : ‖Y k‖ = 1
  pos (k : K) (i : I) : 0 < R k i
  sum_column (i : I) : ∑ k, R k i = 1

/-- Number of cells with the given batch label. -/
def batchSize (batch : I → B) (b : B) : ℕ := (univ.filter (batch · = b)).card

/-- Sum of assignments to cluster `k` over the cells of batch `b` (equation (5)). -/
def observed (batch : I → B) (R : K → I → ℝ) (b : B) (k : K) : ℝ :=
  ∑ i with batch i = b, R k i

/-- Batch frequency times cluster mass (equation (6)), the expected soft count under independence
for normalized assignments. With no cells the entry is zero. -/
def expected (batch : I → B) (R : K → I → ℝ) (b : B) (k : K) : ℝ :=
  (batchSize batch b : ℝ) / Fintype.card I * ∑ i, R k i

omit [Fintype K] in
/-- Summing observed counts over batches recovers the cluster mass. -/
theorem sum_observed_batch (batch : I → B) (R : K → I → ℝ) (k : K) :
    ∑ b, observed batch R b k = ∑ i, R k i := sum_fiberwise univ batch (R k)

omit [Fintype K] in
/-- Summing expected counts over batches recovers the cluster mass, also for an empty cell type. -/
theorem sum_expected_batch (batch : I → B) (R : K → I → ℝ) (k : K) :
    ∑ b, expected batch R b k = ∑ i, R k i := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [expected]
  | inr h =>
    have hsize : ∑ b, (batchSize batch b : ℝ) = Fintype.card I := by
      simpa [batchSize] using sum_fiberwise univ batch (fun _ => (1 : ℝ))
    have hN : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [expected, ← sum_mul, ← sum_div, hsize, div_self hN, one_mul]

omit [Fintype B] in
/-- When each assignment column sums to one, the observed row sum is the size of its batch. -/
theorem sum_observed_cluster (batch : I → B) {R : K → I → ℝ} (hR : ∀ i, ∑ k, R k i = 1)
    (b : B) : ∑ k, observed batch R b k = batchSize batch b := by
  simp only [observed, sum_comm (s := univ) (t := univ.filter (batch · = b)), hR]
  simp [batchSize]

omit [Fintype B] in
/-- When each assignment column sums to one, the expected row sum is the size of its batch. -/
theorem sum_expected_cluster (batch : I → B) {R : K → I → ℝ}
    (hR : ∀ i, ∑ k, R k i = 1) (b : B) : ∑ k, expected batch R b k = batchSize batch b := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [expected, batchSize]
  | inr h =>
    simp only [expected, ← mul_sum, sum_comm (s := (univ : Finset K)), hR, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [Fintype B] [Fintype K] in
/-- With strictly positive assignments, both full-table counts in a cell's own batch are positive
for every cluster. This need not hold for held-out tables. -/
theorem counts_pos_at_cell (batch : I → B) {R : K → I → ℝ} (hR : ∀ k i, 0 < R k i)
    (i : I) (k : K) : 0 < observed batch R (batch i) k ∧ 0 < expected batch R (batch i) k := by
  have hmem : i ∈ univ.filter (batch · = batch i) := by simp
  let : Nonempty I := ⟨i⟩
  have hb : 0 < batchSize batch (batch i) := card_pos.mpr ⟨i, hmem⟩
  refine ⟨sum_pos (fun j _ => hR k j) ⟨i, hmem⟩, ?_⟩
  exact mul_pos (div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr Fintype.card_pos))
    (sum_pos (fun j _ => hR _ j) univ_nonempty)

/-- The sum of `O * log (O / E)` over batch–cluster pairs. For nonnegative assignments this is
count-scale relative entropy, with a zero contribution wherever `O = 0`. -/
def diversity (batch : I → B) (R : K → I → ℝ) : ℝ :=
  ∑ b, ∑ k, observed batch R b k * log (observed batch R b k / expected batch R b k)

/-- Reindex the diversity sum by cells (equation (7)). Evaluation at `batch i` selects the row of
cell `i`. This finite-sum identity needs no positivity. -/
theorem diversity_eq_sum_cells (batch : I → B) (R : K → I → ℝ) :
    diversity batch R = ∑ i, ∑ k, R k i *
      log (observed batch R (batch i) k / expected batch R (batch i) k) := by
  let L := fun b k => log (observed batch R b k / expected batch R b k)
  change (∑ b, ∑ k, observed batch R b k * L b k) = ∑ i, ∑ k, R k i * L (batch i) k
  rw [sum_comm, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_fiberwise univ batch (fun i => R k i * L (batch i) k)]
  refine sum_congr rfl fun b _ => ?_
  unfold observed
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Equation (7) in one-hot vector notation. The row selector is `Pi.single (batch i) 1`. -/
theorem diversity_eq_oneHot_dot (batch : I → B) (R : K → I → ℝ) :
    diversity batch R = ∑ i, ∑ k, R k i * dotProduct (Pi.single (batch i) 1 : B → ℝ)
      (fun b => log (observed batch R b k / expected batch R b k)) := by
  simpa only [single_dotProduct, one_mul] using diversity_eq_sum_cells batch R

/-- For nonnegative assignments diversity is nonnegative, with equality exactly when all observed
and expected entries agree. The result includes empty cell types, empty batches and zero masses. -/
theorem diversity_nonneg_eq_zero_iff (batch : I → B) {R : K → I → ℝ}
    (hR : ∀ k i, 0 ≤ R k i) : 0 ≤ diversity batch R ∧
      (diversity batch R = 0 ↔ ∀ b k, observed batch R b k = expected batch R b k) := by
  let p := fun a : B × K => observed batch R a.1 a.2
  let q := fun a : B × K => expected batch R a.1 a.2
  have hp a : 0 ≤ p a := sum_nonneg fun i _ => hR _ i
  have hq a : 0 ≤ q a := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => hR _ i)
  have hs (a : B × K) : q a = 0 → p a = 0 := by
    intro hz
    rcases mul_eq_zero.1 hz with hb | hk
    · rcases div_eq_zero_iff.1 hb with hb | hN
      · have he : (univ.filter (batch · = a.1)) = ∅ := card_eq_zero.1 (Nat.cast_eq_zero.1 hb)
        simp [p, observed, he]
      · have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.1 hN)
        simp [p, observed]
    · have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => hR a.2 i).1 hk
      exact sum_eq_zero fun i _ => h0 i (mem_univ i)
  have hm : ∑ a, p a = ∑ a, q a := by
    simp only [Fintype.sum_prod_type, p, q]
    rw [sum_comm, sum_comm (f := expected batch R)]
    simp only [sum_observed_batch, sum_expected_batch]
  simpa only [Fintype.sum_prod_type, Prod.forall, p, q, diversity] using
    Real.sum_mul_log_div_nonneg_eq_zero_iff p q hp hq hs hm

/-- Cost of assigning a cell `z` to cluster `k` with the batch row frozen:
`2 * (1 - ⟪Y k, z⟫) + σ * θ * log (o k / e k)`. For unit `z` and `Y k` the first term is the
squared distance; with positive counts the logarithm is the log observed-to-expected ratio. -/
def frozenCost (σ θ : ℝ) (z : V) (Y : K → V) (o e : K → ℝ) (k : K) : ℝ :=
  2 * (1 - ⟪Y k, z⟫) + σ * θ * log (o k / e k)

omit [Fintype K] in
/-- With zero diversity weight and unit cell and centroid vectors, the frozen cost is the squared
distance, independent of temperature and counts. -/
theorem frozenCost_zero_eq_norm_sub_sq (σ : ℝ) {z : V} {Y : K → V} (o e : K → ℝ) (k : K)
    (hz : ‖z‖ = 1) (hy : ‖Y k‖ = 1) : frozenCost σ 0 z Y o e k = ‖z - Y k‖ ^ 2 := by
  rw [frozenCost, norm_sub_sq_real, hz, hy, real_inner_comm z (Y k)]
  ring

/-- Equation (3): assignment-weighted squared distortion, plus `σ` times negative Shannon entropy
and `σ * θ` times the count-scale diversity. The constrained clustering problem uses `σ > 0`,
`θ ≥ 0` and `Feasible Z Y R`. -/
def objective (σ θ : ℝ) (batch : I → B) (Z : I → V) (Y : K → V) (R : K → I → ℝ) : ℝ :=
  (∑ i, ∑ k, R k i * ‖Z i - Y k‖ ^ 2) + σ * (∑ i, ∑ k, R k i * log (R k i)) +
    σ * θ * diversity batch R

omit [InnerProductSpace ℝ V] in
/-- Relative to zero diversity weight, the objective changes by exactly `σ * θ * diversity batch R`,
with no division by the number of cells. -/
theorem objective_sub_noDiversity (σ θ : ℝ) (batch : I → B) (Z : I → V) (Y : K → V)
    (R : K → I → ℝ) : objective σ θ batch Z Y R - objective σ 0 batch Z Y R =
      σ * θ * diversity batch R := by
  simp [objective]

/-- For a feasible configuration the objective is the sum of entropy-regularized column costs
(equation (4)), evaluated using the counts of the full `R`, not held-out counts. -/
theorem objective_eq_sum_cells (σ θ : ℝ) (batch : I → B) {Z : I → V} {Y : K → V}
    {R : K → I → ℝ} (h : Feasible Z Y R) :
    objective σ θ batch Z Y R = ∑ i, Real.entropyRegularizedCost σ
      (frozenCost σ θ (Z i) Y (observed batch R (batch i)) (expected batch R (batch i)))
      (fun k => R k i) := by
  simp only [objective, diversity_eq_sum_cells, entropyRegularizedCost, frozenCost, mul_sum,
    ← sum_add_distrib, norm_sub_sq_real, h.norm_cell, h.norm_centroid]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [real_inner_comm (Z i)]; ring

/-- At `σ > 0` with all counts in the selected frozen batch row positive, the softmax weight of
cluster `k` is proportional to `exp (-2 * (1 - ⟪Y k, z⟫) / σ) * (e k / o k) ^ θ`. The exponent's
geometric numerator is minus the squared distance when `z` and `Y k` are unit vectors. -/
theorem assignment_frozen_eq {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) (z : V) (Y : K → V)
    {o e : K → ℝ} (ho : ∀ k, 0 < o k) (he : ∀ k, 0 < e k) (k : K) :
    Real.softmax (fun j => -frozenCost σ θ z Y o e j / σ) k =
      (exp (-(2 * (1 - ⟪Y k, z⟫)) / σ) * (e k / o k) ^ θ) /
        ∑ j, exp (-(2 * (1 - ⟪Y j, z⟫)) / σ) * (e j / o j) ^ θ := by
  have hw j : exp (-frozenCost σ θ z Y o e j / σ) =
      exp (-(2 * (1 - ⟪Y j, z⟫)) / σ) * (e j / o j) ^ θ := by
    rw [Real.rpow_def_of_pos (div_pos (he j) (ho j)), ← exp_add, log_div (he j).ne' (ho j).ne',
      frozenCost, log_div (ho j).ne' (he j).ne']
    congr 1
    field_simp
    ring
  simp only [Real.softmax, hw]

/-- The weighted sum of cell vectors for fixed assignments `r` to one cluster. -/
def resultant (Z : I → V) (r : I → ℝ) : V := ∑ i, r i • Z i

/-- For unit cell vectors and a unit centroid, distortion is twice the sum of weights minus twice
the pairing of the centroid with the resultant. -/
theorem distortion_eq {Z : I → V} (hZ : ∀ i, ‖Z i‖ = 1) (r : I → ℝ) {y : V}
    (hy : ‖y‖ = 1) : ∑ i, r i * ‖Z i - y‖ ^ 2 =
      2 * (∑ i, r i) - 2 * ⟪y, resultant Z r⟫ := by
  simp only [resultant, inner_sum, real_inner_smul_right, norm_sub_sq_real, hZ, hy,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (Z i)]; ring

/-- For a nonzero resultant, its normalization has unit norm and maximizes the inner product with
the resultant over all unit vectors. -/
theorem centroid_maximizes (Z : I → V) (r : I → ℝ) (hv : resultant Z r ≠ 0) :
    ‖NormedSpace.normalize (resultant Z r)‖ = 1 ∧ ∀ y : V, ‖y‖ = 1 →
      ⟪y, resultant Z r⟫ ≤ ⟪NormedSpace.normalize (resultant Z r), resultant Z r⟫ := by
  refine ⟨NormedSpace.norm_normalize hv, fun y hy => ?_⟩
  calc ⟪y, resultant Z r⟫ ≤ ‖y‖ * ‖resultant Z r‖ := real_inner_le_norm _ _
    _ = ⟪NormedSpace.normalize (resultant Z r), resultant Z r⟫ := by
      rw [hy, one_mul, NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp

/-- For unit cell vectors and a nonzero resultant, the normalized resultant minimizes the weighted
sum of squared distances among unit centroids. -/
theorem centroid_minimizes {Z : I → V} (hZ : ∀ i, ‖Z i‖ = 1) (r : I → ℝ)
    (hv : resultant Z r ≠ 0) {y : V} (hy : ‖y‖ = 1) :
    ∑ i, r i * ‖Z i - NormedSpace.normalize (resultant Z r)‖ ^ 2 ≤
      ∑ i, r i * ‖Z i - y‖ ^ 2 := by
  obtain ⟨hunit, hmax⟩ := centroid_maximizes Z r hv
  rw [distortion_eq hZ r hunit, distortion_eq hZ r hy]
  linarith [hmax y hy]

end Domains.Biology.Omics.MaxDiversitySoftClustering
