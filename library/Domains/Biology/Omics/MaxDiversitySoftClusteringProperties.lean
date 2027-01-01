/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.MaxDiversitySoftClustering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.Extr

/-!
# Properties of maximum-diversity soft clustering

`maximumDiversitySoftClustering` collects, for a feasible configuration of the model in
`Domains.Biology.Omics.MaxDiversitySoftClustering`, the cell-wise form of the objective, the
nonnegativity of the diversity, the unique assignment update with the counts frozen, its two
temperature limits and the centroid step.

`observed` and `expected` count over a chosen set of cells and keep the batch frequencies of all
cells, as the update of a held-out cell needs; for all cells they are the counts of the model.
`IsClusteringMinimizer` is the joint problem, in which every candidate has its own counts.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.MaxDiversitySoftClusteringWanted

open Finset Filter Real
open Domains.Biology.Omics.MaxDiversitySoftClustering
  (Feasible batchSize diversity frozenCost objective resultant assignment_frozen_eq
    centroid_maximizes centroid_minimizes distortion_eq diversity_eq_oneHot_dot
    diversity_nonneg_eq_zero_iff frozenCost_zero_eq_norm_sub_sq objective_eq_sum_cells)
open scoped RealInnerProductSpace Topology

/-- Counts may use all cells or a fixed set of other cells. -/
def observed {N B K : ℕ} (s : Finset (Fin N)) (batch : Fin N → Fin B)
    (R : Fin K → Fin N → ℝ) (b : Fin B) (k : Fin K) : ℝ :=
  ∑ i ∈ s.filter (fun i => batch i = b), R k i

def expected {N B K : ℕ} (s : Finset (Fin N)) (batch : Fin N → Fin B)
    (R : Fin K → Fin N → ℝ) (b : Fin B) (k : Fin K) : ℝ :=
  (batchSize batch b : ℝ) / N * ∑ i ∈ s, R k i

-- For all cells these are the counts of the model.
theorem observed_univ {N B K : ℕ} (batch : Fin N → Fin B) (R : Fin K → Fin N → ℝ) :
    observed univ batch R =
      Domains.Biology.Omics.MaxDiversitySoftClustering.observed batch R := rfl

theorem expected_univ {N B K : ℕ} (batch : Fin N → Fin B) (R : Fin K → Fin N → ℝ) :
    expected univ batch R =
      Domains.Biology.Omics.MaxDiversitySoftClustering.expected batch R := by
  funext b k
  rw [expected, Domains.Biology.Omics.MaxDiversitySoftClustering.expected, Fintype.card_fin]

/-- The joint constrained optimization problem, using full assignment-dependent counts. -/
def IsClusteringMinimizer {N B K d : ℕ} (σ θ : ℝ) (batch : Fin N → Fin B)
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Fin N → ℝ) : Prop :=
  Feasible Z Y R ∧ IsMinOn (fun p => objective σ θ batch Z p.1 p.2)
    {p | Feasible Z p.1 p.2} (Y, R)

def nearest {K d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) : Finset (Fin K) := by
  classical
  exact univ.filter (fun k => ∀ j, ‖z - Y k‖ ^ 2 ≤ ‖z - Y j‖ ^ 2)

private theorem prod_rpow_single {B : ℕ} (x : Fin B → ℝ) (θ : ℝ) (a : Fin B) :
    ∏ b, x b ^ (θ * (Pi.single a 1 : Fin B → ℝ) b) = x a ^ θ := by
  rw [prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

set_option linter.unusedVariables false in
/-- **Properties of maximum-diversity soft clustering.**
Maximum-diversity soft clustering has the stated full-count objective and the unique
entropy-regularized assignment update with counts frozen, together with the spherical centroid
update. A batch function represents one-hot labels. Counts from other cells are the instance
`s = univ.erase i` of `observed` and `expected`, retaining the full-data batch frequencies.
The selected batch row must have positive counts, which can fail for a singleton batch after
removing its cell. Other batch rows may be empty.

At zero diversity weight and fixed embeddings and centroids, the low-temperature limit is
uniform on all nearest centroids, hence one-hot when the nearest centroid is unique; the
high-temperature limit is uniform on all clusters. Normalization requires a nonzero resultant;
when it vanishes, every unit centroid has the same loss. These are individual update statements,
not convergence or global optimality of alternating updates for the joint problem. The formulas
hold without the assumption that there is a cell.

Source: I. Korsunsky, N. Millard, J. Fan et al., "Fast, sensitive and accurate integration of
single-cell data with Harmony", Nature Methods 16 (2019), 1289–1296, Supplementary Note 1,
Section 2, Equations (1)–(8), Algorithm 2, https://doi.org/10.1038/s41592-019-0619-0. -/
theorem maximumDiversitySoftClustering
    (N B K d : ℕ) (hN : 0 < N) (hK : 0 < K) (σ θ : ℝ)
    (hσ : 0 < σ) (hθ : 0 ≤ θ) (batch : Fin N → Fin B)
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Fin N → ℝ) (h : Feasible Z Y R) :
    diversity batch R = ∑ i, ∑ k, R k i *
      dotProduct (Pi.single (batch i) 1)
        (fun b => log (observed univ batch R b k / expected univ batch R b k)) ∧
    (0 ≤ diversity batch R ∧ (diversity batch R = 0 ↔
      ∀ b k, observed univ batch R b k = expected univ batch R b k)) ∧
    (∀ i k, 2 * (1 - ⟪Y k, Z i⟫) = ‖Z i - Y k‖ ^ 2) ∧
    objective σ θ batch Z Y R = ∑ i, ∑ k,
      (R k i * (2 * (1 - ⟪Y k, Z i⟫)) + σ * R k i * log (R k i) +
        σ * θ * R k i * dotProduct (Pi.single (batch i) 1)
          (fun b => log (observed univ batch R b k / expected univ batch R b k))) ∧
    objective σ 0 batch Z Y R = ∑ i,
      entropyRegularizedCost σ (frozenCost σ 0 (Z i) Y (fun _ => 1) (fun _ => 1))
        (fun k => R k i) ∧
    (∀ (i : Fin N) (O E : Fin B → Fin K → ℝ),
      (∀ k, 0 < O (batch i) k) → (∀ k, 0 < E (batch i) k) →
      let c := frozenCost σ θ (Z i) Y (O (batch i)) (E (batch i))
      let r := softmax (fun k => -c k / σ)
      (∀ k, 0 < r k) ∧ (∑ k, r k = 1) ∧
      (∀ p : Convexity.StdSimplex ℝ (Fin K),
        entropyRegularizedCost σ c r ≤ entropyRegularizedCost σ c p.weights ∧
        (entropyRegularizedCost σ c r = entropyRegularizedCost σ c p.weights ↔
          ∀ k, p.weights k = r k)) ∧
      (∀ k, r k =
        (exp (-(2 * (1 - ⟪Y k, Z i⟫)) / σ) *
          ∏ b, (E b k / O b k) ^ (θ * (Pi.single (batch i) 1 : Fin B → ℝ) b)) /
        ∑ j, exp (-(2 * (1 - ⟪Y j, Z i⟫)) / σ) *
          ∏ b, (E b j / O b j) ^ (θ * (Pi.single (batch i) 1 : Fin B → ℝ) b)) ∧
      (∀ k, E (batch i) k < O (batch i) k →
        (E (batch i) k / O (batch i) k) ^ θ ≤ 1 ∧
          (0 < θ → (E (batch i) k / O (batch i) k) ^ θ < 1))) ∧
    (∀ i k, Tendsto
      (fun t : ℝ => softmax
        (fun j => -frozenCost t 0 (Z i) Y (fun _ => 1) (fun _ => 1) j / t) k)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (if k ∈ nearest (Z i) Y then 1 / ((nearest (Z i) Y).card : ℝ) else 0))) ∧
    (∀ i k, Tendsto
      (fun t : ℝ => softmax
        (fun j => -frozenCost t 0 (Z i) Y (fun _ => 1) (fun _ => 1) j / t) k)
      atTop (𝓝 (1 / (K : ℝ)))) ∧
    (∀ k, resultant Z (R k) ≠ 0 →
      ‖NormedSpace.normalize (resultant Z (R k))‖ = 1 ∧
        IsMinOn (fun y => ∑ i, R k i * ‖Z i - y‖ ^ 2) {y | ‖y‖ = 1}
          (NormedSpace.normalize (resultant Z (R k)))) ∧
    (∀ k, resultant Z (R k) = 0 →
      ∀ y y' : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 → ‖y'‖ = 1 →
        ∑ i, R k i * ‖Z i - y‖ ^ 2 = ∑ i, R k i * ‖Z i - y'‖ ^ 2) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hinner : ∀ i k, 2 * (1 - ⟪Y k, Z i⟫) = ‖Z i - Y k‖ ^ 2 := fun i k => by
    rw [norm_sub_sq_real, h.norm_cell, h.norm_centroid, real_inner_comm (Z i) (Y k)]
    ring
  have hcost : ∀ (t : ℝ) (i : Fin N) (j : Fin K),
      frozenCost t 0 (Z i) Y (fun _ => 1) (fun _ => 1) j = ‖Z i - Y j‖ ^ 2 := fun t i j =>
    frozenCost_zero_eq_norm_sub_sq t _ _ j (h.norm_cell i) (h.norm_centroid j)
  have hdiversity := diversity_eq_oneHot_dot batch R
  rw [observed_univ, expected_univ]
  refine ⟨hdiversity, diversity_nonneg_eq_zero_iff batch fun k i => (h.pos k i).le, hinner,
    ?_, ?_, fun i O E hO hE => ?_, fun i k => ?_, fun i k => ?_, fun k hk => ?_,
    fun k hk y y' hy hy' => ?_⟩
  · simp only [objective, hdiversity, hinner, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  · rw [objective_eq_sum_cells σ 0 batch h]
    refine sum_congr rfl fun i _ => congrArg₂ (entropyRegularizedCost σ) (funext fun k => ?_) rfl
    simp only [frozenCost, mul_zero, zero_mul]
  · refine ⟨fun k => softmax_pos _ k, sum_softmax _, fun p => ?_, fun k => ?_, fun k hk => ?_⟩
    · obtain ⟨hle, heq⟩ := softmax_minimizes_entropyRegularizedCost hσ
        (frozenCost σ θ (Z i) Y (O (batch i)) (E (batch i))) p.weights p.nonneg
        (by simp)
      exact ⟨hle, eq_comm.trans (heq.trans funext_iff)⟩
    · simp only [prod_rpow_single (fun b => E b _ / O b _)]
      exact assignment_frozen_eq hσ θ (Z i) Y hO hE k
    · have h0 : 0 ≤ E (batch i) k / O (batch i) k := (div_pos (hE k) (hO k)).le
      have h1 : E (batch i) k / O (batch i) k < 1 := (div_lt_one (hO k)).2 hk
      exact ⟨rpow_le_one h0 h1.le hθ, rpow_lt_one h0 h1⟩
  · have hlim := tendsto_softmax_neg_div_nhdsGT_zero (fun j => ‖Z i - Y j‖ ^ 2) k
    simp only [hcost, nearest, mem_filter, mem_univ, true_and, one_div]
    convert hlim
  · simpa only [hcost, one_div, Fintype.card_fin] using
      tendsto_softmax_neg_div_atTop (fun j => ‖Z i - Y j‖ ^ 2) k
  · exact ⟨(centroid_maximizes Z (R k) hk).1,
      fun y hy => centroid_minimizes h.norm_cell (R k) hk hy⟩
  · rw [distortion_eq h.norm_cell (R k) hy, distortion_eq h.norm_cell (R k) hy', hk,
      inner_zero_right, inner_zero_right]

end WantedExt.Biology.MaxDiversitySoftClusteringWanted
