/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ThresholdAlgorithm
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Cell-specific modality weights and the weighted nearest neighbor graph

A modality supplies profiles, a distance-ordered ranking of the other cells (ties may be
broken arbitrarily), and a bandwidth at each cell. Predictions use the first `k + 1` neighbors
of the *predicting* modality but average profiles in the *predicted* modality. The kernel
subtracts the first-neighbor distance from both the distance and the bandwidth. Bandwidths
are inputs: their upstream estimation by shared-neighbor similarities is not modeled here.

The paper's Euclidean profiles correspond to `EuclideanSpace ℝ (Fin d)` in each modality,
with possibly different dimensions. The predictions also make sense in any real normed space.
The paper's neighbor count is `k + 1` here. The normalized weights, weighted affinities, and
WNN neighborhoods use a finite modality type `[Fintype M]` with decidable equality
`[DecidableEq M]` and at least two modalities `[Nontrivial M]`. The scores are directed:
the weights and bandwidths in the score from `i` to `j` belong to `i`.

Source: Y. Hao et al., “Integrated analysis of multimodal single-cell data”, *Cell* 184(13)
(2021), 3573–3587.e29, STAR Methods, “Weighted Nearest Neighbor Analysis”,
<https://doi.org/10.1016/j.cell.2021.04.048>.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.WeightedNearestNeighbor

open Finset

/-- Profiles on `N + 2` cells with distance-ordered rankings of all other cells,
`k + 1 ≤ N + 1` prediction neighbors, bandwidth above first-neighbor distance, and `ε > 0`. -/
structure Data (M : Type*) (E : M → Type*) [∀ m, NormedAddCommGroup (E m)] (N k : ℕ) where
  /-- Low-dimensional profile of cell `i` in modality `m`. -/
  profile (m : M) : Fin (N + 2) → E m
  /-- A tie-broken ranking of all cells other than the focal cell. -/
  rank (m : M) (i : Fin (N + 2)) : Fin (N + 1) ≃ {j : Fin (N + 2) // j ≠ i}
  /-- Distances do not decrease along a ranking. -/
  ordered (m : M) (i : Fin (N + 2)) :
    Monotone fun a => dist (profile m i) (profile m (rank m i a).val)
  /-- Every ranking contains at least the requested number of prediction neighbors. -/
  enough : k + 1 ≤ N + 1
  /-- Local bandwidth of the affinity kernel at cell `i` in modality `m`. -/
  bandwidth (m : M) (i : Fin (N + 2)) : ℝ
  /-- Subtracting local connectivity leaves a strictly positive kernel scale. -/
  bandwidth_gt (m : M) (i : Fin (N + 2)) :
    dist (profile m i) (profile m (rank m i 0).val) < bandwidth m i
  /-- Stabilizer added to the cross-prediction affinity in each ratio's denominator. -/
  ε : ℝ
  /-- The stabilizer is strictly positive. -/
  ε_pos : 0 < ε

variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] {N k : ℕ}

namespace Data

variable (D : Data M E N k)

/-- The distance from the focal cell to its first neighbor in modality `m`. -/
def localConnectivity (m : M) (i : Fin (N + 2)) : ℝ :=
  dist (D.profile m i) (D.profile m (D.rank m i 0).val)

/-- The affinity to `y` is `exp (-max (d - ρ) 0 / (σ - ρ))`, where `d` is its distance
from the focal profile, `ρ` the first-neighbor distance, and `σ > ρ` the focal bandwidth. -/
def affinity (m : M) (i : Fin (N + 2)) (y : E m) : ℝ :=
  Real.exp (-(max (dist (D.profile m i) y - D.localConnectivity m i) 0) /
    (D.bandwidth m i - D.localConnectivity m i))

/-- The affinity kernel is positive and never larger than one. -/
theorem affinity_mem_Ioc (m : M) (i : Fin (N + 2)) (y : E m) :
    D.affinity m i y ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) (sub_nonneg.mpr (D.bandwidth_gt m i).le))⟩

/-- The affinity to `y` equals one if and only if its distance from the focal profile is at
most the first-neighbor distance. -/
theorem affinity_eq_one_iff (m : M) (i : Fin (N + 2)) (y : E m) :
    D.affinity m i y = 1 ↔ dist (D.profile m i) y ≤ D.localConnectivity m i := by
  have h : D.bandwidth m i - D.localConnectivity m i ≠ 0 := (sub_pos.mpr (D.bandwidth_gt m i)).ne'
  simp [affinity, Real.exp_eq_one_iff, div_eq_zero_iff, h]

/-- A cell has unit affinity to itself. -/
@[simp] theorem affinity_self (m : M) (i : Fin (N + 2)) : D.affinity m i (D.profile m i) = 1 :=
  (D.affinity_eq_one_iff ..).2 (by simpa only [dist_self, localConnectivity] using (dist_nonneg :
    0 ≤ dist (D.profile m i) (D.profile m (D.rank m i 0).val)))

/-- The first neighbor, including a coincident but distinct cell, also receives unit affinity. -/
@[simp] theorem affinity_first (m : M) (i : Fin (N + 2)) :
    D.affinity m i (D.profile m (D.rank m i 0).val) = 1 :=
  (D.affinity_eq_one_iff ..).2 le_rfl

variable [∀ m, NormedSpace ℝ (E m)]

/-- Centroid of the `m`-profiles of the focal cell's first `k + 1` neighbors ranked by `n`. -/
def prediction (m n : M) (i : Fin (N + 2)) : E m :=
  univ.centroid ℝ fun a : Fin (k + 1) => D.profile m (D.rank n i (a.castLE D.enough)).val

/-- The prediction is the sum of the `m`-profiles of the first `k + 1` neighbors in the
`n`-ranking, divided by `k + 1`. -/
theorem prediction_eq_average (m n : M) (i : Fin (N + 2)) :
    D.prediction m n i = ((k + 1 : ℕ) : ℝ)⁻¹ •
      ∑ a : Fin (k + 1), D.profile m (D.rank n i (a.castLE D.enough)).val := by
  unfold prediction Finset.centroid
  rw [affineCombination_eq_linear_combination _ _ _
    (sum_centroidWeights_eq_one_of_nonempty ℝ _ univ_nonempty)]
  simp [centroidWeights, Finset.smul_sum]

/-- Affinity in modality `m` to the prediction computed from the neighbors in modality `n`. -/
def predictionAffinity (m n : M) (i : Fin (N + 2)) : ℝ := D.affinity m i (D.prediction m n i)

/-- At cell `i`, the ratio for target `m` and predictor `n` is `A(m,m) / (A(m,n) + ε)`,
where `A(p,q) = D.predictionAffinity p q i` and `ε = D.ε > 0`. -/
def affinityRatio (i : Fin (N + 2)) (m n : M) : ℝ :=
  D.predictionAffinity m m i / (D.predictionAffinity m n i + D.ε)

/-- The guard `ε > 0` and the strictly positive kernel make each stabilized ratio positive. -/
theorem affinityRatio_pos (i : Fin (N + 2)) (m n : M) : 0 < D.affinityRatio i m n :=
  div_pos (D.affinity_mem_Ioc m i _).1 (add_pos (D.affinity_mem_Ioc m i _).1 D.ε_pos)

/-- The ratio exceeds one if and only if the within-modality prediction affinity exceeds
the prediction affinity from `n` plus the stabilizer `D.ε`. -/
theorem one_lt_affinityRatio_iff (i : Fin (N + 2)) (m n : M) :
    1 < D.affinityRatio i m n ↔ D.predictionAffinity m n i + D.ε < D.predictionAffinity m m i :=
  one_lt_div (add_pos (D.affinity_mem_Ioc m i _).1 D.ε_pos)

end Data

section Weights

variable [Fintype M] [DecidableEq M]

/-- For a finite modality type `[Fintype M]` with `[DecidableEq M]`, the mass of row `m`
is the sum of `exp (s m n)` over modalities `n ≠ m`. -/
def rowMass (s : M → M → ℝ) (m : M) : ℝ := ∑ n ∈ univ.erase m, Real.exp (s m n)

variable [Nontrivial M]

private theorem rowMass_pos (s : M → M → ℝ) (m : M) : 0 < rowMass s m :=
  sum_pos (fun _ _ => Real.exp_pos _) ((erase_nonempty (mem_univ m)).2 univ_nontrivial)

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the sum of the
off-diagonal row masses is strictly positive. -/
theorem totalMass_pos (s : M → M → ℝ) : 0 < ∑ p, rowMass s p :=
  sum_pos (fun p _ => rowMass_pos s p) univ_nonempty

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the weight of `m` is
its off-diagonal row mass divided by the sum of all off-diagonal row masses. -/
def weightOf (s : M → M → ℝ) (m : M) : ℝ :=
  let total : {x : ℝ // 0 < x} := ⟨∑ p, rowMass s p, totalMass_pos s⟩
  rowMass s m / total.val

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), `0 < weightOf s m < 1`. -/
theorem weightOf_mem_Ioo (s : M → M → ℝ) (m : M) : weightOf s m ∈ Set.Ioo 0 1 := by
  obtain ⟨n, h⟩ := exists_ne m
  exact ⟨div_pos (rowMass_pos s m) (totalMass_pos s), (div_lt_one (totalMass_pos s)).2
    (single_lt_sum h (mem_univ m) (mem_univ n) (rowMass_pos s n)
      (fun p _ _ => (rowMass_pos s p).le))⟩

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the sum of `weightOf s m`
over all modalities `m` is one. -/
theorem sum_weightOf (s : M → M → ℝ) : ∑ m, weightOf s m = 1 := by
  simp only [weightOf, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ (totalMass_pos s).ne']

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the weight of `m` is
less than that of `n` if and only if its off-diagonal row mass is less than that of `n`. -/
theorem weightOf_lt_iff (s : M → M → ℝ) (m n : M) :
    weightOf s m < weightOf s n ↔ rowMass s m < rowMass s n :=
  div_lt_div_iff_of_pos_right (totalMass_pos s)

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the weight of row `m`
strictly increases from `s` to `t` if none of its off-diagonal entries decreases, at least
one strictly increases, and the off-diagonal entries of every other row stay fixed. -/
theorem weightOf_lt_of_increase {s t : M → M → ℝ} (m : M)
    (hle : ∀ n, n ≠ m → s m n ≤ t m n) (hlt : ∃ n ≠ m, s m n < t m n)
    (hfix : ∀ p, p ≠ m → ∀ n, n ≠ p → s p n = t p n) : weightOf s m < weightOf t m := by
  have hr : rowMass s m < rowMass t m := by
    obtain ⟨n, hn, hs⟩ := hlt
    exact sum_lt_sum (fun j hj => Real.exp_le_exp.mpr (hle j (mem_erase.mp hj).1))
      ⟨n, mem_erase.mpr ⟨hn, mem_univ _⟩, Real.exp_lt_exp.mpr hs⟩
  have he : ∑ p ∈ univ.erase m, rowMass s p = ∑ p ∈ univ.erase m, rowMass t p := by
    apply sum_congr rfl
    intro p hp
    exact sum_congr rfl fun n hn => congrArg Real.exp (hfix p (mem_erase.mp hp).1 n
      (mem_erase.mp hn).1)
  have hp : 0 < ∑ p ∈ univ.erase m, rowMass t p :=
    sum_pos (fun p _ => rowMass_pos t p) ((erase_nonempty (mem_univ m)).2 univ_nontrivial)
  apply (div_lt_div_iff₀ (totalMass_pos s) (totalMass_pos t)).2
  rw [← sum_erase_add _ (rowMass s) (mem_univ m), ← sum_erase_add _ (rowMass t) (mem_univ m), he]
  rw [mul_add, mul_add, mul_comm (rowMass t m) (rowMass s m), add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_right hr hp

end Weights

/-- For the two modalities `Bool`, the weight of `m` is `exp (s m (!m))` divided by
`exp (s true false) + exp (s false true)`. -/
theorem weightOf_bool (s : Bool → Bool → ℝ) (m : Bool) :
    weightOf s m = Real.exp (s m (!m)) / (Real.exp (s true false) + Real.exp (s false true)) := by
  have h₁ : (univ : Finset Bool).erase true = {false} := by decide
  have h₀ : (univ : Finset Bool).erase false = {true} := by decide
  simp only [weightOf, Fintype.sum_bool]
  cases m <;> simp only [rowMass, h₀, h₁, sum_singleton, Bool.not_true, Bool.not_false]

/-- For the two modalities `Bool`, the weight of `false` is less than that of `true` if and
only if `s false true < s true false`. -/
theorem weightOf_false_lt_true_iff (s : Bool → Bool → ℝ) :
    weightOf s false < weightOf s true ↔ s false true < s true false := by
  rw [weightOf_bool, weightOf_bool, div_lt_div_iff_of_pos_right (add_pos (Real.exp_pos _)
    (Real.exp_pos _)), Real.exp_lt_exp]
  rfl

namespace Data

variable [∀ m, NormedSpace ℝ (E m)] [Fintype M] [DecidableEq M] [Nontrivial M] (D : Data M E N k)

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the weight of `m` at
cell `i` is `weightOf (D.affinityRatio i) m`. -/
def modalityWeight (i : Fin (N + 2)) (m : M) : ℝ := weightOf (D.affinityRatio i) m

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the directed score from
`i` to `j` sums `D.modalityWeight i m * D.affinity m i (D.profile m j)` over `m`. -/
def weightedAffinity (i j : Fin (N + 2)) : ℝ :=
  ∑ m, D.modalityWeight i m * D.affinity m i (D.profile m j)

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the weight of each
modality at each cell lies strictly between zero and one. -/
theorem modalityWeight_mem_Ioo (i : Fin (N + 2)) (m : M) : D.modalityWeight i m ∈ Set.Ioo 0 1 :=
  weightOf_mem_Ioo _ _

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the modality weights at
each cell `i` sum to one. -/
theorem sum_modalityWeight (i : Fin (N + 2)) : ∑ m, D.modalityWeight i m = 1 := sum_weightOf _

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the WNN score from `i`
to `j` lies between the minimum and maximum affinities from `i` to `j` over all modalities,
including the endpoints. -/
theorem weightedAffinity_mem_Icc (i j : Fin (N + 2)) :
    D.weightedAffinity i j ∈ Set.Icc
      (univ.inf' univ_nonempty fun m => D.affinity m i (D.profile m j))
      (univ.sup' univ_nonempty fun m => D.affinity m i (D.profile m j)) := by
  let f := fun m => D.affinity m i (D.profile m j)
  have scale (x : ℝ) : ∑ m, D.modalityWeight i m * x = x := by
    rw [← sum_mul, D.sum_modalityWeight, one_mul]
  constructor
  · calc univ.inf' univ_nonempty f = _ := (scale _).symm
         _ ≤ D.weightedAffinity i j := sum_le_sum fun m hm =>
           mul_le_mul_of_nonneg_left (inf'_le f hm) (D.modalityWeight_mem_Ioo i m).1.le
  · calc D.weightedAffinity i j ≤ _ := sum_le_sum fun m hm =>
           mul_le_mul_of_nonneg_left (le_sup' f hm) (D.modalityWeight_mem_Ioo i m).1.le
         _ = univ.sup' univ_nonempty f := scale _

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the WNN score from `i`
to `j` is positive and at most one. -/
theorem weightedAffinity_mem_Ioc (i j : Fin (N + 2)) : D.weightedAffinity i j ∈ Set.Ioc 0 1 := by
  refine ⟨sum_pos (fun m _ => mul_pos (D.modalityWeight_mem_Ioo i m).1
    (D.affinity_mem_Ioc m i _).1) univ_nonempty, ?_⟩
  calc D.weightedAffinity i j ≤ ∑ m, D.modalityWeight i m := sum_le_sum fun m _ =>
         mul_le_of_le_one_right (D.modalityWeight_mem_Ioo i m).1.le (D.affinity_mem_Ioc m i _).2
       _ = 1 := D.sum_modalityWeight i

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), the WNN score from `i`
to itself equals one. -/
@[simp] theorem weightedAffinity_self (i : Fin (N + 2)) : D.weightedAffinity i i = 1 := by
  simp only [weightedAffinity, affinity_self, mul_one, D.sum_modalityWeight]

end Data

namespace Data

variable (D : Data M E N k) [Fintype M]

/-- For a finite modality type `[Fintype M]`, the union of the first 200 non-self neighbors
in each modality's ranking (all available neighbors if fewer). -/
def candidates (i : Fin (N + 2)) : Finset (Fin (N + 2)) :=
  univ.biUnion fun m => (univ.filter fun a : Fin (N + 1) => a.val < 200).image
    fun a => (D.rank m i a).val

/-- For `[Fintype M]`, cell `j` is a candidate at `i` exactly when it occurs at a zero-based
rank below 200 in some modality's ranking at `i`. -/
theorem mem_candidates_iff (i j : Fin (N + 2)) :
    j ∈ D.candidates i ↔ ∃ m a, a.val < 200 ∧ (D.rank m i a).val = j := by
  simp [candidates]

/-- For a finite modality type `[Fintype M]`, `i` is not in its own candidate pool. -/
@[simp] theorem notMem_candidates_self (i : Fin (N + 2)) : i ∉ D.candidates i := by
  rintro h
  obtain ⟨m, a, _, ha⟩ := (D.mem_candidates_iff i i).mp h
  exact (D.rank m i a).property ha

variable [DecidableEq M] [Nontrivial M] [∀ m, NormedSpace ℝ (E m)]

/-- For a finite modality type `[Fintype M]` with at least two modalities `[Nontrivial M]`,
`s` is an outgoing neighborhood of `i` if the pool has at least `k + 1` candidates and `s`
is a top-`k + 1` choice among them by weighted affinity from `i`. Thus `s` has exactly `k + 1`
members; selected and unselected candidates may tie at the cutoff. -/
def IsWNNNeighborhood (i : Fin (N + 2)) (s : Finset (Fin (N + 2))) : Prop :=
  k + 1 ≤ (D.candidates i).card ∧
    Cslib.Databases.IsTopKAmong (D.weightedAffinity i) (k + 1) (D.candidates i) s

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), if the pool at `i` has
at least `k + 1` candidates, its WNN neighborhoods are precisely its top-`k + 1` choices
by weighted affinity from `i`. -/
theorem isWNNNeighborhood_iff_isTopKAmong (i : Fin (N + 2)) (s : Finset (Fin (N + 2)))
    (h : k + 1 ≤ (D.candidates i).card) : D.IsWNNNeighborhood i s ↔
      Cslib.Databases.IsTopKAmong (D.weightedAffinity i) (k + 1) (D.candidates i) s :=
  and_iff_right h

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), `i` has a WNN
neighborhood if and only if its candidate pool contains at least `k + 1` cells. -/
theorem exists_isWNNNeighborhood_iff (i : Fin (N + 2)) :
    (∃ s, D.IsWNNNeighborhood i s) ↔ k + 1 ≤ (D.candidates i).card := by
  refine ⟨fun ⟨_, hs⟩ => hs.1, fun h => ?_⟩
  obtain ⟨s, hs⟩ :=
    Cslib.Databases.exists_isTopKAmong (D.weightedAffinity i) (k + 1) (D.candidates i)
  exact ⟨s, h, hs⟩

end Data

namespace Data

variable {F : M → Type*} [∀ m, NormedAddCommGroup (F m)] (D : Data M E N k)
variable (e : ∀ m, E m ≃ᵢ F m)

/-- Apply the isometry equivalence `e m` to each profile in modality `m`, retaining the
rankings, bandwidths, and stabilizer. -/
def mapIsometry : Data M F N k where
  profile m i := e m (D.profile m i)
  rank := D.rank
  ordered m i := by simpa only [IsometryEquiv.dist_eq] using D.ordered m i
  enough := D.enough
  bandwidth := D.bandwidth
  bandwidth_gt m i := by simpa only [IsometryEquiv.dist_eq] using D.bandwidth_gt m i
  ε := D.ε
  ε_pos := D.ε_pos

/-- A separate isometry equivalence in each modality preserves first-neighbor distances. -/
@[simp] theorem localConnectivity_mapIsometry (m : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).localConnectivity m i = D.localConnectivity m i := (e m).dist_eq _ _

/-- The modality kernel is invariant when both arguments undergo the same isometry. -/
@[simp] theorem affinity_mapIsometry (m : M) (i : Fin (N + 2)) (y : E m) :
    (D.mapIsometry e).affinity m i (e m y) = D.affinity m i y := by
  simp only [affinity, localConnectivity, mapIsometry, IsometryEquiv.dist_eq]

variable [∀ m, NormedSpace ℝ (E m)] [∀ m, NormedSpace ℝ (F m)]

/-- Under isometry equivalences between real normed profile spaces, the prediction of modality
`m` from the neighbors in `n` is the image under `e m` of the original prediction. -/
@[simp] theorem prediction_mapIsometry (m n : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).prediction m n i = e m (D.prediction m n i) := by
  let f := (e m).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact (univ.map_affineCombination _ _ (sum_centroidWeights_eq_one_of_nonempty ℝ _ univ_nonempty)
    f).symm

/-- Independent isometry equivalences between real normed profile spaces preserve the
prediction affinity of `m` from `n` at cell `i`. -/
@[simp] theorem predictionAffinity_mapIsometry (m n : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).predictionAffinity m n i = D.predictionAffinity m n i := by
  simp only [predictionAffinity, prediction_mapIsometry, affinity_mapIsometry]

/-- Independent isometry equivalences between real normed profile spaces preserve the
stabilized ratio for `m` and `n` at cell `i`. -/
@[simp] theorem affinityRatio_mapIsometry (i : Fin (N + 2)) (m n : M) :
    (D.mapIsometry e).affinityRatio i m n = D.affinityRatio i m n := by
  simp only [affinityRatio, predictionAffinity_mapIsometry]
  rfl

variable [Fintype M] [DecidableEq M] [Nontrivial M]

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), independent isometry
equivalences between real normed profile spaces preserve the weight of `m` at `i`. -/
@[simp] theorem modalityWeight_mapIsometry (i : Fin (N + 2)) (m : M) :
    (D.mapIsometry e).modalityWeight i m = D.modalityWeight i m := by
  unfold modalityWeight
  rw [show (D.mapIsometry e).affinityRatio i = D.affinityRatio i from
    funext fun p => funext fun q => D.affinityRatio_mapIsometry e i p q]

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), independent isometry
equivalences between real normed profile spaces preserve the WNN score from `i` to `j`. -/
@[simp] theorem weightedAffinity_mapIsometry (i j : Fin (N + 2)) :
    (D.mapIsometry e).weightedAffinity i j = D.weightedAffinity i j := by
  unfold weightedAffinity
  exact sum_congr rfl fun m _ => congrArg₂ (· * ·) (D.modalityWeight_mapIsometry e i m)
    (D.affinity_mapIsometry e m i (D.profile m j))

/-- For `[Fintype M]` and `[Nontrivial M]` (at least two modalities), `s` is a WNN neighborhood
of `i` after independent isometry equivalences between real normed profile spaces if and only if
it was one before. -/
theorem isWNNNeighborhood_mapIsometry_iff (i : Fin (N + 2)) (s : Finset (Fin (N + 2))) :
    (D.mapIsometry e).IsWNNNeighborhood i s ↔ D.IsWNNNeighborhood i s := by
  unfold IsWNNNeighborhood
  rw [show (D.mapIsometry e).weightedAffinity i = D.weightedAffinity i from
    funext fun j => D.weightedAffinity_mapIsometry e i j]
  rfl

end Data

end Domains.Biology.Omics.WeightedNearestNeighbor
