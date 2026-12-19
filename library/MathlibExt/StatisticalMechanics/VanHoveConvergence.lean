/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Topology.Connected.Frontier
import MathlibExt.Geometry.LatticePointCubeSandwich
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Van Hove convergence of bounded domains

`WantedExt.StatisticalMechanics.halfOpenCube`,
`WantedExt.StatisticalMechanics.innerCubeCount`, and
`WantedExt.StatisticalMechanics.outerCubeCount` describe the cubical boundary layer.
`WantedExt.StatisticalMechanics.boundaryCollar` describes a fixed-width neighborhood
of the frontier. `WantedExt.StatisticalMechanics.vanHoveConvergence` and
`WantedExt.StatisticalMechanics.vanHoveCollarCriterion` express the two convergence
conditions.

## Main results

* `WantedExt.StatisticalMechanics.vanHove_convergence_equivalence`: equivalence of
  the two conditions for bounded, null-measurable domains of positive volume in
  positive dimension.

## References

D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969,
Chapter 2, Definition 2.1.1, https://doi.org/10.1142/4090; M. E. Fisher, "The free
energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17
(1964), 377–410, §2, https://doi.org/10.1007/BF00250473.
-/

@[expose] public section

open Filter MeasureTheory

namespace WantedExt.StatisticalMechanics

/-- The half-open cube `C_a(k)` is the set of points `x` satisfying
`a * kᵢ ≤ xᵢ < a * kᵢ + a` for every coordinate `i`. -/
def halfOpenCube (d : ℕ) (a : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a * (k i : ℝ) ≤ x i ∧ x i < a * (k i : ℝ) + a}

/-- `N_a⁻(Λ)` counts the indices `k` for which `C_a(k) ⊆ Λ`, returning `0` if there
are infinitely many. -/
noncomputable def innerCubeCount (d : ℕ) (a : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ}.ncard

/-- `N_a⁺(Λ)` counts the indices `k` for which `C_a(k)` meets the closure of `Λ`,
returning `0` if there are infinitely many. -/
noncomputable def outerCubeCount (d : ℕ) (a : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty}.ncard

/-- `∂_r Λ` is the set of points whose extended distance to the frontier of `Λ`
is at most `ENNReal.ofReal r` (negative radii are read as zero). -/
noncomputable def boundaryCollar (d : ℕ) (r : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.cthickening r (frontier Λ)

/-- A sequence `(Λ_n)` of sets in `ℝ^d` converges to infinity in the sense of Van Hove
if every `Λ_n` is bounded and Lebesgue-measurable (`NullMeasurableSet` with respect
to `volume`) with positive volume, the volume `∣Λ_n∣` diverges to `+∞`, and for every
cube side length `a > 0` the relative volume
`a^d * (N_a⁺(Λ_n) - N_a⁻(Λ_n)) / ∣Λ_n∣` of the boundary layer of cubes tends to `0`.
The difference of counts is natural-number subtraction. -/
noncomputable def vanHoveConvergence (d : ℕ)
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ n, Bornology.IsBounded (Λ n)) ∧
    (∀ n, NullMeasurableSet (Λ n) volume) ∧
    (∀ n, 0 < volume (Λ n)) ∧
    Tendsto (fun n => volume (Λ n)) atTop (nhds (⊤ : ENNReal)) ∧
    ∀ a : ℝ, 0 < a →
      Tendsto (fun n =>
        a ^ d * ((outerCubeCount d a (Λ n) - innerCubeCount d a (Λ n) : ℕ) : ℝ) /
          (volume (Λ n)).toReal) atTop (nhds 0)

/-- The volumes `volume (Λ n)` tend to `+∞`, and for every `r > 0` the real ratios
`(volume (boundaryCollar d r (Λ n))).toReal / (volume (Λ n)).toReal` tend to `0`.
An infinite volume is converted to `0`, and real division by `0` gives `0`. -/
noncomputable def vanHoveCollarCriterion (d : ℕ)
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Tendsto (fun n => volume (Λ n)) atTop (nhds (⊤ : ENNReal)) ∧
    ∀ r : ℝ, 0 < r →
      Tendsto (fun n =>
        (volume (boundaryCollar d r (Λ n))).toReal / (volume (Λ n)).toReal)
        atTop (nhds 0)

private theorem halfOpenCube_nonempty (d : ℕ) (a : ℝ) (ha : 0 < a)
    (k : Fin d → ℤ) : (halfOpenCube d a k).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i => a * (k i : ℝ)), fun i => ?_⟩
  exact ⟨le_rfl, lt_add_of_pos_right _ ha⟩

private theorem halfOpenCube_cover (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ k, x ∈ halfOpenCube d a k := by
  refine ⟨fun i => ⌊x i / a⌋, fun i => ?_⟩
  constructor
  · have h := Int.floor_le (x i / a)
    exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')
  · have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x i / a)) ha
    simpa only [mul_add, mul_one, mul_div_cancel₀ _ ha.ne'] using h

private theorem halfOpenCube_disjoint (d : ℕ) (a : ℝ) (ha : 0 < a)
    (k l : Fin d → ℤ) (hkl : k ≠ l) :
    Disjoint (halfOpenCube d a k) (halfOpenCube d a l) := by
  rw [Set.disjoint_left]
  intro x hxk hxl
  apply hkl
  funext i
  have hk := hxk i
  have hl := hxl i
  have hklt : (k i : ℝ) < (l i : ℝ) + 1 := by nlinarith
  have hllt : (l i : ℝ) < (k i : ℝ) + 1 := by nlinarith
  have hk' : k i < l i + 1 := by exact_mod_cast hklt
  have hl' : l i < k i + 1 := by exact_mod_cast hllt
  exact le_antisymm (Int.lt_add_one_iff.mp hk') (Int.lt_add_one_iff.mp hl')

private theorem halfOpenCube_eq_preimage (d : ℕ) (a : ℝ) (k : Fin d → ℤ) :
    halfOpenCube d a k =
      WithLp.ofLp ⁻¹' Set.pi Set.univ
        (fun i => Set.Ico (a * (k i : ℝ)) (a * (k i : ℝ) + a)) := by
  ext x
  simp only [halfOpenCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, Set.mem_Ico, true_implies]

private theorem halfOpenCube_measurable (d : ℕ) (a : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (halfOpenCube d a k) := by
  rw [halfOpenCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem halfOpenCube_volume (d : ℕ) (a : ℝ) (k : Fin d → ℤ) :
    volume (halfOpenCube d a k) = ENNReal.ofReal a ^ d := by
  rw [halfOpenCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem halfOpenCube_diameter (d : ℕ) (a : ℝ) (ha : 0 < a)
    (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ halfOpenCube d a k) (hy : y ∈ halfOpenCube d a k) :
    dist x y ≤ Real.sqrt d * a := by
  rw [EuclideanSpace.dist_eq]
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt (∑ _ : Fin d, a ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        have hi : dist (x i) (y i) ≤ a := by
          rw [Real.dist_eq, abs_le]
          have hxi := hx i
          have hyi := hy i
          constructor <;> linarith
        exact pow_le_pow_left₀ dist_nonneg hi 2
    _ = Real.sqrt d * a := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq ha.le]

private theorem halfOpenCube_convex (d : ℕ) (a : ℝ) (k : Fin d → ℤ) :
    Convex ℝ (halfOpenCube d a k) := by
  intro x hx y hy α β hα hβ hab i
  exact (convex_Ico _ _) (hx i) (hy i) hα hβ hab

private theorem boundaryCube_meets_frontier (d : ℕ) (a : ℝ) (k : Fin d → ℤ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (houter : (halfOpenCube d a k ∩ closure Λ).Nonempty)
    (hinner : ¬ halfOpenCube d a k ⊆ Λ) :
    (halfOpenCube d a k ∩ frontier Λ).Nonempty := by
  obtain ⟨x, hx, hxΛ⟩ := houter
  obtain ⟨y, hy, hyΛ⟩ := Set.not_subset.mp hinner
  by_cases hycl : y ∈ closure Λ
  · exact ⟨y, hy, hycl, fun h => hyΛ (interior_subset h)⟩
  · have hc := (halfOpenCube_convex d a k).isPreconnected
    obtain ⟨z, hz, hzΛ⟩ := hc.inter_frontier_nonempty_of_inter_compl
      ⟨x, hx, hxΛ⟩ ⟨y, hy, hycl⟩
    exact ⟨z, hz, frontier_closure_subset hzΛ⟩

private theorem boundaryCube_subset_collar (d : ℕ) (a : ℝ) (ha : 0 < a)
    (k : Fin d → ℤ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (houter : (halfOpenCube d a k ∩ closure Λ).Nonempty)
    (hinner : ¬ halfOpenCube d a k ⊆ Λ) :
    halfOpenCube d a k ⊆ boundaryCollar d (Real.sqrt d * a) Λ := by
  obtain ⟨y, hy, hyΛ⟩ := boundaryCube_meets_frontier d a k Λ houter hinner
  intro x hx
  exact Metric.mem_cthickening_of_dist_le x y _ _ hyΛ
    (halfOpenCube_diameter d a ha k x y hx hy)

private theorem finite_outerCubeIndices (d : ℕ) (a : ℝ) (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hbound : Bornology.IsBounded Λ) :
    {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty}.Finite := by
  have hS : Bornology.IsBounded (WithLp.ofLp '' closure Λ) :=
    (hbound.isCompact_closure.image (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))).isBounded
  apply (LatticePointCubeSandwich.finite_outerCubeSet _ hS (inv_pos.mpr ha)).subset
  rintro k ⟨y, hyk, hyΛ⟩
  refine ⟨fun i => y i / a, ?_, ?_⟩
  · rw [LatticePointCubeSandwich.mem_integerUnitCube_iff]
    intro i
    have hi := hyk i
    constructor
    · apply (le_div_iff₀ ha).mpr
      simpa only [mul_comm] using hi.1
    · apply (div_lt_iff₀ ha).mpr
      nlinarith
  · refine ⟨y, hyΛ, ?_⟩
    funext i
    simp only [div_inv_eq_mul, div_mul_cancel₀ _ ha.ne']

private theorem innerCubeIndices_subset_outer (d : ℕ) (a : ℝ) (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ} ⊆
      {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty} := by
  intro k hk
  obtain ⟨x, hx⟩ := halfOpenCube_nonempty d a ha k
  exact ⟨x, hx, subset_closure (hk hx)⟩

private theorem boundaryCubeCount_eq (d : ℕ) (a : ℝ) (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hbound : Bornology.IsBounded Λ) :
    ({k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty} \
      {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ}).ncard =
      outerCubeCount d a Λ - innerCubeCount d a Λ := by
  exact Set.ncard_sdiff' (innerCubeIndices_subset_outer d a ha Λ)
    (finite_outerCubeIndices d a ha Λ hbound)

private theorem boundaryCollar_volume_ne_top (d : ℕ) (r : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hbound : Bornology.IsBounded Λ) :
    volume (boundaryCollar d r Λ) ≠ ⊤ := by
  exact ne_of_lt ((hbound.closure.subset frontier_subset_closure).cthickening).measure_lt_top

private theorem cubeUnion_volume (d : ℕ) (a : ℝ) (ha : 0 < a)
    (S : Set (Fin d → ℤ)) (hS : S.Finite) :
    volume (⋃ k ∈ hS.toFinset, halfOpenCube d a k) =
      (S.ncard : ENNReal) * ENNReal.ofReal a ^ d := by
  classical
  rw [measure_biUnion_finset (fun k _ l _ hkl => halfOpenCube_disjoint d a ha k l hkl)
    (fun k _ => halfOpenCube_measurable d a k)]
  simp only [halfOpenCube_volume, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card S hS]

private theorem cubeBoundary_volume_le (d : ℕ) (a : ℝ) (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hbound : Bornology.IsBounded Λ) :
    a ^ d * ((outerCubeCount d a Λ - innerCubeCount d a Λ : ℕ) : ℝ) ≤
      (volume (boundaryCollar d (Real.sqrt d * a) Λ)).toReal := by
  classical
  let B := {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty} \
    {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ}
  have hB : B.Finite := (finite_outerCubeIndices d a ha Λ hbound).sdiff
  have hU : (⋃ k ∈ hB.toFinset, halfOpenCube d a k) ⊆
      boundaryCollar d (Real.sqrt d * a) Λ := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hk, hxk⟩ := Set.mem_iUnion.mp hxk
    have hkB : k ∈ B := hB.mem_toFinset.mp hk
    exact boundaryCube_subset_collar d a ha k Λ hkB.1 hkB.2 hxk
  have hvol := cubeUnion_volume d a ha B hB
  have hle := ENNReal.toReal_mono (boundaryCollar_volume_ne_top d _ Λ hbound)
    (measure_mono hU)
  rw [hvol] at hle
  simpa only [B, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.le, boundaryCubeCount_eq d a ha Λ hbound, mul_comm]
    using hle

private theorem collar_implies_vanHove (d : ℕ) [NeZero d]
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hbound : ∀ n, Bornology.IsBounded (Λ n))
    (hmeas : ∀ n, NullMeasurableSet (Λ n) volume)
    (hpos : ∀ n, 0 < volume (Λ n)) (h : vanHoveCollarCriterion d Λ) :
    vanHoveConvergence d Λ := by
  refine ⟨hbound, hmeas, hpos, h.1, ?_⟩
  intro a ha
  have hr : 0 < Real.sqrt d * a :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) ha
  exact squeeze_zero
    (fun n => div_nonneg (mul_nonneg (pow_nonneg ha.le d) (Nat.cast_nonneg _))
      ENNReal.toReal_nonneg)
    (fun n => div_le_div_of_nonneg_right (cubeBoundary_volume_le d a ha (Λ n) (hbound n))
      ENNReal.toReal_nonneg)
    (h.2 _ hr)

private theorem shifted_innerCube_outer (d : ℕ) (a : ℝ) (ha : 0 < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (u : Fin d → ℤ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin d → ℤ)
    (hk : halfOpenCube d a k ⊆ Λ) :
    (halfOpenCube d a (k + u) ∩ closure Λ).Nonempty := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => a * ((k + u) i : ℝ))
  refine ⟨x, ?_, ?_⟩
  · exact fun i => ⟨le_rfl, lt_add_of_pos_right _ ha⟩
  · apply closure_mono hk
    rw [halfOpenCube_eq_preimage]
    change x ∈ closure ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' _)
    rw [← Homeomorph.preimage_closure, closure_pi_set]
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    rw [closure_Ico (lt_add_of_pos_right _ ha).ne]
    change a * (k i : ℝ) ≤ a * ((k + u) i : ℝ) ∧
      a * ((k + u) i : ℝ) ≤ a * (k i : ℝ) + a
    have h := hu i
    have h0 : 0 ≤ (u i : ℝ) := by exact_mod_cast h.1
    have h1 : (u i : ℝ) ≤ 1 := by exact_mod_cast h.2
    simp only [Pi.add_apply, Int.cast_add]
    constructor <;> nlinarith

private theorem shifted_inner_count (d : ℕ) (I O : Set (Fin d → ℤ))
    (hI : I.Finite) (hO : O.Finite)
    (hshift : ∀ u : Fin d → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
      (fun k => k + u) '' I ⊆ O)
    (δ : Fin d → ℤ) (hδ : ∀ i, -1 ≤ δ i ∧ δ i ≤ 1) :
    (I \ (fun k => k + δ) '' I).ncard ≤ 2 * (O \ I).ncard := by
  let u : Fin d → ℤ := fun i => max (δ i) 0
  let v : Fin d → ℤ := fun i => max (-δ i) 0
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i
    have hi := hδ i
    dsimp [u]
    omega
  have hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i
    have hi := hδ i
    dsimp [v]
    omega
  have hdiff : ∀ i, δ i = u i - v i := by
    intro i
    dsimp [u, v]
    omega
  have hpos : (I \ (fun k => k + u) '' I).ncard ≤ (O \ I).ncard := by
    have hcard : I.ncard ≤ ((fun k => k + u) '' I).ncard := by
      rw [Set.ncard_image_of_injective I (fun _ _ h => add_right_cancel h)]
    have hle := (Set.ncard_le_ncard_iff_ncard_sdiff_le_ncard_sdiff hI (hI.image _)).mp hcard
    exact hle.trans (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (hshift u hu)) hO.sdiff)
  have hneg : (((fun k => k + v) '' I) \ I).ncard ≤ (O \ I).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (hshift v hv)) hO.sdiff
  have hmap : ∀ k ∈ I \ (fun k => k + δ) '' I,
      k + v ∈ (((fun k => k + v) '' I) \ I) ∪ (I \ (fun k => k + u) '' I) := by
    intro k hk
    by_cases hkv : k + v ∈ I
    · right
      refine ⟨hkv, ?_⟩
      rintro ⟨l, hl, hlk⟩
      apply hk.2
      refine ⟨l, hl, ?_⟩
      funext i
      have hi := congr_fun hlk i
      have hd := hdiff i
      change l i + δ i = k i
      change l i + u i = k i + v i at hi
      omega
    · exact Or.inl ⟨⟨k, hk.1, rfl⟩, hkv⟩
  calc (I \ (fun k => k + δ) '' I).ncard
      ≤ ((((fun k => k + v) '' I) \ I) ∪ (I \ (fun k => k + u) '' I)).ncard :=
        Set.ncard_le_ncard_of_injOn (fun k => k + v) hmap
          (fun _ _ _ _ h => add_right_cancel h)
          (((hI.image _).sdiff).union hI.sdiff)
    _ ≤ (((fun k => k + v) '' I) \ I).ncard + (I \ (fun k => k + u) '' I).ncard :=
      Set.ncard_union_le _ _
    _ ≤ 2 * (O \ I).ncard := by omega

private def neighbors (d : ℕ) : Set (Fin d → ℤ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-1) 1)

private theorem neighbors_finite (d : ℕ) : (neighbors d).Finite :=
  Set.Finite.pi (fun _ => Set.finite_Icc _ _)

private theorem nearby_indices (d : ℕ) (a : ℝ) (ha : 0 < a)
    (k l : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ halfOpenCube d a k) (hy : y ∈ halfOpenCube d a l)
    (hxy : dist x y < a) : k - l ∈ neighbors d := by
  simp only [neighbors, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have hcoord : dist (x i) (y i) < a := (PiLp.dist_apply_le x y i).trans_lt hxy
  rw [Real.dist_eq, abs_lt] at hcoord
  have hxi := hx i
  have hyi := hy i
  have hki : (k i : ℝ) < (l i : ℝ) + 2 := by nlinarith
  have hli : (l i : ℝ) < (k i : ℝ) + 2 := by nlinarith
  have hki' : k i < l i + 2 := by exact_mod_cast hki
  have hli' : l i < k i + 2 := by exact_mod_cast hli
  change -1 ≤ k i - l i ∧ k i - l i ≤ 1
  omega

private theorem collar_cover (d : ℕ) (r a : ℝ) (hr : 0 < r) (hra : r < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (I O : Set (Fin d → ℤ))
    (hI : I = {k | halfOpenCube d a k ⊆ Λ})
    (hO : O = {k | (halfOpenCube d a k ∩ closure Λ).Nonempty}) :
    boundaryCollar d r Λ ⊆ ⋃ k ∈ Set.image2 (fun δ k => k + δ) (neighbors d)
      ((O \ I) ∪ ⋃ δ ∈ neighbors d, I \ (fun k => k + δ) '' I), halfOpenCube d a k := by
  intro x hx
  rw [boundaryCollar, isClosed_frontier.cthickening_eq_biUnion_closedBall hr.le] at hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hyΛ, hxy⟩ := Set.mem_iUnion.mp hy
  have hdist : dist x y ≤ r := hxy
  have hycomp : y ∈ closure Λᶜ := by
    have hy' := hyΛ
    rw [frontier_eq_closure_inter_closure] at hy'
    exact hy'.2
  obtain ⟨z, hzΛ, hyz⟩ := Metric.mem_closure_iff.mp hycomp r hr
  obtain ⟨k, hxk⟩ := halfOpenCube_cover d a (hr.trans hra) x
  obtain ⟨j, hyj⟩ := halfOpenCube_cover d a (hr.trans hra) y
  obtain ⟨l, hzl⟩ := halfOpenCube_cover d a (hr.trans hra) z
  have hkj := nearby_indices d a (hr.trans hra) k j x y hxk hyj (hdist.trans_lt hra)
  have hjl := nearby_indices d a (hr.trans hra) j l y z hyj hzl (hyz.trans hra)
  have hjO : j ∈ O := by
    rw [hO]
    exact ⟨y, hyj, frontier_subset_closure hyΛ⟩
  have hlI : l ∉ I := by
    rw [hI]
    exact fun h => hzΛ (h hzl)
  have hj : j ∈ (O \ I) ∪ ⋃ δ ∈ neighbors d, I \ (fun k => k + δ) '' I := by
    by_cases hjI : j ∈ I
    · right
      apply Set.mem_iUnion.mpr ⟨j - l, ?_⟩
      apply Set.mem_iUnion.mpr ⟨hjl, ?_⟩
      refine ⟨hjI, ?_⟩
      rintro ⟨m, hm, hmj⟩
      apply hlI
      have hml : m = l := by
        funext i
        have hi := congr_fun hmj i
        change m i + (j i - l i) = j i at hi
        omega
      exact hml ▸ hm
    · exact Or.inl ⟨hjO, hjI⟩
  apply Set.mem_iUnion.mpr ⟨k, ?_⟩
  apply Set.mem_iUnion.mpr ⟨?_, hxk⟩
  refine ⟨k - j, hkj, j, hj, ?_⟩
  exact add_sub_cancel _ _

private theorem collar_cubeCount_le (d : ℕ) (I O : Set (Fin d → ℤ))
    (hI : I.Finite) (hO : O.Finite)
    (hshift : ∀ u : Fin d → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
      (fun k => k + u) '' I ⊆ O) :
    let S := Set.image2 (fun δ k => k + δ) (neighbors d)
      ((O \ I) ∪ ⋃ δ ∈ neighbors d, I \ (fun k => k + δ) '' I)
    S.Finite ∧ S.ncard ≤ ((neighbors d).ncard * (1 + 2 * (neighbors d).ncard)) *
      (O \ I).ncard := by
  classical
  let D := neighbors d
  have hD : D.Finite := neighbors_finite d
  let : Fintype D := hD.fintype
  let J := ⋃ δ ∈ D, I \ (fun k => k + δ) '' I
  have hJ_eq : J = ⋃ δ : D, I \ (fun k => k + (δ : Fin d → ℤ)) '' I := by
    ext k
    simp [J]
  have hJ : J.Finite := by
    rw [hJ_eq]
    exact Set.finite_iUnion fun _ => hI.sdiff
  have hJcard : J.ncard ≤ D.ncard * (2 * (O \ I).ncard) := by
    rw [hJ_eq]
    calc (⋃ δ : D, I \ (fun k => k + (δ : Fin d → ℤ)) '' I).ncard
        ≤ ∑ δ : D, (I \ (fun k => k + (δ : Fin d → ℤ)) '' I).ncard :=
          Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _ : D, 2 * (O \ I).ncard := by
        apply Finset.sum_le_sum
        intro δ _
        apply shifted_inner_count d I O hI hO hshift δ
        simpa only [D, neighbors, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
          using δ.property
      _ = D.ncard * (2 * (O \ I).ncard) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.cast_id]
  have hT : ((O \ I) ∪ J).Finite := hO.sdiff.union hJ
  refine ⟨hD.image2 (fun δ k => k + δ) hT, ?_⟩
  calc (Set.image2 (fun δ k => k + δ) D ((O \ I) ∪ J)).ncard
      ≤ D.ncard * ((O \ I) ∪ J).ncard := Set.ncard_image2_le hD hT
    _ ≤ D.ncard * ((O \ I).ncard + J.ncard) :=
      Nat.mul_le_mul_left _ (Set.ncard_union_le _ _)
    _ ≤ D.ncard * ((O \ I).ncard + D.ncard * (2 * (O \ I).ncard)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hJcard _)
    _ = (D.ncard * (1 + 2 * D.ncard)) * (O \ I).ncard := by ring

private theorem collar_volume_le (d : ℕ) (r a : ℝ) (hr : 0 < r) (hra : r < a)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hbound : Bornology.IsBounded Λ) :
    (volume (boundaryCollar d r Λ)).toReal ≤
      (((neighbors d).ncard * (1 + 2 * (neighbors d).ncard) : ℕ) : ℝ) *
        (a ^ d * ((outerCubeCount d a Λ - innerCubeCount d a Λ : ℕ) : ℝ)) := by
  classical
  have ha := hr.trans hra
  let I := {k : Fin d → ℤ | halfOpenCube d a k ⊆ Λ}
  let O := {k : Fin d → ℤ | (halfOpenCube d a k ∩ closure Λ).Nonempty}
  have hO : O.Finite := finite_outerCubeIndices d a ha Λ hbound
  have hI : I.Finite := hO.subset (innerCubeIndices_subset_outer d a ha Λ)
  have hshift : ∀ u : Fin d → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
      (fun k => k + u) '' I ⊆ O := by
    intro u hu k hk
    obtain ⟨l, hl, rfl⟩ := hk
    exact shifted_innerCube_outer d a ha Λ u hu l hl
  let S := Set.image2 (fun δ k => k + δ) (neighbors d)
    ((O \ I) ∪ ⋃ δ ∈ neighbors d, I \ (fun k => k + δ) '' I)
  obtain ⟨hS, hScard⟩ := collar_cubeCount_le d I O hI hO hshift
  have hcover : boundaryCollar d r Λ ⊆ ⋃ k ∈ hS.toFinset, halfOpenCube d a k := by
    simpa only [Set.Finite.mem_toFinset] using collar_cover d r a hr hra Λ I O rfl rfl
  have hU : volume (⋃ k ∈ hS.toFinset, halfOpenCube d a k) ≠ ⊤ := by
    rw [cubeUnion_volume d a ha S hS]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hvol := ENNReal.toReal_mono hU (measure_mono hcover)
  rw [cubeUnion_volume d a ha S hS] at hvol
  have hreal : (S.ncard : ℝ) ≤
      (((neighbors d).ncard * (1 + 2 * (neighbors d).ncard) : ℕ) : ℝ) *
        ((O \ I).ncard : ℝ) := by exact_mod_cast hScard
  have hmul := mul_le_mul_of_nonneg_right hreal (pow_nonneg ha.le d)
  calc (volume (boundaryCollar d r Λ)).toReal
      ≤ (S.ncard : ℝ) * a ^ d := by
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal ha.le] using hvol
    _ ≤ (((neighbors d).ncard * (1 + 2 * (neighbors d).ncard) : ℕ) : ℝ) *
        (a ^ d * ((O \ I).ncard : ℝ)) := by nlinarith [hmul]
    _ = _ := by rw [boundaryCubeCount_eq d a ha Λ hbound]

/-- Van Hove convergence of bounded domains, equivalently via boundary collars.
For `d ≥ 1` and a sequence of bounded Lebesgue-measurable sets of positive volume
in `ℝ^d` (Lebesgue-measurable as `NullMeasurableSet` with respect to `volume`),
convergence to infinity in the sense of Van Hove — diverging volume with vanishing
relative boundary layer for every cube side `a > 0` — holds if and only if the volume
diverges and the relative volume of every fixed-width collar `∂_r Λ_n` vanishes.
Sequences are indexed from `0`; the limits are unaffected. Volumes in ratios are
real-valued via `ENNReal.toReal`.

Sources: D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969,
Chapter 2, Definition 2.1.1, https://doi.org/10.1142/4090; M. E. Fisher, "The free
energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17
(1964), 377–410, §2, https://doi.org/10.1007/BF00250473. -/
public theorem vanHove_convergence_equivalence
    (d : ℕ) [NeZero d] (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hbound : ∀ n, Bornology.IsBounded (Λ n))
    (hmeas : ∀ n, NullMeasurableSet (Λ n) volume)
    (hpos : ∀ n, 0 < volume (Λ n)) :
    vanHoveConvergence d Λ ↔ vanHoveCollarCriterion d Λ
    := by
  constructor
  · intro h
    refine ⟨h.2.2.2.1, ?_⟩
    intro r hr
    let a := r + 1
    have ha : 0 < a := by dsimp [a]; linarith
    have hra : r < a := by dsimp [a]; linarith
    let K : ℝ := (((neighbors d).ncard * (1 + 2 * (neighbors d).ncard) : ℕ) : ℝ)
    have hlim := (h.2.2.2.2 a ha).const_mul K
    have hupper : ∀ n, (volume (boundaryCollar d r (Λ n))).toReal /
        (volume (Λ n)).toReal ≤ K *
          (a ^ d * ((outerCubeCount d a (Λ n) - innerCubeCount d a (Λ n) : ℕ) : ℝ) /
            (volume (Λ n)).toReal) := by
      intro n
      calc (volume (boundaryCollar d r (Λ n))).toReal / (volume (Λ n)).toReal
          ≤ (K * (a ^ d *
              ((outerCubeCount d a (Λ n) - innerCubeCount d a (Λ n) : ℕ) : ℝ))) /
                (volume (Λ n)).toReal :=
            div_le_div_of_nonneg_right (collar_volume_le d r a hr hra (Λ n) (hbound n))
              ENNReal.toReal_nonneg
        _ = _ := mul_div_assoc _ _ _
    exact squeeze_zero (fun n => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      hupper (by simpa only [mul_zero] using hlim)
  · exact collar_implies_vanHove d Λ hbound hmeas hpos

end WantedExt.StatisticalMechanics
