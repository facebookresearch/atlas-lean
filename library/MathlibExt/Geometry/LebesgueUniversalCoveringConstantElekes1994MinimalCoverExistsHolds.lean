/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LebesgueUniversalCoveringConstant
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Topology.MetricSpace.Closeds
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import MathlibExt.Geometry.LebesgueUniversalCoveringHansen

/-!
# Existence of a minimal universal convex cover

This module defines the statement `elekes1994MinimalCoverExists`, that some universal convex
cover has area equal to Lebesgue's universal covering constant, and proves it as
`elekes1994MinimalCoverExists_holds`.

## Proof

The constant is finite by Hansen's upper bound, so there are universal convex covers $\Omega_n$
of area less than the constant plus $1/(n+1)$. Each contains a closed disk of radius $1/2$;
translate it so that this disk is centred at the origin. A point $p$ of such a cover spans,
with two antipodal points of the disk, a triangle of area $\lvert p_1 \rvert / 2$ or
$\lvert p_2 \rvert / 2$, so all the covers lie in one closed ball. Their closures are compact
universal convex covers of no larger area, since the frontier of a convex set is Lebesgue-null.

The nonempty compact subsets of a closed ball form a compact space for the Hausdorff distance
(the Blaschke selection theorem, in the form used here), so a subsequence converges to a
nonempty compact set $L$. A Hausdorff limit of convex sets is convex. For a nonempty convex set
$K$ of diameter $1$, the isometries placing $K$ in the covers are $x \mapsto A_n x + b_n$ with
$A_n$ linear isometries and $b_n$ bounded; a convergent subsequence gives an isometry placing
$K$ in $L$. Finally, a compact convex set containing the closed disk of radius $1/2$ about the
origin contains its closed $\delta$-neighbourhood after scaling by $1 + 2 \delta$, so the area
of $L$ is at most $(1 + 2 \delta_n)^2$ times the area of the $n$-th cover, where $\delta_n \to 0$
is the Hausdorff distance. Hence the area of $L$ is at most the constant, and it is at least the
constant because $L$ is a universal convex cover.

## References

* György Elekes, Generalized breadths, circular Cantor sets, and the least area UCC, Discrete
  Comput. Geom. 12 (1994), 439–449, DOI 10.1007/BF02574391.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace Pointwise

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

/-! ## Homotheties -/

/-- If a convex set contains the closed disk of radius `r > 0` about the origin, then moving one
of its points by at most `δ ≥ 0` lands in the set scaled by `1 + δ / r`. -/
private theorem add_mem_smul {Ω : Set Plane} (hΩ : Convex ℝ Ω) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hball : closedBall (0 : Plane) r ⊆ Ω) {k v : Plane} (hk : k ∈ Ω)
    (hv : ‖v‖ ≤ δ) : k + v ∈ (1 + δ / r) • Ω := by
  rcases hδ.eq_or_lt with rfl | hδ
  · rw [norm_le_zero_iff.1 hv, add_zero, zero_div, add_zero, one_smul]
    exact hk
  have hw : (r / δ) • v ∈ Ω := hball (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc r / δ * ‖v‖ ≤ r / δ * δ := by gcongr
      _ = r := by field_simp)
  have hlam : 0 < 1 + δ / r := by positivity
  refine ⟨(1 / (1 + δ / r)) • k + ((δ / r) / (1 + δ / r)) • ((r / δ) • v),
    hΩ hk hw (by positivity) (by positivity) (by field_simp), ?_⟩
  simp only [smul_add, smul_smul]
  match_scalars <;> field_simp

/-- A compact convex set containing the closed disk of radius `1 / 2` about the origin contains
its closed `δ`-neighbourhood after scaling by `1 + 2 * δ`. -/
private theorem cthickening_subset_smul {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ K) {δ : ℝ} (hδ : 0 ≤ δ) :
    cthickening δ K ⊆ (1 + 2 * δ) • K := by
  rw [hK.cthickening_eq_biUnion_closedBall hδ]
  intro z hz
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hz
  obtain ⟨k, hk, hz⟩ := hz
  have h := add_mem_smul hconv (by norm_num : (0 : ℝ) < 1 / 2) hδ hball hk (v := z - k)
    (by rwa [dist_eq_norm] at hz)
  rwa [add_sub_cancel, show δ / (1 / 2) = 2 * δ by ring] at h

/-- Scaling a planar set by `t` multiplies its area by `t ^ 2`. -/
private theorem planarArea_smul (t : ℝ) (S : Set Plane) :
    planarArea (t • S) = ENNReal.ofReal (|t| ^ 2) * planarArea S := by
  rw [planarArea, planarArea, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]

/-! ## Bounded normalization -/

/-- The closed disk of radius `1 / 2` about the origin is a nonempty convex set of diameter `1`. -/
private theorem isUnitDiameterConvexSet_closedBall_half :
    IsUnitDiameterConvexSet (closedBall (0 : Plane) (1 / 2)) := by
  refine ⟨nonempty_closedBall.2 (by norm_num), convex_closedBall _ _, ?_⟩
  rw [diam_closedBall_eq _ (by norm_num)]
  norm_num

/-- The triangle spanned by a point of a convex set and two points of a closed disk of radius
`1 / 2` inside it has area at most any bound on the area of the set. -/
private theorem triangle_bound {Ω : Set Plane} (hΩ : Convex ℝ Ω)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : planarArea Ω ≤ ENNReal.ofReal M) {a b p : Plane} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2)
    (hp : p ∈ Ω) :
    |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / 2 ≤ M := by
  rw [← toReal_volume_convexHull_triangle]
  apply ENNReal.toReal_le_of_le_ofReal hM0
  refine le_trans (measure_mono (convexHull_min ?_ hΩ)) hM
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨hball (mem_closedBall_zero_iff.2 ha), hball (mem_closedBall_zero_iff.2 hb), hp⟩

/-- A point with coordinates `x, y` and `x ^ 2 + y ^ 2 ≤ 1 / 4` has norm at most `1 / 2`. -/
private theorem norm_pt_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 4) : ‖!₂[x, y]‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simpa [Fin.sum_univ_two] using h.trans_eq (by norm_num)

/-- A convex set of area at most `M` containing the closed disk of radius `1 / 2` about the
origin lies in the closed ball of radius `3 * M` about the origin. -/
private theorem norm_le_of_mem {Ω : Set Plane} (hΩ : Convex ℝ Ω)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : planarArea Ω ≤ ENNReal.ofReal M) {p : Plane} (hp : p ∈ Ω) : ‖p‖ ≤ 3 * M := by
  have h1 := triangle_bound hΩ hball hM0 hM (a := !₂[1 / 2, 0]) (b := !₂[-1 / 2, 0])
    (norm_pt_le (by norm_num)) (norm_pt_le (by norm_num)) hp
  have h0 := triangle_bound hΩ hball hM0 hM (a := !₂[0, 1 / 2]) (b := !₂[0, -1 / 2])
    (norm_pt_le (by norm_num)) (norm_pt_le (by norm_num)) hp
  norm_num at h0 h1
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have e0 := abs_le.1 (show |p 0| ≤ 2 * M by linarith)
  have e1 := abs_le.1 (show |p 1| ≤ 2 * M by linarith)
  nlinarith [norm_nonneg p]

/-- A universal convex cover of area at most `M` has a translate whose closure is a compact
universal convex cover containing the closed disk of radius `1 / 2` about the origin, contained
in the closed ball of radius `3 * M` about the origin, and of no larger area. -/
private theorem exists_compact_cover {Ω : Set Plane} (hΩ : IsUniversalConvexCover Ω) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : planarArea Ω ≤ ENNReal.ofReal M) :
    ∃ K : Set Plane, IsUniversalConvexCover K ∧ IsCompact K ∧ Convex ℝ K ∧
      closedBall (0 : Plane) (1 / 2) ⊆ K ∧ K ⊆ closedBall 0 (3 * M) ∧
      planarArea K ≤ planarArea Ω := by
  obtain ⟨e, he⟩ := hΩ.2.2 _ isUnitDiameterConvexSet_closedBall_half
  rw [IsometryEquiv.image_closedBall] at he
  set x := e 0
  set Ω' := (fun y => x + y) ⁻¹' Ω
  have hconv : Convex ℝ Ω' := hΩ.2.1.translate_preimage_right x
  have hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω' := fun y hy =>
    he (by simpa [dist_eq_norm] using hy)
  have harea : planarArea Ω' = planarArea Ω := measure_preimage_add volume x Ω
  have hbdd : Ω' ⊆ closedBall 0 (3 * M) := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_le_of_mem hconv hball hM0 (harea ▸ hM) hp)
  refine ⟨closure Ω', ⟨(nonempty_closedBall.2 (by norm_num)).mono (hball.trans subset_closure),
    hconv.closure, fun S hS => ?_⟩, isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closedBall.subset (closure_minimal hbdd isClosed_closedBall)), hconv.closure,
    hball.trans subset_closure, closure_minimal hbdd isClosed_closedBall, ?_⟩
  · obtain ⟨f, hf⟩ := hΩ.2.2 S hS
    refine ⟨f.trans (IsometryEquiv.addLeft (-x)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    apply subset_closure
    change x + (-x + f s) ∈ Ω
    rw [add_neg_cancel_left]
    exact hf ⟨s, hs, rfl⟩
  · rw [← harea, planarArea, planarArea, closure_eq_interior_union_frontier]
    calc volume (interior Ω' ∪ frontier Ω') ≤ volume (Ω' ∪ frontier Ω') :=
          measure_mono (union_subset_union_left _ interior_subset)
      _ ≤ volume Ω' + volume (frontier Ω') := measure_union_le _ _
      _ = volume Ω' := by rw [hconv.addHaar_frontier (μ := volume), add_zero]

/-! ## Hausdorff limits -/

/-- A continuous linear map preserving norms, followed by a translation, is an isometry of the
plane onto itself. -/
private theorem exists_isometryEquiv_apply {A : Plane →L[ℝ] Plane} (hA : ∀ x, ‖A x‖ = ‖x‖)
    (b : Plane) : ∃ f : Plane ≃ᵢ Plane, ∀ x, f x = A x + b :=
  ⟨((⟨A.toLinearMap, hA⟩ : Plane →ₗᵢ[ℝ] Plane).toLinearIsometryEquiv rfl).toIsometryEquiv.trans
    (IsometryEquiv.addRight b), fun _ => rfl⟩

/-- If every point of `K n` lies within `δ n` of the closed set `L`, and `z` lies within `ε n` of
a point of `K n`, where `δ n` and `ε n` tend to `0`, then `z ∈ L`. -/
private theorem mem_of_forall_dist_le {L : Set Plane} (hL : IsClosed L) (hLne : L.Nonempty)
    {K : ℕ → Set Plane} {δ ε : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) (hKL : ∀ n, ∀ w ∈ K n, infDist w L ≤ δ n) {z : Plane}
    (hz : ∀ n, ∃ w ∈ K n, dist z w ≤ ε n) : z ∈ L := by
  have h : infDist z L ≤ 0 := by
    refine ge_of_tendsto' (by simpa using hε.add hδ) fun n => ?_
    obtain ⟨w, hw, hzw⟩ := hz n
    linarith [infDist_le_infDist_add_dist (x := z) (y := w) (s := L), hKL n w hw]
  exact (hL.mem_iff_infDist_zero hLne).2 (le_antisymm h infDist_nonneg)

/-- **Selection of a limit cover.** A sequence of compact universal convex covers in a fixed
closed ball has a subsequence converging in the Hausdorff distance to a universal convex
cover `L`; `L` lies in the closed `δ n`-neighbourhood of the `n`-th term of the subsequence,
where `δ n` tends to `0`. -/
private theorem exists_limit_cover {R : ℝ} (K : ℕ → Set Plane)
    (hK : ∀ n, IsUniversalConvexCover (K n)) (hc : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ closedBall 0 R) :
    ∃ L : Set Plane, IsUniversalConvexCover L ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        ∀ n, L ⊆ cthickening (δ n) (K (φ n)) := by
  have : CompactSpace (closedBall (0 : Plane) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  have hemb := (isClosed_closedBall (x := (0 : Plane)) (ε := R)).isClosedEmbedding_subtypeVal
  let K' : ℕ → NonemptyCompacts (closedBall (0 : Plane) R) := fun n =>
    ⟨⟨(↑) ⁻¹' K n, hemb.isCompact_preimage (hc n)⟩, by
      obtain ⟨x, hx⟩ := (hK n).1
      exact ⟨⟨x, hsub n hx⟩, hx⟩⟩
  have hK' : ∀ n, ((↑) : closedBall (0 : Plane) R → Plane) '' (K' n : Set _) = K n := fun n => by
    change Subtype.val '' (Subtype.val ⁻¹' K n) = K n
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub n)]
  obtain ⟨L', -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := K') fun n => mem_univ _
  set L : Set Plane := (↑) '' (L' : Set (closedBall (0 : Plane) R))
  have hLc : IsCompact L := L'.isCompact.image continuous_subtype_val
  have hLne : L.Nonempty := L'.nonempty.image _
  set δ : ℕ → ℝ := fun n => hausdorffDist (K (φ n)) L
  have hδeq : ∀ n, δ n = dist (K' (φ n)) L' := fun n => by
    simp only [δ, L, TopologicalSpace.NonemptyCompacts.dist_eq, ← hK']
    exact hausdorffDist_image isometry_subtype_coe
  have hδ : Tendsto δ atTop (𝓝 0) := by
    rw [show δ = fun n => dist (K' (φ n)) L' from funext hδeq]
    exact tendsto_iff_dist_tendsto_zero.1 hlim
  have hfin : ∀ n, hausdorffEDist (K n) L ≠ ⊤ := fun n =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hK n).1 hLne (hc n).isBounded hLc.isBounded
  have hKL : ∀ n, ∀ w ∈ K (φ n), infDist w L ≤ δ n := fun n w hw =>
    infDist_le_hausdorffDist_of_mem hw (hfin _)
  have hclose : ∀ n, ∀ x ∈ L, ∃ y ∈ K (φ n), dist x y < δ n + 1 / (n + 1) := fun n x hx =>
    exists_dist_lt_of_hausdorffDist_lt hx (by rw [hausdorffDist_comm]; simp only [δ]; linarith [
      (by positivity : (0 : ℝ) < 1 / (n + 1))]) (by rw [hausdorffEDist_comm]; exact hfin _)
  have hε : Tendsto (fun n : ℕ => δ n + 1 / (n + 1)) atTop (𝓝 0) := by
    simpa using hδ.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨L, ⟨hLne, ?_, ?_⟩, φ, hφ, δ, fun n => hausdorffDist_nonneg, hδ, fun n z hz => ?_⟩
  · intro x hx y hy a b ha hb hab
    refine mem_of_forall_dist_le hLc.isClosed hLne hδ hε hKL fun n => ?_
    obtain ⟨x', hx', hxx'⟩ := hclose n x hx
    obtain ⟨y', hy', hyy'⟩ := hclose n y hy
    refine ⟨a • x' + b • y', (hK (φ n)).2.1 hx' hy' ha hb hab, ?_⟩
    rw [dist_eq_norm, show a • x + b • y - (a • x' + b • y') = a • (x - x') + b • (y - y') by
      simp only [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← dist_eq_norm,
      ← dist_eq_norm]
    calc a * dist x x' + b * dist y y' ≤ a * (δ n + 1 / (n + 1)) + b * (δ n + 1 / (n + 1)) := by
          gcongr
      _ = δ n + 1 / (n + 1) := by rw [← add_mul, hab, one_mul]
  · intro S hS
    obtain ⟨s₀, hs₀⟩ := hS.1
    choose e he using fun n => (hK (φ n)).2.2 S hS
    obtain ⟨T, hTe, hTn⟩ : ∃ T : ℕ → (Plane →L[ℝ] Plane),
        (∀ n x, e n x = T n x + e n 0) ∧ ∀ n x, ‖T n x‖ = ‖x‖ :=
      ⟨fun n => ((e n).toRealLinearIsometryEquiv : Plane →L[ℝ] Plane), fun n x => by simp,
        fun n x => by simp [← dist_eq_norm, (e n).dist_eq]⟩
    let C : Set (Plane →L[ℝ] Plane) := {A | ∀ x, ‖A x‖ = ‖x‖}
    have hCc : IsCompact C := by
      refine isCompact_of_isClosed_isBounded ?_ ?_
      · simp only [C, ofPred_forall]
        exact isClosed_iInter fun x => isClosed_eq (continuous_norm.comp
          (continuous_eval_const x)) continuous_const
      · refine (isBounded_closedBall (x := (0 : Plane →L[ℝ] Plane)) (r := 1)).subset ?_
        intro A hA
        rw [mem_closedBall_zero_iff]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          rw [hA x, one_mul]
    have hmem : ∀ n, (T n, e n 0) ∈ C ×ˢ closedBall (0 : Plane) (R + ‖s₀‖) := fun n => by
      refine ⟨hTn n, ?_⟩
      have h1 : e n s₀ ∈ closedBall (0 : Plane) R := hsub _ (he n ⟨s₀, hs₀, rfl⟩)
      have h2 : dist (e n 0) (e n s₀) = ‖s₀‖ := by
        rw [(e n).dist_eq, dist_comm, dist_zero_right]
      rw [mem_closedBall_zero_iff] at h1 ⊢
      calc ‖e n 0‖ ≤ ‖e n s₀‖ + dist (e n 0) (e n s₀) := by
            rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
        _ ≤ R + ‖s₀‖ := by rw [h2]; linarith
    obtain ⟨⟨A, b⟩, ⟨hA, -⟩, ψ, hψ, hlim'⟩ := (hCc.prod (isCompact_closedBall _ _)).tendsto_subseq
      hmem
    obtain ⟨f, hf⟩ := exists_isometryEquiv_apply hA b
    refine ⟨f, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hf]
    have hconv : Tendsto (fun n => e (ψ n) s) atTop (𝓝 (A s + b)) := by
      rw [show (fun n => e (ψ n) s) = fun n => T (ψ n) s + e (ψ n) 0 from funext fun n => hTe _ _]
      have h1 : Tendsto (fun n => T (ψ n)) atTop (𝓝 A) :=
        (continuous_fst.tendsto (A, b)).comp hlim'
      have h2 : Tendsto (fun n => e (ψ n) 0) atTop (𝓝 b) :=
        (continuous_snd.tendsto (A, b)).comp hlim'
      exact (((continuous_eval_const s).tendsto A).comp h1).add h2
    refine mem_of_forall_dist_le hLc.isClosed hLne (hδ.comp hψ.tendsto_atTop)
      (tendsto_iff_dist_tendsto_zero.1 hconv |>.congr fun n => dist_comm _ _)
      (fun n => hKL (ψ n)) fun n => ⟨e (ψ n) s, he _ ⟨s, hs, rfl⟩, le_rfl⟩
  · rw [mem_cthickening_iff]
    calc infEDist z (K (φ n)) ≤ hausdorffEDist L (K (φ n)) := infEDist_le_hausdorffEDist_of_mem hz
      _ = hausdorffEDist (K (φ n)) L := hausdorffEDist_comm
      _ = ENNReal.ofReal (δ n) := (ENNReal.ofReal_toReal (hfin _)).symm

@[expose] public noncomputable section

/-- **Statement of the existence of a minimal universal convex cover.** This proposition states
that some nonempty convex set $\Omega$ in the Euclidean plane $\mathbb{R}^2$ is a universal convex
cover, that is, for every nonempty convex set $K \subseteq \mathbb{R}^2$ of diameter $1$ some
isometry $e$ of the plane onto itself satisfies $e(K) \subseteq \Omega$, and that the area (planar
Lebesgue measure) of $\Omega$ equals the Lebesgue universal covering constant, the infimum of the
areas of all universal convex covers.

The existence of such a cover follows from the Blaschke selection theorem. -/
def elekes1994MinimalCoverExists : Prop :=
  ∃ Ω : Set Plane,
    IsUniversalConvexCover Ω ∧
      planarArea Ω = lebesgueUniversalCoveringConstant

/-- **Existence of a minimal universal cover.** There is a universal convex cover $\Omega$ (a
nonempty convex planar set containing a congruent copy of every nonempty convex planar set of
diameter $1$) whose Lebesgue area equals the Lebesgue universal covering constant, the infimum of
the areas of all universal convex covers.

Source: Elekes, Generalized breadths, circular Cantor sets, and the least area UCC (1994). -/
public theorem elekes1994MinimalCoverExists_holds : elekes1994MinimalCoverExists := by
  set c := lebesgueUniversalCoveringConstant
  have hc : c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hansen1992CorrectedBBG2015UpperBound_holds
  have hseq : ∀ n : ℕ, ∃ Ω, IsUniversalConvexCover Ω ∧
      planarArea Ω < c + ENNReal.ofReal (1 / (n + 1)) := fun n => by
    have h : c < c + ENNReal.ofReal (1 / (n + 1)) :=
      ENNReal.lt_add_right hc (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨a, ⟨Ω, hΩ, rfl⟩, ha⟩ := sInf_lt_iff.1 h
    exact ⟨Ω, hΩ, ha⟩
  choose Ω hΩ hΩa using hseq
  have hM0 : 0 ≤ c.toReal + 1 := by positivity
  have hM : ∀ n, planarArea (Ω n) ≤ ENNReal.ofReal (c.toReal + 1) := fun n => by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hc]
    refine (hΩa n).le.trans ?_
    gcongr
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose K hKcov hKc hKconv hKball hKsub hKarea using fun n =>
    exists_compact_cover (hΩ n) hM0 (hM n)
  obtain ⟨L, hL, φ, hφ, δ, hδ0, hδ, hLsub⟩ := exists_limit_cover K hKcov hKc hKsub
  refine ⟨L, hL, le_antisymm ?_ (sInf_le ⟨L, hL, rfl⟩)⟩
  have hbound : ∀ n : ℕ, planarArea L ≤
      ENNReal.ofReal ((1 + 2 * δ n) ^ 2 * (c.toReal + 1 / (n + 1))) := fun n => by
    have hn : (1 : ℝ) / (φ n + 1) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ.id_le n) 1)
    calc planarArea L ≤ planarArea ((1 + 2 * δ n) • K (φ n)) :=
          measure_mono ((hLsub n).trans
            (cthickening_subset_smul (hKc _) (hKconv _) (hKball _) (hδ0 n)))
      _ = ENNReal.ofReal ((1 + 2 * δ n) ^ 2) * planarArea (K (φ n)) := by
          rw [planarArea_smul, abs_of_pos (by linarith [hδ0 n])]
      _ ≤ ENNReal.ofReal ((1 + 2 * δ n) ^ 2) * (c + ENNReal.ofReal (1 / (n + 1))) := by
          gcongr
          refine (hKarea _).trans ((hΩa _).le.trans ?_)
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
            (by positivity), ENNReal.ofReal_toReal hc]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + 2 * δ n) ^ 2 * (c.toReal + 1 / (n + 1))))
      atTop (𝓝 c) := by
    conv => enter [3, 1]; rw [← ENNReal.ofReal_toReal hc]
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hc' : Tendsto (fun _ : ℕ => c.toReal) atTop (𝓝 c.toReal) := tendsto_const_nhds
    simpa using ((h1.add (hδ.const_mul 2)).pow 2).mul
      (hc'.add tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ge_of_tendsto' hlim hbound

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
