/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UrysohnsLemma
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Restricting singular cochains to smooth simplices

For a smooth manifold `M` and a commutative ring `R`, restricting singular cochains of `M` with
coefficients in `R` to smooth simplices is a quasi-isomorphism
(`native_continuous_smooth_cochains_quasiIso`).

The proof deforms all singular simplices into smooth ones at once, compatibly with the simplicial
operators. Consider the singular simplices of the path space of `M` whose final end is a smooth
simplex of `M`. Taking initial ends maps them to the singular simplices of `M`, and this map has
the right lifting property with respect to the inclusions `∂Δ[m] ⟶ Δ[m]`
(`smoothEndPaths_lifting`), hence with respect to every monomorphism. Lifting the identity, with
constant paths prescribed on the smooth simplices, gives a homotopy from the identity to a
retraction onto the smooth simplices. So the smooth singular chains are a deformation retract of
the singular chains, and this passes to the linear duals.

The lifting property says that a singular simplex whose faces are deformed into smooth simplices
is itself deformed into a smooth simplex, by a homotopy extending the given ones. It follows from:

* `exists_smooth_end`: the end of a homotopy can be made smooth near a compact set, without
  changing its start or its values over a closed set along which the end is locally the
  restriction of a smooth map. The changes are made in one chart at a time.
* `exists_boundary_extension`: near each point of the boundary of a simplex, a map that extends
  smoothly from every face extends smoothly from the whole boundary.
* `exists_homotopy_extension`: homotopy extension from the boundary of a simplex.

The statement keeps the hypotheses that `M` is Hausdorff and second countable. The proof does not
use them: simplices are compact, so finitely many charts suffice for each of them.
-/

noncomputable section

open CategoryTheory Opposite Set Filter Topology Convexity
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open scoped Manifold ContDiff Simplicial

/-! ### Smooth approximation of the end of a homotopy -/

section Approximation

variable {V E M Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [TopologicalSpace M]

open Classical in
/-- Add a vector field `w` to a map `f`, read in a chart `φ`, wherever `f` lies in the domain of
the chart. -/
private def chartShift (φ : OpenPartialHomeomorph M E) (f : Z → M) (w : Z → E) (z : Z) : M :=
  if f z ∈ φ.source then φ.symm (φ (f z) + w z) else f z

private lemma chartShift_of_mem {φ : OpenPartialHomeomorph M E} {f : Z → M} {w : Z → E} {z : Z}
    (h : f z ∈ φ.source) : chartShift φ f w z = φ.symm (φ (f z) + w z) := ite_eq_left h

private lemma chartShift_of_eq_zero {φ : OpenPartialHomeomorph M E} {f : Z → M} {w : Z → E}
    {z : Z} (h : w z = 0) : chartShift φ f w z = f z := by
  unfold chartShift
  split_ifs with hz
  · rw [h, add_zero, φ.left_inv hz]
  · rfl

private lemma continuous_chartShift [TopologicalSpace Z] {φ : OpenPartialHomeomorph M E}
    {f : Z → M} {w : Z → E} (hf : Continuous f) (hw : Continuous w)
    (hs : ∀ z ∈ tsupport w, f z ∈ φ.source)
    (ht : ∀ z ∈ tsupport w, φ (f z) + w z ∈ φ.target) : Continuous (chartShift φ f w) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport w
  · have h1 : ∀ᶠ y in 𝓝 z, f y ∈ φ.source :=
      hf.continuousAt.eventually_mem (φ.open_source.mem_nhds (hs z hz))
    refine ContinuousAt.congr ?_ (h1.mono fun y hy ↦ (chartShift_of_mem hy).symm)
    refine ContinuousAt.comp (g := φ.symm) (f := fun y ↦ φ (f y) + w y)
      (φ.symm.continuousAt (ht z hz)) ?_
    exact ((φ.continuousAt (hs z hz)).comp hf.continuousAt).add hw.continuousAt
  · refine hf.continuousAt.congr ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with y hy
    exact (chartShift_of_eq_zero (image_eq_zero_of_notMem_tsupport hy)).symm

/-- On a compact set that a map sends into an open part `W` of a chart, a uniform displacement in
the chart stays in `W`. -/
private lemma exists_ball_subset_chart [TopologicalSpace Z] {φ : OpenPartialHomeomorph M E}
    {f : Z → M} (hf : Continuous f) {K : Set Z} (hK : IsCompact K)
    (hKφ : ∀ z ∈ K, f z ∈ φ.source) {W : Set M} (hW : IsOpen W) (hKW : ∀ z ∈ K, f z ∈ W) :
    ∃ ε > 0, ∀ z ∈ K, Metric.ball (φ (f z)) ε ⊆ φ.target ∩ φ.symm ⁻¹' W := by
  obtain ⟨ε, hε, h⟩ := (hK.image_of_continuousOn
    (φ.continuousOn.comp hf.continuousOn hKφ)).exists_thickening_subset_open
      (φ.symm.isOpen_inter_preimage hW) (by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨φ.map_source (hKφ z hz), ?_⟩
        rw [mem_preimage, Function.comp_apply, φ.left_inv (hKφ z hz)]
        exact hKW z hz)
  exact ⟨ε, hε, fun z hz ↦ (Metric.ball_subset_thickening (mem_image_of_mem _ hz) ε).trans h⟩

variable [NormedSpace ℝ E] [ChartedSpace E M]

private lemma contMDiffAt_chartShift {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {f : V → M} {w : V → E} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f x) (hw : ContDiffAt ℝ ∞ w x) (hs : f x ∈ φ.source)
    (ht : φ (f x) + w x ∈ φ.target) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (chartShift φ f w) x := by
  have h1 : ∀ᶠ y in 𝓝 x, f y ∈ φ.source :=
    hf.continuousAt.eventually_mem (φ.open_source.mem_nhds hs)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (h1.mono fun y hy ↦ chartShift_of_mem hy)
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun y ↦ φ (f y) + w y) x :=
    ((contMDiffAt_of_mem_maximalAtlas hφ hs).comp x hf).add hw.contMDiffAt
  exact (contMDiffAt_symm_of_mem_maximalAtlas hφ ht).comp x h2

/-- Over a closed set `C` that a map sends into a chart, the map read in the chart is uniformly
close to a smooth one, with the same values on a closed set `S` along which the given map is
locally the restriction of a smooth map. -/
private lemma exists_chart_approx [FiniteDimensional ℝ V] {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {f : V → M} (hf : Continuous f)
    {S C : Set V} (hS : IsClosed S) (hC : IsClosed C) (hfC : ∀ x ∈ C, f x ∈ φ.source)
    (hfS : ∀ a ∈ S, ∃ g : V → M, (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ S → g x = f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → E, ContDiff ℝ ∞ g ∧ (∀ x ∈ C, dist (g x) (φ (f x)) < ε) ∧
      ∀ x ∈ C, x ∈ S → g x = φ (f x) := by
  let t : V → Set E := fun x ↦
    {y | (x ∈ C → dist y (φ (f x)) < ε) ∧ (x ∈ C → x ∈ S → y = φ (f x))}
  have ht (x) : Convex ℝ (t x) := (convex_ball (φ (f x)) ε).setOfPred_const_imp.inter
    (convex_singleton _).setOfPred_const_imp.setOfPred_const_imp
  suffices ∀ x, ∃ U ∈ 𝓝 x, ∃ g : V → E, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y by
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V) (n := ⊤) ht this
    exact ⟨g, g.contMDiff.contDiff, fun x ↦ (hg x).1, fun x ↦ (hg x).2⟩
  intro x
  by_cases hx : x ∈ C
  · have hφx : ContinuousAt (fun y ↦ φ (f y)) x :=
      (φ.continuousAt (hfC x hx)).comp hf.continuousAt
    by_cases hxS : x ∈ S
    · obtain ⟨g, hg, hgf⟩ := hfS x hxS
      have hgx : g x = f x := hgf.self_of_nhds hxS
      have hgc : ContinuousAt g x := hg.self_of_nhds.continuousAt
      have hs : g x ∈ φ.source := hgx ▸ hfC x hx
      have h1 : ∀ᶠ y in 𝓝 x, dist (φ (g y)) (φ (f y)) < ε := by
        have : ContinuousAt (fun y ↦ dist (φ (g y)) (φ (f y))) x :=
          ((φ.continuousAt hs).comp hgc).dist hφx
        refine this.eventually_lt continuousAt_const ?_
        simpa [hgx] using hε
      refine ⟨_, inter_mem (hg.and (hgc.eventually_mem (φ.open_source.mem_nhds hs)))
        (inter_mem h1 hgf), fun y ↦ φ (g y), fun y hy ↦ ?_, fun y hy ↦ ⟨fun _ ↦ hy.2.1,
          fun _ h ↦ congrArg φ (hy.2.2 h)⟩⟩
      exact ((contMDiffAt_of_mem_maximalAtlas hφ hy.1.2).comp y hy.1.1).contMDiffWithinAt
    · refine ⟨_, inter_mem (hS.isOpen_compl.mem_nhds hxS)
        (hφx.eventually_mem (Metric.ball_mem_nhds _ hε)), fun _ ↦ φ (f x), contMDiffOn_const,
        fun y hy ↦ ⟨fun _ ↦ ?_, fun _ h ↦ absurd h hy.1⟩⟩
      rw [dist_comm]
      exact hy.2
  · exact ⟨_, hC.isOpen_compl.mem_nhds hx, fun _ ↦ 0, contMDiffOn_const,
      fun y hy ↦ ⟨fun h ↦ absurd h hy, fun h ↦ absurd h hy⟩⟩

/-- One step of the approximation: within one chart, the end of a homotopy is made smooth near a
closed set `L`. This keeps the start of the homotopy, its values over `S`, finitely many open
conditions on the end over compact sets, and the smoothness of the end wherever it was smooth. -/
private lemma exists_smooth_step [FiniteDimensional ℝ V] {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {H : V × unitInterval → M}
    (hH : Continuous H) {S C L : Set V} (hS : IsClosed S) (hC : IsCompact C) (hL : IsClosed L)
    (hLC : L ⊆ interior C) (hHC : ∀ x ∈ C, H (x, 1) ∈ φ.source)
    (hHS : ∀ a ∈ S, ∃ g : V → M, (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ S → g x = H (x, 1))
    {ι : Type*} [Finite ι] {K : ι → Set V} {W : ι → Set M} (hK : ∀ i, IsCompact (K i))
    (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, ∀ x ∈ K i, H (x, 1) ∈ W i) :
    ∃ H' : V × unitInterval → M, Continuous H' ∧ (∀ x, H' (x, 0) = H (x, 0)) ∧
      (∀ x ∈ S, ∀ t, H' (x, t) = H (x, t)) ∧ (∀ i, ∀ x ∈ K i, H' (x, 1) ∈ W i) ∧
      (∀ x ∈ L, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z ↦ H' (z, 1)) y) ∧
      ∀ x, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z ↦ H (z, 1)) x →
        ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z ↦ H' (z, 1)) x := by
  have hf : Continuous fun x ↦ H (x, 1) := by fun_prop
  -- a smooth cutoff `l` in space
  obtain ⟨l, hl1, hl0, hl⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, V) (n := ⊤)
    hL hLC
  have hlC : tsupport l ⊆ C :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hl0 y h)) hC.isClosed
  -- a continuous cutoff `θ` in time
  obtain ⟨u, v, -, hv, hCu, h1v, huv⟩ := generalized_tube_lemma (s := C)
    (t := ({1} : Set unitInterval)) hC isCompact_singleton (φ.open_source.preimage hH)
    (by rintro ⟨x, t⟩ ⟨hx, rfl⟩; exact hHC x hx)
  obtain ⟨θ, hθv, hθ1, hθ⟩ := exists_tsupport_one_of_isOpen_isClosed (s := v ∩ {0}ᶜ)
    (t := ({1} : Set unitInterval)) (hv.inter isClosed_singleton.isOpen_compl)
    isClosed_closure.isCompact isClosed_singleton
    (by rintro _ rfl; exact ⟨h1v rfl, one_ne_zero⟩)
  replace hθ1 : θ 1 = 1 := hθ1 rfl
  have hθ1' : (1 : unitInterval) ∈ tsupport θ := subset_tsupport θ (by simp [hθ1])
  have hθ0 : θ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hθv h).2 rfl
  have hsrc : ∀ p ∈ C ×ˢ tsupport θ, H p ∈ φ.source := fun p hp ↦
    huv ⟨hCu hp.1, (hθv hp.2).1⟩
  -- the size `ε` of the displacement
  obtain ⟨ε₀, hε₀, hA⟩ := exists_ball_subset_chart hH
    (hC.prod (isClosed_tsupport θ).isCompact) hsrc isOpen_univ fun _ _ ↦ mem_univ _
  choose δ hδ hB using fun i ↦ exists_ball_subset_chart hf (hC.inter_right (hK i).isClosed)
    (fun x hx ↦ hHC x hx.1) (hW i) fun x hx ↦ hKW i x hx.2
  obtain ⟨ε, hεi, hε0, hε⟩ := ((eventually_all.2 fun i ↦ Ioo_mem_nhdsGT (hδ i)).and
    (Ioo_mem_nhdsGT hε₀)).exists
  -- the displacement `w` at the end of the homotopy
  obtain ⟨g, hg, hgf, hgS⟩ := exists_chart_approx hφ hf hS hC.isClosed hHC hHS hε0
  let w : V → E := fun x ↦ l x • (g x - φ (H (x, 1)))
  have hw0 : ∀ x ∉ tsupport l, w x = 0 := fun x hx ↦ by
    simp [w, image_eq_zero_of_notMem_tsupport hx]
  have hwc : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport l
    · exact l.contMDiff.continuous.continuousAt.smul (hg.continuous.continuousAt.sub
        ((φ.continuousAt (hHC x (hlC hx))).comp (f := fun x ↦ H (x, 1)) hf.continuousAt))
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [(isClosed_tsupport l).isOpen_compl.mem_nhds hx] with y hy
      exact (hw0 y hy).symm
  have hwε : ∀ x ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : E, e + s • w x ∈ Metric.ball e ε := by
    intro x hx s hs e
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (hl x).1, ← dist_eq_norm]
    calc s * (l x * dist (g x) (φ (H (x, 1)))) ≤ 1 * (1 * dist (g x) (φ (H (x, 1)))) := by
          gcongr
          · exact mul_nonneg (hl x).1 dist_nonneg
          · exact hs.2
          · exact (hl x).2
      _ < ε := by simpa using hgf x hx
  have hwt : ∀ x ∈ C, φ (H (x, 1)) + w x ∈ φ.target := fun x hx ↦ by
    simpa using (hA (x, 1) ⟨hx, hθ1'⟩ (Metric.ball_subset_ball hε.le
      (hwε x hx 1 (right_mem_Icc.2 zero_le_one) _))).1
  have hwS : ∀ x ∈ S, w x = 0 := fun x hx ↦ by
    by_cases h : x ∈ tsupport l
    · simp [w, hgS x (hlC h) hx]
    · exact hw0 x h
  have hend : ∀ x, chartShift φ H (fun p ↦ θ p.2 • w p.1) (x, 1) =
      chartShift φ (fun x ↦ H (x, 1)) w x := fun x ↦ by
    simp [chartShift, hθ1]
  have hsupp : tsupport (fun p : V × unitInterval ↦ θ p.2 • w p.1) ⊆ C ×ˢ tsupport θ := by
    refine closure_minimal (fun p hp ↦ ?_) (hC.isClosed.prod (isClosed_tsupport θ))
    refine ⟨hlC (by_contra fun h ↦ hp ?_), by_contra fun h ↦ hp ?_⟩
    · simp [hw0 _ h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  refine ⟨chartShift φ H (fun p ↦ θ p.2 • w p.1),
    continuous_chartShift hH (by fun_prop) (fun p hp ↦ hsrc p (hsupp hp)) (fun p hp ↦ ?_),
    fun x ↦ chartShift_of_eq_zero (by simp [hθ0]),
    fun x hx t ↦ chartShift_of_eq_zero (by simp [hwS x hx]),
    fun i x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hA p (hsupp hp) (Metric.ball_subset_ball hε.le
      (hwε p.1 (hsupp hp).1 _ (hθ p.2) _))).1
  · rw [hend]
    by_cases h : x ∈ C
    · rw [chartShift_of_mem (f := fun x ↦ H (x, 1)) (hHC x h)]
      simpa using (hB i x ⟨h, hx⟩ (Metric.ball_subset_ball (hεi i).2.le
        (hwε x h 1 (right_mem_Icc.2 zero_le_one) _))).2
    · rw [chartShift_of_eq_zero (hw0 x fun h' ↦ h (hlC h'))]
      exact hKW i x hx
  · -- near `L` the new end is the smooth approximation `g`
    simp only [hend]
    have hx1 : ∀ᶠ y in 𝓝 x, l y = 1 := mem_nhdsSet_iff_forall.1 hl1 x hx
    filter_upwards [hx1.eventually_nhds, mem_interior_iff_mem_nhds.1 (hLC hx)] with y hy hyC
    have hgt : g y ∈ φ.target := by simpa [w, hy.self_of_nhds] using hwt y hyC
    refine ((contMDiffAt_symm_of_mem_maximalAtlas hφ hgt).comp y
      hg.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hy, hf.continuousAt.eventually_mem (φ.open_source.mem_nhds (hHC y hyC))]
      with z hz hz'
    rw [chartShift_of_mem (f := fun x ↦ H (x, 1)) hz']
    simp [w, hz]
  · simp only [hend]
    by_cases h : x ∈ tsupport l
    · have hs := hHC x (hlC h)
      exact contMDiffAt_chartShift hφ hx (l.contMDiff.contDiff.contDiffAt.smul (hg.contDiffAt.sub
        ((contMDiffAt_of_mem_maximalAtlas hφ hs).comp x hx).contDiffAt)) hs (hwt x (hlC h))
    · refine hx.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport l).isOpen_compl.mem_nhds h] with y hy
      exact chartShift_of_eq_zero (hw0 y hy)

/-- **Relative smooth approximation of the end of a homotopy.** Suppose that along a closed set
`S` the end of a homotopy is locally the restriction of a smooth map. Then the homotopy can be
changed, keeping its start and its values over `S`, so that its end is smooth near a given compact
set `K`. -/
private theorem exists_smooth_end [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, E) ∞ M]
    {H : V × unitInterval → M} (hH : Continuous H) {S K : Set V} (hS : IsClosed S)
    (hK : IsCompact K)
    (hHS : ∀ a ∈ S, ∃ g : V → M, (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ S → g x = H (x, 1)) :
    ∃ H' : V × unitInterval → M, Continuous H' ∧ (∀ x, H' (x, 0) = H (x, 0)) ∧
      (∀ x ∈ S, ∀ t, H' (x, t) = H (x, t)) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z ↦ H' (z, 1)) y := by
  classical
  have hf : Continuous fun x ↦ H (x, 1) := by fun_prop
  -- cover `K` by finitely many balls whose doubles are mapped into charts
  have hr : ∀ x : V, ∃ r > 0, ∀ y ∈ Metric.closedBall x (2 * r),
      H (y, 1) ∈ (chartAt E (H (x, 1))).source := fun x ↦ by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hf.continuousAt.preimage_mem_nhds
      ((chartAt E (H (x, 1))).open_source.mem_nhds (mem_chart_source E (H (x, 1)))))
    exact ⟨r / 2, half_pos hr, fun y hy ↦ h (by rwa [mul_div_cancel₀ _ two_ne_zero] at hy)⟩
  choose r hr hrs using hr
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x))
    fun x _ ↦ Metric.ball_mem_nhds x (hr x)
  -- treat the balls one after the other
  suffices ∀ T' ⊆ T, ∃ H' : V × unitInterval → M, Continuous H' ∧ (∀ x, H' (x, 0) = H (x, 0)) ∧
      (∀ x ∈ S, ∀ t, H' (x, t) = H (x, t)) ∧
      (∀ a : T, ∀ x ∈ Metric.closedBall a.1 (2 * r a), H' (x, 1) ∈
        (chartAt E (H (a, 1))).source) ∧
      ∀ a ∈ T', ∀ x ∈ Metric.closedBall a (r a), ∀ᶠ y in 𝓝 x,
        ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z ↦ H' (z, 1)) y by
    obtain ⟨H', h1, h2, h3, -, h5⟩ := this T subset_rfl
    refine ⟨H', h1, h2, h3, fun x hx ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    exact h5 a ha x (Metric.ball_subset_closedBall hxa)
  intro T' hT'
  induction T' using Finset.induction_on with
  | empty => exact ⟨H, hH, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun a ↦ hrs a, by simp⟩
  | insert a T' ha ih =>
    obtain ⟨H', h1, h2, h3, h4, h5⟩ := ih ((Finset.subset_insert a T').trans hT')
    obtain ⟨H'', k1, k2, k3, k4, k5, k6⟩ := exists_smooth_step
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (H (a, 1))) h1 hS
      (isCompact_closedBall a (2 * r a)) (Metric.isClosed_closedBall (x := a) (ε := r a))
      ((Metric.closedBall_subset_ball (by linarith [hr a])).trans
        Metric.ball_subset_interior_closedBall)
      (h4 ⟨a, hT' (Finset.mem_insert_self a T')⟩)
      (fun b hb ↦ by
        obtain ⟨g, hg, hgH⟩ := hHS b hb
        exact ⟨g, hg, hgH.mono fun x hx hxS ↦ (hx hxS).trans (h3 x hxS 1).symm⟩)
      (fun b : T ↦ isCompact_closedBall b.1 (2 * r b)) (fun b ↦ (chartAt E _).open_source) h4
    refine ⟨H'', k1, fun x ↦ (k2 x).trans (h2 x), fun x hx t ↦ (k3 x hx t).trans (h3 x hx t),
      k4, fun b hb x hx ↦ ?_⟩
    obtain rfl | hb := Finset.mem_insert.1 hb
    · exact k5 x hx
    · exact (h5 b hb x hx).mono fun y hy ↦ k6 y hy

end Approximation

/-! ### Homotopies on the boundary of a simplex -/

section Simplex

variable {ι M : Type*} [TopologicalSpace M]

/-- The standard simplex as a subset of its ambient space. -/
private def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The points of `simplexSet ι` are the weights of the points of the standard simplex. -/
private lemma mem_simplexSet_iff [Fintype ι] {x : ι → ℝ} :
    x ∈ simplexSet ι ↔ ∃ y : StdSimplex ℝ ι, ⇑y.weights = x := by
  constructor
  · intro h
    exact ⟨.ofWeights x h.1 h.2, funext fun i ↦ StdSimplex.ofWeights_weights x h.1 h.2 i⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun i ↦ StdSimplex.weights_nonneg i, y.total_of_fintype⟩

private lemma continuous_weights [Finite ι] : Continuous fun x : StdSimplex ℝ ι ↦ ⇑x.weights :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private lemma isCompact_simplexSet [Fintype ι] : IsCompact (simplexSet ι) := by
  have : simplexSet ι = range fun x : StdSimplex ℝ ι ↦ ⇑x.weights :=
    Set.ext fun x ↦ mem_simplexSet_iff
  rw [this]
  exact isCompact_range continuous_weights

/-- The ambient space retracts onto the standard simplex. -/
private lemma exists_simplex_retraction (ι : Type*) [Finite ι] [Nonempty ι] :
    ∃ q : (ι → ℝ) → StdSimplex ℝ ι, Continuous q ∧ ∀ x : StdSimplex ℝ ι, q x.weights = x := by
  have := Fintype.ofFinite ι
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- replace negative coordinates by zero, then raise the total to one or divide by it
  let s : (ι → ℝ) → ℝ := fun x ↦ ∑ i, max (x i) 0
  have hs : ∀ x, 0 < max 1 (s x) := fun x ↦ lt_max_of_lt_left one_pos
  refine ⟨fun x ↦ .ofWeights
    (fun i ↦ (max (x i) 0 + (max 1 (s x) - s x) / Fintype.card ι) / max 1 (s x)) (fun i ↦ ?_) ?_,
    ?_, fun x ↦ ?_⟩
  · have := sub_nonneg.2 (le_max_right 1 (s x))
    have := hs x
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hN.ne', div_eq_one_iff_eq (hs x).ne']
    exact add_sub_cancel _ _
  · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [Function.comp_apply, StdSimplex.ofWeights_weights]
    have hsc : Continuous s := by fun_prop
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (hs x).ne'
  · have h1 : s x.weights = 1 := by
      simp only [s, max_eq_left (StdSimplex.weights_nonneg _), StdSimplex.total_of_fintype]
    refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
    rw [StdSimplex.ofWeights_weights, h1, max_self, sub_self, zero_div, add_zero, div_one,
      max_eq_left (StdSimplex.weights_nonneg _)]

/-- **Homotopy extension from the boundary of a simplex.** A continuous map on a simplex and a
homotopy of its restriction to the boundary, continuous on each face, have a common extension. -/
private lemma exists_homotopy_extension [Finite ι] [Nonempty ι] {b : StdSimplex ℝ ι → M}
    (hb : Continuous b) {G : StdSimplex ℝ ι → C(unitInterval, M)}
    (hG : ∀ i, ContinuousOn G {x | x.weights i = 0})
    (hGb : ∀ i x, x.weights i = 0 → G x 0 = b x) :
    ∃ H : StdSimplex ℝ ι × unitInterval → M, Continuous H ∧ (∀ x, H (x, 0) = b x) ∧
      ∀ i x, x.weights i = 0 → ∀ t, H (x, t) = G x t := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨N, hN, hNι⟩ : ∃ N : ℝ, 0 < N ∧ (Fintype.card ι : ℝ) = N :=
    ⟨_, by exact_mod_cast Fintype.card_pos, rfl⟩
  -- Retract the prism onto its bottom and sides: at `p = (x, t)` lower every coordinate of `x` by
  -- `c p` and `t` by `2 * N * c p`, until a coordinate or the time vanishes, then rescale.
  let c : StdSimplex ℝ ι × unitInterval → ℝ := fun p ↦
    min (Finset.univ.inf' Finset.univ_nonempty fun i ↦ p.1.weights i) (p.2 / (2 * N))
  have hw : ∀ i, Continuous fun p : StdSimplex ℝ ι × unitInterval ↦ p.1.weights i := fun i ↦
    (StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst
  have hcc : Continuous c := (Continuous.finset_inf'_apply _ fun i _ ↦ hw i).min (by fun_prop)
  have hc0 : ∀ p, 0 ≤ c p := fun p ↦
    le_min (Finset.le_inf' _ _ fun i _ ↦ StdSimplex.weights_nonneg i)
      (div_nonneg p.2.2.1 (by positivity))
  have hci : ∀ p i, c p ≤ p.1.weights i := fun p i ↦
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hct : ∀ p, 2 * N * c p ≤ p.2 := fun p ↦
    (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  have hc1 : ∀ p, 0 < 1 - N * c p := fun p ↦ by
    linarith [hct p, p.2.2.2]
  let r : StdSimplex ℝ ι × unitInterval → StdSimplex ℝ ι := fun p ↦
    .ofWeights (fun i ↦ (p.1.weights i - c p) / (1 - N * c p))
      (fun i ↦ div_nonneg (sub_nonneg.2 (hci p i)) (hc1 p).le) (by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hNι, StdSimplex.total_of_fintype, div_self (hc1 p).ne'])
  have hri : ∀ p i, (r p).weights i = (p.1.weights i - c p) / (1 - N * c p) := fun p i ↦
    StdSimplex.ofWeights_weights ..
  have hr : Continuous r := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [Function.comp_apply, hri]
    exact ((hw i).sub hcc).div (by fun_prop) fun p ↦ (hc1 p).ne'
  have hr0 : ∀ p, c p = 0 → r p = p.1 := fun p hp ↦
    StdSimplex.ext (Finsupp.ext fun i ↦ by rw [hri, hp]; simp)
  let τ : StdSimplex ℝ ι × unitInterval → unitInterval := fun p ↦
    ⟨p.2 - 2 * N * c p, sub_nonneg.2 (hct p),
      (sub_le_self _ (mul_nonneg (by positivity) (hc0 p))).trans p.2.2.2⟩
  have hτ : Continuous τ := by fun_prop
  have hτ0 : ∀ p, c p = 0 → τ p = p.2 := fun p hp ↦ Subtype.ext (by simp [τ, hp])
  let H : StdSimplex ℝ ι × unitInterval → M := fun p ↦
    if τ p = 0 then b (r p) else G (r p) (τ p)
  have hHi : ∀ i p, c p = p.1.weights i → H p = G (r p) (τ p) := fun i p hp ↦ by
    by_cases h : τ p = 0
    · have : (r p).weights i = 0 := by simp [hri, hp]
      simp only [H, h, ite_true, hGb i _ this]
    · simp only [H, h, ite_false]
  refine ⟨H, ?_, fun x ↦ ?_, fun i x hx t ↦ ?_⟩
  · -- `H` is continuous where the time vanishes and where a given coordinate vanishes
    let A : Option ι → Set (StdSimplex ℝ ι × unitInterval) := fun o ↦
      o.elim {p | τ p = 0} fun i ↦ {p | c p = p.1.weights i}
    refine (locallyFinite_of_finite A).continuous (eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_)
      (fun o ↦ ?_) fun o ↦ ?_
    · rcases min_choice (Finset.univ.inf' Finset.univ_nonempty fun i ↦ p.1.weights i)
        (p.2 / (2 * N) : ℝ) with h | h
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
          fun i ↦ p.1.weights i
        exact ⟨some i, h.trans hi⟩
      · refine ⟨none, Subtype.ext ?_⟩
        change (p.2 - 2 * N * c p : ℝ) = 0
        rw [show c p = p.2 / (2 * N) from h, mul_div_cancel₀ _ (by positivity), sub_self]
    · cases o with
      | none => exact isClosed_eq hτ continuous_const
      | some i => exact isClosed_eq hcc (hw i)
    · cases o with
      | none =>
        exact (hb.comp hr).continuousOn.congr fun p (hp : τ p = 0) ↦ by simp [H, hp]
      | some i =>
        refine ContinuousOn.congr (f := fun p ↦ G (r p) (τ p)) ?_ fun p hp ↦ hHi i p hp
        refine ContinuousOn.eval ((hG i).comp hr.continuousOn fun p (hp : c p = _) ↦ ?_)
          hτ.continuousOn
        simp [hri, hp]
  · have h0 : c (x, 0) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((hct (x, 0)).trans_eq Icc.coe_zero) (by positivity)) (hc0 _)
    simp only [H, hτ0 _ h0, hr0 _ h0, ite_true]
  · have h0 : c (x, t) = 0 := le_antisymm ((hci (x, t) i).trans_eq hx) (hc0 _)
    rw [hHi i (x, t) (h0.trans hx.symm), hr0 _ h0, hτ0 _ h0]

/-- Every point of a simplex is the image of a point under an order-preserving vertex map that
avoids its vanishing coordinates. -/
private lemma exists_face_rep {m : ℕ} (x : StdSimplex ℝ (Fin (m + 1))) :
    ∃ (k : ℕ) (e : ⦋k⦌ ⟶ ⦋m⦌) (z : StdSimplex ℝ (Fin (k + 1))),
      StdSimplex.map e z = x ∧ ∀ l, x.weights (e l) ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.2 x.support_weights_nonempty)
  let e : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk (x.weights.support.orderEmbOfFin hk).toOrderHom
  have he : range e = x.weights.support := Finset.range_orderEmbOfFin _ hk
  obtain ⟨z, hz⟩ := (StdSimplex.mem_range_map_iff e x).2 fun i hi ↦ by
    rw [he] at hi
    simpa using hi
  exact ⟨k, e, z, hz, fun l ↦ Finsupp.mem_support_iff.1 (by
    rw [← Finset.mem_coe, ← he]; exact mem_range_self l)⟩

private lemma map_succAbove_weights_self {m : ℕ} (i : Fin (m + 2))
    (y : StdSimplex ℝ (Fin (m + 1))) : (StdSimplex.map i.succAbove y).weights i = 0 :=
  (StdSimplex.mem_range_map_iff _ _).1 ⟨y, rfl⟩ i (by simp)

variable {Y : TopCat.{0}} {m : ℕ} (f : (∂Δ[m + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj Y)

/-- The `i`-th face of a map from the boundary of a simplex to a singular set, as a continuous
map. -/
private def boundaryFace (i : Fin (m + 2)) : C(StdSimplex ℝ (Fin (m + 1)), Y) :=
  Y.toSSetObjEquiv (op ⦋m⦌) (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f))

private lemma boundaryFace_congr {i j : Fin (m + 2)} {y y' : StdSimplex ℝ (Fin (m + 1))}
    (h : StdSimplex.map i.succAbove y = StdSimplex.map j.succAbove y') :
    boundaryFace f i y = boundaryFace f j y' := by
  -- both sides are the value of `f` on the simplex of `∂Δ[m + 1]` that carries the common point
  obtain ⟨k, e, z, hz, he⟩ := exists_face_rep (StdSimplex.map i.succAbove y)
  have key : ∀ (i : Fin (m + 2)) (y : StdSimplex ℝ (Fin (m + 1))),
      StdSimplex.map e z = StdSimplex.map i.succAbove y →
      ∃ hs : SSet.stdSimplex.objEquiv.symm e ∈ (∂Δ[m + 1] : SSet.Subcomplex.{0} _).obj (op ⦋k⦌),
        boundaryFace f i y = Y.toSSetObjEquiv (op ⦋k⦌) (f.app (op ⦋k⦌) ⟨_, hs⟩) z := by
    intro i y hy
    have hi : ∀ l, e l ≠ i := fun l hl ↦ he l (by
      rw [hl, ← hz, hy, map_succAbove_weights_self])
    obtain ⟨e', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' e i hi
    have hz' : StdSimplex.map e' z = y :=
      StdSimplex.map_injective i.succAbove_right_injective (by
        rw [← hy, ← StdSimplex.map_comp]
        rfl)
    refine ⟨((SSet.boundary.ι i).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm e')).2, ?_⟩
    rw [← hz']
    exact congrArg (fun s ↦ Y.toSSetObjEquiv (op ⦋k⦌) s z)
      ((SSet.yonedaEquiv_naturality e' (SSet.boundary.ι i ≫ f)).trans
        (SSet.yonedaEquiv_comp (SSet.stdSimplex.map e') (SSet.boundary.ι i ≫ f)))
  obtain ⟨h1, h2⟩ := key i y hz
  obtain ⟨h3, h4⟩ := key j y' (hz.trans h)
  rw [h2, h4]

/-- A map from the boundary of a simplex to a singular set glues to a function on the topological
simplex, whose values away from the boundary are arbitrary. -/
private lemma exists_boundary_glue [Nonempty Y] : ∃ G : StdSimplex ℝ (Fin (m + 2)) → Y,
    ∀ i y, G (StdSimplex.map i.succAbove y) = boundaryFace f i y := by
  classical
  refine ⟨fun x ↦ if h : ∃ p : Fin (m + 2) × StdSimplex ℝ (Fin (m + 1)),
    StdSimplex.map p.1.succAbove p.2 = x then boundaryFace f h.choose.1 h.choose.2 else
      Classical.arbitrary Y, fun i y ↦ ?_⟩
  have h : ∃ p : Fin (m + 2) × StdSimplex ℝ (Fin (m + 1)),
    StdSimplex.map p.1.succAbove p.2 = StdSimplex.map i.succAbove y := ⟨(i, y), rfl⟩
  exact (dite_eq_left h).trans (boundaryFace_congr f h.choose_spec)

end Simplex

/-! ### Smooth extension from the faces of a simplex -/

section Corners

variable {ι E M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `a` be a point whose coordinates in `J` vanish, where `J` is not the whole index set. If a
vector-valued map on the simplex extends smoothly near `a` from each face `x j = 0` with `j ∈ J`,
then it extends smoothly near `a` from the union of these faces. -/
private lemma exists_corner_extension {a : ι → ℝ} {v : ι} {J : Finset ι} (hv : v ∉ J)
    (hJ : ∀ j ∈ J, a j = 0) {u : (ι → ℝ) → E}
    (h : ∀ j ∈ J, ∃ g : (ι → ℝ) → E, (∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ simplexSet ι → x j = 0 → g x = u x) :
    ∃ g : (ι → ℝ) → E, (∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ simplexSet ι → (∃ j ∈ J, x j = 0) → g x = u x := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, .of_forall fun x ↦ contDiffAt_const, by simp⟩
  | insert j J hj ih =>
    obtain ⟨g₀, hg₀, hu₀⟩ := ih (fun h ↦ hv (Finset.mem_insert_of_mem h))
      (fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    obtain ⟨g₁, hg₁, hu₁⟩ := h j (Finset.mem_insert_self j J)
    have hjv : v ≠ j := fun h ↦ hv (h ▸ Finset.mem_insert_self j J)
    -- project onto the face `x j = 0` by moving the `j`-th coordinate onto the `v`-th; correct
    -- `g₀` by the pullback of its error on that face, which vanishes on the earlier faces
    let p : (ι → ℝ) → ι → ℝ := fun x ↦ x + x j • (Pi.single v 1 - Pi.single j 1)
    have hp : ContDiff ℝ ∞ p := by fun_prop
    have hp0 : ∀ x : ι → ℝ, x j = 0 → p x = x := fun x hx ↦ by simp [p, hx]
    have hpa : Tendsto p (𝓝 a) (𝓝 a) := by
      simpa only [ContinuousAt, hp0 a (hJ j (Finset.mem_insert_self j J))] using
        hp.continuous.continuousAt (x := a)
    have hpj : ∀ x, p x j = 0 := fun x ↦ by simp [p, hjv.symm]
    have hpi : ∀ x, ∀ i ≠ j, i ≠ v → p x i = x i := fun x i hi hi' ↦ by simp [p, hi, hi']
    have hpS : ∀ x ∈ simplexSet ι, p x ∈ simplexSet ι := fun x hx ↦ by
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = j
        · rw [hi, hpj]
        · by_cases hi' : i = v
          · subst hi'
            simpa [p, hi] using add_nonneg (hx.1 i) (hx.1 j)
          · rw [hpi x i hi hi']
            exact hx.1 i
      · simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2]
    refine ⟨fun x ↦ g₀ x + (g₁ (p x) - g₀ (p x)), ?_, ?_⟩
    · filter_upwards [hg₀, hpa.eventually hg₀, hpa.eventually hg₁] with x h1 h2 h3
      exact h1.add ((h3.comp x hp.contDiffAt).sub (h2.comp x hp.contDiffAt))
    · filter_upwards [hu₀, hpa.eventually hu₀, hpa.eventually hu₁] with x h1 h2 h3 hx ⟨i, hi, hxi⟩
      by_cases hij : x j = 0
      · rw [hp0 x hij] at h3 ⊢
        rw [h3 hx hij, add_sub_cancel]
      · have hiJ : i ∈ J := (Finset.mem_insert.1 hi).resolve_left fun h ↦ hij (h ▸ hxi)
        have hiv : i ≠ v := fun h ↦ hv (h ▸ hi)
        have hpx : p x i = 0 := by rw [hpi x i (fun h ↦ hij (h ▸ hxi)) hiv, hxi]
        rw [h3 (hpS x hx) (hpj x), h2 (hpS x hx) ⟨i, hiJ, hpx⟩, h1 hx ⟨i, hiJ, hxi⟩, sub_self,
          add_zero]

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Smooth extension from the boundary of a simplex.** Let `a` be a boundary point of a simplex.
If a map to a manifold extends smoothly near `a` from each face containing `a`, then it extends
smoothly near `a` from the whole boundary. -/
private lemma exists_boundary_extension {a : ι → ℝ} (ha : a ∈ simplexSet ι)
    (ha0 : ∃ i, a i = 0) {f : (ι → ℝ) → M} (hf : ContinuousAt f a)
    (h : ∀ j, a j = 0 → ∃ g : (ι → ℝ) → M,
      (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ g x) ∧
        ∀ᶠ x in 𝓝 a, x ∈ simplexSet ι → x j = 0 → g x = f x) :
    ∃ g : (ι → ℝ) → M, (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ g x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ simplexSet ι → (∃ j, x j = 0) → g x = f x := by
  classical
  let φ := chartAt E (f a)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : f a ∈ φ.source := mem_chart_source E (f a)
  have hfs : ∀ᶠ x in 𝓝 a, f x ∈ φ.source := hf.eventually_mem (φ.open_source.mem_nhds hs)
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! hc
    simpa [hc] using ha.2
  obtain ⟨g, hg, hgf⟩ := exists_corner_extension (E := E) (a := a) (v := v)
    (J := {j | a j = 0}) (u := fun x ↦ φ (f x)) (by simpa using hv) (by simp) (fun j hj ↦ by
      have hj : a j = 0 := by simpa using hj
      obtain ⟨g, hg, hgf⟩ := h j hj
      have hga : g a = f a := hgf.self_of_nhds ha hj
      refine ⟨fun x ↦ φ (g x), ?_, hgf.mono fun x hx h1 h2 ↦ congrArg φ (hx h1 h2)⟩
      filter_upwards [hg, hg.self_of_nhds.continuousAt.eventually_mem
        (φ.open_source.mem_nhds (hga ▸ hs))] with x hx hx'
      exact ((contMDiffAt_of_mem_maximalAtlas hφ hx').comp x hx).contDiffAt)
  obtain ⟨i, hi⟩ := ha0
  have hga : g a = φ (f a) := hgf.self_of_nhds ha ⟨i, by simpa using hi, hi⟩
  -- near `a` the only faces are those containing `a`
  have hpos : ∀ᶠ x in 𝓝 a, ∀ j, x j = 0 → a j = 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : a j = 0
    · exact .of_forall fun _ _ ↦ hj
    · exact ((continuous_apply j).continuousAt.eventually_ne hj).mono fun x hx h ↦ absurd h hx
  refine ⟨fun x ↦ φ.symm (g x), ?_, ?_⟩
  · filter_upwards [hg, hg.self_of_nhds.continuousAt.eventually_mem
      (φ.open_target.mem_nhds (hga ▸ φ.map_source hs))] with x hx hx'
    exact (contMDiffAt_symm_of_mem_maximalAtlas hφ hx').comp x hx.contMDiffAt
  · filter_upwards [hgf, hpos, hfs] with x h1 h2 h3 hx ⟨j, hj⟩
    rw [h1 hx ⟨j, by simpa using h2 j hj, hj⟩, φ.left_inv h3]

end Corners

/-! ### Paths ending in smooth simplices -/

section SmoothSimplices

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- A smooth simplex, regarded as the `i`-th face of a simplex, extends smoothly to the ambient
space near each point of that face. -/
private lemma exists_extension_of_face {m : ℕ} {x : nativeSingularSet (M := M) _⦋m⦌}
    (hx : IsSmoothSimplex (n := n) m x) (i : Fin (m + 2)) {a : StdSimplex ℝ (Fin (m + 2))}
    (ha : a.weights i = 0) :
    ∃ g : (Fin (m + 2) → ℝ) → M,
      (∀ᶠ y in 𝓝 ⇑a.weights,
        ContMDiffAt 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Coordinates n) ∞ g y) ∧
      ∀ y, g (StdSimplex.map i.succAbove y).weights =
        (TopCat.of M).toSSetObjEquiv (op ⦋m⦌) x y := by
  obtain ⟨Q⟩ := hx
  let l : (Fin (m + 2) → ℝ) → SimplexCoordinates m := fun y ↦
    WithLp.toLp 2 fun k ↦ y (i.succAbove k.succ)
  have hl : ContDiff ℝ ∞ l := PiLp.contDiff_toLp.comp (by fun_prop)
  have hly : ∀ y : StdSimplex ℝ (Fin (m + 1)), l (StdSimplex.map i.succAbove y).weights =
      simplexCoordinates m (ULift.up y) := fun y ↦
    PiLp.ext fun k ↦ Finsupp.mapDomain_apply_of_injective i.succAbove_right_injective _ _
  obtain ⟨b, rfl⟩ := a.face_factor_succAbove i ha
  have hb : l (StdSimplex.map i.succAbove b).weights ∈ Q.neighborhood := by
    rw [hly]
    refine Q.contains ⟨fun k ↦ StdSimplex.weights_nonneg k.succ, ?_⟩
    have h := b.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    exact (le_add_of_nonneg_left (StdSimplex.weights_nonneg 0)).trans_eq h
  refine ⟨Q.map ∘ l, ?_, fun y ↦ ?_⟩
  · filter_upwards [hl.continuous.continuousAt.eventually_mem
      (Q.open_neighborhood.mem_nhds hb)] with y hy
    exact ((Q.smooth _ hy).contMDiffAt (Q.open_neighborhood.mem_nhds hy)).comp y
      hl.contDiffAt.contMDiffAt
  · rw [Function.comp_apply, hly]
    exact (Q.normalized (ULift.up y)).symm

/-- A singular simplex is smooth if it is the restriction of a map on the ambient space that is
smooth near the standard simplex. -/
private lemma isSmoothSimplex_of_ambient {m : ℕ} {x : nativeSingularSet (M := M) _⦋m⦌}
    {F : (Fin (m + 1) → ℝ) → M} (hF : ∀ y ∈ simplexSet (Fin (m + 1)), ∀ᶠ z in 𝓝 y,
      ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Coordinates n) ∞ F z)
    (hx : ∀ y, (TopCat.of M).toSSetObjEquiv (op ⦋m⦌) x y = F y.weights) :
    IsSmoothSimplex (n := n) m x := by
  let l : SimplexCoordinates m → Fin (m + 1) → ℝ := fun t ↦
    Fin.cons (1 - ∑ k, t k) fun k ↦ t k
  have hl : ContDiff ℝ ∞ l := by
    refine contDiff_pi.2 fun k ↦ ?_
    cases k using Fin.cases with
    | zero =>
      simp only [l, Fin.cons_zero]
      fun_prop
    | succ k =>
      simp only [l, Fin.cons_succ]
      fun_prop
  refine ⟨⟨l ⁻¹' {y | ∀ᶠ z in 𝓝 y,
      ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Coordinates n) ∞ F z},
    isOpen_setOfPred_eventually_nhds.preimage hl.continuous, fun t ht ↦ hF _ ⟨fun k ↦ ?_, ?_⟩,
    F ∘ l, fun t ht ↦ ?_, fun y ↦ ?_⟩⟩
  · cases k using Fin.cases with
    | zero => simpa [l] using ht.2
    | succ k => simpa [l] using ht.1 k
  · simp [l, Fin.sum_univ_succ]
  · exact ((mem_ofPred_eq ▸ ht).self_of_nhds.comp t hl.contDiffAt.contMDiffAt).contMDiffWithinAt
  · refine (hx y.down).trans (congrArg F (funext fun k ↦ ?_))
    cases k using Fin.cases with
    | zero =>
      have h := y.down.total_of_fintype
      rw [Fin.sum_univ_succ] at h
      exact eq_sub_of_add_eq h
    | succ k => rfl

/-- Evaluation of paths at a fixed time. -/
private def evalAt (M : Type) [TopologicalSpace M] (t : unitInterval) :
    TopCat.of C(unitInterval, M) ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun γ ↦ γ t, continuous_eval_const t⟩

/-- The singular simplices of the path space whose final end is a smooth simplex. -/
private def smoothEndPaths (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [SmoothSingularSource (n := n) (M := M)] :
    (TopCat.toSSet.obj (TopCat.of C(unitInterval, M))).Subcomplex where
  obj p := {x | IsSmoothSimplex (n := n) (M := M) p.unop.len
    ((TopCat.toSSet.map (evalAt M 1)).app p x)}
  map f _ hx := SmoothSingularSource.closed _ _ f _ hx

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [SmoothSingularSource (n := n) (M := M)]

/-- **Smooth approximation of a simplex relative to its boundary.** Given a singular simplex and
homotopies of its faces into smooth simplices, compatible on common faces, there is a homotopy of
the simplex into a smooth simplex that restricts to the given ones. -/
private theorem exists_path_simplex {m : ℕ} (b : C(StdSimplex ℝ (Fin (m + 2)), M))
    (f : (∂Δ[m + 1] : SSet.{0}) ⟶ smoothEndPaths n M)
    (hf : ∀ i y, boundaryFace (f ≫ (smoothEndPaths n M).ι) i y 0 =
      b (StdSimplex.map i.succAbove y)) :
    ∃ x : (smoothEndPaths n M : SSet) _⦋m + 1⦌,
      (∀ i, (smoothEndPaths n M : SSet).δ i x = SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)) ∧
      ∀ y, (TopCat.of C(unitInterval, M)).toSSetObjEquiv (op ⦋m + 1⦌) x.1 y 0 = b y := by
  have : Nonempty C(unitInterval, M) := ⟨.const _ (b (Classical.arbitrary _))⟩
  -- glue the homotopies of the faces and extend them over the simplex
  obtain ⟨G, hG⟩ := exists_boundary_glue (Y := TopCat.of C(unitInterval, M))
    (f ≫ (smoothEndPaths n M).ι)
  obtain ⟨H, hH, hH0, hHG⟩ := exists_homotopy_extension b.continuous (G := G) (fun i ↦ by
      obtain ⟨s, hs⟩ := (Fin.succAbove_right_injective (p := i)).hasLeftInverse
      refine ((boundaryFace (f ≫ (smoothEndPaths n M).ι) i).continuous.comp
        (StdSimplex.continuous_map ℝ s)).continuousOn.congr fun x hx ↦ ?_
      obtain ⟨y, rfl⟩ := x.face_factor_succAbove i hx
      rw [hG, Function.comp_apply, ← StdSimplex.map_comp, hs.comp_eq_id, StdSimplex.map_id])
    (fun i x hx ↦ by
      obtain ⟨y, rfl⟩ := x.face_factor_succAbove i hx
      rw [hG, hf])
  -- make the end of the extended homotopy smooth
  obtain ⟨q, hq, hqs⟩ := exists_simplex_retraction (Fin (m + 2))
  have hS : IsClosed (simplexSet (Fin (m + 2)) ∩ ⋃ i, {x | x i = 0}) :=
    isCompact_simplexSet.isClosed.inter (isClosed_iUnion_of_finite fun i ↦
      isClosed_eq (continuous_apply i) continuous_const)
  obtain ⟨H', hH', hH'0, hH'S, hH'K⟩ := exists_smooth_end (E := Coordinates n)
    (H := fun p ↦ H (q p.1, p.2)) (by fun_prop) hS isCompact_simplexSet (by
      rintro a ⟨ha, ha0⟩
      obtain ⟨g, hg, hgf⟩ := exists_boundary_extension (E := Coordinates n) ha (mem_iUnion.1 ha0)
        (f := fun x ↦ H (q x, 1)) (by fun_prop) (fun j hj ↦ by
          obtain ⟨α, rfl⟩ := mem_simplexSet_iff.1 ha
          obtain ⟨g, hg, hgf⟩ := exists_extension_of_face
            (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).2 j hj
          refine ⟨g, hg, .of_forall fun x hx hxj ↦ ?_⟩
          obtain ⟨β, rfl⟩ := mem_simplexSet_iff.1 hx
          obtain ⟨y, rfl⟩ := β.face_factor_succAbove j hxj
          rw [hgf, hqs, hHG j _ hxj, hG]
          rfl)
      exact ⟨g, hg, hgf.mono fun x hx hxS ↦ hx hxS.1 (mem_iUnion.1 hxS.2)⟩)
  let τ : C(StdSimplex ℝ (Fin (m + 2)), C(unitInterval, M)) := ContinuousMap.curry
    ⟨fun p ↦ H' (p.1.weights, p.2),
      hH'.comp ((continuous_weights.comp continuous_fst).prodMk continuous_snd)⟩
  have hτ : IsSmoothSimplex (n := n) (M := M) (m + 1) ((TopCat.toSSet.map (evalAt M 1)).app
      (op ⦋m + 1⦌) (((TopCat.of C(unitInterval, M)).toSSetObjEquiv (op ⦋m + 1⦌)).symm τ)) :=
    isSmoothSimplex_of_ambient (F := fun z ↦ H' (z, 1)) hH'K fun y ↦ rfl
  refine ⟨⟨_, hτ⟩, fun i ↦ Subtype.ext <|
    ((TopCat.of C(unitInterval, M)).toSSetObjEquiv (op ⦋m⦌)).injective <|
      ContinuousMap.ext fun y ↦ ContinuousMap.ext fun t ↦ ?_, fun y ↦ ?_⟩
  · have hy := map_succAbove_weights_self i y
    change H' ((StdSimplex.map i.succAbove y).weights, t) =
      boundaryFace (f ≫ (smoothEndPaths n M).ι) i y t
    rw [hH'S _ ⟨mem_simplexSet_iff.2 ⟨_, rfl⟩, mem_iUnion.2 ⟨i, hy⟩⟩, hqs, hHG i _ hy, hG]
  · change H' (y.weights, 0) = b y
    rw [hH'0, hqs, hH0]

/-- Taking initial ends of the paths ending in smooth simplices has the right lifting property
with respect to the boundary inclusions of the simplices. -/
private theorem smoothEndPaths_lifting (m : ℕ) :
    HasLiftingProperty (SSet.boundary m).ι
      ((smoothEndPaths n M).ι ≫ TopCat.toSSet.map (evalAt M 0)) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let b' := (TopCat.of M).toSSetObjEquiv (op ⦋m⦌) (SSet.yonedaEquiv b)
  suffices ∃ x : (smoothEndPaths n M : SSet) _⦋m⦌,
      (SSet.boundary m).ι ≫ SSet.yonedaEquiv.symm x = t ∧
      ∀ y, (TopCat.of C(unitInterval, M)).toSSetObjEquiv (op ⦋m⦌) x.1 y 0 = b' y by
    obtain ⟨x, hx, hxb⟩ := this
    refine ⟨⟨⟨SSet.yonedaEquiv.symm x, hx, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    refine ((TopCat.of M).toSSetObjEquiv (op ⦋m⦌)).injective (ContinuousMap.ext fun y ↦ ?_)
    refine Eq.trans ?_ (hxb y)
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  cases m with
  | zero =>
    refine ⟨⟨((TopCat.of C(unitInterval, M)).toSSetObjEquiv (op ⦋0⦌)).symm
      (ContinuousMap.const'.comp b'), ?_⟩, SSet.boundary.hom_ext₀, fun y ↦ rfl⟩
    exact isSmoothSimplex_of_ambient (F := fun _ ↦ b' (Classical.arbitrary _))
      (fun y _ ↦ .of_forall fun z ↦ contMDiffAt_const)
      fun y ↦ congrArg b' (Subsingleton.elim _ _)
  | succ m =>
    obtain ⟨x, hx, hxb⟩ := exists_path_simplex b' t fun i y ↦ by
      have h := congrArg (fun g ↦ (TopCat.of M).toSSetObjEquiv (op ⦋m⦌)
        (SSet.yonedaEquiv (SSet.boundary.ι i ≫ g)) y) sq.w
      dsimp only at h
      rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact h
    refine ⟨x, SSet.boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_, hxb⟩
    rw [← hx, SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

/-! ### Comparison of chains and cochains -/

/-- There are a retraction `r` of the singular set onto the smooth simplices and a map `s` to the
singular set of the path space, with initial ends the identity and final ends `r`. -/
private theorem exists_retraction : ∃ (r : nativeSingularSet (M := M) ⟶ smoothSingularSet (n := n))
    (s : nativeSingularSet (M := M) ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, M))),
    smoothSingularInclusion ≫ r = 𝟙 _ ∧ s ≫ TopCat.toSSet.map (evalAt M 0) = 𝟙 _ ∧
      r ≫ smoothSingularInclusion = s ≫ TopCat.toSSet.map (evalAt M 1) := by
  let i := smoothSingularInclusion (n := n) (M := M)
  have hi : Mono i := by
    have : ∀ p, Mono (i.app p) := fun p ↦ (mono_iff_injective _).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app i
  have hp : (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((smoothEndPaths n M).ι ≫ TopCat.toSSet.map (evalAt M 0)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact smoothEndPaths_lifting m
  have := hp i hi
  -- lift the identity, with constant paths prescribed on the smooth simplices
  let c : TopCat.of M ⟶ TopCat.of C(unitInterval, M) := TopCat.ofHom ContinuousMap.const'
  have sq : CommSq (SSet.Subcomplex.lift (B := smoothEndPaths n M)
      (i ≫ TopCat.toSSet.map c) (by rintro k _ ⟨x, rfl⟩; exact x.2))
      i ((smoothEndPaths n M).ι ≫ TopCat.toSSet.map (evalAt M 0)) (𝟙 _) := ⟨rfl⟩
  let s := sq.lift ≫ (smoothEndPaths n M).ι
  let r : nativeSingularSet (M := M) ⟶ smoothSingularSet (n := n) :=
    { app p := ↾fun x ↦ ⟨(s ≫ TopCat.toSSet.map (evalAt M 1)).app p x, (sq.lift.app p x).2⟩
      naturality p q f := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom
          ((s ≫ TopCat.toSSet.map (evalAt M 1)).naturality f) x }
  refine ⟨r, s, ?_, ?_, rfl⟩
  · rw [← cancel_mono i]
    change ((i ≫ sq.lift) ≫ (smoothEndPaths n M).ι) ≫ TopCat.toSSet.map (evalAt M 1) = _
    rw [sq.fac_left]
    rfl
  · exact (Category.assoc ..).trans sq.fac_right

/-- The inclusion of the smooth singular chains into the singular chains is a homotopy
equivalence. -/
private def smoothChainsEquiv (R : Type) [CommRing R] : HomotopyEquiv
    (smoothSingularChains (n := n) (M := M) R) (singularChains R (TopCat.of M)) :=
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let r := (exists_retraction (n := n) (M := M)).choose
  let s := (exists_retraction (n := n) (M := M)).choose_spec.choose
  have h := (exists_retraction (n := n) (M := M)).choose_spec.choose_spec
  let e : TopCat.Homotopy (evalAt M 0) (evalAt M 1) :=
    { toFun := fun p ↦ p.2 p.1
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  let hF : Homotopy (F.map (TopCat.toSSet.map (evalAt M 1)))
      (F.map (TopCat.toSSet.map (evalAt M 0))) :=
    (e.toSSet.chainComplexMap (ModuleCat.of R R)).symm
  { hom := F.map smoothSingularInclusion
    inv := F.map r
    homotopyHomInvId := .ofEq <|
      (F.map_comp _ _).symm.trans <| (congrArg F.map h.1).trans (F.map_id _)
    homotopyInvHomId := (Homotopy.ofEq <| (F.map_comp _ _).symm.trans <|
      (congrArg F.map h.2.2).trans (F.map_comp _ _)).trans <| (hF.compLeft (F.map s)).trans <|
        .ofEq <| (F.map_comp _ _).symm.trans <| (congrArg F.map h.2.1).trans (F.map_id _) }

/-- Smooth approximation compares the literal continuous-to-smooth dual cochain map. -/
@[nolint unusedArguments] -- The proof uses neither `T2Space M` nor `SecondCountableTopology M`.
public theorem native_continuous_smooth_cochains_quasiIso [T2Space M] [SecondCountableTopology M]
    (R : Type) [CommRing R] : QuasiIso (continuousToSmoothCochains (n := n) (M := M) R) := by
  let e := smoothChainsEquiv (n := n) (M := M) R
  let D := HomologicalComplex.opFunctor (ModuleCat.{0} R) (.down ℕ)
  let e' : HomotopyEquiv (D.obj (op (singularChains R (TopCat.of M))))
      (D.obj (op (smoothSingularChains (n := n) (M := M) R))) :=
    { hom := D.map e.hom.op
      inv := D.map e.inv.op
      homotopyHomInvId := (Homotopy.ofEq (by rw [← D.map_comp, ← op_comp])).trans
        (e.homotopyInvHomId.op.trans (.ofEq (by rw [op_id, D.map_id])))
      homotopyInvHomId := (Homotopy.ofEq (by rw [← D.map_comp, ← op_comp])).trans
        (e.homotopyHomInvId.op.trans (.ofEq (by rw [op_id, D.map_id]))) }
  exact ((coefficientDual R).mapHomotopyEquiv e').quasiIso_hom

end SmoothSimplices
