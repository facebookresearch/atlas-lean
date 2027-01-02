/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Limits of holomorphic functions on the complex points of a scheme

Holomorphic functions on open sets of complex points are the functions that are holomorphic in
charts. A locally uniform limit of holomorphic functions is holomorphic. A locally bounded family of
holomorphic functions converges locally uniformly along every ultrafilter on its index set, and its
sums with summable coefficients are holomorphic.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf

open CategoryTheory TopologicalSpace Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open scoped Manifold ContDiff

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d]

section Basic

variable {N N' : Set (space X)} {f g : space X → ℂ}

theorem HolOn.mono (h : HolOn X d N f) (hN : N' ⊆ N) : HolOn X d N' f := by
  rw [holOn_iff] at h ⊢
  exact ContMDiffOn.mono h hN

theorem HolOn.congr (h : HolOn X d N f) (hfg : ∀ p ∈ N, g p = f p) : HolOn X d N g := by
  rw [holOn_iff] at h ⊢
  exact ContMDiffOn.congr h hfg

theorem HolOn.add (hf : HolOn X d N f) (hg : HolOn X d N g) : HolOn X d N fun p ↦ f p + g p := by
  rw [holOn_iff] at hf hg ⊢
  exact ContMDiffOn.add hf hg

theorem HolOn.mul (hf : HolOn X d N f) (hg : HolOn X d N g) : HolOn X d N fun p ↦ f p * g p := by
  rw [holOn_iff] at hf hg ⊢
  exact ContMDiffOn.mul hf hg

theorem holOn_const (N : Set (space X)) (r : ℂ) : HolOn X d N fun _ ↦ r := by
  rw [holOn_iff]
  exact contMDiffOn_const

/-- Powers of holomorphic functions are holomorphic, a corollary of `ContMDiffOn.pow`. -/
theorem HolOn.pow (hf : HolOn X d N f) (n : ℕ) : HolOn X d N fun p ↦ f p ^ n := by
  rw [holOn_iff] at hf ⊢
  exact ContMDiffOn.pow hf n

/-- Differences of holomorphic functions are holomorphic, a corollary of `ContMDiffOn.sub`. -/
theorem HolOn.sub (hf : HolOn X d N f) (hg : HolOn X d N g) : HolOn X d N fun p ↦ f p - g p := by
  rw [holOn_iff] at hf hg ⊢
  exact ContMDiffOn.sub hf hg

theorem HolOn.inv (hf : HolOn X d N f) (h : ∀ p ∈ N, f p ≠ 0) : HolOn X d N fun p ↦ (f p)⁻¹ := by
  rw [holOn_iff] at hf ⊢
  exact ContMDiffOn.inv₀ hf h

theorem HolOn.continuousOn (h : HolOn X d N f) : ContinuousOn f N := by
  rw [holOn_iff] at h
  exact ContMDiffOn.continuousOn h

/-- Holomorphy is a local condition. -/
theorem holOn_of_locally (h : ∀ p ∈ N, ∃ N' ∈ 𝓝 p, HolOn X d N' f) : HolOn X d N f := by
  rw [holOn_iff]
  intro p hp
  obtain ⟨N', hN', h⟩ := h p hp
  rw [holOn_iff] at h
  exact ((h p (mem_of_mem_nhds hN')).contMDiffAt hN').contMDiffWithinAt

variable (d) in
/-- The part of the target of a chart that corresponds to a set of complex points. -/
abbrev chartSet (z : space X) (N : Set (space X)) : Set (CoordinateSpace d) :=
  (chartAt (CoordinateSpace d) z).target ∩ (chartAt (CoordinateSpace d) z).symm ⁻¹' N

theorem isOpen_chartSet (z : space X) (hN : IsOpen N) : IsOpen (chartSet d z N) :=
  (chartAt (CoordinateSpace d) z).isOpen_inter_preimage_symm hN

/-- A holomorphic function is holomorphic in every chart. -/
theorem HolOn.differentiableOn (h : HolOn X d N f) (hN : IsOpen N) (z : space X) :
    DifferentiableOn ℂ (fun y ↦ f ((chartAt (CoordinateSpace d) z).symm y)) (chartSet d z N) := by
  rw [holOn_iff] at h
  intro y hy
  have h₁ : ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ f
      ((chartAt (CoordinateSpace d) z).symm y) := (h _ hy.2).contMDiffAt (hN.mem_nhds hy.2)
  have h₂ : ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, CoordinateSpace d) ∞
      (chartAt (CoordinateSpace d) z).symm y :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt (CoordinateSpace d) z).open_target.mem_nhds hy.1)
  exact ((h₁.comp y h₂).contDiffAt.differentiableAt (by simp)).differentiableWithinAt

/-- A holomorphic function of the coordinates of a chart is holomorphic. -/
theorem holOn_of_differentiableOn (z : space X) {B : Set (CoordinateSpace d)} (hB : IsOpen B)
    {k : CoordinateSpace d → ℂ} (hk : DifferentiableOn ℂ k B) :
    HolOn X d ((chartAt (CoordinateSpace d) z).source ∩ chartAt (CoordinateSpace d) z ⁻¹' B)
      fun p ↦ k (chartAt (CoordinateSpace d) z p) := by
  rw [holOn_iff]
  intro p hp
  have h₁ : ContDiffAt ℂ ∞ k (chartAt (CoordinateSpace d) z p) :=
    (MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen hB hk).contDiffAt
      (hB.mem_nhds hp.2)
  have h₂ : ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, CoordinateSpace d) ∞
      (chartAt (CoordinateSpace d) z) (chartAt (CoordinateSpace d) z).source := contMDiffOn_chart
  exact (h₁.contMDiffAt.comp p (h₂.contMDiffAt
    ((chartAt (CoordinateSpace d) z).open_source.mem_nhds hp.1))).contMDiffWithinAt

/-- A function on an open set is holomorphic if it is so in a chart at every point. -/
theorem holOn_of_chart (hN : IsOpen N) (h : ∀ z ∈ N, DifferentiableOn ℂ
    (fun y ↦ f ((chartAt (CoordinateSpace d) z).symm y)) (chartSet d z N)) : HolOn X d N f := by
  refine holOn_of_locally fun z hz ↦ ?_
  have hzs : z ∈ (chartAt (CoordinateSpace d) z).source := mem_chart_source _ z
  refine ⟨_, ?_, (holOn_of_differentiableOn z (isOpen_chartSet z hN) (h z hz)).congr
    (N := (chartAt (CoordinateSpace d) z).source ∩
      chartAt (CoordinateSpace d) z ⁻¹' chartSet d z N) (g := f) fun p hp ↦ ?_⟩
  · refine ((chartAt (CoordinateSpace d) z).isOpen_inter_preimage
      (isOpen_chartSet z hN)).mem_nhds ⟨hzs, ?_, ?_⟩
    · exact (chartAt (CoordinateSpace d) z).map_source hzs
    · rw [Set.mem_preimage, (chartAt (CoordinateSpace d) z).left_inv hzs]
      exact hz
  · rw [(chartAt (CoordinateSpace d) z).left_inv hp.1]

end Basic

section Limit

variable {ι : Type*} {N : Set (space X)} {F : ι → space X → ℂ} {f : space X → ℂ}

/-- A locally uniform limit of holomorphic functions is holomorphic. -/
theorem holOn_of_tendstoLocallyUniformlyOn {φ : Filter ι} [NeBot φ] (hN : IsOpen N)
    (hF : ∀ᶠ i in φ, HolOn X d N (F i)) (h : TendstoLocallyUniformlyOn F f φ N) :
    HolOn X d N f := by
  refine holOn_of_chart hN fun z _ ↦ ?_
  refine MathlibExt.SeveralComplexVariables.differentiableOn_of_tendstoLocallyUniformlyOn (φ := φ)
    (G := fun i y ↦ F i ((chartAt (CoordinateSpace d) z).symm y)) ?_
    (hF.mono fun i hi ↦ hi.differentiableOn hN z) (isOpen_chartSet z hN)
  exact h.comp (chartAt (CoordinateSpace d) z).symm (fun y hy ↦ hy.2)
    ((chartAt (CoordinateSpace d) z).continuousOn_symm.mono fun y hy ↦ hy.1)

/-- A family of functions is locally bounded on a set, uniformly in the index. -/
def LocBdd (N : Set (space X)) (F : ι → space X → ℂ) : Prop :=
  ∀ p ∈ N, ∃ V ∈ 𝓝 p, ∃ C : ℝ, ∀ i, ∀ q ∈ V, ‖F i q‖ ≤ C

theorem locBdd_iff : LocBdd N F ↔ ∀ p ∈ N, ∃ V ∈ 𝓝 p, ∃ C : ℝ, ∀ i, ∀ q ∈ V, ‖F i q‖ ≤ C := by
  rw [LocBdd]

theorem LocBdd.mono {N' : Set (space X)} (h : LocBdd N F) (hN : N' ⊆ N) : LocBdd N' F := by
  rw [locBdd_iff] at h ⊢
  exact fun p hp ↦ h p (hN hp)

theorem LocBdd.add {G : ι → space X → ℂ} (hF : LocBdd N F) (hG : LocBdd N G) :
    LocBdd N fun i p ↦ F i p + G i p := by
  rw [locBdd_iff] at hF hG ⊢
  intro p hp
  obtain ⟨V, hV, C, hC⟩ := hF p hp
  obtain ⟨W, hW, C', hC'⟩ := hG p hp
  exact ⟨V ∩ W, inter_mem hV hW, C + C', fun i q hq ↦
    (norm_add_le _ _).trans (add_le_add (hC i q hq.1) (hC' i q hq.2))⟩

theorem LocBdd.mul_continuousOn {a : space X → ℂ} (hF : LocBdd N F) (hN : IsOpen N)
    (ha : ContinuousOn a N) : LocBdd N fun i p ↦ a p * F i p := by
  rw [locBdd_iff] at hF ⊢
  intro p hp
  obtain ⟨V, hV, C, hC⟩ := hF p hp
  have h₁ : ∀ᶠ q in 𝓝 p, ‖a q‖ < ‖a p‖ + 1 :=
    (ha.continuousAt (hN.mem_nhds hp)).norm.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨V ∩ {q | ‖a q‖ < ‖a p‖ + 1}, inter_mem hV h₁, (‖a p‖ + 1) * C, fun i q hq ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (le_of_lt hq.2) (hC i q hq.1) (norm_nonneg _) (by positivity)

/-- On a compact subset, a locally bounded family is bounded near the subset. -/
theorem LocBdd.exists_bound (h : LocBdd N F) {K : Set (space X)} (hK : IsCompact K)
    (hKN : K ⊆ N) : ∃ (V : Opens (space X)) (C : ℝ), K ⊆ V ∧ 0 ≤ C ∧
      ∀ i, ∀ q ∈ V, ‖F i q‖ ≤ C := by
  rw [locBdd_iff] at h
  refine hK.induction_on (p := fun s ↦ ∃ (V : Opens (space X)) (C : ℝ), s ⊆ V ∧ 0 ≤ C ∧
      ∀ i, ∀ q ∈ V, ‖F i q‖ ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨⊥, 0, Set.empty_subset _, le_rfl, fun i q hq ↦ hq.elim⟩
  · rintro s t hst ⟨V, C, htV, hC, h⟩
    exact ⟨V, C, hst.trans htV, hC, h⟩
  · rintro s t ⟨V, C, hsV, hC, h⟩ ⟨W, C', htW, hC', h'⟩
    refine ⟨V ⊔ W, C + C', Set.union_subset_union hsV htW, add_nonneg hC hC', fun i q hq ↦ ?_⟩
    rcases hq with hq | hq
    · exact (h i q hq).trans (le_add_of_nonneg_right hC')
    · exact (h' i q hq).trans (le_add_of_nonneg_left hC)
  · intro p hp
    obtain ⟨V, hV, C, hC⟩ := h p (hKN hp)
    refine ⟨interior V, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hV),
      ⟨interior V, isOpen_interior⟩, |C|, subset_rfl, abs_nonneg _, fun i q hq ↦
        (hC i q (interior_subset hq)).trans (le_abs_self C)⟩

/-- A locally bounded family of holomorphic functions is equicontinuous. -/
theorem equicontinuousAt_of_locBdd (hN : IsOpen N) (hF : ∀ i, HolOn X d N (F i))
    (h : LocBdd N F) {p : space X} (hp : p ∈ N) : EquicontinuousAt F p := by
  rw [locBdd_iff] at h
  obtain ⟨V, hV, C, hC⟩ := h p hp
  let N' : Set (space X) := N ∩ interior V
  have hN' : IsOpen N' := hN.inter isOpen_interior
  have hpN' : p ∈ N' := ⟨hp, mem_interior_iff_mem_nhds.2 hV⟩
  let φ := chartAt (CoordinateSpace d) p
  have hps : p ∈ φ.source := mem_chart_source _ p
  have hx : φ p ∈ chartSet d p N' := ⟨φ.map_source hps, by
    rw [Set.mem_preimage, φ.left_inv hps]
    exact hpN'⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartSet p hN') _ hx
  -- The functions are uniformly Lipschitz near `p` in the chart.
  have hlip (i : ι) (y : CoordinateSpace d) (hy : y ∈ Metric.ball (φ p) (r / 3)) :
      ‖F i (φ.symm y) - F i (φ.symm (φ p))‖ ≤ |C| / (r / 3) * ‖y - φ p‖ := by
    have hd := (hF i).mono (N' := N') Set.inter_subset_left |>.differentiableOn hN' p
    have hsub {w : CoordinateSpace d} (hw : w ∈ Metric.ball (φ p) (r / 3)) :
        Metric.closedBall w (r / 3) ⊆ chartSet d p N' := fun u hu ↦ hball (by
      rw [Metric.mem_ball] at hw ⊢
      rw [Metric.mem_closedBall] at hu
      linarith [dist_triangle u w (φ p)])
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (f := fun y ↦ F i (φ.symm y)) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (convex_ball (φ p) (r / 3))
      (Metric.mem_ball_self (by positivity)) hy
    · exact hd.differentiableAt ((isOpen_chartSet p hN').mem_nhds
        (hsub hw (Metric.mem_closedBall_self (by positivity))))
    · refine MathlibExt.SeveralComplexVariables.norm_fderiv_le_of_forall_mem_closedBall_norm_le
        (by positivity) (fun u hu ↦ hd.differentiableAt
          ((isOpen_chartSet p hN').mem_nhds (hsub hw hu))) fun u hu ↦ ?_
      exact (hC i _ (interior_subset (hsub hw hu).2.2)).trans (le_abs_self C)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hcont : ContinuousAt φ p := φ.continuousAt hps
  have h₁ : ∀ᶠ q in 𝓝 p, q ∈ φ.source := φ.open_source.mem_nhds hps
  have h₂ : ∀ᶠ q in 𝓝 p, φ q ∈ Metric.ball (φ p) (r / 3) :=
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  have h₃ : ∀ᶠ q in 𝓝 p, |C| / (r / 3) * ‖φ q - φ p‖ < ε := by
    have h₄ : ContinuousAt (fun q ↦ |C| / (r / 3) * ‖φ q - φ p‖) p :=
      continuousAt_const.mul (hcont.sub continuousAt_const).norm
    refine h₄.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero, mul_zero]
    exact hε
  filter_upwards [h₁, h₂, h₃] with q hq₁ hq₂ hq₃ i
  have h₄ := hlip i (φ q) hq₂
  rw [φ.left_inv hq₁, φ.left_inv hps] at h₄
  rw [dist_comm, dist_eq_norm]
  exact h₄.trans_lt hq₃

/-- **Montel's theorem along an ultrafilter.** A locally bounded family of holomorphic functions
converges locally uniformly along every ultrafilter on its index set. -/
theorem exists_tendstoLocallyUniformlyOn (φ : Ultrafilter ι) (hN : IsOpen N)
    (hF : ∀ i, HolOn X d N (F i)) (h : LocBdd N F) :
    ∃ f : space X → ℂ, TendstoLocallyUniformlyOn F f φ N := by
  have hlim (p : space X) (hp : p ∈ N) : ∃ r : ℂ, Tendsto (fun i ↦ F i p) φ (𝓝 r) := by
    obtain ⟨V, hV, C, hC⟩ := locBdd_iff.1 h p hp
    obtain ⟨r, -, hr⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (φ.map fun i ↦ F i p) (by
        refine le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun i ↦ ?_))
        exact mem_closedBall_zero_iff.2 (hC i p (mem_of_mem_nhds hV)))
    exact ⟨r, hr⟩
  classical
  let f (p : space X) : ℂ := if hp : p ∈ N then (hlim p hp).choose else 0
  have hf (p : space X) (hp : p ∈ N) : Tendsto (fun i ↦ F i p) φ (𝓝 (f p)) := by
    have h₁ : f p = (hlim p hp).choose := dite_eq_left hp
    rw [h₁]
    exact (hlim p hp).choose_spec
  have : LocallyCompactSpace (space X) := ChartedSpace.locallyCompactSpace (CoordinateSpace d) _
  refine ⟨f, (tendstoLocallyUniformlyOn_iff_forall_isCompact hN).2 fun K hKN hK ↦ ?_⟩
  have h₁ := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K}) (F := F)
    (fun K' hK' ↦ by rw [Set.mem_singleton_iff.1 hK']; exact hK)
    (fun K' hK' p hp ↦ by
      rw [Set.mem_singleton_iff.1 hK'] at hp
      exact (equicontinuousAt_of_locBdd hN hF h (hKN hp)).equicontinuousWithinAt _) φ f).2 (by
        refine tendsto_pi_nhds.2 fun p ↦ hf p.1 (hKN ?_)
        obtain ⟨K', hK', hp⟩ := p.2
        exact Set.mem_singleton_iff.1 hK' ▸ hp)
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h₁) K rfl

/-- A sum of a locally bounded family of holomorphic functions with summable coefficients is
holomorphic. -/
theorem holOn_tsum (hN : IsOpen N) (hF : ∀ i, HolOn X d N (F i)) (h : LocBdd N F) {a : ι → ℂ}
    (ha : Summable fun i ↦ ‖a i‖) : HolOn X d N fun p ↦ ∑' i, a i * F i p := by
  refine holOn_of_locally fun p hp ↦ ?_
  obtain ⟨V, hV, C, hC⟩ := locBdd_iff.1 h p hp
  let N' : Set (space X) := N ∩ interior V
  have hN' : IsOpen N' := hN.inter isOpen_interior
  refine ⟨N', hN'.mem_nhds ⟨hp, mem_interior_iff_mem_nhds.2 hV⟩, ?_⟩
  refine holOn_of_tendstoLocallyUniformlyOn (φ := atTop)
    (F := fun (s : Finset ι) p ↦ ∑ i ∈ s, a i * F i p) hN' (Eventually.of_forall fun s ↦ ?_)
    (tendstoUniformlyOn_tsum (u := fun i ↦ ‖a i‖ * |C|) (ha.mul_right _) fun i q hq ↦ ?_
      ).tendstoLocallyUniformlyOn
  · classical
    refine Finset.induction_on s ?_ fun i s hi hs ↦ ?_
    · simpa only [Finset.sum_empty] using holOn_const N' 0
    · simp only [Finset.sum_insert hi]
      exact ((holOn_const N' (a i)).mul ((hF i).mono Set.inter_subset_left)).add hs
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hC i q (interior_subset hq.2)).trans (le_abs_self C))
      (norm_nonneg _)

end Limit

end MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
