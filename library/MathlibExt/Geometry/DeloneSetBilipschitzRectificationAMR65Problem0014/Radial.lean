/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
import MathlibExt.Geometry.Convex.RadialConvexBody
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# Radial extension with local distortion bounds

The same constant works at every base point but the neighborhood may depend on that point.
This formulation allows pasting on closed sets without controlling angles across the seams.
-/

open Set Function Metric Filter Topology NormedSpace
open scoped NNReal Pointwise

namespace MathlibExt.Geometry.PlanarFilling

/-- An injective map with a uniform two-sided distortion estimate from each base point to
all sufficiently close points in its domain. -/
public structure Chart (s : Set ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f s
  inj : InjOn f s
  distortion : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x,
    dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y)

/-- A compact convex set with nonempty interior. -/
public structure Body (s : Set ℂ) : Prop where
  comp : IsCompact s
  convex : Convex ℝ s
  full : (interior s).Nonempty

variable {s t : Set ℂ} {f g : ℂ → ℂ}

public theorem Chart.comp (hg : Chart t g) (hf : Chart s f) (hm : MapsTo f s t) :
    Chart s (g ∘ f) := by
  obtain ⟨A, hA, ha⟩ := hf.distortion
  obtain ⟨B, hB, hb⟩ := hg.distortion
  refine ⟨hg.cont.comp hf.cont hm, hg.inj.comp hf.inj hm, A * B, mul_nonneg hA hB, ?_⟩
  intro x hx
  have ht := (hf.cont x hx).tendsto_nhdsWithin hm
  filter_upwards [ha x hx, ht.eventually (hb _ (hm hx))] with y hy hz
  constructor
  · exact hz.1.trans ((mul_le_mul_of_nonneg_left hy.1 hB).trans_eq (by ring))
  · exact hy.2.trans ((mul_le_mul_of_nonneg_left hz.2 hA).trans_eq (by simp [mul_assoc]))

public theorem Chart.mono (hf : Chart s f) (hst : t ⊆ s) : Chart t f := by
  obtain ⟨K, hK, hd⟩ := hf.distortion
  exact ⟨hf.cont.mono hst, hf.inj.mono hst, K, hK, fun x hx ↦
    (hd x (hst hx)).filter_mono (nhdsWithin_mono _ hst)⟩

public theorem Chart.congr (hf : Chart s f) (he : EqOn f g s) : Chart s g := by
  obtain ⟨K, hK, hd⟩ := hf.distortion
  refine ⟨hf.cont.congr he.symm, fun x hx y hy h ↦
    hf.inj hx hy ((he hx).trans (h.trans (he hy).symm)), K, hK, ?_⟩
  intro x hx
  filter_upwards [self_mem_nhdsWithin, hd x hx] with y hy h
  rwa [← he hx, ← he hy]

public theorem Chart.paste (hs : IsClosed s) (ht : IsClosed t) (hf : Chart s f) (hg : Chart t f)
    (hi : InjOn f (s ∪ t)) : Chart (s ∪ t) f := by
  obtain ⟨A, hA, ha⟩ := hf.distortion
  obtain ⟨B, hB, hb⟩ := hg.distortion
  refine ⟨hf.cont.union_of_isClosed hg.cont hs ht, hi, max A B, le_max_of_le_left hA, ?_⟩
  intro x _
  rw [nhdsWithin_union, eventually_sup]
  constructor
  · by_cases hx : x ∈ s
    · filter_upwards [ha x hx] with y h
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
        h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · rw [show 𝓝[s] x = ⊥ from notMem_closure_iff_nhdsWithin_eq_bot.mp
        (by rwa [hs.closure_eq])]; simp
  · by_cases hx : x ∈ t
    · filter_upwards [hb x hx] with y h
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),
        h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    · rw [show 𝓝[t] x = ⊥ from notMem_closure_iff_nhdsWithin_eq_bot.mp
        (by rwa [ht.closure_eq])]; simp

private theorem of_bounds (e : ℂ ≃ₜ ℂ) {K L : ℝ≥0} (h : LipschitzWith K e)
    (h' : LipschitzWith L e.symm) : Chart s e := by
  refine ⟨e.continuous.continuousOn, e.injective.injOn, max (K : ℝ) L, by positivity, fun x _ ↦ ?_⟩
  refine Eventually.of_forall fun y ↦ ⟨(h.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg), ?_⟩
  have ha : dist x y ≤ L * dist (e x) (e y) := by simpa using h'.dist_le_mul (e x) (e y)
  exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

public theorem Body.round (h : Body s) :
    ∃ e : ℂ ≃ₜ ℂ, e '' s = closedBall 0 1 ∧ e '' frontier s = sphere 0 1 ∧
      Chart univ e ∧ Chart univ e.symm := by
  obtain ⟨a, ha⟩ := h.full
  let u := Homeomorph.addLeft (-a)
  let S := (-a) +ᵥ s
  have h0 : 0 ∈ interior S := by simpa [S, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using ha
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hs : u '' s = S := rfl
  have hc : IsCompact S := hs ▸ h.comp.image u.continuous
  obtain ⟨R, hout⟩ := hc.isBounded.subset_closedBall 0
  have hR : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨v, _, _, hv, hv', hl, hl'⟩ := RadialConvexBody.radial_distortion (K := S)
    (h.convex.vadd _) hc.isClosed ⟨r, hr.le⟩ ⟨max R 1, hR.le⟩ hr hR hin
    (hout.trans (closedBall_subset_closedBall (le_max_left ..)))
  have hu : LipschitzWith 1 u := (isometry_add_left (-a)).lipschitzWith
  have hu' : LipschitzWith 1 u.symm := by
    simpa [u, Homeomorph.addLeft] using (isometry_add_left a).lipschitzWith
  refine ⟨u.trans v, ?_, ?_, of_bounds _ (hl.comp hu) (hu'.comp hl'),
    of_bounds _ (hu'.comp hl') (hl.comp hu)⟩
  · change (v ∘ u) '' s = _
    rw [image_comp, hs, hv]
  · change (v ∘ u) '' frontier s = _
    rw [image_comp, u.image_frontier, hs, hv']

private noncomputable def cone (f : ℂ → ℂ) (x : ℂ) := ‖x‖ • f (NormedSpace.normalize x)

private theorem cone_norm (hm : MapsTo f (sphere 0 1) (sphere 0 1)) (x : ℂ) : ‖cone f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, cone]
  have hn := mem_sphere_zero_iff_norm.mp (hm (mem_sphere_zero_iff_norm.mpr (norm_normalize hx)))
  rw [cone, norm_smul, hn, mul_one, Real.norm_of_nonneg (norm_nonneg _)]

private theorem cone_dir (hm : MapsTo f (sphere 0 1) (sphere 0 1)) {x : ℂ} (hx : x ≠ 0) :
    NormedSpace.normalize (cone f x) = f (NormedSpace.normalize x) := by
  rw [cone, normalize_smul_of_pos (norm_pos_iff.mpr hx)]
  exact normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp (hm (mem_sphere_zero_iff_norm.mpr (norm_normalize hx))))

private theorem cone_dist {x y a b : ℂ} {K : ℝ} (hK : 0 ≤ K) (hy : y ≠ 0)
    (hb : b ≠ 0) (hax : ‖a‖ = ‖x‖) (hby : ‖b‖ = ‖y‖)
    (hd : dist (NormedSpace.normalize a) (NormedSpace.normalize b) ≤
      K * dist (NormedSpace.normalize x) (NormedSpace.normalize y)) :
    dist a b ≤ (2 * K + 1) * dist x y := by
  have aux {p q : ℂ} (hq : q ≠ 0) : dist (‖p‖ • NormedSpace.normalize q) q ≤ dist p q := by
    calc
      dist (‖p‖ • NormedSpace.normalize q) q = ‖(‖p‖ - ‖q‖) • NormedSpace.normalize q‖ := by
        rw [sub_smul, norm_smul_normalize, dist_eq_norm]
      _ ≤ dist p q := by
        rw [norm_smul, norm_normalize hq, mul_one, Real.norm_eq_abs, dist_eq_norm]
        exact abs_norm_sub_norm_le ..
  have diff (p q : ℂ) : dist p (‖p‖ • NormedSpace.normalize q) =
      ‖p‖ * dist (NormedSpace.normalize p) (NormedSpace.normalize q) := by
    simpa using dist_smul₀ ‖p‖ (NormedSpace.normalize p) (NormedSpace.normalize q)
  have hu : ‖x‖ * dist (NormedSpace.normalize x) (NormedSpace.normalize y) ≤ 2 * dist x y := by
    rw [← diff]
    linarith [dist_triangle_right x (‖x‖ • NormedSpace.normalize y) y, aux (p := x) hy]
  have hv : dist (‖a‖ • NormedSpace.normalize b) b ≤ dist x y := by
    calc
      dist (‖a‖ • NormedSpace.normalize b) b = ‖(‖a‖ - ‖b‖) • NormedSpace.normalize b‖ := by
        rw [sub_smul, norm_smul_normalize, dist_eq_norm]
      _ ≤ dist x y := by
        rw [norm_smul, norm_normalize hb, mul_one, hax, hby, Real.norm_eq_abs, dist_eq_norm]
        exact abs_norm_sub_norm_le ..
  refine (dist_triangle _ (‖a‖ • NormedSpace.normalize b) _).trans ?_
  rw [diff, hax]
  rw [hax] at hv
  linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg x), mul_le_mul_of_nonneg_left hu hK]

private theorem cone_chart (hf : Chart (sphere 0 1) f) (hm : MapsTo f (sphere 0 1) (sphere 0 1)) :
    Chart univ (cone f) := by
  obtain ⟨K, hK, hd⟩ := hf.distortion
  have hnorm := cone_norm hm
  have hne {x} (h : x ≠ 0) : cone f x ≠ 0 := norm_ne_zero_iff.mp (by rwa [hnorm, norm_ne_zero_iff])
  have hs {x : ℂ} (h : x ≠ 0) : NormedSpace.normalize x ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_normalize h)
  have he (x : ℂ) : ∀ᶠ y in 𝓝 x,
      dist (cone f x) (cone f y) ≤ (2 * K + 1) * dist x y ∧
      dist x y ≤ (2 * K + 1) * dist (cone f x) (cone f y) := by
    by_cases hx : x = 0
    · subst x
      apply Eventually.of_forall
      intro y
      have hz : cone f 0 = 0 := by simp [cone]
      rw [hz, dist_zero_left, dist_zero_left, hnorm]
      exact ⟨le_mul_of_one_le_left (norm_nonneg _) (by linarith),
        le_mul_of_one_le_left (norm_nonneg _) (by linarith)⟩
    have hc : ContinuousAt NormedSpace.normalize x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    have ht : Tendsto NormedSpace.normalize (𝓝 x) (𝓝[sphere (0 : ℂ) 1] (NormedSpace.normalize x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc, (eventually_ne_nhds hx).mono fun _ h ↦ hs h⟩
    filter_upwards [eventually_ne_nhds hx, ht.eventually (hd _ (hs hx))] with y hy he
    exact ⟨cone_dist hK hy (hne hy) (hnorm _) (hnorm _)
      (by rw [cone_dir hm hx, cone_dir hm hy]; exact he.1),
      cone_dist hK (hne hy) hy (hnorm _).symm (hnorm _).symm
        (by rw [cone_dir hm hx, cone_dir hm hy]; exact he.2)⟩
  refine ⟨?_, ?_, 2 * K + 1, by positivity, fun x _ ↦ (he x).filter_mono nhdsWithin_le_nhds⟩
  · apply Continuous.continuousOn
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hcon : Tendsto (fun y ↦ (2 * K + 1) * dist x y) (𝓝 x) (𝓝 0) := by
      have hcts : Continuous (fun y ↦ (2 * K + 1) * dist x y) :=
        continuous_const.mul (continuous_const.dist continuous_id)
      simpa only [dist_self, mul_zero] using hcts.tendsto x
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((he x).mono fun _ h ↦ (dist_comm _ _).le.trans h.1) hcon
  · intro x _ y _ h
    have heq : ‖x‖ = ‖y‖ := by rw [← hnorm, h, hnorm]
    by_cases hx : x = 0
    · subst x
      rwa [norm_zero, eq_comm, norm_eq_zero, eq_comm] at heq
    have hy : y ≠ 0 := norm_ne_zero_iff.mp (by rwa [← heq, norm_ne_zero_iff])
    have hd' := hf.inj (hs hx) (hs hy) (by rw [← cone_dir hm hx, h, cone_dir hm hy])
    calc
      _ = ‖x‖ • NormedSpace.normalize x := (norm_smul_normalize x).symm
      _ = y := by rw [hd', heq, norm_smul_normalize]

public theorem convex_fill (hs : Body s) (ht : Body t) (hf : Chart (frontier s) f)
    (he : f '' frontier s = frontier t) : ∃ F, Chart s F ∧ EqOn F f (frontier s) := by
  obtain ⟨a, _, ha, ha₁, ha₂⟩ := hs.round
  obtain ⟨b, _, hb, hb₁, hb₂⟩ := ht.round
  let F := b ∘ f ∘ a.symm
  have hma : MapsTo a.symm (sphere 0 1) (frontier s) := by
    rw [← ha]
    rintro _ ⟨x, hx, rfl⟩; simpa
  have hF : Chart (sphere 0 1) F := hb₁.comp (hf.comp (ha₂.mono (subset_univ _)) hma)
    (fun _ _ ↦ mem_univ _)
  have hm : MapsTo F (sphere 0 1) (sphere 0 1) := by
    intro x hx
    rw [← hb, ← he]
    exact mem_image_of_mem _ (mem_image_of_mem _ (hma hx))
  refine ⟨b.symm ∘ cone F ∘ a, hb₂.comp
    ((cone_chart hF hm).comp (ha₁.mono (subset_univ _)) (fun _ _ ↦ mem_univ _))
    (fun _ _ ↦ mem_univ _), ?_⟩
  intro x hx
  have hn : ‖a x‖ = 1 := mem_sphere_zero_iff_norm.mp (ha ▸ mem_image_of_mem a hx)
  simp [cone, hn, normalize_eq_self_of_norm_eq_one hn, F]

end MathlibExt.Geometry.PlanarFilling
