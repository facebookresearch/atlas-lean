/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CATZeroSpaceSharedDefs

import Mathlib.Topology.MetricSpace.ProperSpace
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.Convex.NormedConvexSets

/-!
# Almost geodesic completeness of cocompact CAT(0) spaces

If the full isometry group of a noncompact proper CAT(0) space acts cocompactly, then some
uniform radius suffices for a ray from any point to pass within that radius of any other point.

The proof uses limits of geodesic segments to show that failure of this property would give
bounded continuous deformations missing arbitrarily large balls. Combining the deformations
over a finite colored net would then give a fixed-point-free map factoring through a cube,
contradicting Brouwer's fixed point theorem.

CAT(0) (`IsCATZero`, `MathlibExt.Geometry.CATZeroSpaceSharedDefs`, shared with Q 1.17) is a
nonempty geodesic space with the Berg–Nikolaev four-point condition (`IsCAT0FourPoint`,
MathlibExt), which characterizes CAT(0) among geodesic spaces.

## Attribution
Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q 2.18 (Ross
Geoghegan), https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf. UnsolvedMath record
UM-01100218 (`AMR-010-0218`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
CAT(0) four-point condition characterization: Berg–Nikolaev (`IsCAT0FourPoint`).
-/

@[expose] public section

namespace MathlibExt.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218Wanted

open MathlibExt.Geometry.CATZeroSpaceShared

/-- `γ` is a geodesic ray from `a`: `γ 0 = a` and `γ` is an isometric embedding of `[0, ∞)`. -/
def IsGeodesicRayFrom {X : Type*} [MetricSpace X] (γ : ℝ → X) (a : X) : Prop :=
  γ 0 = a ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|

/-- `X` is almost geodesically complete: there is `R ≥ 0` such that for all `a`, `b` some geodesic
ray from `a` passes within `R` of `b`. -/
def IsAlmostGeodesicallyComplete (X : Type*) [MetricSpace X] : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ a b : X, ∃ γ : ℝ → X, IsGeodesicRayFrom γ a ∧
    ∃ t : ℝ, 0 ≤ t ∧ dist (γ t) b ≤ R

/-- `Isom(X)` acts cocompactly: some compact `K` has `⋃_{g ∈ Isom(X)} g K = X`. -/
def IsIsometryCocompact (X : Type*) [MetricSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : X ≃ᵢ X, x ∈ g '' K

/-- Geoghegan's question (Bestvina Q 2.18), answered: every non-compact proper CAT(0) space on
which `Isom(X)` acts cocompactly is almost geodesically complete. -/
def cocompactCATZeroAlmostGeodesicallyComplete : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X], IsCATZero X → ¬ CompactSpace X →
    IsIsometryCocompact X → IsAlmostGeodesicallyComplete X

open Set Filter Metric
open scoped Topology

variable {X : Type*} [MetricSpace X]

private def clip (d t : ℝ) := min d (max 0 t)

private lemma clip_of_mem {d t : ℝ} (ht : t ∈ Icc 0 d) : clip d t = t := by
  simp [clip, max_eq_right ht.1, min_eq_right ht.2]

private lemma clip_mem {d : ℝ} (hd : 0 ≤ d) (t : ℝ) : clip d t ∈ Icc 0 d :=
  ⟨le_min hd (le_max_left ..), min_le_left ..⟩

private structure Segment (a x : X) (f : ℝ → X) : Prop where
  start : f 0 = a
  finish : f (dist a x) = x
  metric (s t : ℝ) : dist (f s) (f t) = |clip (dist a x) s - clip (dist a x) t|

private lemma exists_segment (hg : IsGeodesicSpace X) (a x : X) :
    ∃ f, Segment a x f := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := hg a x
  refine ⟨fun t ↦ γ (clip (dist a x) t), ?_, ?_, fun s t ↦
    hγ _ (clip_mem dist_nonneg s) _ (clip_mem dist_nonneg t)⟩
  · simpa [clip, dist_nonneg] using h₀
  · simpa [clip, dist_nonneg] using h₁

private lemma Segment.dist_start {a x : X} {f : ℝ → X} (h : Segment a x f) (t : ℝ) :
    dist (f t) a = clip (dist a x) t := by
  nth_rw 1 [← h.start]
  rw [h.metric, clip_of_mem ⟨le_rfl, dist_nonneg⟩, sub_zero,
    abs_of_nonneg (clip_mem dist_nonneg t).1]

private lemma Segment.cont {a x : X} {f : ℝ → X} (h : Segment a x f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  rw [h.metric]
  rw [Real.dist_eq] at hs
  unfold clip
  grind [abs_le, abs_lt]

private lemma segment_unique {a x : X} (hc : IsCAT0FourPoint X) {f g : ℝ → X}
    (hf : Segment a x f) (hg : Segment a x g) : f = g := by
  let S := Icc 0 (dist a x) ∩ {t | f t = g t}
  have hcv : Convex ℝ S := by
    apply (NormedConvexSets.convex_iff_midpoint_mem
      (isClosed_Icc.inter (isClosed_eq hf.cont hg.cont))).2
    rintro s ⟨hs, hes⟩ t ⟨ht, het⟩
    let m := (1 / 2 : ℝ) * (s + t)
    have hm : m ∈ Icc 0 (dist a x) :=
      ⟨by dsimp [m]; linarith [hs.1, ht.1], by dsimp [m]; linarith [hs.2, ht.2]⟩
    refine ⟨hm, ?_⟩
    change f m = g m
    change f s = g s at hes
    change f t = g t at het
    have H := hc (f s) (f m) (f t) (g m)
    rw [hf.metric, hf.metric, hf.metric, het, hg.metric, hes, hg.metric] at H
    simp only [clip_of_mem hs, clip_of_mem ht, clip_of_mem hm, sq_abs] at H
    apply dist_eq_zero.mp
    nlinarith [dist_nonneg (x := f m) (y := g m), show m = (s+t)/2 by dsimp [m]; ring]
  have hI := hcv.ordConnected.out (show 0 ∈ S from
    ⟨⟨le_rfl, dist_nonneg⟩, hf.start.trans hg.start.symm⟩)
    (show dist a x ∈ S from ⟨⟨dist_nonneg, le_rfl⟩, hf.finish.trans hg.finish.symm⟩)
  funext t
  let u := clip (dist a x) t
  have hu := clip_mem (dist_nonneg (x := a) (y := x)) t
  have hft : f t = f u := dist_eq_zero.mp (by rw [hf.metric, clip_of_mem hu, sub_self, abs_zero])
  have hgt : g t = g u := dist_eq_zero.mp (by rw [hg.metric, clip_of_mem hu, sub_self, abs_zero])
  exact hft.trans ((hI hu).2.trans hgt.symm)

private lemma compact_limit {ι : Type*} (U : Ultrafilter ι) {f : ι → X}
    {a : X} {r : ℝ} [ProperSpace X] (hb : ∀ᶠ i in (U : Filter ι), dist (f i) a ≤ r) :
    ∃ x, Tendsto f (U : Filter ι) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall a r).ultrafilter_le_nhds (U.map f) (by
    rwa [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map])
  exact ⟨x, hx⟩

private noncomputable def seg (hg : IsGeodesicSpace X) (a x : X) : ℝ → X :=
  (exists_segment hg a x).choose

private lemma seg_spec (hg : IsGeodesicSpace X) (a x : X) : Segment a x (seg hg a x) :=
  (exists_segment hg a x).choose_spec

private lemma clip_lip (d s t : ℝ) : |clip d s - clip d t| ≤ |s - t| := by
  unfold clip
  grind [abs_le, le_abs_self, neg_le_abs]

private lemma point_limits [ProperSpace X] {ι : Type*} (U : Ultrafilter ι) (a : X)
    (x : ι → X) (hg : IsGeodesicSpace X) :
    ∃ p : ℝ → X, ∀ t, Tendsto (fun i ↦ seg hg a (x i) t) (U : Filter ι) (𝓝 (p t)) := by
  choose p hp using fun t : ℝ ↦ compact_limit U (a := a) (r := max 0 t)
    (Eventually.of_forall fun i ↦
      ((seg_spec hg a (x i)).dist_start t).le.trans (min_le_right ..))
  exact ⟨p, hp⟩

private lemma cont_seg [ProperSpace X] (hg : IsGeodesicSpace X) (hc : IsCAT0FourPoint X)
    (a : X) : Continuous (fun z : X × ℝ ↦ seg hg a z.1 z.2) := by
  apply continuous_iff_continuousAt.2
  intro z
  apply (tendsto_iff_ultrafilter ..).2
  intro U hU
  have hx : Tendsto Prod.fst (U : Filter (X × ℝ)) (𝓝 z.1) :=
    continuous_fst.continuousAt.mono_left hU
  have hd := (tendsto_const_nhds (x := a)).dist hx
  obtain ⟨p, hp⟩ := point_limits U a Prod.fst hg
  have eval_limit {v : X × ℝ → ℝ} {t : ℝ} (hv : Tendsto v (U : Filter _) (𝓝 t)) :
      Tendsto (fun i ↦ seg hg a i.1 (v i)) (U : Filter _) (𝓝 (p t)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hstep (i : X × ℝ) :
        dist (seg hg a i.1 (v i)) (seg hg a i.1 t) ≤ |v i - t| :=
      ((seg_spec hg a i.1).metric (v i) t).le.trans (clip_lip ..)
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦
      (dist_triangle _ (seg hg a i.1 t) _).trans (add_le_add (hstep i) le_rfl))
    simpa [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.1 hv).add
      (tendsto_iff_dist_tendsto_zero.1 (hp t))
  have hseg : Segment a z.1 p := by
    constructor
    · exact tendsto_nhds_unique (hp 0) (tendsto_const_nhds.congr
        fun i ↦ (seg_spec hg a i.1).start.symm)
    · exact tendsto_nhds_unique (eval_limit hd)
        (hx.congr fun i ↦ (seg_spec hg a i.1).finish.symm)
    · intro s t
      apply tendsto_nhds_unique ((hp s).dist (hp t))
      have hs := hd.min (tendsto_const_nhds (x := max 0 s))
      have ht := hd.min (tendsto_const_nhds (x := max 0 t))
      exact (hs.sub ht).abs.congr fun i ↦ ((seg_spec hg a i.1).metric s t).symm
  rw [segment_unique hc hseg (seg_spec hg a z.1)] at eval_limit
  exact eval_limit (continuous_snd.continuousAt.mono_left hU)

private lemma ray_limit [ProperSpace X] {ι : Type*} (U : Ultrafilter ι) (a : X) (x : ι → X)
    (hg : IsGeodesicSpace X) (hfar : ∀ r : ℝ, ∀ᶠ i in (U : Filter ι), r ≤ dist a (x i)) :
    ∃ p, IsGeodesicRayFrom p a ∧
      ∀ t, Tendsto (fun i ↦ seg hg a (x i) t) (U : Filter ι) (𝓝 (p t)) := by
  obtain ⟨p, hp⟩ := point_limits U a x hg
  refine ⟨p, ⟨?_, ?_⟩, hp⟩
  · exact tendsto_nhds_unique (hp 0)
      (tendsto_const_nhds.congr fun i ↦ (seg_spec hg a (x i)).start.symm)
  · intro s t hs ht
    apply tendsto_nhds_unique ((hp s).dist (hp t))
    apply tendsto_const_nhds.congr'
    filter_upwards [hfar s, hfar t] with i his hit
    rw [(seg_spec hg a (x i)).metric, clip_of_mem ⟨hs, his⟩, clip_of_mem ⟨ht, hit⟩]

private lemma exists_ray [ProperSpace X] (hg : IsGeodesicSpace X) (hn : ¬ CompactSpace X)
    (a : X) : ∃ p, IsGeodesicRayFrom p a := by
  have far (r : ℝ) : ∃ x, r < dist a x := by
    by_contra! h
    apply hn
    apply isCompact_univ_iff.mp
    apply (isCompact_closedBall a r).of_isClosed_subset isClosed_univ
    exact fun x _ ↦ (dist_comm x a).le.trans (h x)
  choose x hx using far
  let U := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨p, hp, -⟩ := ray_limit U a x hg (fun r ↦ Ultrafilter.of_le _
    ((eventually_ge_atTop r).mono fun s hrs ↦ hrs.trans (hx s).le))
  exact ⟨p, hp⟩

private lemma retract_misses [ProperSpace X] (hg : IsGeodesicSpace X) {a b : X} {r : ℝ}
    (hab : r < dist a b)
    (hmiss : ∀ p, IsGeodesicRayFrom p a → ∀ t, 0 ≤ t → 2 * r < dist (p t) b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, r < dist (seg hg a x (dist a x - D)) b := by
  by_contra! hn
  choose x hx using fun k : ℝ ↦ hn (max 0 k) (le_max_left ..)
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have large (s : ℝ) : ∀ᶠ k in (U : Filter ℝ), s ≤ k :=
    Ultrafilter.of_le _ (eventually_ge_atTop s)
  let time (k : ℝ) := dist a (x k) - max 0 k
  have dpos (k : ℝ) : max 0 k < dist a (x k) := by
    by_contra! h
    have hzero : seg hg a (x k) (time k) = a := by
      apply dist_eq_zero.mp
      rw [(seg_spec hg a (x k)).dist_start]
      simp [clip, time, max_eq_left (sub_nonpos.mpr h), dist_nonneg]
    exact hab.not_ge (hzero ▸ hx k)
  have hfar (s : ℝ) : ∀ᶠ k in (U : Filter ℝ), s ≤ dist a (x k) :=
    (large s).mono fun k hk ↦ hk.trans ((le_max_right 0 k).trans (dpos k).le)
  obtain ⟨p, hp, hlim⟩ := ray_limit U a x hg hfar
  let s := dist a b
  apply (hmiss p hp s dist_nonneg).not_ge
  apply le_of_tendsto ((hlim s).dist (tendsto_const_nhds (x := b)))
  filter_upwards [hfar s] with k hk
  let z := seg hg a (x k) (time k)
  have ht : time k ∈ Icc 0 (dist a (x k)) :=
    ⟨sub_nonneg.mpr (dpos k).le, sub_le_self _ (le_max_left ..)⟩
  have hz : dist z a = time k := (seg_spec hg a (x k)).dist_start _ |>.trans (clip_of_mem ht)
  have hb : dist z b ≤ r := hx k
  have hst : |s - time k| ≤ r := by
    rw [abs_le]
    dsimp [s]
    constructor <;> linarith [dist_triangle z b a, dist_triangle a z b, dist_comm a z,
      dist_comm b a]
  have hd := (seg_spec hg a (x k)).metric s (time k)
  rw [clip_of_mem ⟨dist_nonneg, hk⟩, clip_of_mem ht] at hd
  linarith [dist_triangle (seg hg a (x k) s) z b, show dist (seg hg a (x k) s) z ≤ r
    from hd.le.trans hst]

private lemma cobounded (h : IsIsometryCocompact X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, ∃ g : X ≃ᵢ X, dist (g x) y ≤ L := by
  obtain ⟨K, hk, hK⟩ := h
  refine ⟨diam K, diam_nonneg, fun x y ↦ ?_⟩
  obtain ⟨g, u, hu, rfl⟩ := hK x
  obtain ⟨k, v, hv, rfl⟩ := hK y
  exact ⟨g.symm.trans k, by simpa [k.dist_eq] using dist_le_diam_of_mem hk.isBounded hu hv⟩

private structure Motion (X : Type*) [MetricSpace X] (b : X) (r D : ℝ) where
  move : ℝ × X → X
  cont : Continuous move
  start (y : X) : move (0, y) = y
  bound (u : ℝ) (hu : u ∈ Icc 0 1) (y : X) : dist (move (u, y)) y ≤ D
  miss (y : X) : r < dist (move (1, y)) b

private lemma motions [ProperSpace X] (hc : IsCATZero X) (hn : ¬ CompactSpace X)
    (hco : IsIsometryCocompact X) (hbad : ¬ IsAlmostGeodesicallyComplete X) :
    ∀ r : ℝ, 0 ≤ r → ∃ D : ℝ, 0 ≤ D ∧ ∀ b : X, Nonempty (Motion X b r D) := by
  obtain ⟨L, hL, orbit⟩ := cobounded hco
  change ¬ ∃ R : ℝ, 0 ≤ R ∧ ∀ a b : X, ∃ γ : ℝ → X, IsGeodesicRayFrom γ a ∧
    ∃ t : ℝ, 0 ≤ t ∧ dist (γ t) b ≤ R at hbad
  push Not at hbad
  intro r hr
  obtain ⟨a, b, hmiss⟩ := hbad (2 * (r + L)) (by positivity)
  obtain ⟨p, hp⟩ := exists_ray hc.2.1 hn a
  have hab := hmiss p hp 0 le_rfl
  rw [hp.1] at hab
  obtain ⟨D, hD, hm⟩ := retract_misses hc.2.1 (by linarith : r + L < dist a b) hmiss
  refine ⟨D, hD, fun c ↦ ?_⟩
  obtain ⟨g, hg⟩ := orbit b c
  let v (z : ℝ × X) := dist a (g.symm z.2) - z.1 * D
  refine ⟨⟨fun z ↦ g (seg hc.2.1 a (g.symm z.2) (v z)), ?_, ?_, ?_, ?_⟩⟩
  · have hv : Continuous v := by dsimp [v]; fun_prop
    exact g.continuous.comp ((cont_seg hc.2.1 hc.2.2 a).comp
      ((g.symm.continuous.comp continuous_snd).prodMk hv))
  · intro y
    simp [v, (seg_spec hc.2.1 a (g.symm y)).finish]
  · intro u hu y
    let x := g.symm y
    change dist (g (seg hc.2.1 a x (dist a x - u * D))) y ≤ D
    conv_lhs => rhs; rw [← g.apply_symm_apply y]
    rw [g.dist_eq]
    change dist (seg hc.2.1 a x (dist a x - u * D)) x ≤ D
    have he := (seg_spec hc.2.1 a x).metric (dist a x - u * D) (dist a x)
    rw [(seg_spec hc.2.1 a x).finish] at he
    calc
      _ ≤ |dist a x - u * D - dist a x| := he.le.trans (clip_lip ..)
      _ = u * D := by
        rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hu.1 hD)]
      _ ≤ D := by simpa using mul_le_mul_of_nonneg_right hu.2 hD
  · intro y
    dsimp [v]
    rw [one_mul]
    have := hm (g.symm y)
    linarith [dist_triangle (g (seg hc.2.1 a (g.symm y) (dist a (g.symm y) - D))) c (g b),
      g.dist_eq (seg hc.2.1 a (g.symm y) (dist a (g.symm y) - D)) b, dist_comm c (g b)]

-- A deformation with finitely many scalar controls factors through a cube.
private def Factors (f : X → X) : Prop :=
  ∃ (n : ℕ) (w : X → Fin n → ℝ) (p : (Fin n → ℝ) → X),
    Continuous w ∧ Continuous p ∧ (∀ x i, w x i ∈ Icc 0 1) ∧ ∀ x, p (w x) = f x

private lemma factors_const (o : X) : Factors (fun _ : X ↦ o) :=
  ⟨0, fun _ _ ↦ 0, fun _ ↦ o, continuous_const, continuous_const,
    fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩

private lemma Factors.step {f : X → X} (hf : Factors f) {H : ℝ × X → X} (hH : Continuous H)
    {u : X → ℝ} (hu : Continuous u) (hI : ∀ x, u x ∈ Icc 0 1) :
    Factors (fun x ↦ H (u x, f x)) := by
  obtain ⟨n, w, p, hw, hp, hwi, h⟩ := hf
  refine ⟨n + 1, fun x ↦ Fin.cons (u x) (w x), fun v ↦ H (v 0, p (fun i ↦ v i.succ)),
    continuous_pi fun i ↦ Fin.cases hu (fun j ↦ (continuous_apply j).comp hw) i,
    hH.comp ((continuous_apply 0).prodMk (hp.comp (continuous_pi fun j ↦ continuous_apply j.succ))),
    fun x i ↦ Fin.cases (hI x) (hwi x) i, fun x ↦ ?_⟩
  simp [h]

private lemma Factors.fixed {f : X → X} (hf : Factors f) : ∃ x, f x = x := by
  obtain ⟨n, w, p, hw, hp, hi, h⟩ := hf
  obtain ⟨v, -, hv⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (K := Icc (0 : Fin n → ℝ) 1) isCompact_Icc (convex_Icc ..)
    ⟨0, le_rfl, zero_le_one⟩ (hw.comp hp).continuousOn
    (fun v _ ↦ ⟨fun i ↦ (hi (p v) i).1, fun i ↦ (hi (p v) i).2⟩)
  exact ⟨p v, (h _).symm.trans (congrArg p hv)⟩

private def weight (c x : X) := min 1 (max 0 (3 - dist x c))

private lemma weight_cont (c : X) : Continuous (weight c) := by unfold weight; fun_prop

private lemma weight_mem (c x : X) : weight c x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma apply_separated {r D : ℝ} (H : ∀ c : X, Motion X c r D) (S : Finset X)
    (sep : (S : Set X).Pairwise (fun c d ↦ 6 ≤ dist c d)) {f : X → X} (hf : Factors f) :
    ∃ g : X → X, Factors g ∧ (∀ x, (∀ c ∈ S, 3 ≤ dist x c) → g x = f x) ∧
      ∀ x c, c ∈ S → dist x c < 3 → g x = (H c).move (weight c x, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, fun _ _ ↦ rfl, by simp⟩
  | @insert b S hb ih =>
    have hsep : (S : Set X).Pairwise (fun c d ↦ 6 ≤ dist c d) :=
      sep.mono (by exact_mod_cast Finset.subset_insert b S)
    obtain ⟨g, hg, hoff, hon⟩ := ih hsep
    have apart {c} (hc : c ∈ S) := sep (Finset.mem_insert_self b S)
      (Finset.mem_insert_of_mem hc) (fun he ↦ hb (he ▸ hc))
    refine ⟨fun x ↦ (H b).move (weight b x, g x), hg.step (H b).cont (weight_cont b)
      (weight_mem b), ?_, ?_⟩
    · intro x hx
      change (H b).move (weight b x, g x) = f x
      have hbx := hx b (Finset.mem_insert_self b S)
      have hz : weight b x = 0 := by simp [weight, sub_nonpos.mpr hbx]
      rw [hz, (H b).start]
      exact hoff x fun c hc ↦ hx c (Finset.mem_insert_of_mem hc)
    · intro x c hc hxc
      change (H b).move (weight b x, g x) = (H c).move (weight c x, f x)
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [hoff x]
        intro d hd
        linarith [apart hd, dist_triangle c x d, dist_comm c x]
      · have hbx : 3 ≤ dist x b := by
          linarith [apart hc, dist_triangle b x c, dist_comm b x]
        have hz : weight b x = 0 := by simp [weight, sub_nonpos.mpr hbx]
        rw [hz, (H b).start, hon x c hc hxc]

private lemma avoid_layers (o : X)
    (push : ∀ r : ℝ, 0 ≤ r → ∃ D : ℝ, 0 ≤ D ∧ ∀ c : X, Nonempty (Motion X c r D))
    (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, ∀ C : Fin n → Finset X,
      (∀ i, (C i : Set X).Pairwise (fun c d ↦ 6 ≤ dist c d)) →
      ∃ f : X → X, Factors f ∧ (∀ x, dist (f x) o ≤ B) ∧
        ∀ x i c, c ∈ C i → dist x c ≤ 2 → r < dist (f x) x := by
  induction n generalizing r with
  | zero => exact ⟨0, fun _ _ ↦ ⟨_, factors_const o, by simp, fun _ i ↦ Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨D, hD, hH⟩ := push (r + 2) (by linarith)
    let H (c : X) := (hH c).some
    obtain ⟨B, hB⟩ := ih (r + D) (add_nonneg hr hD)
    refine ⟨B + D, fun C hs ↦ ?_⟩
    obtain ⟨f, hf, hfB, hfr⟩ := hB (fun i ↦ C i.succ) (fun i ↦ hs i.succ)
    obtain ⟨g, hg, hoff, hon⟩ := apply_separated H (C 0) (hs 0) hf
    have hb (x : X) : dist (g x) (f x) ≤ D := by
      by_cases h : ∃ c ∈ C 0, dist x c < 3
      · obtain ⟨c, hc, hd⟩ := h
        rw [hon x c hc hd]
        exact (H c).bound _ (weight_mem c x) _
      · push Not at h
        rwa [hoff x h, dist_self]
    refine ⟨g, hg, fun x ↦ by linarith [dist_triangle (g x) (f x) o, hfB x, hb x], ?_⟩
    intro x i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro c hc hd
      have hw : weight c x = 1 := by unfold weight; grind
      rw [hon x c hc (by linarith), hw]
      linarith [(H c).miss (f x), dist_triangle ((H c).move (1, f x)) x c]
    · intro c hc hd
      linarith [hfr x j c hc hd, hb x, dist_triangle (f x) (g x) x, dist_comm (f x) (g x)]

private lemma finite_net (o : X) [ProperSpace X] (R ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset X, ∀ x, dist x o ≤ R → ∃ y ∈ T, dist x y < ε := by
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall o R).elim_nhds_subcover (fun y ↦ ball y ε)
    (fun _ _ ↦ ball_mem_nhds _ hε)
  exact ⟨T, fun x hx ↦ by simpa using hT (show x ∈ closedBall o R from hx)⟩

-- Transport every radius-six configuration to the same totally bounded region.
private lemma packing_bound [ProperSpace X] (o : X) (hco : IsIsometryCocompact X) :
    ∃ N : ℕ, ∀ y : X, ∀ v : Fin (N + 1) → X, (∀ i, dist (v i) y ≤ 6) →
      (∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)) → False := by
  classical
  obtain ⟨L, -, orbit⟩ := cobounded hco
  obtain ⟨T, hT⟩ := finite_net o (6 + L) (1/3) (by norm_num)
  refine ⟨T.card, fun y v hy hsep ↦ ?_⟩
  obtain ⟨g, hg⟩ := orbit y o
  have near (i) : ∃ c : T, dist (g (v i)) c < 1/3 := by
    obtain ⟨c, hc, hd⟩ := hT (g (v i)) (by
      linarith [dist_triangle (g (v i)) (g y) o, g.dist_eq (v i) y, hy i])
    exact ⟨⟨c, hc⟩, hd⟩
  choose c hc using near
  have inj : Function.Injective c := by
    intro i j he
    by_contra hij
    have hj := hc j
    rw [← he] at hj
    linarith [hc i, dist_triangle_right (g (v i)) (g (v j)) (c i), g.dist_eq (v i) (v j),
      hsep i j hij]
  simpa using Fintype.card_le_of_injective c inj

private lemma color_net {N : ℕ}
    (hpack : ∀ y : X, ∀ v : Fin (N + 1) → X, (∀ i, dist (v i) y ≤ 6) →
      (∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)) → False) (T : Finset X) :
    ∃ C : Fin (N + 1) → Finset X,
      (∀ i, (C i : Set X).Pairwise (fun c d ↦ 6 ≤ dist c d)) ∧
      ∀ y ∈ T, ∃ i, ∃ c ∈ C i, dist y c ≤ 1 := by
  classical
  let separated (p q : X × Fin (N + 1)) :=
    1 ≤ dist p.1 q.1 ∧ (p.2 = q.2 → 6 ≤ dist p.1 q.1)
  have greedy (U : Finset X) : ∃ A : Finset (X × Fin (N + 1)),
      (A : Set _).Pairwise separated ∧ ∀ y ∈ U, ∃ p ∈ A, dist y p.1 ≤ 1 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert y U _ ih =>
      obtain ⟨A, hs, hA⟩ := ih
      by_cases h : ∃ p ∈ A, dist y p.1 ≤ 1
      · exact ⟨A, hs, fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun e ↦ e ▸ h) (hA z)⟩
      have free : ∃ i, ∀ p ∈ A, p.2 = i → 6 ≤ dist y p.1 := by
        by_contra! hall
        choose v hv he hd using hall
        apply hpack y (fun i ↦ (v i).1) (fun i ↦ (dist_comm ..).le.trans (hd i).le)
        intro i j hij
        exact (hs (hv i) (hv j) fun eq ↦ hij ((he i).symm.trans
          ((congrArg Prod.snd eq).trans (he j)))).1
      obtain ⟨i, hi⟩ := free
      push Not at h
      let p : X × Fin (N + 1) := (y, i)
      have hsep (q) (hq : q ∈ A) : separated p q :=
        ⟨(h q hq).le, fun eq ↦ hi q hq eq.symm⟩
      refine ⟨insert p A, ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact hsep v hv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · obtain ⟨h₁, h₂⟩ := hsep u hu
            exact ⟨(dist_comm ..).ge.trans' h₁, fun e ↦ (dist_comm ..).ge.trans' (h₂ e.symm)⟩
          · exact hs hu hv huv
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨p, Finset.mem_insert_self .., by simp [p]⟩
        · obtain ⟨q, hq, hdist⟩ := hA z hz
          exact ⟨q, Finset.mem_insert_of_mem hq, hdist⟩
  obtain ⟨A, hs, hA⟩ := greedy T
  let C (i : Fin (N + 1)) := (A.filter fun p ↦ p.2 = i).image Prod.fst
  have mem (i) (x : X) : x ∈ C i ↔ (x, i) ∈ A := by
    simp [C, Finset.mem_image, and_assoc]
  refine ⟨C, ?_, ?_⟩
  · intro i c hc d hd hcd
    exact (hs ((mem i c).1 hc) ((mem i d).1 hd) (fun e ↦ hcd (congrArg Prod.fst e))).2 rfl
  · intro y hy
    obtain ⟨⟨c, i⟩, hc, hd⟩ := hA y hy
    exact ⟨i, c, (mem i c).2 hc, hd⟩

/--
Resolved true: Geoghegan and Ontaneda proved that every non-compact proper CAT(0) space on which the
full isometry group acts cocompactly is almost geodesically complete (Ontaneda had the case of a
cocompact group with discrete orbits). Source: M. Bestvina, Questions in Geometric Group Theory
(updated July 2004), Q 2.18 (Ross Geoghegan),
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf; resolution: R. Geoghegan and P.
Ontaneda, Boundaries of cocompact proper CAT(0) spaces, Topology 46 (2007), 129-137,
arXiv:math/0407506 (as 'Cocompact proper CAT(0) spaces'), Theorem 5: "Every non-compact cocompact
proper CAT(0) space is almost geodesically complete" (cocompact: a compact generating domain for the
full isometry group), from Theorem 1 and Ontaneda's Theorem A, https://arxiv.org/abs/math/0407506.
-/
public theorem cocompactCATZeroAlmostGeodesicallyComplete_holds :
    cocompactCATZeroAlmostGeodesicallyComplete := by
  intro X _ _ hc hn hco
  by_contra hbad
  obtain ⟨o⟩ := hc.1
  obtain ⟨N, hN⟩ := packing_bound o hco
  obtain ⟨B, hB⟩ := avoid_layers o (motions hc hn hco hbad) (N + 1) 0 le_rfl
  obtain ⟨T, hT⟩ := finite_net o B 1 one_pos
  obtain ⟨C, hsep, hC⟩ := color_net hN T
  obtain ⟨f, hf, hbound, hmove⟩ := hB C hsep
  obtain ⟨x, hfix⟩ := hf.fixed
  obtain ⟨y, hy, hxy⟩ := hT x (hfix ▸ hbound x)
  obtain ⟨i, c, hcC, hyc⟩ := hC y hy
  have hpos := hmove x i c hcC (by linarith [dist_triangle x y c])
  simp [hfix] at hpos

end MathlibExt.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218Wanted
