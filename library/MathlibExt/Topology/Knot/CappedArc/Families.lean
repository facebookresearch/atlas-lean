/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Rounding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Comparing smooth approximations of loops

Control the derivative in one scalar projection near each point. For parameters
farther apart, use convergence and separation on the limiting curve. Compactness
on a period makes these conclusions simultaneous.
-/

@[expose] public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace

variable {ι : Type*} {l : Filter ι} {f : ℝ → R3} {F G : ι → ℝ → R3}

/-- A period-one parametrization of a simple closed curve in three-space.
It is continuous and injective on every half-open interval of length one. -/
structure Loop (f : ℝ → R3) : Prop where
  continuous : Continuous f
  periodic : Function.Periodic f 1
  simple : ∀ x y, x < y → y < x + 1 → f x ≠ f y

/-- Every smooth regular simple loop of period one is a continuous simple loop of period one. -/
theorem SmoothLoop.loop (h : SmoothLoop f) : Loop f :=
  ⟨h.smooth.continuous, h.periodic, h.simple⟩

private theorem onPeriod (hc : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (h : ∀ z ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1 / 2), deriv f z.1 ≠ 0 ∧
      (0 < z.2 → f z.1 ≠ f (z.1 + z.2))) : SmoothLoop f := by
  have near (x y : ℝ) (h₁ : x < y) (h₂ : y ≤ x + 1 / 2) : f x ≠ f y := by
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one x 0
    have hz : (x - k • (1 : ℝ), y - x) ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1 / 2) :=
      ⟨⟨hk.1, sub_nonneg.mpr h₁.le⟩, ⟨by simpa using hk.2.le, by dsimp; linarith⟩⟩
    have e := (h _ hz).2 (sub_pos.mpr h₁)
    dsimp only at e
    rwa [show x - k • (1 : ℝ) + (y - x) = y - k • (1 : ℝ) by abel,
      hp.sub_zsmul_eq, hp.sub_zsmul_eq] at e
  refine ⟨hc, hp, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one x 0
    have hz : (x - k • (1 : ℝ), 0) ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1 / 2) :=
      ⟨⟨hk.1, le_rfl⟩, ⟨by simpa using hk.2.le, by norm_num⟩⟩
    have e : deriv f (x - k • (1 : ℝ)) ≠ 0 := (h _ hz).1
    rwa [← deriv_comp_sub_const, show (fun y => f (y - k • (1 : ℝ))) = f from
      funext fun _ => hp.sub_zsmul_eq k] at e
  · intro x y h₁ h₂
    rcases le_or_gt y (x + 1 / 2) with hy | hy
    · exact near x y h₁ hy
    have e := near y (x + 1) h₂ (by linarith)
    rw [hp] at e
    exact e.symm

/-- On a convex set, a strictly positive projected derivative of a smooth
curve gives a strictly increasing projection by `strictMonoOn_of_deriv_pos`. -/
theorem strictMono_projection {U : Set ℝ} (hU : Convex ℝ U) (hc : ContDiff ℝ ∞ f)
    {L : R3 →L[ℝ] ℝ} (h : ∀ s ∈ U, 0 < L (deriv f s)) : StrictMonoOn (L ∘ f) U := by
  refine strictMonoOn_of_deriv_pos hU (L.continuous.comp hc.continuous).continuousOn ?_
  intro x hx
  rw [(L.hasFDerivAt.comp_hasDerivAt x (hc.differentiable (by norm_num) x).hasDerivAt).deriv]
  exact h x (interior_subset hx)

private theorem eventuallySmooth (hf : Loop f)
    (hc : ∀ᶠ i in l, ContDiff ℝ ∞ (F i) ∧ Function.Periodic (F i) 1)
    (ht : ∀ x, Tendsto (fun z : ι × ℝ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    (hp : ∀ x, ∃ L : R3 →L[ℝ] ℝ, ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝 x, 0 < L (deriv (F z.1) z.2)) :
    ∀ᶠ i in l, SmoothLoop (F i) := by
  let K := Icc ((0, 0) : ℝ × ℝ) (1, 1 / 2)
  let P (i : ι) (z : ℝ × ℝ) := deriv (F i) z.1 ≠ 0 ∧
    (0 < z.2 → F i z.1 ≠ F i (z.1 + z.2))
  have he : ∀ᶠ z : ι × ℝ × ℝ in l ×ˢ 𝓝ˢ K, P z.1 z.2 := by
    apply (show IsCompact K from isCompact_Icc).mem_prod_nhdsSet_of_forall
    rintro ⟨x, d⟩ hz
    rw [nhds_prod_eq]
    let m := l ×ˢ 𝓝 x ×ˢ 𝓝 d
    have hi : Tendsto Prod.fst m l := tendsto_fst
    have hx : Tendsto (fun z : ι × ℝ × ℝ => z.2.1) m (𝓝 x) := tendsto_snd.fst
    have hy : Tendsto (fun z : ι × ℝ × ℝ => z.2.1 + z.2.2) m (𝓝 (x + d)) :=
      hx.add tendsto_snd.snd
    obtain ⟨L, hL⟩ := hp x
    have reg : ∀ᶠ z in m, deriv (F z.1) z.2.1 ≠ 0 := by
      filter_upwards [(hi.prodMk hx).eventually hL] with z h e
      change 0 < L (deriv (F z.1) z.2.1) at h
      simp [e] at h
    change ∀ᶠ z in m, P z.1 z.2
    rcases eq_or_lt_of_le (show 0 ≤ d from hz.1.2) with hd | hd
    · rw [← hd, add_zero] at hy
      obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp hL
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
      have mem := isOpen_Ioo.mem_nhds hab
      filter_upwards [reg, hi.eventually hc, hi.eventually hA, hx.eventually_mem mem,
        hy.eventually_mem mem] with z hr hc' ha hu hv
      have hm : StrictMonoOn (L ∘ F z.1) (Ioo a b) :=
        strictMono_projection (convex_Ioo _ _) hc'.1 (fun _ ht' => hAB ha (hsub ht'))
      exact ⟨hr, fun h e => (hm hu hv (lt_add_of_pos_right _ h)).ne (congrArg L e)⟩
    · have ne := hf.simple x (x + d) (by linarith)
        (by linarith [show d ≤ 1 / 2 from hz.2.2])
      have h := (ht x).comp (hi.prodMk hx)
      have k := (ht (x + d)).comp (hi.prodMk hy)
      have ev := (h.prodMk_nhds k).eventually (isOpen_ne_fun continuous_fst
        continuous_snd |>.eventually_mem (show f x ≠ f (x + d) from ne))
      filter_upwards [reg, ev] with z hr hne
      exact ⟨hr, fun _ => hne⟩
  filter_upwards [hc, he.curry] with i hi h
  exact onPeriod hi.1 hi.2 h.self_of_nhdsSet

private theorem compare (hf : Loop f)
    (hc : ∀ᶠ i in l, ContDiff ℝ ∞ (F i) ∧ Function.Periodic (F i) 1 ∧
      ContDiff ℝ ∞ (G i) ∧ Function.Periodic (G i) 1)
    (ht : ∀ x, Tendsto (fun z : ι × ℝ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) ∧
      Tendsto (fun z : ι × ℝ => G z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    (hp : ∀ x, ∃ L : R3 →L[ℝ] ℝ, ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝 x,
      0 < L (deriv (F z.1) z.2) ∧ 0 < L (deriv (G z.1) z.2)) :
    ∀ᶠ i in l, Carries (F i) (G i) := by
  let m := l ×ˢ 𝓟 (Icc (0 : ℝ) 1)
  let W := fun (z : ι × ℝ) (x : ℝ) => AffineMap.lineMap (F z.1 x) (G z.1 x) z.2
  suffices h : ∀ᶠ z in m, SmoothLoop (W z) from
    h.curry.mono fun i hi => carries_lineMap (eventually_principal.mp hi)
  apply eventuallySmooth hf
  · filter_upwards [tendsto_fst.eventually hc] with z h
    refine ⟨?_, fun x => ?_⟩
    · simp only [W, AffineMap.lineMap_apply_module]
      exact ((contDiff_const (c := 1 - z.2)).smul h.1).add
        ((contDiff_const (c := z.2)).smul h.2.2.1)
    · unfold W
      rw [h.2.1, h.2.2.2]
  · intro x
    have h : Tendsto (fun z : (ι × ℝ) × ℝ => (z.1.1, z.2)) (m ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
      tendsto_fst.fst.prodMk tendsto_snd
    have a := (ht x).1.comp h
    have b := (ht x).2.comp h
    have e := b.sub a
    rw [sub_self] at e
    have hb : IsBoundedUnder (· ≤ ·) (m ×ˢ 𝓝 x) (norm ∘ fun z => z.1.2) := by
      refine ⟨1, eventually_map.mpr ?_⟩
      filter_upwards [tendsto_fst.snd.eventually (eventually_mem_set.mpr
        (show Icc (0 : ℝ) 1 ∈ 𝓟 (Icc 0 1) from mem_principal_self _))] with z hz
      exact (Real.norm_of_nonneg hz.1).le.trans hz.2
    have k := a.add (hb.smul_tendsto_zero e)
    rw [add_zero] at k
    refine k.congr fun z => ?_
    simp only [W, Function.comp_apply, AffineMap.lineMap_apply_module]
    module
  · intro x
    obtain ⟨L, hL⟩ := hp x
    have h : Tendsto (fun z : (ι × ℝ) × ℝ => (z.1.1, z.2)) (m ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
      tendsto_fst.fst.prodMk tendsto_snd
    refine ⟨L, ?_⟩
    have he : ∀ᶠ z in m ×ˢ 𝓝 x, z.1.2 ∈ Icc (0 : ℝ) 1 :=
      tendsto_fst.snd.eventually_mem (mem_principal_self _)
    filter_upwards [he, tendsto_fst.fst.eventually hc, h.eventually hL] with z hz hfg hpos
    obtain ⟨u, v⟩ := hpos
    have da := (hfg.1.differentiable (by norm_num) z.2).hasDerivAt
    have db := (hfg.2.2.1.differentiable (by norm_num) z.2).hasDerivAt
    simp only [W, AffineMap.lineMap_apply_module]
    change 0 < L (deriv ((1 - z.1.2) • F z.1.1 + z.1.2 • G z.1.1) z.2)
    rw [((da.const_smul (1 - z.1.2)).add (db.const_smul z.1.2)).deriv]
    simp only [map_add, map_smul, smul_eq_mul]
    rcases hz.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]; simpa using u
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz.2) u.le) (mul_pos h₀ v)

/-- The curves `F i` are eventually period-one, converge to the simple loop `f`
jointly in the index and parameter, and eventually share a strictly increasing
linear projection with `f` on a neighborhood of each parameter. -/
structure Projects (l : Filter ι) (F : ι → ℝ → R3) (f : ℝ → R3) : Prop where
  loop : Loop f
  periodic : ∀ᶠ i in l, Function.Periodic (F i) 1
  tends : ∀ x, Tendsto (fun z : ι × ℝ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x))
  rises : ∀ x, ∃ (L : R3 →L[ℝ] ℝ) (U : Set ℝ), U ∈ 𝓝 x ∧ StrictMonoOn (L ∘ f) U ∧
    ∀ᶠ i in l, StrictMonoOn (L ∘ F i) U

/-- All sufficiently fine roundings of `f` can be carried to `g` pointwise by
smooth ambient isotopies, one for each mesh. -/
def RoundedTo (f g : ℝ → R3) : Prop := ∀ᶠ n in atTop, Carries (rounding n f) g

/-- Assume `Projects l F f` and fix any map `g`. Eventually along `l`, all sufficiently fine
roundings of `F i` admit smooth ambient isotopies to `g` pointwise if and only if all
sufficiently fine roundings of `f` do. -/
theorem Projects.stable (h : Projects l F f) (g : ℝ → R3) :
    ∀ᶠ i in l, RoundedTo (F i) g ↔ RoundedTo f g := by
  have aux : ∀ᶠ p in l ×ˢ (atTop : Filter ℕ), Carries (rounding p.2 (F p.1)) (rounding p.2 f) := by
    apply compare h.loop
    · filter_upwards [tendsto_fst.eventually h.periodic,
        tendsto_snd.eventually (eventually_gt_atTop 0)] with p hp hn
      exact ⟨smooth_rounding _ _, periodic_rounding hp hn, smooth_rounding _ _,
        periodic_rounding h.loop.periodic hn⟩
    · intro x
      exact ⟨tendsto_rounding tendsto_fst.snd tendsto_snd fun _ hy =>
          (h.tends x).comp (tendsto_fst.fst.prodMk hy),
        tendsto_rounding tendsto_fst.snd tendsto_snd fun _ hy =>
          h.loop.continuous.continuousAt.tendsto.comp hy⟩
    · intro x
      obtain ⟨L, U, hu, hm, hn⟩ := h.rises x
      refine ⟨L, ?_⟩
      exact (positive_rounding tendsto_fst.snd tendsto_snd hu
        (tendsto_fst.fst.eventually hn)).and
          (positive_rounding tendsto_fst.snd tendsto_snd hu (Eventually.of_forall fun _ => hm))
  filter_upwards [aux.curry] with i hi
  exact ⟨fun ht => (hi.and ht).mono fun _ e => e.1.symm.trans e.2,
    fun ht => (hi.and ht).mono fun _ e => e.1.trans e.2⟩

private theorem SmoothLoop.projected_interval (h : SmoothLoop f) (x : ℝ) :
    ∃ (L : R3 →L[ℝ] ℝ) (a b : ℝ), x ∈ Ioo a b ∧ StrictMonoOn (L ∘ f) (Ioo a b) ∧
      ∀ᶠ t in 𝓝 x, 0 < L (deriv f t) := by
  let L := innerSL ℝ (deriv f x)
  have hL : Continuous (fun s => L (deriv f s)) :=
    L.continuous.comp (h.smooth.continuous_deriv (by norm_num))
  have hl : 0 < L (deriv f x) := real_inner_self_pos.mpr (h.regular x)
  have ev := hL.continuousAt.eventually (lt_mem_nhds hl)
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  have hm : StrictMonoOn (L ∘ f) (Ioo a b) :=
    strictMono_projection (convex_Ioo _ _) h.smooth fun _ h' => hab h'
  exact ⟨L, a, b, hx, hm, ev⟩

/-- For a smooth regular simple loop `f` of period one and any map `g`, all sufficiently fine
roundings of `f` admit smooth ambient isotopies to `g` pointwise if and only if there is such an
isotopy from `f` to `g`. -/
theorem SmoothLoop.roundedTo_iff (h : SmoothLoop f) (g : ℝ → R3) :
    RoundedTo f g ↔ Carries f g := by
  have aux : ∀ᶠ n in atTop, Carries (rounding n f) f := by
    apply compare h.loop
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ⟨smooth_rounding _ _, periodic_rounding h.periodic hn, h.smooth, h.periodic⟩
    · intro x
      exact ⟨tendsto_rounding tendsto_fst tendsto_snd fun _ hy =>
        h.smooth.continuous.continuousAt.tendsto.comp hy,
        h.smooth.continuous.continuousAt.tendsto.comp tendsto_snd⟩
    · intro x
      obtain ⟨L, a, b, hx, hm, ev⟩ := h.projected_interval x
      exact ⟨L, (positive_rounding tendsto_fst tendsto_snd (isOpen_Ioo.mem_nhds hx)
        (Eventually.of_forall fun _ => hm)).and (tendsto_snd.eventually ev)⟩
  constructor
  · intro hg
    obtain ⟨_, e, e'⟩ := (aux.and hg).exists
    exact e.symm.trans e'
  exact fun hg => aux.mono fun _ e => e.trans hg

/-- Suppose `S` is preconnected and `A` satisfies `Projects` at every point of `S` relative to
`S`. For any `x, y ∈ S` and any map `g`, all sufficiently fine roundings of `A x` admit smooth
ambient isotopies to `g` pointwise if and only if those of `A y` do. -/
theorem roundedTo_iff_of_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    {A : X → ℝ → R3} (hS : IsPreconnected S)
    (h : ∀ x ∈ S, Projects (𝓝[S] x) A (A x)) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (g : ℝ → R3) : RoundedTo (A x) g ↔ RoundedTo (A y) g :=
  hS.induction₂ (fun a b => RoundedTo (A a) g ↔ RoundedTo (A b) g)
    (fun a ha => ((h a ha).stable g).mono fun _ e => e.symm)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy

/-- Each parameter has a neighborhood on which a continuous linear functional
of the parametrization is strictly increasing. -/
def LocalRise (f : ℝ → R3) : Prop :=
  ∀ t, ∃ (L : R3 →L[ℝ] ℝ) (U : Set ℝ), U ∈ 𝓝 t ∧ StrictMonoOn (L ∘ f) U

/-- For a smooth regular simple loop of period one, each time has a neighborhood on which some
continuous linear projection increases strictly along the loop. -/
theorem SmoothLoop.localRise (h : SmoothLoop f) : LocalRise f := by
  intro x
  obtain ⟨L, a, b, hx, hm, _⟩ := h.projected_interval x
  exact ⟨L, _, isOpen_Ioo.mem_nhds hx, hm⟩

private theorem Loop.reparam (h : Loop f) {r : ℝ → ℝ} (hr : Continuous r) (hm : StrictMono r)
    (hp : ∀ t, r (t + 1) = r t + 1) : Loop (f ∘ r) where
  continuous := h.continuous.comp hr
  periodic x := by simp only [Function.comp_apply, hp, h.periodic _]
  simple x y hxy hy := h.simple _ _ (hm hxy) (by rw [← hp]; exact hm hy)

/-- Precomposing a simple continuous period-one loop with local strict projections
by a continuous strictly increasing lift commuting with translation by one
preserves its eventual rounded comparison with any fixed parametrization. -/
theorem Loop.roundedTo_comp (h : Loop f) (rise : LocalRise f) {r : ℝ → ℝ}
    (hr : Continuous r) (hm : StrictMono r) (hp : ∀ t, r (t + 1) = r t + 1)
    (g : ℝ → R3) : RoundedTo (f ∘ r) g ↔ RoundedTo f g := by
  let v := fun (s t : ℝ) => (1 - s) * t + s * r t
  let A := fun s => f ∘ v s
  have cv : Continuous (fun z : ℝ × ℝ => v z.1 z.2) := by unfold v; fun_prop
  have mv (s) (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono (v s) := by
    intro x y hxy
    unfold v
    rcases hs.1.eq_or_lt with h₀ | h₀
    · simpa [← h₀] using hxy
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr hs.2))
      (mul_lt_mul_of_pos_left (hm hxy) h₀)
  have hv (s) (hs : s ∈ Icc (0 : ℝ) 1) : Loop (A s) :=
    h.reparam (by unfold v; fun_prop) (mv _ hs) (fun t => by unfold v; rw [hp]; ring)
  have pr (s) (hs : s ∈ Icc (0 : ℝ) 1) : Projects (𝓝[Icc (0 : ℝ) 1] s) A (A s) := by
    have ht (t : ℝ) : Tendsto (fun z : ℝ × ℝ => v z.1 z.2)
        (𝓝[Icc (0 : ℝ) 1] s ×ˢ 𝓝 t) (𝓝 (v s t)) := by
      apply (cv.tendsto (s, t)).mono_left
      rw [nhds_prod_eq]
      exact prod_mono nhdsWithin_le_nhds le_rfl
    refine ⟨hv s hs, eventually_mem_nhdsWithin.mono fun i hi => (hv i hi).periodic,
      fun t => (h.continuous.tendsto _).comp (ht t), ?_⟩
    intro t
    obtain ⟨L, U, hu, hl⟩ := rise (v s t)
    obtain ⟨B, hb, C, hc, hbc⟩ := mem_prod_iff.mp ((ht t).eventually_mem hu)
    have sm (i) (hi : i ∈ B) (hi' : i ∈ Icc (0 : ℝ) 1) : StrictMonoOn (L ∘ A i) C :=
      hl.comp ((mv _ hi').strictMonoOn C) fun y h' => @hbc (i, y) ⟨hi, h'⟩
    exact ⟨L, C, hc, sm s (mem_of_mem_nhdsWithin hs hb) hs,
      ((eventually_mem_set.mpr hb).and eventually_mem_nhdsWithin).mono fun _ h' =>
        sm _ h'.1 h'.2⟩
  have e := roundedTo_iff_of_preconnected isPreconnected_Icc pr
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) g
  rwa [show A 1 = f ∘ r by ext1; simp [A, v], show A 0 = f by ext1; simp [A, v]] at e

end MathlibExt.Topology.Knot.CappedArc
