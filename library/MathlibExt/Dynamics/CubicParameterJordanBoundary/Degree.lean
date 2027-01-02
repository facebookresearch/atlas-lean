/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.CauchyHomology
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LocalNormalForm

/-!
# Degree, fibres and holomorphic logarithms
-/

@[expose] public section

/-!
## Proper holomorphic maps to the disc with one simple zero
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- A proper holomorphic function on a bounded open set to the open unit disc. -/
structure IsProperMap' (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  diff : DifferentiableOn ℂ f U
  mapsTo : MapsTo f U (ball 0 1)
  boundary : ∀ x ∈ frontier U, Tendsto (fun z => ‖f z‖) (𝓝[U] x) (𝓝 1)

/- A proper holomorphic function on a bounded connected open set to the open unit disc. -/
structure IsProperToDisc (U : Set ℂ) (f : ℂ → ℂ) : Prop extends IsProperMap' U f where
  isPreconnected : IsPreconnected U

namespace IsProperMap'

variable {U : Set ℂ} {f : ℂ → ℂ}

theorem analyticAt (h : IsProperMap' U f) {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ f z :=
  h.diff.analyticAt (h.isOpen.mem_nhds hz)

theorem exists_subseq (h : IsProperMap' U f) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {x : ℕ → ℂ}
    (hx : ∀ k, x k ∈ U) (hfx : Tendsto (fun k => f (x k)) atTop (𝓝 a)) :
    ∃ z ∈ U, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) ∧ f z = a := by
  obtain ⟨z, hz, φ, hφ, hφt⟩ := h.isBounded.isCompact_closure.tendsto_subseq
    fun k => subset_closure (hx k)
  have hfφ : Tendsto (fun k => f (x (φ k))) atTop (𝓝 a) := hfx.comp hφ.tendsto_atTop
  by_cases hzU : z ∈ U
  · exact ⟨z, hzU, φ, hφ, hφt, tendsto_nhds_unique
      ((h.analyticAt hzU).continuousAt.tendsto.comp hφt) hfφ⟩
  · exfalso
    have hfr : z ∈ frontier U := h.isOpen.frontier_eq ▸ ⟨hz, hzU⟩
    have h1 := (h.boundary z hfr).comp
      (tendsto_nhdsWithin_iff.2 ⟨hφt, Eventually.of_forall fun k => hx _⟩)
    have h2 := tendsto_nhds_unique h1 hfφ.norm
    rw [mem_ball_zero_iff] at ha
    linarith

/- A proper map to the disc is not locally constant. -/
theorem not_eventually_eq (h : IsProperMap' U f) {x : ℂ} (hx : x ∈ U) :
    ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
  intro hc
  set A : Set ℂ := {z | z ∈ U ∧ ∀ᶠ y in 𝓝 z, f y = f x} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hz'⟩
    filter_upwards [h.isOpen.mem_nhds hz, hz'.eventually_nhds] with y a b using ⟨a, b⟩
  have hAU : A ⊆ U := fun z hz => hz.1
  have hAb : Bornology.IsBounded A := h.isBounded.subset hAU
  -- the frontier is not empty
  have hne : (frontier A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have hcl : IsClopen A := isClopen_iff_frontier_eq_empty.2 h0
    have huniv := hcl.eq_univ ⟨x, hx, hc⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hAb)
  obtain ⟨y, hy⟩ := hne
  rw [hAo.frontier_eq] at hy
  have hyU : y ∉ U := by
    intro hyU
    refine hy.2 ⟨hyU, ?_⟩
    rcases (h.analyticAt hyU).eventually_eq_or_eventually_ne
      (analyticAt_const (v := f x)) with h1 | h1
    · exact h1
    · exfalso
      rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy.1 _ h1
      have hzy : z ≠ y := by rintro rfl; exact hyU |> fun _ => hy.2 hz2
      exact hz1 hzy hz2.2.self_of_nhds
  have hyf : y ∈ frontier U := h.isOpen.frontier_eq ▸ ⟨closure_mono hAU hy.1, hyU⟩
  have hnb : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.1
  have h1 := (h.boundary y hyf).mono_left (nhdsWithin_mono y hAU)
  have h2 : Tendsto (fun z => ‖f z‖) (𝓝[A] y) (𝓝 ‖f x‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hz.2.self_of_nhds]
  have h3 := h.mapsTo hx
  rw [mem_ball_zero_iff, tendsto_nhds_unique h2 h1] at h3
  exact lt_irrefl _ h3

end IsProperMap'

namespace IsProperToDisc

variable {U : Set ℂ} {f : ℂ → ℂ}

/- The values taken at least twice, with multiplicity. -/
def multi (U : Set ℂ) (f : ℂ → ℂ) : Set ℂ :=
  {a | (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ f x = a ∧ f y = a) ∨ ∃ x ∈ U, f x = a ∧ deriv f x = 0}

theorem map_nhds_le (h : IsProperToDisc U f) {z₀ : ℂ} (h0 : z₀ ∈ U) (hs : deriv f z₀ ≠ 0) {x : ℂ}
    (hx : x ∈ U) : ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
  intro hc
  have h1 := (h.diff.analyticOnNhd h.isOpen).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f x)) h.isPreconnected hx hc
  apply hs
  have h2 : f =ᶠ[𝓝 z₀] fun _ => f x := by
    filter_upwards [h.isOpen.mem_nhds h0] with z hz using h1 hz
  rw [h2.deriv_eq, deriv_const]

theorem isOpen_multi (h : IsProperToDisc U f) {z₀ : ℂ} (h0 : z₀ ∈ U) (hs : deriv f z₀ ≠ 0) :
    IsOpen (multi U f) := by
  rw [isOpen_iff_mem_nhds]
  have hnhds : ∀ x ∈ U, 𝓝 (f x) ≤ map f (𝓝 x) := fun x hx =>
    (h.analyticAt hx).eventually_constant_or_nhds_le_map_nhds.resolve_left
      (h.map_nhds_le h0 hs hx)
  rintro a (⟨x, hx, y, hy, hxy, rfl, hfy⟩ | ⟨x, hx, rfl, hd⟩)
  · obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := t2_separation hxy
    have h1 : f '' (V ∩ U) ∈ 𝓝 (f x) :=
      hnhds x hx (image_mem_map ((hV.inter h.isOpen).mem_nhds ⟨hxV, hx⟩))
    have h2 : f '' (W ∩ U) ∈ 𝓝 (f x) := by
      rw [← hfy]; exact hnhds y hy (image_mem_map ((hW.inter h.isOpen).mem_nhds ⟨hyW, hy⟩))
    filter_upwards [h1, h2] with b hb1 hb2
    obtain ⟨p, hp, rfl⟩ := hb1
    obtain ⟨q, hq, hqe⟩ := hb2
    exact Or.inl ⟨p, hp.2, q, hq.2, fun he => Set.disjoint_left.1 hVW hp.1 (he ▸ hq.1), rfl, hqe⟩
  · obtain ⟨m, hm, u, s, hso, hxs, hu0, hu1, hua, hui, hue⟩ :=
      (h.analyticAt hx).exists_eq_add_pow (h.map_nhds_le h0 hs hx)
    -- the order is at least two
    have hm2 : 2 ≤ m := by
      by_contra hcon
      have hm1 : m = 1 := by omega
      subst hm1
      have h1 : f =ᶠ[𝓝 x] fun z => f x + u z := by
        filter_upwards [hso.mem_nhds hxs] with z hz
        rw [hue z hz, pow_one]
      rw [h1.deriv_eq, deriv_const_add] at hd
      exact hu1 hd
    have huD : DifferentiableOn ℂ u (s ∩ U) := fun z hz =>
      (hua z hz.1).differentiableAt.differentiableWithinAt
    have hop := Complex.isOpen_image_of_injOn (hso.inter h.isOpen) huD (hui.mono inter_subset_left)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 0 ⟨x, ⟨hxs, hx⟩, hu0⟩
    have hm0 : m ≠ 0 := by omega
    filter_upwards [ball_mem_nhds (f x) (pow_pos hε m)] with b hb
    rcases eq_or_ne b (f x) with rfl | hbne
    · exact Or.inr ⟨x, hx, rfl, hd⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b - f x) (by omega : 0 < m)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hm0] at hw
      exact hbne (sub_eq_zero.1 hw.symm)
    have hwn : ‖w‖ < ε := by
      rw [mem_ball, dist_eq_norm, ← hw, norm_pow] at hb
      exact lt_of_pow_lt_pow_left₀ m hε.le hb
    have hprim := Complex.isPrimitiveRoot_exp m hm0
    set ω := Complex.exp (2 * Real.pi * Complex.I / m) with hω
    have hω1 : ω ≠ 1 := hprim.ne_one (by omega)
    have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one hm0
    obtain ⟨p, hp, hpe⟩ := hball (show w ∈ ball 0 ε by rwa [mem_ball_zero_iff])
    obtain ⟨q, hq, hqe⟩ := hball (show w * ω ∈ ball 0 ε by
      rwa [mem_ball_zero_iff, norm_mul, hωn, mul_one])
    refine Or.inl ⟨p, hp.2, q, hq.2, ?_, ?_, ?_⟩
    · rintro rfl
      rw [hpe] at hqe
      exact hω1 (mul_left_cancel₀ hw0 (by rw [← hqe, mul_one]))
    · rw [hue p hp.1, hpe, hw]; ring
    · rw [hue q hq.1, hqe, mul_pow, hprim.pow_eq_one, mul_one, hw]; ring

theorem mem_multi_of_mem_closure (h : IsProperToDisc U f) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hc : a ∈ closure (multi U f)) : a ∈ multi U f := by
  obtain ⟨b, hb, hbt⟩ := mem_closure_iff_seq_limit.1 hc
  by_cases hfreq : ∃ᶠ k in atTop, ∃ x ∈ U, f x = b k ∧ deriv f x = 0
  · obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hfreq
    choose x hx hxb hxd using hφ'
    obtain ⟨z, hz, ψ, hψ, hzt, hfz⟩ := h.exists_subseq ha hx
      ((hbt.comp hφ.tendsto_atTop).congr fun k => (hxb k).symm)
    refine Or.inr ⟨z, hz, hfz, ?_⟩
    have h1 := (h.analyticAt hz).deriv.continuousAt.tendsto.comp hzt
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (hxd _).symm)
  · rw [not_frequently] at hfreq
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfreq
    have hb' : ∀ k, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ f x = b (k + N) ∧ f y = b (k + N) := fun k =>
      (hb (k + N)).resolve_right (hN _ (by omega))
    choose x hx y hy hxy hxb hyb using hb'
    have hbN : Tendsto (fun k => b (k + N)) atTop (𝓝 a) := hbt.comp (tendsto_add_atTop_nat N)
    obtain ⟨z, hz, φ, hφ, hzt, hfz⟩ := h.exists_subseq ha hx (hbN.congr fun k => (hxb k).symm)
    obtain ⟨w, hw, ψ, hψ, hwt, hfw⟩ := h.exists_subseq ha (x := fun k => y (φ k)) (fun k => hy _)
      ((hbN.comp hφ.tendsto_atTop).congr fun k => (hyb _).symm)
    have hzt' : Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 z) := hzt.comp hψ.tendsto_atTop
    by_cases hzw : z = w
    · subst hzw
      refine Or.inr ⟨z, hz, hfz, ?_⟩
      by_contra hd
      have h1 : HasStrictDerivAt f (deriv f z) z := (h.analyticAt hz).hasStrictDerivAt
      let e := (h1.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
      have he : e.source ∈ 𝓝 z := e.open_source.mem_nhds
        (h1.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
      obtain ⟨k, hk1, hk2⟩ := ((hzt'.eventually he).and (hwt.eventually he)).exists
      exact hxy _ (e.injOn hk1 hk2 ((hxb _).trans (hyb _).symm))
    · exact Or.inl ⟨z, hz, w, hw, hzw, hfz, hfw⟩

/- A proper holomorphic map to the disc with a single zero, which is simple, is bijective. -/
theorem bijOn (h : IsProperToDisc U f) {z₀ : ℂ} (h0 : z₀ ∈ U) (hz : f z₀ = 0)
    (hs : deriv f z₀ ≠ 0) (hu : ∀ z ∈ U, f z = 0 → z = z₀) : BijOn f U (ball 0 1) := by
  have hball : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnot0 : (0 : ℂ) ∉ multi U f := by
    rintro (⟨x, hx, y, hy, hxy, hfx, hfy⟩ | ⟨x, hx, hfx, hd⟩)
    · exact hxy ((hu x hx hfx).trans (hu y hy hfy).symm)
    · rw [hu x hx hfx] at hd; exact hs hd
  have hempty : ∀ a ∈ ball (0 : ℂ) 1, a ∉ multi U f := by
    intro a ha ham
    have := hball.subset_of_closure_inter_subset (h.isOpen_multi h0 hs) ⟨a, ha, ham⟩
      fun x hx => h.mem_multi_of_mem_closure hx.2 hx.1
    exact hnot0 (this h00)
  refine ⟨h.mapsTo, fun x hx y hy hxy => ?_, ?_⟩
  · by_contra hne
    exact hempty _ (h.mapsTo hx) (Or.inl ⟨x, hx, y, hy, hne, rfl, hxy.symm⟩)
  · refine hball.subset_of_closure_inter_subset ?_ ⟨0, h00, z₀, h0, hz⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      exact ((h.analyticAt hx).eventually_constant_or_nhds_le_map_nhds.resolve_left
        (h.map_nhds_le h0 hs hx)) (image_mem_map (h.isOpen.mem_nhds hx))
    · rintro a ⟨hac, ha⟩
      obtain ⟨b, hb, hbt⟩ := mem_closure_iff_seq_limit.1 hac
      choose x hx hxb using hb
      obtain ⟨z, hz', -, -, -, hfz⟩ := h.exists_subseq ha hx (hbt.congr fun k => (hxb k).symm)
      exact ⟨z, hz', hfz⟩

end IsProperToDisc

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The number of points in a fibre of a proper holomorphic map to the disc
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- `m` is the multiplicity of `f` at `z`: in arbitrarily small neighbourhoods of `z` the value
`f z` is taken only at `z`, and every other nearby value is taken at exactly `m` points. -/
def HasMult (f : ℂ → ℂ) (z : ℂ) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ W ∈ 𝓝 z, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧ (∀ x ∈ V, f x = f z → x = z) ∧
    ∀ᶠ a in 𝓝 (f z), a ≠ f z → (V ∩ f ⁻¹' {a}).encard = m

/- The multiplicity of `f z + u ^ m` at `z`, for `u` injective near `z` with `u z = 0`. -/
theorem hasMult_of_eq_pow {f u : ℂ → ℂ} {z : ℂ} {s : Set ℂ} {m : ℕ} (hm : 1 ≤ m) (hso : IsOpen s)
    (hzs : z ∈ s) (hu0 : u z = 0) (hua : ∀ x ∈ s, AnalyticAt ℂ u x) (hui : InjOn u s)
    (hue : ∀ x ∈ s, f x = f z + u x ^ m) : HasMult f z m := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨hm, fun W hW => ?_⟩
  obtain ⟨W', hW'W, hW'o, hzW'⟩ := _root_.mem_nhds_iff.1 hW
  -- a disc in the image of `u`
  have hso' : IsOpen (s ∩ W') := hso.inter hW'o
  have huD : DifferentiableOn ℂ u (s ∩ W') := fun x hx =>
    (hua x hx.1).differentiableAt.differentiableWithinAt
  have hop := Complex.isOpen_image_of_injOn hso' huD (hui.mono inter_subset_left)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 0 ⟨z, ⟨hzs, hzW'⟩, hu0⟩
  set V : Set ℂ := (s ∩ W') ∩ u ⁻¹' ball 0 ε with hV
  have hVo : IsOpen V := huD.continuousOn.isOpen_inter_preimage hso' isOpen_ball
  have hzV : z ∈ V := ⟨⟨hzs, hzW'⟩, by rw [mem_preimage, hu0]; exact mem_ball_self hε⟩
  refine ⟨V, hVo, hzV, fun x hx => hW'W hx.1.2, fun x hx hfx => ?_, ?_⟩
  · rw [hue x hx.1.1] at hfx
    have h1 : u x ^ m = 0 := by linear_combination hfx
    exact hui hx.1.1 hzs ((pow_eq_zero_iff hm0).1 h1 |>.trans hu0.symm)
  · filter_upwards [ball_mem_nhds (f z) (pow_pos hε m)] with a ha hane
    -- the fibre corresponds to the `m`-th roots of `a - f z`
    set b := a - f z with hb
    have hb0 : b ≠ 0 := sub_ne_zero.2 hane
    have hbn : ‖b‖ < ε ^ m := by rwa [mem_ball, dist_eq_norm] at ha
    have himg : u '' (V ∩ f ⁻¹' {a}) = {w | w ^ m = b} := by
      ext w
      constructor
      · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
        have h1 : f x = a := hxa
        rw [hue x hx.1.1] at h1
        change u x ^ m = b
        rw [hb, ← h1]; ring
      · intro hw
        have hw' : w ^ m = b := hw
        have hwn : ‖w‖ < ε := by
          rw [← hw', norm_pow] at hbn
          exact lt_of_pow_lt_pow_left₀ m hε.le hbn
        obtain ⟨x, hx, hxe⟩ := hball (show w ∈ ball 0 ε by rwa [mem_ball_zero_iff])
        refine ⟨x, ⟨⟨hx, by rw [mem_preimage, hxe, mem_ball_zero_iff]; exact hwn⟩, ?_⟩, hxe⟩
        change f x = a
        rw [hue x hx.1, hxe, hw', hb]; ring
    have hinj : InjOn u (V ∩ f ⁻¹' {a}) := hui.mono fun x hx => hx.1.1.1
    rw [← hinj.encard_image, himg]
    -- count the roots
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq b (by omega : 0 < m)
    have hw₀0 : w₀ ≠ 0 := by rintro rfl; rw [zero_pow hm0] at hw₀; exact hb0 hw₀.symm
    have hprim := Complex.isPrimitiveRoot_exp m hm0
    set ω := Complex.exp (2 * Real.pi * Complex.I / m) with hω
    have hroots : {w : ℂ | w ^ m = b} = (fun k : ℕ => w₀ * ω ^ k) '' (Finset.range m : Set ℕ) := by
      ext w
      constructor
      · intro hw
        have hw' : w ^ m = b := hw
        have h1 : (w / w₀) ^ m = 1 := by rw [div_pow, hw', hw₀, div_self hb0]
        have : NeZero m := ⟨hm0⟩
        obtain ⟨k, hk, hke⟩ := hprim.eq_pow_of_pow_eq_one h1
        refine ⟨k, by simpa using hk, ?_⟩
        simp only [hke]; field_simp
      · rintro ⟨k, -, rfl⟩
        change (w₀ * ω ^ k) ^ m = b
        rw [mul_pow, hw₀, ← pow_mul, mul_comm k m, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
    have hinj2 : InjOn (fun k : ℕ => w₀ * ω ^ k) (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      have hi' : i < m := by simpa using hi
      have hj' : j < m := by simpa using hj
      exact hprim.pow_inj hi' hj' (mul_left_cancel₀ hw₀0 hij)
    rw [hroots, hinj2.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_range]

/- A nonconstant analytic function has a multiplicity at every point. -/
theorem exists_hasMult {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hc : ¬ ∀ᶠ x in 𝓝 z, f x = f z) : ∃ m, HasMult f z m := by
  obtain ⟨m, hm, u, s, hso, hzs, hu0, -, hua, hui, hue⟩ := hf.exists_eq_add_pow hc
  exact ⟨m, hasMult_of_eq_pow hm hso hzs hu0 hua hui hue⟩

namespace IsProperMap'

variable {U : Set ℂ} {f : ℂ → ℂ}

/- The fibre over a value, with multiplicities given by `m`, has total multiplicity `N`. -/
def HasCount (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ) (N : ℕ) : Prop :=
  ∃ (F : Finset ℂ) (m : ℂ → ℕ), (∀ x, x ∈ F ↔ x ∈ U ∧ f x = a) ∧ (∀ x ∈ F, HasMult f x (m x)) ∧
    ∑ x ∈ F, m x = N

theorem finite_fiber (h : IsProperMap' U f) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    {x | x ∈ U ∧ f x = a}.Finite := by
  have hn := fun x (hx : x ∈ U) => h.not_eventually_eq hx
  by_contra hinf
  have hinf' : {x | x ∈ U ∧ f x = a}.Infinite := hinf
  set x : ℕ → ℂ := fun k => (hinf'.natEmbedding _ k : ℂ) with hx
  have hxm : ∀ k, x k ∈ U ∧ f (x k) = a := fun k => (hinf'.natEmbedding _ k).2
  have hxi : Function.Injective x := fun i j hij =>
    (hinf'.natEmbedding _).injective (Subtype.ext hij)
  obtain ⟨z, hz, φ, hφ, hφt, hfz⟩ := h.exists_subseq ha (fun k => (hxm k).1)
    (tendsto_const_nhds.congr fun k => (hxm k).2.symm)
  obtain ⟨m, -, hm⟩ := exists_hasMult (h.analyticAt hz) (hn z hz)
  obtain ⟨V, hV, hzV, -, hVz, -⟩ := hm univ univ_mem
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφt.eventually (hV.mem_nhds hzV))
  have h1 := hVz _ (hN N le_rfl) ((hxm _).2.trans hfz.symm)
  have h2 := hVz _ (hN (N + 1) (by omega)) ((hxm _).2.trans hfz.symm)
  have h3 := hxi (h1.trans h2.symm)
  exact absurd (hφ.injective h3) (by omega)

/- The total multiplicity of the fibres is locally constant. -/
theorem eventually_hasCount (h : IsProperMap' U f) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ N, HasCount U f a N ∧ ∀ᶠ b in 𝓝 a, b ≠ a → {x | x ∈ U ∧ f x = b}.encard = N := by
  classical
  have hn := fun x (hx : x ∈ U) => h.not_eventually_eq hx
  have hfin := h.finite_fiber ha
  set F := hfin.toFinset with hF
  have hFm : ∀ x, x ∈ F ↔ x ∈ U ∧ f x = a := fun x => by simp [hF]
  have hex : ∀ x, ∃ m, x ∈ U → HasMult f x m := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨m, hm⟩ := exists_hasMult (h.analyticAt hx) (hn x hx)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose m hm using hex
  refine ⟨∑ x ∈ F, m x, ⟨F, m, hFm, fun x hx => hm x ((hFm x).1 hx).1, rfl⟩, ?_⟩
  -- disjoint neighbourhoods of the points of the fibre
  obtain ⟨W, hW, hWd⟩ := (F.finite_toSet).t2_separation
  have hV : ∀ x, ∃ V, x ∈ F → IsOpen V ∧ x ∈ V ∧ V ⊆ W x ∩ U ∧
      ∀ᶠ b in 𝓝 a, b ≠ a → (V ∩ f ⁻¹' {b}).encard = m x := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨hxU, hxa⟩ := (hFm x).1 hx
      obtain ⟨V, h1, h2, h3, -, h5⟩ := (hm x hxU).2 (W x ∩ U)
        (((hW x).2.inter h.isOpen).mem_nhds ⟨(hW x).1, hxU⟩)
      rw [hxa] at h5
      exact ⟨V, fun _ => ⟨h1, h2, h3, h5⟩⟩
    · exact ⟨∅, fun h' => absurd h' hx⟩
  choose V hV using hV
  -- nearby fibres lie in the union of the neighbourhoods
  have hcover : ∀ᶠ b in 𝓝 a, ∀ x ∈ U, f x = b → ∃ y ∈ F, x ∈ V y := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨b, hb, hb'⟩ := exists_seq_forall_of_frequently hcon
    have hb'' : ∀ k, ∃ x ∈ U, f x = b k ∧ ∀ y ∈ F, x ∉ V y := fun k => by
      have := hb' k; push Not at this; exact this
    choose x hx hxb hxV using hb''
    obtain ⟨z, hz, φ, hφ, hφt, hfz⟩ := h.exists_subseq ha hx (hb.congr fun k => (hxb k).symm)
    have hzF : z ∈ F := (hFm z).2 ⟨hz, hfz⟩
    obtain ⟨k, hk⟩ := (hφt.eventually ((hV z hzF).1.mem_nhds (hV z hzF).2.1)).exists
    exact hxV _ z hzF hk
  have hall : ∀ᶠ b in 𝓝 a, ∀ x ∈ F, b ≠ a → (V x ∩ f ⁻¹' {b}).encard = m x :=
    (Filter.eventually_all_finset F).2 fun x hx => (hV x hx).2.2.2
  filter_upwards [hcover, hall] with b h1 h2 hba
  have heq : {x | x ∈ U ∧ f x = b} = ⋃ y ∈ F, V y ∩ f ⁻¹' {b} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
      exists_and_right, exists_prop]
    constructor
    · rintro ⟨hx, hxb⟩
      obtain ⟨y, hy, hxy⟩ := h1 x hx hxb
      exact ⟨⟨y, hy, hxy⟩, hxb⟩
    · rintro ⟨⟨y, hy, hxy⟩, hxb⟩
      exact ⟨((hV y hy).2.2.1 hxy).2, hxb⟩
  rw [heq]
  -- add up over the disjoint pieces
  have hdisj : ∀ G ⊆ F, (⋃ y ∈ G, V y ∩ f ⁻¹' {b}).encard = ∑ y ∈ G, m y := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simp
    | insert y G hyG ih =>
      intro hG
      have hyF : y ∈ F := hG (Finset.mem_insert_self _ _)
      rw [Finset.set_biUnion_insert, encard_union_eq, ih ((Finset.subset_insert _ _).trans hG),
        h2 y hyF hba, Finset.sum_insert hyG]
      · push_cast; rfl
      · rw [Set.disjoint_left]
        rintro x ⟨hx, -⟩ hx'
        simp only [mem_iUnion, mem_inter_iff, exists_prop] at hx'
        obtain ⟨w, hw, hxw, -⟩ := hx'
        have hwF : w ∈ F := hG (Finset.mem_insert_of_mem hw)
        have hne : y ≠ w := by rintro rfl; exact hyG hw
        exact Set.disjoint_left.1 (hWd hyF hwF hne) ((hV y hyF).2.2.1 hx).1
          ((hV w hwF).2.2.1 hxw).1
  exact_mod_cast hdisj F subset_rfl

/- **Fibre count.** If the fibre over `0` of a proper holomorphic map to the disc has total
multiplicity `N`, then every fibre has at most `N` points. -/
theorem encard_fiber_le (h : IsProperMap' U f) {N : ℕ}
    (h0 : ∀ᶠ b in 𝓝 (0 : ℂ), b ≠ 0 → {x | x ∈ U ∧ f x = b}.encard = N) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : {x | x ∈ U ∧ f x = a}.encard ≤ N := by
  classical
  choose! c hc using fun a (ha : a ∈ ball (0 : ℂ) 1) => h.eventually_hasCount ha
  -- the total multiplicity is locally constant on the disc
  have hloc : ∀ a ∈ ball (0 : ℂ) 1, ∀ᶠ b in 𝓝 a, b ∈ ball (0 : ℂ) 1 → c b = c a := by
    intro a ha
    have h1 := (hc a ha).2
    rw [_root_.eventually_nhds_iff] at h1
    obtain ⟨t, ht, hto, hat⟩ := h1
    filter_upwards [hto.mem_nhds hat] with b hb hbb
    by_cases hba : b = a
    · rw [hba]
    -- compare both counts at a third point
    have h3 := (hc b hbb).2
    have hne : (𝓝[≠] b).NeBot := inferInstance
    have h4 : ∀ᶠ x in 𝓝[≠] b, (x ≠ a ∧ x ∈ t) ∧
        (x ≠ b → {y | y ∈ U ∧ f y = x}.encard = c b) ∧ x ≠ b := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hba),
        nhdsWithin_le_nhds (hto.mem_nhds hb), nhdsWithin_le_nhds h3, self_mem_nhdsWithin]
        with x a1 a2 a3 a4 using ⟨⟨a1, a2⟩, a3, a4⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := h4.exists
    have e1 := ht x hx1.2 hx1.1
    have e2 := hx2 hx3
    rw [e1] at e2
    exact_mod_cast e2.symm
  have hconst : ∀ a ∈ ball (0 : ℂ) 1, c a = c 0 := by
    intro a ha
    have hpre : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
    refine hpre.constant (f := c) (fun x hx => ?_) ha (mem_ball_self one_pos)
    have : ∀ᶠ b in 𝓝[ball 0 1] x, c b = c x := by
      rw [eventually_nhdsWithin_iff]; exact hloc x hx
    exact (tendsto_const_nhds (x := c x)).congr' (this.mono fun b hb => hb.symm)
  have hc0 : c 0 = N := by
    have hne : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
    have h1 := (hc 0 (mem_ball_self one_pos)).2
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (((h1.and h0).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ) (a := 0))).exists
    have e1 := hx1 hx3
    rw [hx2 hx3] at e1
    exact_mod_cast e1.symm
  obtain ⟨⟨F, m, hF, hm, hs⟩, -⟩ := hc a ha
  have hset : {x | x ∈ U ∧ f x = a} = F := by ext x; simp [hF]
  rw [hset, encard_coe_eq_coe_finsetCard]
  have h1 : F.card ≤ ∑ x ∈ F, m x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => (hm x hx).1
  rw [hs, hconst a ha, hc0] at h1
  exact_mod_cast h1

/- If `z₀` is the only zero, with multiplicity `N`, then every fibre has at most `N` points. -/
theorem encard_fiber_le_of_unique (h : IsProperMap' U f) {z₀ : ℂ} (h0 : z₀ ∈ U) (hz : f z₀ = 0)
    (hu : ∀ x ∈ U, f x = 0 → x = z₀) {N : ℕ} (hN : HasMult f z₀ N) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : {x | x ∈ U ∧ f x = a}.encard ≤ N := by
  refine h.encard_fiber_le ?_ ha
  obtain ⟨V, hVo, hzV, hVU, -, hV⟩ := hN.2 U (h.isOpen.mem_nhds h0)
  rw [hz] at hV
  have hcover : ∀ᶠ b in 𝓝 (0 : ℂ), ∀ x ∈ U, f x = b → x ∈ V := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨b, hb, hb'⟩ := exists_seq_forall_of_frequently hcon
    have hb'' : ∀ k, ∃ x ∈ U, f x = b k ∧ x ∉ V := fun k => by
      have := hb' k; push Not at this; exact this
    choose x hx hxb hxV using hb''
    obtain ⟨z, hz', φ, hφ, hφt, hfz⟩ := h.exists_subseq (mem_ball_self one_pos) hx
      (hb.congr fun k => (hxb k).symm)
    rw [hu z hz' hfz] at hφt
    obtain ⟨k, hk⟩ := (hφt.eventually (hVo.mem_nhds hzV)).exists
    exact hxV _ hk
  filter_upwards [hV, hcover] with b h1 h2 hb0
  rw [← h1 hb0]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hxb⟩; exact ⟨h2 x hx hxb, hxb⟩
  · rintro ⟨hx, hxb⟩; exact ⟨hVU hx, hxb⟩

end IsProperMap'

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Primitives and logarithms on domains with connected complement in the sphere
-/

section

open Set Metric Filter Topology MeasureTheory

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

private noncomputable def om (f : ℂ → ℂ) : ℂ → ℂ →L[ℂ] ℂ :=
  fun z => f z • ContinuousLinearMap.id ℂ ℂ

private def Reach (f : ℂ → ℂ) (U : Set ℂ) (z₀ z I : ℂ) : Prop :=
  ∃ γ : Path z₀ z, γ.IsPiecewiseC1 ∧ range γ ⊆ U ∧ CurveIntegrable (om f) γ ∧
    curveIntegral (om f) γ = I

private theorem segment_step {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hf : ContinuousOn f (ball a r))
    {G : ℂ → ℂ} (hG : ∀ z ∈ ball a r, HasDerivAt G (f z) z) {x y : ℂ} (hx : x ∈ ball a r)
    (hy : y ∈ ball a r) :
    CurveIntegrable (om f) (Path.segment x y) ∧
      curveIntegral (om f) (Path.segment x y) = G y - G x := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ ball a r := fun t ht =>
    (convex_ball a r).lineMap_mem hx hy ht
  have hc : ContinuousOn (fun t : ℝ => om f (AffineMap.lineMap x y t) (y - x)) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => f (AffineMap.lineMap x y t)) (Icc 0 1) :=
      hf.comp (AffineMap.lineMap_continuous).continuousOn hmem
    simp only [om, smul_apply, ContinuousLinearMap.id_apply]
    exact h1.smul continuousOn_const
  have hint : IntervalIntegrable (fun t : ℝ => om f (AffineMap.lineMap x y t) (y - x)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  refine ⟨curveIntegrable_segment.2 hint, ?_⟩
  rw [curveIntegral_segment]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (AffineMap.lineMap x y t))
      (om f (AffineMap.lineMap x y t) (y - x)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun t : ℝ => AffineMap.lineMap x y t) (y - x) t :=
      AffineMap.hasDerivAt_lineMap
    have h2 := (hG _ (hmem t ht)).scomp t h1
    refine h2.congr_deriv ?_
    simp [om, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private theorem Reach.step {f : ℂ → ℂ} {U : Set ℂ} {z₀ a : ℂ} {r : ℝ} (hU : ball a r ⊆ U)
    (hf : ContinuousOn f (ball a r)) {G : ℂ → ℂ} (hG : ∀ z ∈ ball a r, HasDerivAt G (f z) z)
    {x y I : ℂ} (hx : x ∈ ball a r) (hy : y ∈ ball a r) (h : Reach f U z₀ x I) :
    Reach f U z₀ y (I + (G y - G x)) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := segment_step hf hG hx hy
  refine ⟨γ.trans (Path.segment x y), h1.trans (Path.isPiecewiseC1_segment x y), ?_,
    h3.trans h5, ?_⟩
  · rw [Path.trans_range]
    refine union_subset h2 ?_
    rw [Path.range_segment]
    exact ((convex_ball a r).segment_subset hx hy).trans hU
  · rw [curveIntegral_trans h3 h5, h4, h6]

/- A holomorphic function on a connected open set whose complement in the sphere is connected has
a primitive. -/
theorem exists_primitive {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hc : IsConnected (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, fun z hz => absurd hz (notMem_empty z)⟩
  have hloc : ∀ a ∈ U, ∃ r > 0, ball a r ⊆ U ∧ ∃ G : ℂ → ℂ, ∀ z ∈ ball a r,
      HasDerivAt G (f z) z := fun a ha => by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hU a ha
    exact ⟨r, hr, hs, (hf.mono hs).isExactOn_ball⟩
  -- every point of `U` can be reached
  have hreach : U ⊆ {z | z ∈ U ∧ ∃ I, Reach f U z₀ z I} := by
    refine hUc.subset_of_closure_inter_subset ?_ ?_ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro a ⟨ha, I, hI⟩
      obtain ⟨r, hr, hs, G, hG⟩ := hloc a ha
      filter_upwards [ball_mem_nhds a hr] with z hz
      exact ⟨hs hz, _, hI.step hs (hf.continuousOn.mono hs) hG (mem_ball_self hr) hz⟩
    · refine ⟨z₀, hz₀, hz₀, 0, Path.refl z₀, ?_, ?_, ?_, ?_⟩
      · simpa using Path.isPiecewiseC1_segment z₀ z₀
      · rintro _ ⟨t, rfl⟩; simpa using hz₀
      · exact CurveIntegrable.refl _ _
      · exact curveIntegral_refl _ _
    · rintro a ⟨hac, ha⟩
      obtain ⟨r, hr, hs, G, hG⟩ := hloc a ha
      obtain ⟨z, hz, -, I, hI⟩ := mem_closure_iff_nhds.1 hac _ (ball_mem_nhds a hr)
      exact ⟨ha, _, hI.step hs (hf.continuousOn.mono hs) hG hz (mem_ball_self hr)⟩
  -- the value does not depend on the path
  have huniq : ∀ z I₁ I₂, Reach f U z₀ z I₁ → Reach f U z₀ z I₂ → I₁ = I₂ := by
    rintro z _ _ ⟨γ₁, a1, a2, a3, rfl⟩ ⟨γ₂, b1, b2, b3, rfl⟩
    have h1 := (Complex.curveIntegral_eq_zero_of_differentiableOn hU hf).2 hc (γ₁.trans γ₂.symm)
      (a1.trans b1.symm) (by
        rw [Path.trans_range, Path.symm_range]; exact union_subset a2 b2)
    have h2 := curveIntegral_trans a3 b3.symm
    rw [curveIntegral_symm] at h2
    have h3 : curveIntegral (om f) (γ₁.trans γ₂.symm) = 0 := h1
    rw [h3] at h2
    linear_combination -h2
  have hex : ∀ z, ∃ I, z ∈ U → Reach f U z₀ z I := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨-, I, hI⟩ := hreach hz
      exact ⟨I, fun _ => hI⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose F hF using hex
  refine ⟨F, fun a ha => ?_⟩
  obtain ⟨r, hr, hs, G, hG⟩ := hloc a ha
  have h1 : F =ᶠ[𝓝 a] fun z => F a + (G z - G a) := by
    filter_upwards [ball_mem_nhds a hr] with z hz
    exact huniq z _ _ (hF z (hs hz))
      ((hF a ha).step hs (hf.continuousOn.mono hs) hG (mem_ball_self hr) hz)
  exact (((hG a (mem_ball_self hr)).sub_const _).const_add _).congr_of_eventuallyEq h1

/- A nonvanishing holomorphic function on a connected open set whose complement in the sphere is
connected has a holomorphic logarithm. -/
theorem exists_log {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hc : IsConnected (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, g z = Complex.exp (L z) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨F, hF⟩ := exists_primitive hU hUc hc ((hg.deriv hU).div hg hg0)
  have hgd : ∀ z ∈ U, HasDerivAt g (deriv g z) z := fun z hz =>
    ((hg z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hk : ∀ z ∈ U, HasDerivAt (fun z => g z * Complex.exp (-F z)) 0 z := fun z hz => by
    refine ((hgd z hz).mul (hF z hz).neg.cexp).congr_deriv ?_
    have := hg0 z hz
    simp only [Pi.div_apply]
    field_simp; ring
  have hconst : ∀ z ∈ U, g z * Complex.exp (-F z) = g z₀ * Complex.exp (-F z₀) := fun z hz =>
    hU.is_const_of_deriv_eq_zero hUc
      (fun x hx => (hk x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hk x hx).deriv) hz hz₀
  set k := g z₀ * Complex.exp (-F z₀) with hkdef
  have hk0 : k ≠ 0 := mul_ne_zero (hg0 z₀ hz₀) (Complex.exp_ne_zero _)
  refine ⟨fun z => F z + Complex.log k, fun z hz =>
    ((hF z hz).add_const _).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hk0, ← hconst z hz, Complex.exp_neg]
  field_simp

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
