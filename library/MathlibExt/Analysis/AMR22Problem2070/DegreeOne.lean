/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.Coordinates
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A closed holomorphic map with a simple singleton fiber

The interior of the set of points with singleton fibers is also closed: a second preimage
persists by openness, and a critical point forces multiple fibers in a punctured neighborhood.
-/

@[expose] public section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex Set Filter Topology

private lemma collide {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hn : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hd : deriv f a = 0) {s : Set ℂ} (hs : s ∈ 𝓝 a) :
    ∀ᶠ z in 𝓝[≠] a, ∃ w ∈ s, f w = f z ∧ w ≠ z := by
  let g := fun z => f z - f a
  have hg : AnalyticAt ℂ g a := hf.sub analyticAt_const
  have h₀ : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by simpa only [g, sub_eq_zero] using hn
  obtain ⟨n, u, hu, hne, he⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h₀
  have h0 : n ≠ 0 := by
    rintro rfl
    exact hne (by simpa [g, eq_comm] using he.self_of_nhds)
  have h1 : n ≠ 1 := by
    rintro rfl
    have hh : g =ᶠ[𝓝 a] fun z => (z - a) * u z :=
      he.mono fun z hz => by simpa [smul_eq_mul] using hz
    have h := ((hasDerivAt_id' a).sub_const a).mul hu.differentiableAt.hasDerivAt
    have hg' : HasDerivAt g 0 a := by
      simpa [g, hd] using hf.differentiableAt.hasDerivAt.sub_const (f a)
    exact hne (by simpa using (h.congr_of_eventuallyEq hh).unique hg')
  let c := u a ^ (n : ℂ)⁻¹
  have hc : c ^ n = u a := cpow_nat_inv_pow _ h0
  have hc' : c ≠ 0 := fun h => hne (hc.symm.trans (by rw [h, zero_pow h0]))
  let v (z : ℂ) := c * (u z / u a) ^ (n : ℂ)⁻¹
  have hv : AnalyticAt ℂ v a := by
    apply analyticAt_const.mul
    apply (hu.div analyticAt_const hne).cpow analyticAt_const
    change u a / u a ∈ slitPlane
    rw [div_self hne]
    exact one_mem_slitPlane
  have hva : v a = c := by simp [v, div_self hne]
  let k (z : ℂ) := (z - a) * v z
  have hk : AnalyticAt ℂ k a := (analyticAt_id.sub analyticAt_const).mul hv
  have hk₀ : k a = 0 := by simp [k]
  have hk' : deriv k a ≠ 0 := by
    have h := ((hasDerivAt_id' a).sub_const a).mul hv.differentiableAt.hasDerivAt
    change deriv ((fun z => z - a) * v) a ≠ 0
    rw [h.deriv]
    simpa [hva] using hc'
  have heq : ∀ᶠ z in 𝓝 a, f z - f a = k z ^ n := by
    filter_upwards [he] with z hz
    change g z = _
    unfold k v
    rw [hz, smul_eq_mul, mul_pow, mul_pow, hc, cpow_nat_inv_pow _ h0, mul_div_cancel₀ _ hne]
  let ζ := exp (2 * Real.pi * I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n h0
  have ht : Tendsto (fun z => ζ * k z) (𝓝 a) (𝓝 (k a)) := by
    have h := (continuousAt_const (y := ζ)).mul hk.continuousAt
    rw [show 𝓝 (k a) = 𝓝 (ζ * k a) by rw [hk₀, mul_zero]]
    exact h.tendsto
  have hmem : k '' (s ∩ {z | f z - f a = k z ^ n}) ∈ 𝓝 (k a) := by
    rw [← hk.hasStrictDerivAt.map_nhds_eq hk']
    exact mem_map_iff_exists_image.mpr ⟨_, inter_mem hs heq, Subset.rfl⟩
  have hz' : ∀ᶠ z in 𝓝[≠] a, k z ≠ 0 := by
    have hh := hk.hasStrictDerivAt.eventually_left_inverse hk'
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
    intro hz₀
    rw [hz₀, ← hk₀, hh.self_of_nhds] at hz
    exact hza hz.symm
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hz',
    (ht.eventually (show ∀ᶠ w in 𝓝 (k a), w ∈ k '' (s ∩ {z | f z - f a = k z ^ n}) from
      hmem)).filter_mono nhdsWithin_le_nhds] with z hz hkz hw
  obtain ⟨w, ⟨hws, hwe⟩, hkw⟩ := hw
  refine ⟨w, hws, sub_left_inj.mp (show f w - f a = f z - f a from ?_), ?_⟩
  · change f w - f a = k w ^ n at hwe
    rw [hwe, hkw, mul_pow, hζ.pow_eq_one, one_mul, hz]
  · rintro rfl
    exact hζ.ne_one (by omega) (mul_right_cancel₀ hkz (hkw.symm.trans (one_mul _).symm))

variable {φ : ℝ → ℝ} {W : Pair} {p : ℝ × ℝ}

private lemma Parameter.map_eq (k : Parameter φ p) : map k.toFun (𝓝 p) = 𝓝 (k.toFun p) := by
  refine le_antisymm k.direct.tendsto ?_
  intro s hs
  change ∀ᶠ y in 𝓝 (k.toFun p), y ∈ s
  filter_upwards [k.back.eventually (show ∀ᶠ z in 𝓝 p, k.toFun z ∈ s from hs), k.right]
    with y hy he
  exact he ▸ hy

private lemma no_constant (hp : ∀ t, Nonempty (Parameter φ t)) (hw : HolomorphicPair φ W)
    (hn : ¬ ∀ t, physical φ W t = physical φ W p) :
    ¬ ∀ᶠ t in 𝓝 p, physical φ W t = physical φ W p := by
  let F := physical φ W
  let S := interior {t | F t = F p}
  intro h
  have hs : p ∈ S := mem_interior_iff_mem_nhds.mpr h
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro z hz
    obtain ⟨k⟩ := hp z
    obtain ⟨V, hv, he⟩ := k.expression W hw
    rcases hv.eventually_eq_or_eventually_ne (analyticAt_const (v := F p)) with h₁ | h₁
    · apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [k.direct.tendsto.eventually h₁, he] with t ht ht'
      exact ht'.trans ht
    · rw [eventually_nhdsWithin_iff] at h₁
      by_contra hnot
      have hfreq := mem_closure_iff_frequently.mp hz
      obtain ⟨t, hts, ht, ht', ht''⟩ := (hfreq.and_eventually
        ((k.direct.tendsto.eventually h₁).and (he.and k.left))).exists
      have hne : k.toFun t ≠ k.toFun z := by
        intro heq
        rw [heq, k.left.self_of_nhds] at ht''
        exact hnot (ht''.symm ▸ hts)
      exact ht hne (ht'.symm.trans (show F t = F p from interior_subset hts))
  have hall := (show IsClopen S from ⟨hclosed, isOpen_interior⟩).eq_univ ⟨p, hs⟩
  exact hn fun z => interior_subset (show z ∈ S by rw [hall]; exact mem_univ _)

private def UniqueAt (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := ∀ q, F q = F p → q = p

private lemma near_unique {F : ℝ × ℝ → ℂ} (hF : IsClosedMap F) (hc : Continuous F)
    (hu : UniqueAt F p) {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 p) (hi : InjOn F s) :
    p ∈ interior {z | UniqueAt F z} := by
  have hl := hF.eventually_nhds_fiber (p := fun z => z ∈ s) (F p) (by
    intro x hx
    rw [hu x hx]
    exact hs)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hs, (hc.tendsto p).eventually hl] with z hz ht
  intro q hq
  exact hi (ht q hq) hz hq

private lemma noncritical (k : Parameter φ p) {F : ℝ × ℝ → ℂ} {V : ℂ → ℂ}
    (hv : AnalyticAt ℂ V (k.toFun p)) (he : F =ᶠ[𝓝 p] V ∘ k.toFun)
    (hn : ¬ ∀ᶠ t in 𝓝 p, F t = F p) (hp : p ∈ closure (interior {z | UniqueAt F z})) :
    deriv V (k.toFun p) ≠ 0 := by
  intro hd
  have hnc : ¬ ∀ᶠ w in 𝓝 (k.toFun p), V w = V (k.toFun p) := by
    intro hh
    apply hn
    filter_upwards [he, k.direct.tendsto.eventually hh] with t ht ht'
    exact ht.trans (ht'.trans he.self_of_nhds.symm)
  let s := {w | k.toFun (k.inv w) = w ∧ F (k.inv w) = V (k.toFun (k.inv w))}
  have hs : s ∈ 𝓝 (k.toFun p) := k.right.and (k.back.eventually he)
  have hc := collide hv hnc hd hs
  rw [eventually_nhdsWithin_iff] at hc
  have hne : ∀ᶠ z in 𝓝[≠] p, ¬ UniqueAt F z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [he, k.left, k.direct.tendsto.eventually hc] with z hz hl hh hzp hu
    have hneq : k.toFun z ≠ k.toFun p := by
      intro h
      rw [h, k.left.self_of_nhds] at hl
      exact hzp hl.symm
    obtain ⟨w, ⟨hr, hr'⟩, hw, hne⟩ := hh hneq
    rw [hr] at hr'
    exact hne (hr.symm.trans (congrArg k.toFun (hu (k.inv w) (hr'.trans (hw.trans hz.symm)))))
  let S := interior {z | UniqueAt F z}
  by_cases hm : p ∈ S
  · obtain ⟨z, hz, hz'⟩ := (hne.and (mem_nhdsWithin_of_mem_nhds
      (show S ∈ 𝓝 p from isOpen_interior.mem_nhds hm) : ∀ᶠ z in 𝓝[≠] p, z ∈ S)).exists
    exact hz (interior_subset hz')
  · rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨z, hz, ht⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually hne).exists
    exact ht (ne_of_mem_of_not_mem hz hm) (interior_subset hz)

private lemma locally_injective (k : Parameter φ p) {F : ℝ × ℝ → ℂ} {V : ℂ → ℂ}
    (hv : AnalyticAt ℂ V (k.toFun p)) (he : F =ᶠ[𝓝 p] V ∘ k.toFun)
    (hd : deriv V (k.toFun p) ≠ 0) : ∃ s ∈ 𝓝 p, InjOn F s := by
  let j := hv.hasStrictDerivAt.localInverse _ _ _ hd
  have hj : ∀ᶠ t in 𝓝 p, k.inv (j (F t)) = t := by
    filter_upwards [he, k.left,
      k.direct.tendsto.eventually (hv.hasStrictDerivAt.eventually_left_inverse hd)]
      with z hz hl hr
    rw [hz, Function.comp_apply, show j (V (k.toFun z)) = k.toFun z from hr, hl]
  exact ⟨_, hj, fun x hx y hy hxy => hx.symm.trans ((congrArg (k.inv ∘ j) hxy).trans hy)⟩

/-- If a holomorphic pair has local parameters everywhere and the physical map is closed,
a singleton fiber at which it is locally injective makes the map bijective. In every local
expression of that pair, the derivative at the corresponding parameter is nonzero. -/
private theorem degree_one (hw : HolomorphicPair φ W) (hpar : ∀ t, Nonempty (Parameter φ t))
    (hclosed : IsClosedMap (physical φ W))
    (hunique : ∀ q, physical φ W q = physical φ W p → q = p)
    (hinj : ∃ s ∈ 𝓝 p, InjOn (physical φ W) s) :
    Function.Bijective (physical φ W) ∧ ∀ t (k : Parameter φ t) (V : ℂ → ℂ),
      AnalyticAt ℂ V (k.toFun t) → physical φ W =ᶠ[𝓝 t] V ∘ k.toFun → deriv V (k.toFun t) ≠ 0 := by
  let F := physical φ W
  let S := interior {z | UniqueAt F z}
  have hc : Continuous F := hw.continuous hpar
  have hn (t : ℝ × ℝ) : ¬ ∀ᶠ z in 𝓝 t, F z = F t := by
    refine no_constant hpar hw ?_
    intro h
    obtain ⟨q, hq⟩ := exists_ne p
    exact hq (hunique _ ((h q).trans (h p).symm))
  have ho : IsOpenMap F := by
    rw [isOpenMap_iff_nhds_le]
    intro t
    obtain ⟨k⟩ := hpar t
    obtain ⟨V, hv, he⟩ := k.expression W hw
    rcases hv.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      apply hn t
      filter_upwards [he, k.direct.tendsto.eventually h] with z hz hz'
      exact hz.trans (hz'.trans he.self_of_nhds.symm)
    · rw [show F t = V (k.toFun t) from he.self_of_nhds, map_congr he, ← map_map, k.map_eq]
      exact h
  have hS : IsClosed S := by
    apply isClosed_of_closure_subset
    intro t ht
    obtain ⟨k⟩ := hpar t
    obtain ⟨V, hv, he⟩ := k.expression W hw
    obtain ⟨U, hu, hi⟩ := locally_injective k hv he (noncritical k hv he (hn t) ht)
    apply near_unique hclosed hc _ hu hi
    intro z hz
    by_contra hzt
    obtain ⟨A, B, hA, hB, hzA, htB, hdis⟩ := t2_separation hzt
    have hN := ho.image_mem_nhds (hA.mem_nhds hzA)
    rw [show F z = F t from hz] at hN
    obtain ⟨w, hwS, hwB, hwA⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
      ((hB.eventually_mem htB).and ((hc.tendsto t).eventually
        (show ∀ᶠ b in 𝓝 (F t), b ∈ F '' A from hN)))).exists
    obtain ⟨a, ha, haw⟩ := hwA
    have hu' : UniqueAt F w := interior_subset hwS
    exact disjoint_left.mp hdis ha (hu' a haw ▸ hwB)
  obtain ⟨s, hs, hi⟩ := hinj
  have h₀ : p ∈ S := near_unique hclosed hc hunique hs hi
  have hall : S = univ := (show IsClopen S from ⟨hS, isOpen_interior⟩).eq_univ ⟨p, h₀⟩
  have hfull (x : ℝ × ℝ) : x ∈ S := hall.symm ▸ mem_univ x
  have hr : range F = univ :=
    (show IsClopen (range F) from ⟨hclosed.isClosed_range, ho.isOpen_range⟩).eq_univ
      ⟨F p, mem_range_self p⟩
  exact ⟨⟨fun x y hxy => (show UniqueAt F y from interior_subset (hfull y)) x hxy,
    range_eq_univ.mp hr⟩,
    fun t k _ hv he => noncritical k hv he (hn t) (subset_closure (hfull t))⟩

/-- Suppose local parameters exist everywhere and the physical map of a holomorphic pair
is closed, with a singleton fiber and injectivity near its preimage. Then it is onto, and
the physical map of every other holomorphic pair for the same identification is an entire
function of the first one. -/
theorem descend_pair {G : Pair} (hw : HolomorphicPair φ W) (hg : HolomorphicPair φ G)
    (hpar : ∀ t, Nonempty (Parameter φ t)) (hclosed : IsClosedMap (physical φ W))
    (hunique : ∀ q, physical φ W q = physical φ W p → q = p)
    (hinj : ∃ s ∈ 𝓝 p, InjOn (physical φ W) s) :
    Function.Surjective (physical φ W) ∧ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ t, F (physical φ W t) = physical φ G t := by
  obtain ⟨hb, hn⟩ := degree_one hw hpar hclosed hunique hinj
  let e := Equiv.ofBijective (physical φ W) hb
  let F := physical φ G ∘ e.symm
  have hF (t) : F (physical φ W t) = physical φ G t :=
    congrArg (physical φ G) (e.symm_apply_apply t)
  refine ⟨hb.2, F, ?_, hF⟩
  intro z
  obtain ⟨x, rfl⟩ := hb.2 z
  obtain ⟨k⟩ := hpar x
  obtain ⟨V, hv, he⟩ := k.expression W hw
  obtain ⟨U, hu, he'⟩ := k.expression G hg
  have hd := hn x k V hv he
  let j := hv.hasStrictDerivAt.localInverse _ _ _ hd
  have hj : j (V (k.toFun x)) = k.toFun x :=
    (hv.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have ht : Tendsto j (𝓝 (V (k.toFun x))) (𝓝 (k.toFun x)) := by
    simpa only [hj] using (show ContinuousAt j (V (k.toFun x)) from
      (hv.analyticAt_localInverse hd).continuousAt).tendsto
  have hloc : F =ᶠ[𝓝 (V (k.toFun x))] U ∘ j := by
    filter_upwards [ht.eventually k.right, hv.hasStrictDerivAt.eventually_right_inverse hd,
      (k.back.comp ht).eventually he, (k.back.comp ht).eventually he'] with w h₁ h₂ h₃ h₄
    change V (j w) = w at h₂
    change physical φ W (k.inv (j w)) = V (k.toFun (k.inv (j w))) at h₃
    change physical φ G (k.inv (j w)) = U (k.toFun (k.inv (j w))) at h₄
    rw [h₁, h₂] at h₃
    rw [h₁] at h₄
    exact (congrArg F h₃.symm).trans ((hF _).trans h₄)
  rw [show physical φ W x = V (k.toFun x) from he.self_of_nhds]
  exact ((show AnalyticAt ℂ U (j (V (k.toFun x))) by rwa [hj]).comp
    (hv.analyticAt_localInverse hd)).differentiableAt.congr_of_eventuallyEq hloc

end MathlibExt.Analysis.ConformalWelding
