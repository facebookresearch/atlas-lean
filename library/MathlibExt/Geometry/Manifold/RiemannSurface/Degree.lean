/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RiemannSurface.MapIdentity
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The degree of a holomorphic map between compact Riemann surfaces

For `X`, `Y` with `ChartedSpace ℂ` structures, `f : X → Y` and `y : Y`,
`RiemannSurface.fiberDegree f y` is the sum of the multiplicities
`RiemannSurface.multiplicityAt f x` over the fibre `f ⁻¹' {y}`, as a `finsum`: it is `0` when
infinitely many points of the fibre have nonzero multiplicity. An infinite fibre alone does not
force this: points where `f` is locally constant have multiplicity `0`, so for a constant map the
fibre over its value is all of `X` and its fibre degree is `0`. For a nonconstant `f` under the
hypotheses of `RiemannSurface.fiberDegree_eq_of_ne`, every fibre is finite
(`RiemannSurface.finite_preimage_singleton`). The results below are for one-dimensional complex
manifolds (`IsManifold 𝓘(ℂ) 1`).

## Main results

* `RiemannSurface.fiberDegree_eq_of_ne`: if `X` is compact, Hausdorff and preconnected, `Y` is
  Hausdorff and preconnected, and `f` is holomorphic and not constant, then `fiberDegree f y` does
  not depend on `y`. Each fibre is finite (`RiemannSurface.finite_preimage_singleton`).
* `RiemannSurface.degree f hf`, for `X`, `Y` charted on `ℂ` and `hf` the holomorphy of `f`: the
  fibre degree of `f` over the image of a point of `X` (`0` if `X` is empty). For complex-analytic
  one-dimensional manifolds `X` compact, connected and Hausdorff and `Y` connected and Hausdorff,
  `RiemannSurface.degree_eq_fiberDegree` shows that it is `fiberDegree f y` for every `y`, and
  `RiemannSurface.degree_eq_zero_iff` that it vanishes exactly for constant maps (the multiplicities
  of a constant map are all `0`); a map of nonzero degree is surjective
  (`RiemannSurface.surjective_of_degree_ne_zero`).

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995, Chapter II, Proposition 4.8 and
  Definition 4.9.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The fibre degree of `f : X → Y` over `y`: the sum of the multiplicities of `f` at the points
of `f ⁻¹' {y}`, as a `finsum`, so `0` if infinitely many of these multiplicities are nonzero. If
the fibre is infinite but only finitely many of its multiplicities are nonzero, the fibre degree is
the sum of those. -/
noncomputable def fiberDegree (f : X → Y) (y : Y) : ℕ :=
  ∑ᶠ x ∈ f ⁻¹' {y}, multiplicityAt f x

/-- An equation `ζ ^ m = c` with `m ≥ 1` and `c ≠ 0` has exactly `m` solutions in `ℂ`. -/
private lemma card_nthRootsFinset {m : ℕ} (hm : m ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (Polynomial.nthRootsFinset m c).card = m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hα : Complex.exp (Complex.log c / m) ^ m = c := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log hc]
  have hcard : Multiset.card (Polynomial.nthRoots m c) = m := by
    rw [hζ.card_nthRoots]
    simp only [ite_eq_left_iff, not_exists]
    exact fun h ↦ absurd hα (h _)
  classical
  rw [Polynomial.nthRootsFinset, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hc)]
  exact hcard

/-- If `f` is constant near `p`, its multiplicity at `p` is `0`. -/
theorem multiplicityAt_eq_zero {f : X → Y} {p : X} (h : ∀ᶠ x in 𝓝 p, f x = f p) :
    multiplicityAt f p = 0 := by
  have ht : Tendsto (extChartAt 𝓘(ℂ) p).symm (𝓝 (extChartAt 𝓘(ℂ) p p)) (𝓝 p) := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p).tendsto
    rwa [extChartAt_to_inv] at this
  have hev : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f z -
      writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f (extChartAt 𝓘(ℂ) p p) = 0 := by
    filter_upwards [ht.eventually h] with z hz
    have hz' : f ((chartAt ℂ p).symm z) = f p := by simpa [mfld_simps] using hz
    simp [writtenInExtChartAt, hz']
  rw [multiplicityAt, analyticOrderNatAt, analyticOrderAt_eq_top.mpr hev, ENat.toNat_top]

/-- The fibre degree of a constant map is `0`. -/
theorem fiberDegree_eq_zero_of_forall_eq {f : X → Y} (hc : ∀ a b, f a = f b) (y : Y) :
    fiberDegree f y = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  exact multiplicityAt_eq_zero (Eventually.of_forall fun x' ↦ hc x' x)

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-- **Nonconstant maps are locally nonconstant.** Let `X` be preconnected and `Y` Hausdorff, and
let `f : X → Y` be holomorphic and not constant. Then `f` is constant on no neighbourhood of any
point. -/
theorem not_eventually_eq_of_ne [PreconnectedSpace X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {a b : X} (hab : f a ≠ f b) (p : X) :
    ¬ ∀ᶠ x in 𝓝 p, f x = f p := by
  intro h
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp h
  have h' := eq_of_eqOn_of_isOpen hf (mdifferentiable_const (c := f p)) hUo ⟨p, hpU⟩
    fun x hx ↦ hU x hx
  exact hab ((congrFun h' a).trans (congrFun h' b).symm)

/-- Around a point `p`, a coordinate `κ` in which `f` is `κ ↦ κ ^ m` in the chart at `f p`,
defined on an open set `Q` inside a given neighbourhood of `p` that `κ` maps bijectively onto a
disc, with multiplicity `1` at the points of `Q` other than `p`. -/
private lemma exists_local_coordinate (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnc : ∀ q, ¬ ∀ᶠ x in 𝓝 q, f x = f q) {p : X} {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ Q : Set X, ∃ κ : X → ℂ, ∃ δ : ℝ, IsOpen Q ∧ p ∈ Q ∧ Q ⊆ V ∧ 0 < δ ∧ κ p = 0 ∧
      InjOn κ Q ∧ MapsTo κ Q (Metric.ball 0 δ) ∧ Metric.ball 0 δ ⊆ κ '' Q ∧
      (∀ x ∈ Q, x ≠ p → multiplicityAt f x = 1) ∧
      ∀ x ∈ Q, f x ∈ (chartAt ℂ (f p)).source ∧
        chartAt ℂ (f p) (f x) = chartAt ℂ (f p) (f p) + κ x ^ multiplicityAt f p := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨u, s, hs, hps, hu0, hd, ha, hinj, hnf⟩ :=
    exists_eq_add_pow_multiplicityAt (Eventually.of_forall hf) (hnc p)
  have hram := eventually_nhdsWithin_iff.mp
    (eventually_not_isRamificationPoint (p := p) (Eventually.of_forall hf))
  have hQ'mem : V ∩ (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' s ∩
      {x | x ≠ p → ¬ IsRamificationPoint f x} ∈ 𝓝 p :=
    inter_mem (inter_mem (inter_mem hV ((chartAt ℂ p).open_source.mem_nhds hp))
      ((chartAt ℂ p).continuousAt hp (hs.mem_nhds hps))) hram
  obtain ⟨Q', hQ'sub, hQ'o, hpQ'⟩ := mem_nhds_iff.mp hQ'mem
  have hmap : (u ∘ chartAt ℂ p) '' Q' ∈ 𝓝 (0 : ℂ) := by
    have h1 : chartAt ℂ p '' Q' ∈ 𝓝 (chartAt ℂ p p) :=
      (chartAt ℂ p).image_mem_nhds hp (hQ'o.mem_nhds hpQ')
    have h2 := (ha _ hps).hasStrictDerivAt.map_nhds_eq hd
    rw [hu0] at h2
    rw [← h2, image_comp]
    exact image_mem_map h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmap
  have hκc : ContinuousOn (u ∘ chartAt ℂ p) Q' := fun x hx ↦
    ((ha _ (hQ'sub hx).1.2).continuousAt.comp
      ((chartAt ℂ p).continuousAt (hQ'sub hx).1.1.2)).continuousWithinAt
  refine ⟨Q' ∩ (u ∘ chartAt ℂ p) ⁻¹' Metric.ball 0 δ, u ∘ chartAt ℂ p, δ,
    hκc.isOpen_inter_preimage hQ'o Metric.isOpen_ball, ⟨hpQ', by simp [hu0, hδ]⟩,
    fun x hx ↦ (hQ'sub hx.1).1.1.1, hδ, by simp [hu0], ?_, fun x hx ↦ hx.2, ?_, ?_, ?_⟩
  · intro x hx x' hx' h
    exact (chartAt ℂ p).injOn (hQ'sub hx.1).1.1.2 (hQ'sub hx'.1).1.1.2
      (hinj (hQ'sub hx.1).1.2 (hQ'sub hx'.1).1.2 h)
  · intro ζ hζ
    obtain ⟨x, hx, rfl⟩ := hball hζ
    exact ⟨x, ⟨hx, hζ⟩, rfl⟩
  · intro x hx hxp
    have h1 := (one_le_multiplicityAt_iff (Eventually.of_forall hf)).mpr (hnc x)
    have h2 := (hQ'sub hx.1).2 hxp
    rw [IsRamificationPoint, not_le] at h2
    omega
  · intro x hx
    exact hnf x (hQ'sub hx.1).1.1.2 (hQ'sub hx.1).1.2

/-- **Finite fibres.** Let `X` be compact and `Y` Hausdorff, and let `f : X → Y` be holomorphic and
constant on no neighbourhood of any point. Then every fibre of `f` is finite. -/
theorem finite_preimage_singleton [CompactSpace X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hnc : ∀ q, ¬ ∀ᶠ x in 𝓝 q, f x = f q) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  have hclosed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf.continuous
  refine hclosed.isCompact.finite (isDiscrete_iff_nhdsWithin.mpr fun p hp ↦ ?_)
  obtain ⟨Q, κ, δ, hQo, hpQ, -, -, hκ0, hinj, -, -, -, hnf⟩ :=
    exists_local_coordinate hf hnc (p := p) univ_mem
  have hm : multiplicityAt f p ≠ 0 := Nat.one_le_iff_ne_zero.mp
    ((one_le_multiplicityAt_iff (Eventually.of_forall hf)).mpr (hnc p))
  refine le_antisymm (le_pure_iff.mpr (mem_nhdsWithin.mpr ⟨Q, hQo, hpQ, fun x hx ↦ ?_⟩))
    (pure_le_nhdsWithin hp)
  have hfx : f x = f p := (hx.2 : f x = y).trans (hp : f p = y).symm
  have h := (hnf x hx.1).2
  rw [hfx] at h
  have hκ : κ x ^ multiplicityAt f p = 0 := by linear_combination -h
  exact hinj hx.1 hpQ ((pow_eq_zero_iff hm).mp hκ |>.trans hκ0.symm)

/-- The fibre degree is locally constant. -/
private lemma eventually_fiberDegree_eq [CompactSpace X] [T2Space X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hnc : ∀ q, ¬ ∀ᶠ x in 𝓝 q, f x = f q) (y₀ : Y) :
    ∀ᶠ y in 𝓝 y₀, fiberDegree f y = fiberDegree f y₀ := by
  classical
  have hfin := finite_preimage_singleton hf hnc y₀
  obtain ⟨V, hV, hVdisj⟩ := hfin.t2_separation
  choose Q κ δ hQo hpQ hQV hδ hκ0 hinj hmaps hsurj hmult hnf using
    fun p ↦ exists_local_coordinate hf hnc (p := p) ((hV p).2.mem_nhds (hV p).1)
  set ψ := chartAt ℂ y₀
  have hy₀ : y₀ ∈ ψ.source := mem_chart_source ℂ y₀
  have hfp : ∀ p ∈ hfin.toFinset, f p = y₀ := fun p hp ↦ hfin.mem_toFinset.mp hp
  -- the complement of the sets `Q p` has an image avoiding `y₀`
  have hC : IsClosed (f '' (⋃ p ∈ hfin.toFinset, Q p)ᶜ) :=
    ((isOpen_biUnion fun p _ ↦ hQo p).isClosed_compl.isCompact.image hf.continuous).isClosed
  have hy₀C : y₀ ∉ f '' (⋃ p ∈ hfin.toFinset, Q p)ᶜ := by
    rintro ⟨x, hx, hfx⟩
    exact hx (mem_biUnion (hfin.mem_toFinset.mpr hfx) (hpQ x))
  have hψc : ∀ p ∈ hfin.toFinset, ∀ᶠ y in 𝓝 y₀,
      ‖ψ y - ψ y₀‖ < δ p ^ multiplicityAt f p := by
    intro p _
    have h := ((ψ.continuousAt hy₀).sub_const (ψ y₀)).norm
    rw [sub_self, norm_zero] at h
    exact h.eventually (gt_mem_nhds (pow_pos (hδ p) _))
  filter_upwards [(eventually_all_finset _).mpr hψc, hC.isOpen_compl.mem_nhds hy₀C,
    ψ.open_source.mem_nhds hy₀] with y hyR hyC hys
  by_cases hyy : y = y₀
  · rw [hyy]
  have hc : ψ y - ψ y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hyy (ψ.injOn hys hy₀ h)
  have hfiny := finite_preimage_singleton hf hnc y
  -- every point of the fibre over `y` lies in some `Q p`, where its multiplicity is `1`
  have hcover : ∀ x ∈ hfiny.toFinset, ∃ p ∈ hfin.toFinset, x ∈ Q p := by
    intro x hx
    by_contra! h
    exact hyC ⟨x, by simpa using h, hfiny.mem_toFinset.mp hx⟩
  have hone : ∀ x ∈ hfiny.toFinset, multiplicityAt f x = 1 := by
    intro x hx
    obtain ⟨p, hp, hxQ⟩ := hcover x hx
    refine hmult p x hxQ fun hxp ↦ hyy ?_
    rw [← (hfiny.mem_toFinset.mp hx : f x = y), hxp, hfp p hp]
  -- the part of the fibre in `Q p` has `multiplicityAt f p` points
  have hcard : ∀ p ∈ hfin.toFinset,
      (hfiny.toFinset.filter (· ∈ Q p)).card = multiplicityAt f p := by
    intro p hp
    have hm : multiplicityAt f p ≠ 0 := Nat.one_le_iff_ne_zero.mp
      ((one_le_multiplicityAt_iff (Eventually.of_forall hf)).mpr (hnc p))
    have hnf' : ∀ x ∈ Q p, f x ∈ ψ.source ∧ ψ (f x) = ψ y₀ + κ p x ^ multiplicityAt f p := by
      intro x hx
      have h := hnf p x hx
      rw [hfp p hp] at h
      exact h
    rw [← card_nthRootsFinset hm hc]
    refine Finset.card_bij (fun x _ ↦ κ p x) (fun x hx ↦ ?_) (fun x hx x' hx' h ↦ ?_) fun ζ hζ ↦ ?_
    · obtain ⟨hx, hxQ⟩ := Finset.mem_filter.mp hx
      have h := (hnf' x hxQ).2
      rw [(hfiny.mem_toFinset.mp hx : f x = y)] at h
      rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm), h]
      ring
    · exact hinj p (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2 h
    · rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm)] at hζ
      have hζδ : ζ ∈ Metric.ball (0 : ℂ) (δ p) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖ζ‖ ^ multiplicityAt f p < δ p ^ multiplicityAt f p := by
          rw [← norm_pow, hζ]
          exact hyR p hp
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (hδ p).le hm).mp h1
      obtain ⟨x, hxQ, rfl⟩ := hsurj p hζδ
      refine ⟨x, Finset.mem_filter.mpr ⟨hfiny.mem_toFinset.mpr ?_, hxQ⟩, rfl⟩
      refine ψ.injOn (hnf' x hxQ).1 hys ?_
      rw [(hnf' x hxQ).2, hζ]
      ring
  -- assemble
  have hpart : hfiny.toFinset =
      hfin.toFinset.biUnion (fun p ↦ hfiny.toFinset.filter (· ∈ Q p)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨p, hp, hxQ⟩ := hcover x hx
      exact ⟨p, hp, hx, hxQ⟩
    · rintro ⟨p, -, hx, -⟩
      exact hx
  have hdisj : (hfin.toFinset : Set X).PairwiseDisjoint
      (fun p ↦ hfiny.toFinset.filter (· ∈ Q p)) := by
    intro p hp p' hp' hpp'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Set.disjoint_left.mp (hVdisj (hfin.mem_toFinset.mp hp) (hfin.mem_toFinset.mp hp') hpp')
      (hQV p (Finset.mem_filter.mp hx).2) (hQV p' (Finset.mem_filter.mp hx').2)
  rw [fiberDegree, fiberDegree, finsum_mem_eq_finite_toFinset_sum _ hfiny,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl hone, Finset.sum_const,
    smul_eq_mul, mul_one, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl hcard

/-- **Constancy of the fibre degree.** Let `X` be compact, Hausdorff and preconnected and `Y`
Hausdorff and preconnected, and let `f : X → Y` be holomorphic and not constant. Then the sum of
the multiplicities of `f` over the fibre `f ⁻¹' {y}` does not depend on `y`. -/
theorem fiberDegree_eq_of_ne [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    [T2Space Y] [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {a b : X}
    (hab : f a ≠ f b) (y y' : Y) : fiberDegree f y = fiberDegree f y' := by
  have hlc : IsLocallyConstant (fiberDegree f) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_fiberDegree_eq hf (not_eventually_eq_of_ne hf hab))
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ y')

end RiemannSurface

namespace RiemannSurface

open scoped Classical in
/-- The degree of a holomorphic map `f : X → Y` between spaces charted on `ℂ`: the fibre degree of
`f` over the image of a point of `X`, and `0` if `X` is empty. For complex-analytic
one-dimensional manifolds `X` compact, connected and Hausdorff and `Y` connected and Hausdorff, it
is `0` for constant maps and the common value of `fiberDegree f y` otherwise
(`RiemannSurface.degree_eq_fiberDegree`). -/
@[nolint unusedArguments]
noncomputable def degree {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (_hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) : ℕ :=
  if h : Nonempty X then fiberDegree f (f h.some) else 0

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- **The degree is the fibre degree over any point.** -/
theorem degree_eq_fiberDegree {f : X → Y} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (y : Y) :
    degree f hf = fiberDegree f y := by
  have hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := hf.mdifferentiable (by simp)
  rw [degree]
  split_ifs with hX
  · by_cases hc : ∀ a b, f a = f b
    · rw [fiberDegree_eq_zero_of_forall_eq hc, fiberDegree_eq_zero_of_forall_eq hc]
    · obtain ⟨a, b, hab⟩ : ∃ a b, f a ≠ f b := by simpa using hc
      exact fiberDegree_eq_of_ne hf' hab _ _
  · exact absurd (inferInstance : Nonempty X) hX

/-- **Degree zero.** The degree of `f` is `0` exactly when `f` is constant. -/
theorem degree_eq_zero_iff {f : X → Y} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    degree f hf = 0 ↔ ∀ a b, f a = f b := by
  have hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := hf.mdifferentiable (by simp)
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  swap
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [degree_eq_fiberDegree hf (f x), fiberDegree_eq_zero_of_forall_eq hc]
  by_contra hc
  obtain ⟨a, b, hab⟩ : ∃ a b, f a ≠ f b := by simpa using hc
  have hnc := not_eventually_eq_of_ne hf' hab
  have hfin := finite_preimage_singleton hf' hnc (f a)
  have h1 : 1 ≤ multiplicityAt f a :=
    (one_le_multiplicityAt_iff (Eventually.of_forall hf')).mpr (hnc a)
  have h2 : multiplicityAt f a ≤ fiberDegree f (f a) := by
    rw [fiberDegree, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr rfl)
  rw [← degree_eq_fiberDegree hf] at h2
  omega

/-- **Nonconstant maps are surjective.** If the degree of `f` is not `0`, then `f` is
surjective. -/
theorem surjective_of_degree_ne_zero {f : X → Y} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f)
    (h : degree f hf ≠ 0) : Function.Surjective f := by
  intro y
  by_contra hy
  simp only [not_exists] at hy
  refine h ?_
  rw [degree_eq_fiberDegree hf y, fiberDegree]
  have : f ⁻¹' {y} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hy x hx
  rw [this, finsum_mem_empty]

end RiemannSurface
