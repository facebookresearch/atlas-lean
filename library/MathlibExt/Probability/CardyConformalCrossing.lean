/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import MathlibExt.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathlibExt.Analysis.Calculus.PathIndependence
import MathlibExt.Analysis.Complex.CauchyHomology
import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.Normed.Module.Connected

/-!
# Cardy's conformal crossing functional in Carleson's triangular coordinates

This file defines Cardy's crossing functional of a bounded Jordan domain with four boundary marks
through the conformal map onto the unit-side equilateral triangle, and proves its description by a
Gamma-weighted integral of the cross-ratio.

## Main definitions

All names below are in the namespace `MathlibExt.Probability.CardyConformalCrossingWanted`.

* `IsJordanQuad`: a bounded Jordan domain with four counterclockwise boundary marks.
* `triangleVertex`, `triangle`: the third vertex and the open unit-side equilateral triangle.
* `IsConformalHomeomorph`: a holomorphic bijection that is a homeomorphism of closures.
* `IsNormalizedTriangleMap`, `triangleMap`, `cardyCrossing`: the normalized map onto the triangle
  and the crossing functional.
* `upperHalfPlaneClosure`, `IsHalfPlaneNormalization`, `cardyIntegral`: the half-plane
  normalization and Cardy's integral.

## Main results

* `cardyConformalCrossing`: for every bounded Jordan quad the normalized map onto the triangle
  exists and is unique on the closure, the fourth mark lies on the remaining side, the crossing
  functional lies in `(0, 1)` and is conformally invariant, a half-plane normalization with
  cross-ratio in `(0, 1)` exists, and each such normalization computes the functional as
  `cardyIntegral η`, whose integrand is integrable on `[0, η]`.

## Proof outline

* The Riemann map comes from the extremal problem for injective maps into the disc; square roots
  exist because the complement of the domain in the Riemann sphere is connected.
* The Riemann map extends to a homeomorphism of closures by the length-area estimate and a plane
  separation lemma for `frontier D` and compact sets, proved with continuous logarithms of
  `(z - a) / (z - b)`.
* The disc is mapped onto the triangle by the affine normalization `discTri` of the
  Schwarz–Christoffel integral `scMap ζ = ∫₀¹ ζ (1 - (t ζ)³)^(-2/3) dt`; on the boundary arc
  between two prevertices, `cardyIntegral` gives the normalized distance of `discTri` from
  `triangleVertex`.
* Disc automorphisms with three fixed points in the closed disc are the identity, which gives
  uniqueness.

Source: proof derived here for the statement in
`WantedExt.Probability.CardyConformalCrossingWanted` (J. L. Cardy, "Critical percolation in finite
geometries", J. Phys. A 25 (1992), L201–L206 (not read; unverified); W. Werner, "Lectures on
two-dimensional critical percolation", IAS/Park City Math. Ser. 16 (2009),
Section 2 (not read; unverified)).
-/

@[expose] public section

open Set
open scoped OnePoint

namespace MathlibExt.Probability.CardyConformalCrossingWanted

/-- A bounded Jordan domain with four counterclockwise boundary marks. The continuous argument
lift has winding number one about an interior point; no boundary smoothness is required. -/
def IsJordanQuad (D : Set ℂ) (a b c d : ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∃ γ : ℝ → ℂ, Continuous γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      InjOn γ (Ico 0 (2 * Real.pi)) ∧ range γ = frontier D ∧
      (∃ z ∈ D, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (2 * Real.pi)) ∧
        (∀ t ∈ Icc 0 (2 * Real.pi),
          Complex.exp (θ t * Complex.I) = (γ t - z) / (‖γ t - z‖ : ℂ)) ∧
        θ (2 * Real.pi) = θ 0 + 2 * Real.pi) ∧
      ∃ tb tc td : ℝ, 0 < tb ∧ tb < tc ∧ tc < td ∧ td < 2 * Real.pi ∧
        a = γ 0 ∧ b = γ tb ∧ c = γ tc ∧ d = γ td

/-- The third vertex of the unit-side equilateral triangle, whose first two vertices are `0, 1`. -/
noncomputable def triangleVertex : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

/-- The open equilateral triangle with vertices `0`, `1`, and `exp (iπ/3)`. -/
noncomputable def triangle : Set ℂ := interior (convexHull ℝ {0, 1, triangleVertex})

/-- A holomorphic bijection of interiors that extends to a homeomorphism of closures. -/
def IsConformalHomeomorph (D E : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧ BijOn f D E ∧ ContinuousOn f (closure D) ∧
    BijOn f (closure D) (closure E) ∧
    ContinuousOn (Function.invFunOn f (closure D)) (closure E)

/-- `f` is a conformal closure homeomorphism of `D` onto the open triangle
(`IsConformalHomeomorph D triangle f`) with `f a = 0`, `f b = 1` and `f c = exp (iπ/3)`. -/
def IsNormalizedTriangleMap (D : Set ℂ) (a b c : ℂ) (f : ℂ → ℂ) : Prop :=
  IsConformalHomeomorph D triangle f ∧ f a = 0 ∧ f b = 1 ∧ f c = triangleVertex

/-- A chosen map `f` with `IsNormalizedTriangleMap D a b c f` (a conformal closure homeomorphism of
`D` onto the triangle taking `a, b, c` to `0, 1, exp (iπ/3)`) when one exists; an arbitrary function
otherwise. -/
noncomputable def triangleMap (D : Set ℂ) (a b c : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsNormalizedTriangleMap D a b c)

/-- The distance from the image of `d` under `triangleMap D a b c` to the vertex `exp (iπ/3)`. -/
noncomputable def cardyCrossing (D : Set ℂ) (a b c d : ℂ) : ℝ :=
  ‖triangleMap D a b c d - triangleVertex‖

/-- The closure of the upper half-plane in the Riemann sphere, including infinity. -/
noncomputable def upperHalfPlaneClosure : Set (OnePoint ℂ) :=
  closure ((fun z : ℂ => (z : OnePoint ℂ)) '' UpperHalfPlane.upperHalfPlaneSet)

/-- A conformal upper-half-plane coordinate extending to a closure homeomorphism and sending
`(a, b, c, d)` to `(0, η, 1, ∞)`. Its restriction to the interior is finite-valued. -/
def IsHalfPlaneNormalization (D : Set ℂ) (a b c d : ℂ) (η : ℝ)
    (F : ℂ → OnePoint ℂ) : Prop :=
  ContinuousOn F (closure D) ∧ BijOn F (closure D) upperHalfPlaneClosure ∧
    ContinuousOn (Function.invFunOn F (closure D)) upperHalfPlaneClosure ∧
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧
      BijOn f D UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ D, F z = (f z : OnePoint ℂ)) ∧
    F a = ((0 : ℂ) : OnePoint ℂ) ∧ F b = ((η : ℂ) : OnePoint ℂ) ∧
    F c = ((1 : ℂ) : OnePoint ℂ) ∧ F d = ∞

/-- Cardy's integral `Γ(2/3) / Γ(1/3)² · ∫₀^η (u(1 − u))^(−2/3) du`; for `η` outside `[0, 1]` the
negative base is read with `x^(−2/3) = −|x|^(−2/3) / 2` for `x < 0`. -/
noncomputable def cardyIntegral (η : ℝ) : ℝ :=
  Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 *
    ∫ u in (0 : ℝ)..η, Real.rpow (u * (1 - u)) (-2 / 3)

section Helpers

open Metric Filter Topology MeasureTheory

/-! ### Logarithms on plane compacta and boundary extension -/

/-- `K` carries a continuous `g` with `exp (g z) * (z - b) = z - a` on `K` (a continuous
logarithm of `z ↦ (z - a) / (z - b)` whenever `b ∉ K`). -/
private def HasLog (K : Set ℂ) (a b : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ z ∈ K, Complex.exp (g z) * (z - b) = z - a

private lemma hasLog_trans {K : Set ℂ} {a b c : ℂ} (h1 : HasLog K a b) (h2 : HasLog K b c) :
    HasLog K a c := by
  obtain ⟨g, hg, h⟩ := h1
  obtain ⟨g', hg', h'⟩ := h2
  refine ⟨fun z => g z + g' z, hg.fun_add hg', fun z hz => ?_⟩
  rw [Complex.exp_add, mul_assoc, h' z hz, h z hz]

private lemma hasLog_symm {K : Set ℂ} {a b : ℂ} (h : HasLog K a b) : HasLog K b a := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun z => -g z, hg.fun_neg, fun z hz => ?_⟩
  rw [← h z hz, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- On points closer to `q` than `a` is, `z - a` has a continuous logarithm. -/
private lemma exists_log_sub {K : Set ℂ} {a q : ℂ} (ha : ∀ z ∈ K, ‖z - q‖ < ‖q - a‖) :
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ z ∈ K, Complex.exp (g z) * (q - a) = z - a := by
  have key : ∀ z ∈ K, 1 + (z - q) / (q - a) ∈ Complex.slitPlane := fun z hz => by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt (ha z hz))]
    exact ha z hz
  refine ⟨fun z => Complex.log (1 + (z - q) / (q - a)), ?_, fun z hz => ?_⟩
  · exact ContinuousOn.clog (by fun_prop) key
  · have hq : q - a ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (ha z hz))
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (key z hz))]
    field_simp
    ring

private lemma hasLog_of_ball {K : Set ℂ} {a b q : ℂ} (hqa : q ≠ a) (hqb : q ≠ b)
    (ha : ∀ z ∈ K, ‖z - q‖ < ‖q - a‖)
    (hb : ∀ z ∈ K, ‖z - q‖ < ‖q - b‖) : HasLog K a b := by
  obtain ⟨g, hg, h⟩ := exists_log_sub ha
  obtain ⟨g', hg', h'⟩ := exists_log_sub hb
  refine ⟨fun z => g z - g' z + Complex.log ((q - a) / (q - b)),
    (hg.fun_sub hg').fun_add continuousOn_const, fun z hz => ?_⟩
  rw [← h z hz, ← h' z hz, Complex.exp_add, Complex.exp_sub,
    Complex.exp_log (div_ne_zero (sub_ne_zero.2 hqa) (sub_ne_zero.2 hqb))]
  have := Complex.exp_ne_zero (g' z)
  have := sub_ne_zero.2 hqb
  field_simp

private lemma hasLog_of_far {K : Set ℂ} {a b : ℂ} (h : ∀ z ∈ K, ‖a - b‖ < ‖z - a‖) :
    HasLog K b a := by
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (h z hz))
  have hslit : ∀ z ∈ K, 1 + (a - b) / (z - a) ∈ Complex.slitPlane := fun z hz => by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
    exact h z hz
  have hc : ContinuousOn (fun z : ℂ => (a - b) / (z - a)) K := by
    intro z hz
    have h0 := hne z hz
    have h1 : ContinuousAt (fun z : ℂ => (a - b) / (z - a)) z := by
      fun_prop (disch := assumption)
    exact h1.continuousWithinAt
  have hc' : ContinuousOn (fun z : ℂ => 1 + (a - b) / (z - a)) K := continuousOn_const.fun_add hc
  refine ⟨fun z => Complex.log (1 + (a - b) / (z - a)), hc'.clog hslit, fun z hzK => ?_⟩
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hzK)), add_mul,
    div_mul_cancel₀ _ (hne z hzK)]
  ring

private lemma hasLog_eventually {K : Set ℂ} (hK : IsClosed K) {a : ℂ} (ha : a ∉ K) :
    ∀ᶠ b in 𝓝 a, HasLog K a b := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hK.isOpen_compl a ha
  refine Filter.eventually_of_mem (ball_mem_nhds a hr) fun b hb => hasLog_symm ?_
  refine hasLog_of_far fun z hz => ?_
  have hb' : ‖a - b‖ < r := mem_ball_iff_norm'.1 hb
  refine hb'.trans_le (not_lt.1 fun h => ?_)
  have h2 : z ∈ Kᶜ := hsub (mem_ball_iff_norm.2 h)
  exact absurd hz h2

private lemma hasLog_of_isPreconnected {K C : Set ℂ} (hK : IsClosed K) (hC : IsPreconnected C)
    (hd : Disjoint C K) {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) : HasLog K a b := by
  refine hC.induction₂' (fun x y => HasLog K x y) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => hasLog_trans h h') ha hb
  have := (hasLog_eventually hK (disjoint_left.1 hd hx)).filter_mono
    (nhdsWithin_le_nhds (s := C))
  filter_upwards [this] with y hy
  exact ⟨hy, hasLog_symm hy⟩

private lemma eq_of_int_valued {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {u : X → ℝ}
    (hu : ContinuousOn u S) (hint : ∀ x ∈ S, ∃ n : ℤ, u x = n) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : u x = u y := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ u x < u y := by
    intro x hx y hy hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨m, hm⟩ := hint y hy
    have hnm : n + 1 ≤ m := by
      rw [hn, hm] at hlt
      exact_mod_cast hlt
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : (n : ℝ) + 1 / 2 ∈ u '' S :=
      hS.intermediate_value hx hy hu ⟨by rw [hn]; linarith, by rw [hm]; linarith⟩
    obtain ⟨z, hz, hzn⟩ := hmem
    obtain ⟨k, hk⟩ := hint z hz
    rw [hk] at hzn
    have h2 : (2 * k : ℝ) = 2 * n + 1 := by linarith
    have h3 : 2 * k = 2 * n + 1 := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- Gluing step used for plane separation: continuous logarithms on two closed sets with
preconnected intersection agree up to a constant on the intersection, so they glue. -/
private lemma hasLog_union {K L : Set ℂ} (hK : IsClosed K) (hL : IsClosed L)
    (hc : IsPreconnected (K ∩ L)) {a b : ℂ} (hbK : b ∉ K) (h1 : HasLog K a b)
    (h2 : HasLog L a b) : HasLog (K ∪ L) a b := by
  classical
  obtain ⟨g, hg, h⟩ := h1
  obtain ⟨g', hg', h'⟩ := h2
  obtain ⟨c, hc1, hcI⟩ : ∃ c : ℂ, Complex.exp c = 1 ∧ ∀ z ∈ K ∩ L, g z = g' z + c := by
    rcases (K ∩ L).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, Complex.exp_zero, by simp [he]⟩
    have hexp : ∀ z ∈ K ∩ L, Complex.exp (g z - g' z) = 1 := fun z hz => by
      have hzb : z - b ≠ 0 := sub_ne_zero.2 fun e => hbK (e ▸ hz.1)
      have := mul_right_cancel₀ hzb ((h z hz.1).trans (h' z hz.2).symm)
      rw [Complex.exp_sub, this, div_self (Complex.exp_ne_zero _)]
    refine ⟨g x₀ - g' x₀, hexp x₀ hx₀, fun z hz => ?_⟩
    have hform : ∀ z ∈ K ∩ L, ∃ n : ℤ, g z - g' z = n * (2 * Real.pi * Complex.I) :=
      fun z hz => Complex.exp_eq_one_iff.1 (hexp z hz)
    have hcont : ContinuousOn (fun z => (g z - g' z).im / (2 * Real.pi)) (K ∩ L) :=
      (Complex.continuous_im.comp_continuousOn ((hg.mono inter_subset_left).fun_sub
        (hg'.mono inter_subset_right))).div_const _
    have him : ∀ z ∈ K ∩ L, ∀ n : ℤ, g z - g' z = n * (2 * Real.pi * Complex.I) →
        (g z - g' z).im / (2 * Real.pi) = n := fun z _ n hn => by
      rw [hn]
      have := Real.pi_pos
      simp
    have := eq_of_int_valued hc hcont (fun z hz => (hform z hz).imp fun n hn => him z hz n hn)
      hz hx₀
    obtain ⟨n, hn⟩ := hform z hz
    obtain ⟨m, hm⟩ := hform x₀ hx₀
    rw [him z hz n hn, him x₀ hx₀ m hm] at this
    have hnm : n = m := by exact_mod_cast this
    rw [hm, ← hnm, ← hn]
    ring
  refine ⟨fun z => if z ∈ K then g z else g' z + c, ?_, fun z hz => ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hK hL
    · exact hg.congr fun z hz => by simp [hz]
    · have hsum : ContinuousOn (fun z => g' z + c) L := hg'.fun_add continuousOn_const
      refine hsum.congr fun z hz => ?_
      by_cases hzK : z ∈ K
      · simpa [hzK] using hcI z ⟨hzK, hz⟩
      · simp [hzK]
  · by_cases hzK : z ∈ K
    · simpa [hzK] using h z hzK
    · have hzL := hz.resolve_left hzK
      simpa [hzK, Complex.exp_add, hc1] using h' z hzL

private lemma frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hUo : IsOpen (connectedComponentIn Kᶜ a) := hK.isOpen_compl.connectedComponentIn
  have hVo : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ hVo hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  rw [hUo.frontier_eq] at hx
  exact hx.2 (by rw [h1, ← h2]; exact hxV)

/-- A continuous function on `ℂ` that never vanishes cannot restrict to `z - a` on a circle
centered at `a` of positive radius `R`. -/
private lemma no_nonvanishing_extension {a : ℂ} {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : Continuous F) (h0 : ∀ z, F z ≠ 0) (hb : ∀ z, ‖z - a‖ = R → F z = z - a) : False := by
  have hcont : Continuous fun z => a - (R / ‖F z‖ : ℝ) • F z := by
    have h1 : Continuous fun z => (R / ‖F z‖ : ℝ) :=
      continuous_const.div hF.norm fun z => norm_ne_zero_iff.2 (h0 z)
    have h2 : Continuous fun z => (R / ‖F z‖ : ℝ) • F z := h1.fun_smul hF
    exact continuous_const.fun_sub h2
  have hnorm : ∀ z, ‖(R / ‖F z‖ : ℝ) • F z‖ = R := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _
      (norm_ne_zero_iff.2 (h0 z))]
  obtain ⟨z, hz, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall a R) (convex_closedBall a R) ⟨a, mem_closedBall_self hR.le⟩
    hcont.continuousOn (fun z _ => by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm])
  have h1 : z - a = -((R / ‖F z‖ : ℝ) • F z) := by
    have hfix' : a - (R / ‖F z‖ : ℝ) • F z = z := hfix
    calc z - a = (a - (R / ‖F z‖ : ℝ) • F z) - a := by rw [hfix']
      _ = _ := by ring
  have h2 : ‖z - a‖ = R := by rw [h1, norm_neg, hnorm]
  rw [hb z h2, h2, div_self hR.ne', one_smul] at h1
  have h3 : z - a = 0 := by linear_combination h1 / 2
  rw [h3, norm_zero] at h2
  exact hR.ne h2

private lemma mem_component_of_isBounded {K : Set ℂ} (hK : IsClosed K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K)
    (hbdd : Bornology.IsBounded (connectedComponentIn Kᶜ a)) (h : HasLog K a b) :
    b ∈ connectedComponentIn Kᶜ a := by
  classical
  by_contra hbU
  set U := connectedComponentIn Kᶜ a with hU
  have hfr : frontier U ⊆ K := frontier_component_subset hK a
  have haU : a ∈ U := mem_connectedComponentIn ha
  obtain ⟨g, hg, hgK⟩ := h
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(K, ℂ))
  have hGK : ∀ z ∈ K, G z = g z := fun z hz => congrArg (fun f : C(K, ℂ) => f ⟨z, hz⟩) hG
  have hbcl : ∀ z ∈ closure U, z ≠ b := by
    rintro z hz rfl
    by_cases hzU : z ∈ U
    · exact hbU hzU
    · exact hb (hfr ⟨hz, fun h => hzU (interior_subset h)⟩)
  obtain ⟨R, hR, hUR⟩ := hbdd.subset_ball_lt 0 a
  refine no_nonvanishing_extension (a := a) hR
    (F := U.piecewise (fun z => Complex.exp (G z) * (z - b)) (fun z => z - a)) ?_ ?_ ?_
  · refine continuous_piecewise (fun z hz => ?_) (by fun_prop) (by fun_prop)
    rw [hGK z (hfr hz)]
    exact hgK z (hfr hz)
  · intro z
    by_cases hz : z ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 (hbcl z (subset_closure hz)))
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact sub_ne_zero.2 fun e => hz (e ▸ haU)
  · intro z hz
    refine piecewise_eq_of_notMem _ _ _ fun hzU => ?_
    have := hUR hzU
    rw [mem_ball, dist_eq_norm] at this
    exact this.ne hz

/-- Points off a compact set `K` that carry a logarithm lie in one connected subset of `Kᶜ`. -/
private lemma exists_isPreconnected_of_hasLog {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K) (h : HasLog K a b) :
    ∃ V : Set ℂ, IsPreconnected V ∧ Disjoint V K ∧ a ∈ V ∧ b ∈ V := by
  suffices b ∈ connectedComponentIn Kᶜ a from
    ⟨_, isPreconnected_connectedComponentIn, disjoint_left.2 fun z hz =>
      connectedComponentIn_subset _ _ hz, mem_connectedComponentIn ha, this⟩
  by_cases h1 : Bornology.IsBounded (connectedComponentIn Kᶜ a)
  · exact mem_component_of_isBounded hK.isClosed ha hb h1 h
  by_cases h2 : Bornology.IsBounded (connectedComponentIn Kᶜ b)
  · have := mem_component_of_isBounded hK.isClosed hb ha h2 (hasLog_symm h)
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn hb
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hfar : ∀ x, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) →
      (closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Kᶜ x := by
    intro x hx
    obtain ⟨y, hy, hyR⟩ : ∃ y ∈ connectedComponentIn Kᶜ x, y ∉ closedBall (0 : ℂ) R := by
      by_contra hcon
      push Not at hcon
      exact hx (isBounded_closedBall.subset hcon)
    rw [connectedComponentIn_eq hy]
    refine IsPreconnected.subset_connectedComponentIn ?_ hyR (compl_subset_compl.2 hR)
    exact (isConnected_compl_closedBall (by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two) 0 R).isPreconnected
  have hw : ((|R| + 1 : ℝ) : ℂ) ∉ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  rw [connectedComponentIn_eq (hfar a h1 hw), ← connectedComponentIn_eq (hfar b h2 hw)]
  exact mem_connectedComponentIn hb

private lemma det_smulRight_complex (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- The area formula for an injective holomorphic map. -/
private lemma lintegral_deriv_sq {S : Set ℂ} (hS : IsOpen S) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S) (hi : InjOn G S) :
    ∫⁻ w in S, ENNReal.ofReal (‖deriv G w‖ ^ 2) = volume (G '' S) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS.measurableSet
    (f' := fun w => (deriv G w • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ?_ hi]
  · refine lintegral_congr fun w => ?_
    rw [det_smulRight_complex, abs_of_nonneg (by positivity)]
  · intro w hw
    have h1 := (hG.differentiableAt (hS.mem_nhds hw)).hasDerivAt
    have h2 : HasFDerivAt G (deriv G w • ContinuousLinearMap.id ℂ ℂ) w :=
      h1.hasFDerivAt.congr_fderiv (by ext; simp)
    exact (h2.restrictScalars ℝ).hasFDerivWithinAt

/-- Length-area estimate on vertical lines: a holomorphic injection on an open subset of the
horizontal strip `|Im w| < π / 2` with interval vertical slices and finite-area image has small
oscillation on some vertical slice arbitrarily far to the left. -/
private lemma exists_small_slice {S : Set ℂ} (hS : IsOpen S) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S) (hi : InjOn G S) (hvol : volume (G '' S) ≠ ⊤)
    (himS : ∀ w ∈ S, |w.im| < Real.pi / 2)
    (hseg : ∀ s θ₁ θ₂ θ : ℝ, θ₁ ≤ θ → θ ≤ θ₂ → (⟨s, θ₁⟩ : ℂ) ∈ S → (⟨s, θ₂⟩ : ℂ) ∈ S →
      (⟨s, θ⟩ : ℂ) ∈ S)
    {ε : ℝ} (hε : 0 < ε) (s₀ : ℝ) :
    ∃ s < s₀, ∀ θ₁ θ₂ : ℝ, (⟨s, θ₁⟩ : ℂ) ∈ S → (⟨s, θ₂⟩ : ℂ) ∈ S →
      ‖G ⟨s, θ₁⟩ - G ⟨s, θ₂⟩‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  set F : ℂ → ENNReal := S.indicator fun w => ENNReal.ofReal (‖deriv G w‖ ^ 2) with hF
  have hFm : Measurable F :=
    (((measurable_deriv G).norm.pow_const 2).ennreal_ofReal).indicator hS.measurableSet
  -- lower bound for the integral over each slice
  have hslice : ∀ s < s₀, ENNReal.ofReal (ε ^ 2 / Real.pi) ≤ ∫⁻ θ : ℝ, F ⟨s, θ⟩ := by
    intro s hs
    obtain ⟨θ₁, θ₂, hθ, h1, h2, hlt⟩ : ∃ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ ∧ (⟨s, θ₁⟩ : ℂ) ∈ S ∧
        (⟨s, θ₂⟩ : ℂ) ∈ S ∧ ε < ‖G ⟨s, θ₂⟩ - G ⟨s, θ₁⟩‖ := by
      obtain ⟨θ₁, θ₂, h1, h2, h⟩ := hcon s hs
      rcases le_total θ₁ θ₂ with hle | hle
      · exact ⟨θ₁, θ₂, hle, h1, h2, by rwa [norm_sub_rev]⟩
      · exact ⟨θ₂, θ₁, hle, h2, h1, h⟩
    have hmem : ∀ θ ∈ Icc θ₁ θ₂, (⟨s, θ⟩ : ℂ) ∈ S := fun θ hθ => hseg s θ₁ θ₂ θ hθ.1 hθ.2 h1 h2
    have hl : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (⟨s, θ⟩ : ℂ)) Complex.I θ := fun θ => by
      have h : HasDerivAt (fun θ : ℝ => (s : ℂ) + (θ : ℂ) * Complex.I) (1 * Complex.I) θ :=
        ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add _
      rw [one_mul] at h
      convert h using 2 with t
      exact Complex.mk_eq_add_mul_I s t
    have hlc : Continuous fun θ : ℝ => (⟨s, θ⟩ : ℂ) :=
      continuous_iff_continuousAt.2 fun θ => (hl θ).continuousAt
    have hdc : ContinuousOn (fun θ : ℝ => deriv G ⟨s, θ⟩) (Icc θ₁ θ₂) :=
      (hG.deriv hS).continuousOn.comp hlc.continuousOn hmem
    have hFTC : ∫ θ in θ₁..θ₂, deriv G ⟨s, θ⟩ * Complex.I = G ⟨s, θ₂⟩ - G ⟨s, θ₁⟩ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ => G ⟨s, θ⟩)
        (fun θ hθ' => ?_) ?_
      · rw [uIcc_of_le hθ] at hθ'
        exact ((hG.differentiableAt (hS.mem_nhds (hmem θ hθ'))).hasDerivAt).comp θ (hl θ)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hθ]
        exact hdc.fun_mul continuousOn_const
    set t : ℝ := ε / Real.pi with ht
    have ht0 : 0 < t := div_pos hε hpi
    have hnc : ContinuousOn (fun θ : ℝ => ‖deriv G ⟨s, θ⟩‖) (uIcc θ₁ θ₂) := by
      rw [uIcc_of_le hθ]
      exact hdc.norm
    have hlen : θ₂ - θ₁ ≤ Real.pi := by
      have e1 := abs_lt.1 (himS _ h1)
      have e2 := abs_lt.1 (himS _ h2)
      simp only at e1 e2
      linarith
    have hI1 : ε ≤ ∫ θ in θ₁..θ₂, ‖deriv G ⟨s, θ⟩‖ := by
      refine hlt.le.trans ?_
      rw [← hFTC]
      refine (intervalIntegral.norm_integral_le_integral_norm hθ).trans_eq ?_
      simp
    have hI2 : ε ^ 2 / Real.pi ≤ ∫ θ in θ₁..θ₂, ‖deriv G ⟨s, θ⟩‖ ^ 2 := by
      have e1 : ∫ θ in θ₁..θ₂, (2 * t * ‖deriv G ⟨s, θ⟩‖ - t ^ 2) ≤
          ∫ θ in θ₁..θ₂, ‖deriv G ⟨s, θ⟩‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hθ ?_ ?_ fun θ _ => ?_
        · exact ((continuousOn_const.fun_mul hnc).fun_sub continuousOn_const).intervalIntegrable
        · exact (hnc.fun_pow 2).intervalIntegrable
        · nlinarith [sq_nonneg (‖deriv G ⟨s, θ⟩‖ - t)]
      rw [intervalIntegral.integral_sub
        (continuousOn_const.fun_mul hnc).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at e1
      have e2 : 2 * t * ε ≤ 2 * t * ∫ θ in θ₁..θ₂, ‖deriv G ⟨s, θ⟩‖ :=
        mul_le_mul_of_nonneg_left hI1 (by positivity)
      have e3 : (θ₂ - θ₁) * t ^ 2 ≤ Real.pi * t ^ 2 :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      have e4 : 2 * t * ε - Real.pi * t ^ 2 = ε ^ 2 / Real.pi := by
        rw [ht]
        field_simp
        ring
      linarith
    calc ENNReal.ofReal (ε ^ 2 / Real.pi)
        ≤ ENNReal.ofReal (∫ θ in θ₁..θ₂, ‖deriv G ⟨s, θ⟩‖ ^ 2) := ENNReal.ofReal_le_ofReal hI2
      _ = ∫⁻ θ in Ioc θ₁ θ₂, ENNReal.ofReal (‖deriv G ⟨s, θ⟩‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le hθ]
          refine ofReal_integral_eq_lintegral_ofReal ?_
            (Eventually.of_forall fun θ => by positivity)
          exact (hnc.fun_pow 2).intervalIntegrable.1
      _ = ∫⁻ θ in Ioc θ₁ θ₂, F ⟨s, θ⟩ := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ' => ?_
          simp only [hF]
          rw [indicator_of_mem (hmem θ (Ioc_subset_Icc_self hθ'))]
      _ ≤ ∫⁻ θ : ℝ, F ⟨s, θ⟩ := setLIntegral_le_lintegral _ _
  have hfub : ∫⁻ w, F w = ∫⁻ s : ℝ, ∫⁻ θ : ℝ, F ⟨s, θ⟩ := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × ℝ => F (Complex.measurableEquivRealProd.symm p))
        (hFm.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
    rfl
  have hfin : ∫⁻ w, F w ≠ ⊤ := by
    rw [hF, lintegral_indicator hS.measurableSet, lintegral_deriv_sq hS hG hi]
    exact hvol
  refine hfin (top_le_iff.1 ?_)
  rw [hfub]
  calc (⊤ : ENNReal) = ∫⁻ _ in Iio s₀, ENNReal.ofReal (ε ^ 2 / Real.pi) := by
        rw [setLIntegral_const, Real.volume_Iio, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ ≤ ∫⁻ s in Iio s₀, ∫⁻ θ : ℝ, F ⟨s, θ⟩ :=
        setLIntegral_mono' measurableSet_Iio fun s hs => hslice s hs
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Some circular crosscut near a boundary point of the disc has an image of small diameter. -/
private lemma exists_small_crosscut {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : InjOn g (ball 0 1)) (hb : Bornology.IsBounded (g '' ball 0 1)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r < δ ∧ ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      ‖z₁ - ζ‖ = r → ‖z₂ - ζ‖ = r → ‖g z₁ - g z₂‖ ≤ ε := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  set E : ℂ → ℂ := fun w => ζ * (1 - Complex.exp w) with hE
  have hEd : Differentiable ℂ E := by fun_prop
  set S : Set ℂ := {w | |w.im| < Real.pi / 2} ∩ E ⁻¹' ball 0 1 with hSdef
  have hS : IsOpen S := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_ball.preimage hEd.continuous)
  have hEmem : ∀ w, E w ∈ ball (0 : ℂ) 1 ↔ Real.exp w.re < 2 * Real.cos w.im := by
    intro w
    have h1 : ‖E w‖ ^ 2 = 1 + Real.exp w.re * (Real.exp w.re - 2 * Real.cos w.im) := by
      rw [hE, norm_mul, hζ, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
        Complex.one_im]
      linear_combination Real.exp w.re ^ 2 * Real.sin_sq_add_cos_sq w.im
    have h2 := Real.exp_pos w.re
    rw [mem_ball_zero_iff]
    constructor
    · intro h
      have : ‖E w‖ ^ 2 < 1 := by nlinarith [norm_nonneg (E w)]
      by_contra hcon
      nlinarith [mul_nonneg h2.le (sub_nonneg.2 (not_lt.1 hcon))]
    · intro h
      have : ‖E w‖ ^ 2 < 1 := by nlinarith [mul_pos h2 (sub_pos.2 h)]
      nlinarith [norm_nonneg (E w)]
  have hEi : InjOn E S := by
    intro w hw w' hw' h
    have h1 : Complex.exp w = Complex.exp w' := by
      have := mul_left_cancel₀ hζ0 h
      linear_combination -this
    have f1 : |w.im| < Real.pi / 2 := hw.1
    have f2 : |w'.im| < Real.pi / 2 := hw'.1
    have e1 := abs_lt.1 f1
    have e2 := abs_lt.1 f2
    have := Real.pi_pos
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith)
      (by linarith) h1
  have hmaps : MapsTo E S (ball 0 1) := fun w hw => hw.2
  have himg : (g ∘ E) '' S ⊆ g '' ball 0 1 := by
    rw [image_comp]
    exact image_mono hmaps.image_subset
  obtain ⟨s, hs, hsmall⟩ := exists_small_slice hS (hg.comp hEd.differentiableOn hmaps)
    (hi.comp hEi hmaps) (hb.subset himg).measure_lt_top.ne (fun w hw => hw.1)
    (fun s θ₁ θ₂ θ h1 h2 hS1 hS2 => by
      have f1 : |θ₁| < Real.pi / 2 := hS1.1
      have f2 : |θ₂| < Real.pi / 2 := hS2.1
      have a1 := abs_lt.1 f1
      have a2 := abs_lt.1 f2
      have b1 := (hEmem _).1 hS1.2
      have b2 := (hEmem _).1 hS2.2
      simp only at b1 b2
      have hpi := Real.pi_pos
      have f3 : |θ| < Real.pi / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨f3, (hEmem _).2 ?_⟩
      simp only
      rcases le_total 0 θ with h | h
      · have := Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith) h2
        linarith
      · have := Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith)
          (neg_le_neg h1)
        rw [Real.cos_neg, Real.cos_neg] at this
        linarith) hε (Real.log δ)
  refine ⟨Real.exp s, Real.exp_pos s, (Real.lt_log_iff_exp_lt hδ).1 hs, ?_⟩
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖z - ζ‖ = Real.exp s →
      ∃ θ : ℝ, (⟨s, θ⟩ : ℂ) ∈ S ∧ E ⟨s, θ⟩ = z := by
    intro z hz hzs
    have hz1 : ‖z / ζ‖ < 1 := by
      rw [norm_div, hζ, div_one]
      exact mem_ball_zero_iff.1 hz
    set u := 1 - z / ζ with hu
    have hun : ‖u‖ = Real.exp s := by
      rw [← hzs, norm_sub_rev z ζ, hu, one_sub_div hζ0, norm_div, hζ, div_one]
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hun]; exact Real.exp_pos s)
    have hre : 0 < u.re := by
      have := (Complex.re_le_norm (z / ζ)).trans_lt hz1
      rw [hu, Complex.sub_re, Complex.one_re]
      linarith
    have hlog : (⟨s, u.arg⟩ : ℂ) = Complex.log u := by
      apply Complex.ext
      · rw [Complex.log_re, hun, Real.log_exp]
      · rw [Complex.log_im]
    have hEz : E ⟨s, u.arg⟩ = z := by
      rw [hlog, hE]
      simp only
      rw [Complex.exp_log hu0, hu]
      field_simp
      ring
    refine ⟨u.arg, ⟨?_, ?_⟩, hEz⟩
    · exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    · rw [mem_preimage, hEz]
      exact hz
  intro z₁ h₁ z₂ h₂ e₁ e₂
  obtain ⟨θ₁, hθ₁, rfl⟩ := key z₁ h₁ e₁
  obtain ⟨θ₂, hθ₂, rfl⟩ := key z₂ h₂ e₂
  exact hsmall θ₁ θ₂ hθ₁ hθ₂

/-- A simple closed curve is a homeomorphic image of the circle, in modulus-of-continuity form. -/
private lemma exists_param_close {γ : ℝ → ℂ} (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hi : InjOn γ (Ico 0 (2 * Real.pi))) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, ∀ s ∈ Icc 0 (2 * Real.pi), ∀ t ∈ Icc 0 (2 * Real.pi),
      ‖γ s - γ t‖ ≤ ε → ∃ s', γ s' = γ s ∧ |s' - t| ≤ δ := by
  have hpi := Real.pi_pos
  set K : Set (ℝ × ℝ) := (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) ∩
    ({p | δ ≤ |p.1 - p.2|} ∩ ({p | δ ≤ |p.1 + 2 * Real.pi - p.2|} ∩
      {p | δ ≤ |p.1 - 2 * Real.pi - p.2|})) with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))
  have h0 : γ (2 * Real.pi) = γ 0 := by simpa using hp 0
  have hpos : ∀ p ∈ K, 0 < ‖γ p.1 - γ p.2‖ := by
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, h1, h2, h3⟩
    simp only at hs ht ⊢
    replace h1 : δ ≤ |s - t| := h1
    replace h2 : δ ≤ |s + 2 * Real.pi - t| := h2
    replace h3 : δ ≤ |s - 2 * Real.pi - t| := h3
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rcases hs.2.eq_or_lt with hs' | hs'
    · rcases ht.2.eq_or_lt with ht' | ht'
      · rw [hs', ht', sub_self, abs_zero] at h1
        linarith
      · rw [hs', h0] at h
        have := hi ⟨le_rfl, by linarith⟩ ⟨ht.1, ht'⟩ h
        rw [hs', ← this, sub_self, sub_zero, abs_zero] at h3
        linarith
    · rcases ht.2.eq_or_lt with ht' | ht'
      · rw [ht', h0] at h
        have := hi ⟨hs.1, hs'⟩ ⟨le_rfl, by linarith⟩ h
        rw [ht', this, zero_add, sub_self, abs_zero] at h2
        linarith
      · rw [hi ⟨hs.1, hs'⟩ ⟨ht.1, ht'⟩ h, sub_self, abs_zero] at h1
        linarith
  obtain ⟨ε, hε, hmin⟩ : ∃ ε > 0, ∀ p ∈ K, ε < ‖γ p.1 - γ p.2‖ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨p, hpK, hpm⟩ := hKc.exists_isMinOn hne
        (f := fun p : ℝ × ℝ => ‖γ p.1 - γ p.2‖) (by fun_prop)
      exact ⟨_, half_pos (hpos p hpK), fun q hq => (half_lt_self (hpos p hpK)).trans_le (hpm hq)⟩
  refine ⟨ε, hε, fun s hs t ht hst => ?_⟩
  by_contra hcon
  push Not at hcon
  refine absurd hst (not_le.2 (hmin (s, t) ⟨⟨hs, ht⟩, ?_, ?_, ?_⟩))
  · exact (hcon s rfl).le
  · exact (hcon _ (hp s)).le
  · exact (hcon _ (hp.sub_eq s)).le

/-- Every subset of a simple closed curve of small diameter lies in a subarc of small diameter. -/
private lemma exists_small_arc {γ : ℝ → ℂ} (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hi : InjOn γ (Ico 0 (2 * Real.pi))) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ P ⊆ range γ, (∀ p ∈ P, ∀ q ∈ P, ‖p - q‖ ≤ ε) →
      ∃ A, IsPreconnected A ∧ IsCompact A ∧ P ⊆ A ∧ A ⊆ range γ ∧
        ∀ p ∈ P, ∀ a ∈ A, ‖a - p‖ ≤ η := by
  have hpi := Real.pi_pos
  have hrep : ∀ x : ℝ, ∃ s ∈ Icc 0 (2 * Real.pi), γ s = γ x := fun x => by
    obtain ⟨s, hs, h⟩ := hp.exists_mem_Ico₀ (by positivity) x
    exact ⟨s, Ico_subset_Icc_self hs, h.symm⟩
  have huc : UniformContinuousOn γ (Icc (-1) (2 * Real.pi + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
  set δ := min (δ' / 2) 1 with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ') one_pos
  obtain ⟨ε, hε, h⟩ := exists_param_close hc hp hi hδ
  refine ⟨ε, hε, fun P hP hd => ?_⟩
  rcases P.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · exact ⟨∅, isPreconnected_empty, isCompact_empty, he.subset, empty_subset _, by simp [he]⟩
  obtain ⟨t', ht'⟩ := hP hp₀
  obtain ⟨t, ht, htt⟩ := hrep t'
  rw [ht'] at htt
  have hclose : ∀ a ∈ γ '' Icc (t - δ) (t + δ), ‖a - p₀‖ ≤ η / 2 := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 : δ ≤ 1 := min_le_right _ _
    have h2 : δ ≤ δ' / 2 := min_le_left _ _
    rw [← htt, ← dist_eq_norm]
    refine (hu s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩ t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_).le
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2]
  have hPA : P ⊆ γ '' Icc (t - δ) (t + δ) := by
    intro p hpP
    obtain ⟨s', hs'⟩ := hP hpP
    obtain ⟨s, hs, hss⟩ := hrep s'
    rw [hs'] at hss
    obtain ⟨u, hu1, hu2⟩ := h s hs t ht (by rw [hss, htt]; exact hd p hpP p₀ hp₀)
    rw [abs_le] at hu2
    exact ⟨u, ⟨by linarith [hu2.1], by linarith [hu2.2]⟩, hu1.trans hss⟩
  refine ⟨γ '' Icc (t - δ) (t + δ), isPreconnected_Icc.image _ hc.continuousOn,
    isCompact_Icc.image hc, hPA, image_subset_range _ _, fun p hpP a ha => ?_⟩
  calc ‖a - p‖ = ‖(a - p₀) - (p - p₀)‖ := by congr 1; ring
    _ ≤ ‖a - p₀‖ + ‖p - p₀‖ := norm_sub_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hclose a ha) (hclose p (hPA hpP))
    _ = η := by ring

private lemma subset_of_disjoint_frontier {D V : Set ℂ} (ho : IsOpen D) (hV : IsPreconnected V)
    (hd : Disjoint V (frontier D)) {x : ℂ} (hxV : x ∈ V) (hxD : x ∈ D) : V ⊆ D := by
  refine hV.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (disjoint_left.2 fun z hz h => h (subset_closure hz)) (fun z hz => ?_) ⟨x, hxV, hxD⟩
  by_cases hzD : z ∈ D
  · exact Or.inl hzD
  · refine Or.inr fun hzc => disjoint_left.1 hd hz ?_
    rw [ho.frontier_eq]
    exact ⟨hzc, hzD⟩

/-- Plane separation inside a bounded open preconnected set `D`: if `frontier D ∩ K` is
preconnected and `K` is compact with `HasLog K w₀ w₁`, then `w₀, w₁ ∈ D \ K` lie in a
preconnected subset of `D` disjoint from `K`. -/
private lemma exists_connected_avoiding {D K : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    (hb : Bornology.IsBounded D) (hK : IsCompact K) (hint : IsPreconnected (frontier D ∩ K))
    {w₀ w₁ : ℂ} (h₀ : w₀ ∈ D) (h₁ : w₁ ∈ D) (h₀K : w₀ ∉ K) (h₁K : w₁ ∉ K)
    (hlog : HasLog K w₀ w₁) :
    ∃ V, IsPreconnected V ∧ V ⊆ D ∧ Disjoint V K ∧ w₀ ∈ V ∧ w₁ ∈ V := by
  have hfD : Disjoint D (frontier D) := by
    rw [ho.frontier_eq]
    exact disjoint_left.2 fun z hz h => h.2 hz
  have hfc : IsCompact (frontier D) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h1 : HasLog (frontier D) w₀ w₁ :=
    hasLog_of_isPreconnected isClosed_frontier hc hfD h₀ h₁
  have h2 := hasLog_union isClosed_frontier hK.isClosed hint (disjoint_left.1 hfD h₁) h1 hlog
  have hn : ∀ w ∈ D, w ∉ K → w ∉ frontier D ∪ K := fun w hw hwK h =>
    h.elim (disjoint_left.1 hfD hw) hwK
  obtain ⟨V, hV, hVd, hV0, hV1⟩ :=
    exists_isPreconnected_of_hasLog (hfc.union hK) (hn _ h₀ h₀K) (hn _ h₁ h₁K) h2
  rw [disjoint_union_right] at hVd
  exact ⟨V, hV, subset_of_disjoint_frontier ho hV hVd.1 hV0 h₀, hVd.2, hV0, hV1⟩

/-- A biholomorphic map of the unit disc onto a bounded domain bounded by a simple closed
curve, recorded with its inverse and a parametrization of the boundary. -/
private structure DiscMap (D : Set ℂ) (g φ : ℂ → ℂ) (γ : ℝ → ℂ) : Prop where
  isOpen : IsOpen D
  conn : IsPreconnected D
  bdd : Bornology.IsBounded D
  diff : DifferentiableOn ℂ g (ball 0 1)
  maps : MapsTo g (ball 0 1) D
  contInv : ContinuousOn φ D
  mapsInv : MapsTo φ D (ball 0 1)
  left : ∀ z ∈ ball (0 : ℂ) 1, φ (g z) = z
  right : ∀ w ∈ D, g (φ w) = w
  cont : Continuous γ
  per : Function.Periodic γ (2 * Real.pi)
  inj : InjOn γ (Ico 0 (2 * Real.pi))
  range_eq : range γ = frontier D

private lemma DiscMap.injOn {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ} (h : DiscMap D g φ γ) :
    InjOn g (ball 0 1) := fun x hx y hy hxy => by
  rw [← h.left x hx, hxy, h.left y hy]

private lemma exists_mem_sphere_notMem {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {Q : Set ℂ} (hQ : IsClosed Q) (hQb : Q ⊆ ball 0 1) :
    ∃ z ∈ ball (0 : ℂ) 1, ‖z - ζ‖ = r ∧ z ∉ Q := by
  have hS : IsPreconnected (sphere ζ r) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) ζ r
  have hn : ∀ c : ℝ, ‖(c : ℂ) * ζ‖ = |c| := fun c => by
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hd : ∀ c : ℝ, ‖(c : ℂ) * ζ - ζ‖ = |c - 1| := fun c => by
    rw [← hn (c - 1)]
    congr 1
    push_cast
    ring
  have h1 : ((1 - r : ℝ) : ℂ) * ζ ∈ sphere ζ r ∩ ball 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm, hd, show 1 - r - 1 = -r by ring, abs_neg, abs_of_pos hr0]
    · rw [mem_ball_zero_iff, hn, abs_of_pos (by linarith)]
      linarith
  have h2 : ((1 + r : ℝ) : ℂ) * ζ ∈ sphere ζ r ∩ Qᶜ := by
    refine ⟨?_, fun hq => ?_⟩
    · rw [mem_sphere_iff_norm, hd, show 1 + r - 1 = r by ring, abs_of_pos hr0]
    · have h3 := mem_ball_zero_iff.1 (hQb hq)
      rw [hn, abs_of_pos (by linarith)] at h3
      linarith
  have hcov : sphere ζ r ⊆ ball 0 1 ∪ Qᶜ := fun z _ => by
    by_cases hz : z ∈ Q
    · exact Or.inl (hQb hz)
    · exact Or.inr hz
  obtain ⟨z, hz, hzb, hzQ⟩ := hS _ _ isOpen_ball hQ.isOpen_compl hcov ⟨_, h1⟩ ⟨_, h2⟩
  exact ⟨z, hzb, mem_sphere_iff_norm.1 hz, hzQ⟩

/-- Small oscillation of a disc map near every boundary point. -/
private lemma DiscMap.exists_small_osc {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1, ‖z₁ - ζ‖ < ρ → ‖z₂ - ζ‖ < ρ →
      ‖g z₁ - g z₂‖ ≤ η := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw0 : g 0 ∈ D := h.maps h0b
  have hfD : ∀ p ∈ frontier D, p ∉ D := fun p hp => by
    rw [h.isOpen.frontier_eq] at hp
    exact hp.2
  obtain ⟨d, hd, hdD⟩ := Metric.isOpen_iff.1 h.isOpen _ hw0
  have hdf : ∀ p ∈ frontier D, d ≤ ‖p - g 0‖ := fun p hp => not_lt.1 fun hlt =>
    hfD p hp (hdD (mem_ball_iff_norm.2 hlt))
  set η' := min (η / 4) (d / 4) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'1 : η' ≤ η / 4 := min_le_left _ _
  have hη'2 : η' ≤ d / 4 := min_le_right _ _
  obtain ⟨ε₁, hε₁, harc⟩ := exists_small_arc h.cont h.per h.inj hη'0
  set ε := min ε₁ η' with hε
  have hε0 : 0 < ε := lt_min hε₁ hη'0
  obtain ⟨r, hr0, hr1, hr⟩ := exists_small_crosscut h.diff h.injOn
    (h.bdd.subset h.maps.image_subset) hζ hε0 one_pos
  set C : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ ‖z - ζ‖ = r} with hC
  set P := closure (g '' C) with hP
  have hCD : g '' C ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.maps hz.1
  have hPD : P ⊆ closure D := closure_mono hCD
  have hPc : IsCompact P := h.bdd.isCompact_closure.of_isClosed_subset isClosed_closure hPD
  have hPd : ∀ p ∈ P, ∀ q ∈ P, ‖p - q‖ ≤ ε := by
    have h1 : ∀ q ∈ g '' C, P ⊆ closedBall q ε := by
      rintro _ ⟨z, hz, rfl⟩
      refine closure_minimal ?_ isClosed_closedBall
      rintro _ ⟨z', hz', rfl⟩
      exact mem_closedBall_iff_norm.2 (hr z' hz'.1 z hz.1 hz'.2 hz.2)
    intro p hp q hq
    have h2 : g '' C ⊆ closedBall p ε := fun q hq => mem_closedBall_comm.1 (h1 q hq hp)
    exact mem_closedBall_iff_norm'.1 (closure_minimal h2 isClosed_closedBall hq)
  -- the closed crosscut reaches the boundary
  obtain ⟨p₀, hp₀P, hp₀f⟩ : (P ∩ frontier D).Nonempty := by
    by_contra hcon
    have hPD' : P ⊆ D := fun p hp => by
      by_contra hpD
      refine hcon ⟨p, hp, ?_⟩
      rw [h.isOpen.frontier_eq]
      exact ⟨hPD hp, hpD⟩
    have hQ : IsCompact (φ '' P) := hPc.image_of_continuousOn (h.contInv.mono hPD')
    obtain ⟨z, hz, hzr, hzQ⟩ := exists_mem_sphere_notMem hζ hr0 hr1 hQ.isClosed
      ((image_mono hPD').trans h.mapsInv.image_subset)
    exact hzQ ⟨g z, subset_closure ⟨z, ⟨hz, hzr⟩, rfl⟩, h.left z hz⟩
  obtain ⟨A, hApre, hAc, hPA, hAγ, hAd⟩ := harc (P ∩ frontier D)
    (by rw [h.range_eq]; exact inter_subset_right)
    (fun p hp q hq => (hPd p hp.1 q hq.1).trans (min_le_left _ _))
  rw [h.range_eq] at hAγ
  have hKb : ∀ z ∈ P ∪ A, ‖z - p₀‖ ≤ η' := by
    rintro z (hz | hz)
    · exact (hPd z hz p₀ hp₀P).trans (min_le_right _ _)
    · exact hAd p₀ ⟨hp₀P, hp₀f⟩ z hz
  have hinter : frontier D ∩ (P ∪ A) = A := by
    ext z
    constructor
    · rintro ⟨hzf, hzP | hzA⟩
      · exact hPA ⟨hzP, hzf⟩
      · exact hzA
    · exact fun hz => ⟨hAγ hz, Or.inr hz⟩
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖z - ζ‖ < r → ‖g z - p₀‖ ≤ 2 * η' := by
    intro z hz hzr
    by_contra hcon
    push Not at hcon
    have hd0 := hdf p₀ hp₀f
    have hn0 : ∀ x ∈ P ∪ A, ‖x - p₀‖ < ‖p₀ - g 0‖ := fun x hx =>
      (hKb x hx).trans_lt (by linarith)
    have hn1 : ∀ x ∈ P ∪ A, ‖x - p₀‖ < ‖p₀ - g z‖ := fun x hx => by
      rw [norm_sub_rev p₀]
      exact (hKb x hx).trans_lt (by linarith)
    have hne0 : p₀ ≠ g 0 := fun e => hfD p₀ hp₀f (e ▸ hw0)
    have hne1 : p₀ ≠ g z := fun e => hfD p₀ hp₀f (e ▸ h.maps hz)
    obtain ⟨V, hV, hVD, hVK, hV0, hV1⟩ := exists_connected_avoiding h.isOpen h.conn h.bdd
      (hPc.union hAc) (by rw [hinter]; exact hApre) hw0 (h.maps hz)
      (fun hx => by
        have := hn0 _ hx
        rw [norm_sub_rev] at this
        exact lt_irrefl _ this)
      (fun hx => by
        have := hn1 _ hx
        rw [norm_sub_rev] at this
        exact lt_irrefl _ this)
      (hasLog_of_ball hne0 hne1 hn0 hn1)
    have hφV : IsPreconnected (φ '' V) := hV.image _ (h.contInv.mono hVD)
    obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := hφV.intermediate_value (f := fun x => ‖x - ζ‖)
      ⟨g z, hV1, h.left z hz⟩ ⟨g 0, hV0, h.left 0 h0b⟩ (by fun_prop)
      (show r ∈ Icc ‖z - ζ‖ ‖0 - ζ‖ from ⟨hzr.le, by rw [zero_sub, norm_neg, hζ]; exact hr1.le⟩)
    refine disjoint_left.1 hVK hv (Or.inl (subset_closure ⟨φ v, ⟨h.mapsInv (hVD hv), hvr⟩, ?_⟩))
    exact h.right v (hVD hv)
  refine ⟨r, hr0, fun z₁ h₁ z₂ h₂ e₁ e₂ => ?_⟩
  calc ‖g z₁ - g z₂‖ = ‖(g z₁ - p₀) - (g z₂ - p₀)‖ := by congr 1; ring
    _ ≤ ‖g z₁ - p₀‖ + ‖g z₂ - p₀‖ := norm_sub_le _ _
    _ ≤ 2 * η' + 2 * η' := add_le_add (key z₁ h₁ e₁) (key z₂ h₂ e₂)
    _ ≤ η := by linarith

/-- Continuous extension of a disc map to the closed disc. -/
private lemma DiscMap.exists_extension {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ EqOn G g (ball 0 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hin : ∀ x ∈ ball (0 : ℂ) 1, Tendsto g (𝓝[ball 0 1] x) (𝓝 (g x)) := fun x hx =>
    h.diff.continuousOn x hx
  refine ⟨extendFrom (ball 0 1) g, continuousOn_extendFrom hcl.symm.subset fun x hx => ?_,
    fun x hx => extendFrom_eq (subset_closure hx) (hin x hx)⟩
  by_cases hxb : x ∈ ball (0 : ℂ) 1
  · exact ⟨g x, hin x hxb⟩
  have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
    (not_lt.1 fun hlt => hxb (mem_ball_zero_iff.2 hlt))
  have hne : (𝓝[ball (0 : ℂ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl.symm ▸ hx)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨hne.map g, fun ε hε => ?_⟩)
  obtain ⟨ρ, hρ, hosc⟩ := h.exists_small_osc hx1 (half_pos hε)
  refine ⟨g '' (ball 0 1 ∩ ball x ρ), image_mem_map (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ))), ?_⟩
  rintro _ ⟨z₁, h₁, rfl⟩ _ ⟨z₂, h₂, rfl⟩
  rw [dist_eq_norm]
  exact (hosc z₁ h₁.1 z₂ h₂.1 (mem_ball_iff_norm.1 h₁.2) (mem_ball_iff_norm.1 h₂.2)).trans_lt
    (half_lt_self hε)

/-! ### The extension is a homeomorphism -/

private lemma DiscMap.mem_frontier_of_sphere {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGg : EqOn G g (ball 0 1)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : G ζ ∈ frontier D := by
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hζ]
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hw : ContinuousWithinAt G (ball 0 1) ζ := (hG ζ hζc).mono ball_subset_closedBall
  have hmaps : MapsTo G (ball 0 1) D := fun z hz => by
    rw [hGg hz]
    exact h.maps hz
  rw [h.isOpen.frontier_eq]
  refine ⟨closure_mono hmaps.image_subset (hw.mem_closure_image hcl), fun hD => ?_⟩
  have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun z => φ (G z)) (𝓝[ball 0 1] ζ) (𝓝 (φ (G ζ))) :=
    ((h.contInv _ hD).continuousAt (h.isOpen.mem_nhds hD)).tendsto.comp hw
  have h2 : Tendsto (fun z => φ (G z)) (𝓝[ball 0 1] ζ) (𝓝 ζ) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hGg hz, h.left z hz, id]
  have h3 := mem_ball_zero_iff.1 (h.mapsInv hD)
  rw [tendsto_nhds_unique h1 h2, hζ] at h3
  exact lt_irrefl _ h3

/-- The signed side of the line through `a` and `b`. -/
private noncomputable def side (a b z : ℂ) : ℝ := ((z - a) * starRingEnd ℂ (b - a)).im

private lemma continuous_side (a b : ℂ) : Continuous (side a b) :=
  Complex.continuous_im.comp (by fun_prop)

private lemma side_swap (a b z : ℂ) : side b a z = -side a b z := by
  simp only [side, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma chord_identity {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    2 * (a.re * (b - a).re + a.im * (b - a).im) + Complex.normSq (b - a) = 0 := by
  have h1 : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have h2 : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb, one_pow]
  rw [Complex.normSq_apply] at h1 h2 ⊢
  simp only [Complex.sub_re, Complex.sub_im]
  linear_combination h2 - h1

private lemma mem_segment_of_side {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hz : ‖z‖ ≤ 1) (hs : side a b z = 0) : z ∈ segment ℝ a b := by
  have hv := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have hch := chord_identity ha hb
  set v := b - a with hvdef
  set r := ((z - a) * starRingEnd ℂ v).re with hr
  have h1 : (z - a) * starRingEnd ℂ v = r := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hs)
  set t := r / Complex.normSq v with ht
  have hrt : r = t * Complex.normSq v := by rw [ht, div_mul_cancel₀ _ hv.ne']
  have hv0 : starRingEnd ℂ v ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 hab.symm
  have h2 : z - a = t * v := by
    refine mul_right_cancel₀ hv0 ?_
    rw [h1, mul_assoc, Complex.mul_conj, hrt, Complex.ofReal_mul]
  have h3 : Complex.normSq z = 1 - t * Complex.normSq v + t ^ 2 * Complex.normSq v := by
    have e : z = a + t * v := by linear_combination h2
    have h1 : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
    rw [e]
    rw [Complex.normSq_apply] at h1 hch ⊢
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination h1 + t * hch
  have h4 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h5 : t * (1 - t) ≥ 0 := by
    by_contra hcon
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hcon)) hv]
  have h6 : 0 ≤ t := by nlinarith
  have h7 : t ≤ 1 := by nlinarith
  refine ⟨1 - t, t, by linarith, h6, by ring, ?_⟩
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  linear_combination -h2 + (t : ℂ) * hvdef

private lemma side_eq_zero_of_mem {a b z : ℂ} (hz : z ∈ segment ℝ a b) : side a b z = 0 := by
  obtain ⟨r, s, -, -, hrs, rfl⟩ := hz
  obtain rfl : r = 1 - s := by linarith
  simp only [side, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma exists_side_pos {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 0 < side a b ζ := by
  have hv0 := sub_ne_zero.2 hab.symm
  have hv := Complex.normSq_pos.2 hv0
  have hch := chord_identity ha hb
  have h1 : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hnp : 0 < ‖b - a‖ := norm_pos_iff.2 hv0
  have hn2 : ‖b - a‖ ^ 2 = Complex.normSq (b - a) := (Complex.normSq_eq_norm_sq _).symm
  set v := b - a with hvdef
  refine ⟨Complex.I * v / (‖v‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm, div_self hn]
  · have h2 : side a b (Complex.I * v / (‖v‖ : ℂ)) = ‖v‖ - (a.im * v.re - a.re * v.im) := by
      have e : (Complex.I * v / (‖v‖ : ℂ) - a) * starRingEnd ℂ v =
          Complex.I * (‖v‖ : ℂ) - a * starRingEnd ℂ v := by
        have hn' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hn
        have : v * starRingEnd ℂ v = (‖v‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        field_simp
        linear_combination Complex.I * this
      rw [side, ← hvdef, e]
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h2]
    have h3 : (a.im * v.re - a.re * v.im) ^ 2 < ‖v‖ ^ 2 := by
      have h4 : (a.im * v.re - a.re * v.im) ^ 2 + (a.re * v.re + a.im * v.im) ^ 2 =
          Complex.normSq v := by
        rw [Complex.normSq_apply] at h1 ⊢
        linear_combination (v.re * v.re + v.im * v.im) * h1
      have h5 : a.re * v.re + a.im * v.im = -(Complex.normSq v / 2) := by linarith
      rw [h5] at h4
      rw [hn2]
      nlinarith [mul_pos hv hv]
    linarith [abs_lt_of_sq_lt_sq h3 hnp.le, (abs_lt.1 (abs_lt_of_sq_lt_sq h3 hnp.le)).2]

/-- If two boundary points of the disc have the same image, the extension is constant on the arc on
one side of the chord joining them. -/
private lemma DiscMap.const_side {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGg : EqOn G g (ball 0 1)) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (heq : G a = G b) : (∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < side a b ζ → G ζ = G a) ∨
      (∀ ζ : ℂ, ‖ζ‖ = 1 → side a b ζ < 0 → G ζ = G a) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨ξ₀, hξ₀, hs₀, hG₀⟩, ⟨ξ₁, hξ₁, hs₁, hG₁⟩⟩ := hcon
  have hfD : ∀ p ∈ frontier D, p ∉ D := fun p hp => by
    rw [h.isOpen.frontier_eq] at hp
    exact hp.2
  have hac : a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ha.le
  have hbc : b ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hb.le
  have hseg : segment ℝ a b ⊆ closedBall 0 1 := (convex_closedBall (0 : ℂ) 1).segment_subset hac hbc
  set K := G '' segment ℝ a b with hK
  have hKc : IsCompact K := by
    refine IsCompact.image_of_continuousOn ?_ (hG.mono hseg)
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hpf : G a ∈ frontier D := h.mem_frontier_of_sphere hG hGg ha
  have hKD : ∀ s ∈ segment ℝ a b, G s ≠ G a → s ∈ ball (0 : ℂ) 1 := by
    intro s hs hne
    rw [← insert_endpoints_openSegment] at hs
    rcases hs with rfl | rfl | hs
    · exact absurd rfl hne
    · exact absurd heq.symm hne
    · exact openSegment_subset_ball_of_ne hac hbc hab hs
  have hint : frontier D ∩ K = {G a} := by
    ext x
    constructor
    · rintro ⟨hxf, s, hs, rfl⟩
      by_contra hne
      have hsb := hKD s hs hne
      refine hfD _ hxf ?_
      rw [hGg hsb]
      exact h.maps hsb
    · rintro rfl
      exact ⟨hpf, a, left_mem_segment _ _ _, rfl⟩
  -- the rest of the boundary curve is connected and misses `K`
  have hB : IsPreconnected (frontier D \ {G a}) := by
    rw [← h.range_eq] at hpf ⊢
    obtain ⟨t₀, ht₀⟩ := hpf
    have e : range γ \ {G a} = γ '' Ioo t₀ (t₀ + 2 * Real.pi) := by
      have hpi := Real.pi_pos
      have hinj : InjOn γ (Ico t₀ (t₀ + 2 * Real.pi)) := by
        intro x hx y hy hxy
        obtain ⟨x', hx', hxx⟩ := h.per.exists_mem_Ico₀ (by positivity) x
        obtain ⟨y', hy', hyy⟩ := h.per.exists_mem_Ico₀ (by positivity) y
        have e1 := toIcoMod_eq_self (Real.two_pi_pos) (a := t₀) |>.2 hx
        have e2 := toIcoMod_eq_self (Real.two_pi_pos) (a := t₀) |>.2 hy
        have hm : ∀ u : ℝ, γ (toIcoMod Real.two_pi_pos 0 u) = γ u := fun u => by
          rw [toIcoMod]
          exact h.per.sub_zsmul_eq _
        have hmem : ∀ u : ℝ, toIcoMod Real.two_pi_pos 0 u ∈ Ico 0 (2 * Real.pi) := fun u =>
          toIcoMod_mem_Ico' Real.two_pi_pos u
        have h3 := h.inj (hmem x) (hmem y) (by rw [hm, hm, hxy])
        rw [← e1, ← e2]
        have h4 := (toIcoMod_inj Real.two_pi_pos).1 h3
        exact (toIcoMod_inj Real.two_pi_pos).2 h4
      ext x
      constructor
      · rintro ⟨⟨t, rfl⟩, hne⟩
        obtain ⟨s, hs, hst⟩ := h.per.exists_mem_Ico (by positivity) t t₀
        rw [hst]
        refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => hne ?_, hs.2⟩, rfl⟩
        rw [mem_singleton_iff, hst, ← e, ht₀]
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨s, rfl⟩, fun e => ?_⟩
        rw [mem_singleton_iff, ← ht₀] at e
        exact hs.1.ne' (hinj ⟨hs.1.le, hs.2⟩ ⟨le_rfl, by linarith⟩ e)
    rw [e]
    exact isPreconnected_Ioo.image _ h.cont.continuousOn
  have hBK : Disjoint (frontier D \ {G a}) K := disjoint_left.2 fun x hx hxK => by
    have : x ∈ frontier D ∩ K := ⟨hx.1, hxK⟩
    rw [hint] at this
    exact hx.2 this
  have hf₀ := h.mem_frontier_of_sphere hG hGg hξ₀
  have hf₁ := h.mem_frontier_of_sphere hG hGg hξ₁
  have hlog : HasLog K (G ξ₀) (G ξ₁) :=
    hasLog_of_isPreconnected hKc.isClosed hB hBK ⟨hf₀, hG₀⟩ ⟨hf₁, hG₁⟩
  -- move from the boundary points to nearby interior points
  have near : ∀ ξ : ℂ, ‖ξ‖ = 1 → G ξ ∉ K → ∀ S : Set ℂ, S ∈ 𝓝 ξ →
      ∃ z ∈ ball (0 : ℂ) 1, z ∈ S ∧ HasLog K (G ξ) (G z) := by
    intro ξ hξ hξK S hS
    have hcl : ξ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hξ]
    have hne : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hw : ContinuousWithinAt G (ball 0 1) ξ :=
      (hG ξ (mem_closedBall_zero_iff.2 hξ.le)).mono ball_subset_closedBall
    obtain ⟨z, h1, h2, h3⟩ := ((hw.eventually (hasLog_eventually hKc.isClosed hξK)).and
      ((eventually_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds hS : ∀ᶠ z in 𝓝[ball 0 1] ξ, z ∈ S))).exists
    exact ⟨z, h2, h3, h1⟩
  obtain ⟨z₀, hz₀, hz₀s, hl₀⟩ := near ξ₀ hξ₀ (disjoint_left.1 hBK ⟨hf₀, hG₀⟩) {z | 0 < side a b z}
    ((isOpen_lt continuous_const (continuous_side a b)).mem_nhds hs₀)
  obtain ⟨z₁, hz₁, hz₁s, hl₁⟩ := near ξ₁ hξ₁ (disjoint_left.1 hBK ⟨hf₁, hG₁⟩) {z | side a b z < 0}
    ((isOpen_lt (continuous_side a b) continuous_const).mem_nhds hs₁)
  have hzK : ∀ z ∈ ball (0 : ℂ) 1, side a b z ≠ 0 → G z ∉ K := by
    rintro z hz hsz ⟨s, hs, hsz'⟩
    have hsb : s ∈ ball (0 : ℂ) 1 := hKD s hs fun e => hfD _ hpf (by
      rw [← e, hsz', hGg hz]
      exact h.maps hz)
    rw [hGg hsb, hGg hz] at hsz'
    rw [← h.injOn hsb hz hsz'] at hsz
    exact hsz (side_eq_zero_of_mem hs)
  have hl := hasLog_trans (hasLog_trans (hasLog_symm hl₀) hlog) hl₁
  have hz₀K := hzK z₀ hz₀ (ne_of_gt hz₀s)
  have hz₁K := hzK z₁ hz₁ (ne_of_lt hz₁s)
  rw [hGg hz₀] at hl hz₀K
  rw [hGg hz₁] at hl hz₁K
  obtain ⟨V, hV, hVD, hVK, hV0, hV1⟩ := exists_connected_avoiding h.isOpen h.conn h.bdd hKc
    (by rw [hint]; exact isPreconnected_singleton) (h.maps hz₀) (h.maps hz₁) hz₀K hz₁K hl
  have hφV : IsPreconnected (φ '' V) := hV.image _ (h.contInv.mono hVD)
  obtain ⟨_, ⟨v, hv, rfl⟩, hvs⟩ := hφV.intermediate_value (f := side a b)
    ⟨g z₁, hV1, h.left z₁ hz₁⟩ ⟨g z₀, hV0, h.left z₀ hz₀⟩ (continuous_side a b).continuousOn
    (show (0 : ℝ) ∈ Icc (side a b z₁) (side a b z₀) from ⟨le_of_lt hz₁s, le_of_lt hz₀s⟩)
  have hvb := h.mapsInv (hVD hv)
  refine disjoint_left.1 hVK hv ⟨φ v,
    mem_segment_of_side ha hb hab (mem_ball_zero_iff.1 hvb).le hvs, ?_⟩
  rw [hGg hvb, h.right v (hVD hv)]

/-- The extension of a disc map is not constant on a boundary arc. -/
private lemma DiscMap.not_const_arc {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGg : EqOn G g (ball 0 1)) {U : Set ℂ} (hU : IsOpen U) {ξ p : ℂ} (hξ : ‖ξ‖ = 1) (hξU : ξ ∈ U)
    (hc : ∀ ζ ∈ U, ‖ζ‖ = 1 → G ζ = p) : False := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp : p ∉ D := by
    rw [← hc ξ hξU hξ]
    have := h.mem_frontier_of_sphere hG hGg hξ
    rw [h.isOpen.frontier_eq] at this
    exact this.2
  obtain ⟨t, ht, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
    (fun x => {ζ : ℂ | ξ * starRingEnd ℂ x * ζ ∈ U}) (fun x hx => by
      refine (hU.preimage (by fun_prop)).mem_nhds ?_
      change ξ * starRingEnd ℂ x * x ∈ U
      have : starRingEnd ℂ x * x = 1 := by
        rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 hx]
        simp
      rwa [mul_assoc, this, mul_one])
  have hrot : ∀ x ∈ t, ∀ z : ℂ, ‖ξ * starRingEnd ℂ x * z‖ = ‖z‖ := fun x hx z => by
    rw [norm_mul, norm_mul, hξ, RCLike.norm_conj, mem_sphere_zero_iff_norm.1 (ht x hx), one_mul,
      one_mul]
  set F : ℂ → ℂ := fun z => ∏ x ∈ t, (G (ξ * starRingEnd ℂ x * z) - p) with hF
  have hFd : DiffContOnCl ℂ F (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.fun_finsetProd fun x hx => ?_
      refine DifferentiableOn.sub_const ?_ _
      have h1 : DifferentiableOn ℂ G (ball 0 1) := h.diff.congr hGg
      refine h1.comp (by fun_prop) fun z hz => ?_
      rw [mem_ball_zero_iff, hrot x hx]
      exact mem_ball_zero_iff.1 hz
    · rw [closure_ball 0 one_ne_zero]
      refine continuousOn_finsetProd t fun x hx => ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine hG.comp (by fun_prop) fun z hz => ?_
      rw [mem_closedBall_zero_iff, hrot x hx]
      exact mem_closedBall_zero_iff.1 hz
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hFd (C := 0)
    (fun z hz => by
      rw [frontier_ball 0 one_ne_zero] at hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
      rw [norm_le_zero_iff]
      refine Finset.prod_eq_zero hx ?_
      rw [hc _ hzx (by rw [hrot x hx, mem_sphere_zero_iff_norm.1 hz]), sub_self])
    (subset_closure h0b)
  rw [norm_le_zero_iff, hF] at hle
  obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 hle
  rw [mul_zero, hGg h0b, sub_eq_zero] at hx
  exact hp (hx ▸ h.maps h0b)

private lemma DiscMap.bijOn_closedBall {D : Set ℂ} {g φ : ℂ → ℂ} {γ : ℝ → ℂ}
    (h : DiscMap D g φ γ) {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGg : EqOn G g (ball 0 1)) : BijOn G (closedBall 0 1) (closure D) := by
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ ball (0 : ℂ) 1 ∨ ‖z‖ = 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact Or.inl (mem_ball_zero_iff.2 h1)
    · exact Or.inr h1
  have hD : ∀ z ∈ ball (0 : ℂ) 1, G z ∈ D := fun z hz => by
    rw [hGg hz]
    exact h.maps hz
  have hS : ∀ z : ℂ, ‖z‖ = 1 → G z ∈ frontier D := fun z hz => h.mem_frontier_of_sphere hG hGg hz
  have hfD : ∀ p ∈ frontier D, p ∉ D := fun p hp => by
    rw [h.isOpen.frontier_eq] at hp
    exact hp.2
  refine ⟨fun z hz => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · rcases hball z hz with h1 | h1
    · exact subset_closure (hD z h1)
    · exact frontier_subset_closure (hS z h1)
  · rcases hball x hx with h1 | h1 <;> rcases hball y hy with h2 | h2
    · rw [hGg h1, hGg h2] at hxy
      exact h.injOn h1 h2 hxy
    · exact absurd (hxy ▸ hD x h1) (hfD _ (hS y h2))
    · exact absurd (hxy ▸ hD y h2) (hfD _ (hS x h1))
    · by_contra hne
      rcases h.const_side hG hGg h1 h2 hne hxy with hc | hc
      · obtain ⟨ξ, hξ, hs⟩ := exists_side_pos h1 h2 hne
        exact h.not_const_arc hG hGg (U := {ζ | 0 < side x y ζ})
          (isOpen_lt continuous_const (continuous_side x y)) hξ hs
          fun ζ hζ hζ1 => hc ζ hζ1 hζ
      · obtain ⟨ξ, hξ, hs⟩ := exists_side_pos h2 h1 (Ne.symm hne)
        rw [side_swap] at hs
        exact h.not_const_arc hG hGg (U := {ζ | side x y ζ < 0})
          (isOpen_lt (continuous_side x y) continuous_const) hξ (neg_pos.1 hs)
          fun ζ hζ hζ1 => hc ζ hζ1 hζ
  · have h1 : IsClosed (G '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hG).isClosed
    refine closure_minimal (fun w hw => ?_) h1
    exact ⟨φ w, ball_subset_closedBall (h.mapsInv hw), by rw [hGg (h.mapsInv hw), h.right w hw]⟩

/-! ### Disc automorphisms and the Riemann mapping argument -/

private noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + starRingEnd ℂ a * z)

private lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + starRingEnd ℂ a * z ≠ 0 := by
  intro h
  have h1 : starRingEnd ℂ a * z = -1 := by linear_combination h
  have h2 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h2
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma mob_normSq (a z : ℂ) :
    Complex.normSq (1 + starRingEnd ℂ a * z) - Complex.normSq (z + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private lemma normSq_lt_one {a : ℂ} (ha : ‖a‖ < 1) : Complex.normSq a < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg a]

private lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den ha hz.le)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have h1 := mob_normSq a z
  have h2 : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq z) :=
    mul_pos (sub_pos.2 (normSq_lt_one ha)) (sub_pos.2 (normSq_lt_one hz))
  linarith

private lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : mob (-a) (mob a z) = z := by
  have h1 := mob_den ha hz
  have h2 : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    have h := mob_den (a := a) (z := -a) ha (by rw [norm_neg]; exact ha.le)
    intro h'
    exact h (by linear_combination h')
  have h3 : 1 + starRingEnd ℂ (-a) * mob a z =
      (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * z) := by
    rw [mob, map_neg, eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have h4 : mob a z + -a = z * (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * z) := by
    rw [mob, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  rw [mob, h3, h4, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]

private lemma mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

private lemma mob_neg_self (a : ℂ) : mob (-a) a = 0 := by simp [mob]

private lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
  have h : DifferentiableAt ℂ (fun z => (z + a) / (1 + starRingEnd ℂ a * z)) z :=
    DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (mob_den ha hz')
  exact h.differentiableWithinAt

/-- When `b ^ 2 = -w` with `‖b‖ < 1` and `‖w‖ < 1`, the composite `mob w (mob b z ^ 2)` is a
self-map of the unit disc fixing `0` whose derivative at `0` has modulus less than one. -/
private lemma norm_deriv_square_lt {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ < 1) (hbw : b ^ 2 = -w) :
    ‖deriv (fun z => mob w (mob b z ^ 2)) 0‖ < 1 := by
  set Ψ : ℂ → ℂ := fun z => mob w (mob b z ^ 2) with hΨ
  have hsq : ∀ z : ℂ, ‖z‖ < 1 → ‖z ^ 2‖ < 1 := fun z hz => by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hmaps : MapsTo Ψ (ball 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    exact norm_mob_lt hw (hsq _ (norm_mob_lt hb hz))
  have hd : DifferentiableOn ℂ Ψ (ball 0 1) := by
    refine (differentiableOn_mob hw).comp ((differentiableOn_mob hb).fun_pow 2) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz ⊢
    exact hsq _ (norm_mob_lt hb hz)
  have h0 : Ψ 0 = 0 := by
    simp only [hΨ, mob_zero, hbw]
    simp [mob]
  have hmaps' : MapsTo Ψ (ball 0 1) (closedBall (Ψ 0) 1) := by
    rw [h0]
    exact hmaps.mono_right ball_subset_closedBall
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmaps' one_pos
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨C, hC, hEq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hd hmaps'
    ⟨0, mem_ball_self one_pos, by rw [dslope_same, heq, div_one]⟩
  have hC0 : C ≠ 0 := by
    rw [← norm_ne_zero_iff, hC]
    norm_num
  have ht : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have ht' : ‖-(1 / 2 : ℂ)‖ < 1 := by rwa [norm_neg]
  have hbn : ‖-b‖ < 1 := by rwa [norm_neg]
  have hinv : ∀ t : ℂ, ‖t‖ < 1 → mob b (mob (-b) t) = t := fun t ht => by
    have := mob_neg_mob hbn ht.le
    rwa [neg_neg] at this
  have e1 := hEq (mem_ball_zero_iff.2 (norm_mob_lt hbn ht))
  have e2 := hEq (mem_ball_zero_iff.2 (norm_mob_lt hbn ht'))
  simp only [hΨ] at e1 e2
  rw [hinv _ ht] at e1
  rw [hinv _ ht'] at e2
  rw [neg_sq, e1] at e2
  simp only [sub_zero, smul_eq_mul, add_right_inj] at e2
  have e3 := congrArg (mob b) (mul_right_cancel₀ hC0 e2)
  rw [hinv _ ht, hinv _ ht'] at e3
  norm_num at e3

open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted in
/-- Riemann mapping for a connected open subset of the disc on which zero-free holomorphic
functions have holomorphic square roots: the extremal injective map is onto. -/
private lemma exists_riemann_core {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (h0 : (0 : ℂ) ∈ Ω) (hsub : Ω ⊆ ball 0 1)
    (hsqrt : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω → (∀ z ∈ Ω, h z ≠ 0) →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ ∀ z ∈ Ω, s z ^ 2 = h z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧ BijOn g Ω (ball 0 1) ∧ g 0 = 0 := by
  obtain ⟨g, ⟨hgd, hgi, hg0, hgm⟩, hmax⟩ :=
    exists_mem_admissibleFamily_norm_deriv_eq_sSup Ω ho hc h0 hsub
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 ho 0 h0
  have hbdd : BddAbove ((fun f : ℂ → ℂ => ‖deriv f 0‖) '' AdmissibleFamily Ω) := by
    refine ⟨1 / r, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.1.mono hrΩ) ?_ hr
    rw [hf.2.2.1]
    exact fun z hz => ball_subset_closedBall (hf.2.2.2 (hrΩ hz))
  have hle : ∀ f ∈ AdmissibleFamily Ω, ‖deriv f 0‖ ≤ ‖deriv g 0‖ := fun f hf => by
    rw [hmax]
    exact le_csSup hbdd ⟨f, hf, rfl⟩
  have hpos : 0 < ‖deriv g 0‖ := by
    have := hle id ⟨differentiableOn_id, injOn_id Ω, rfl, hsub⟩
    rw [deriv_id, norm_one] at this
    linarith
  refine ⟨g, hgd, ⟨hgm, hgi, fun w hw => ?_⟩, hg0⟩
  by_contra hwg
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hwn : ‖-w‖ < 1 := by rwa [norm_neg]
  have hgn : ∀ z ∈ Ω, ‖g z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hgm hz)
  have hinv : ∀ t : ℂ, ‖t‖ < 1 → mob w (mob (-w) t) = t := fun t ht => by
    have := mob_neg_mob hwn ht.le
    rwa [neg_neg] at this
  obtain ⟨s, hsd, hs⟩ := hsqrt (fun z => mob (-w) (g z))
    ((differentiableOn_mob hwn).comp hgd hgm) (fun z hz hzero => hwg ⟨z, hz, by
      rw [← hinv (g z) (hgn z hz), hzero, mob_zero]⟩)
  have hsn : ∀ z ∈ Ω, ‖s z‖ < 1 := fun z hz => by
    have h1 := norm_mob_lt hwn (hgn z hz)
    rw [← hs z hz, norm_pow] at h1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hb := hsn 0 h0
  have hbn : ‖-s 0‖ < 1 := by rwa [norm_neg]
  have hbw : s 0 ^ 2 = -w := by rw [hs 0 h0, hg0, mob_zero]
  set k : ℂ → ℂ := fun z => mob (-s 0) (s z) with hk
  have hkd : DifferentiableOn ℂ k Ω :=
    (differentiableOn_mob hbn).comp hsd fun z hz => mem_ball_zero_iff.2 (hsn z hz)
  have hk0 : k 0 = 0 := mob_neg_self _
  have hinvb : ∀ z ∈ Ω, mob (s 0) (k z) = s z := fun z hz => by
    have := mob_neg_mob hbn (hsn z hz).le
    rwa [neg_neg] at this
  have hgk : ∀ z ∈ Ω, g z = mob w (mob (s 0) (k z) ^ 2) := fun z hz => by
    rw [hinvb z hz, hs z hz, hinv _ (hgn z hz)]
  have hkm : MapsTo k Ω (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_mob_lt hbn (hsn z hz))
  have hki : InjOn k Ω := fun x hx y hy hxy => hgi hx hy (by rw [hgk x hx, hgk y hy, hxy])
  have hkle := hle k ⟨hkd, hki, hk0, hkm⟩
  have hΨd : DifferentiableAt ℂ (fun z => mob w (mob (s 0) z ^ 2)) (k 0) := by
    rw [hk0]
    refine DifferentiableOn.differentiableAt (s := ball 0 1) ?_ (ball_mem_nhds _ one_pos)
    refine (differentiableOn_mob hw1).comp ((differentiableOn_mob hb).fun_pow 2) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).2 (norm_mob_lt hb hz)
  have hderiv : deriv g 0 = deriv (fun z => mob w (mob (s 0) z ^ 2)) 0 * deriv k 0 := by
    have h1 : g =ᶠ[𝓝 0] (fun z => mob w (mob (s 0) z ^ 2)) ∘ k :=
      Filter.eventually_of_mem (ho.mem_nhds h0) hgk
    rw [h1.deriv_eq, deriv_comp 0 hΨd (hkd.differentiableAt (ho.mem_nhds h0)), hk0]
  have hlt := norm_deriv_square_lt hb hw1 hbw
  rw [hderiv, norm_mul] at hkle hpos
  have hk' : 0 < ‖deriv k 0‖ := by
    by_contra hcon
    have : ‖deriv k 0‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
    rw [this, mul_zero] at hpos
    exact lt_irrefl _ hpos
  nlinarith

/-! ### Primitives and square roots -/

/-- From a point off a nonempty open set `D` one can walk straight to `frontier D` without
entering `D`. -/
private lemma exists_segment_to_frontier {D : Set ℂ} (ho : IsOpen D) {z₀ y : ℂ} (hz₀ : z₀ ∈ D)
    (hy : y ∉ D) : ∃ p ∈ frontier D, segment ℝ y p ⊆ Dᶜ := by
  set l : ℝ → ℂ := fun t => y + t • (z₀ - y) with hl
  have hlc : Continuous l := by fun_prop
  set S : Set ℝ := Icc 0 1 ∩ l ⁻¹' closure D with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_closure.preimage hlc)
  have hSn : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, subset_closure (by simpa [hl] using hz₀)⟩
  obtain ⟨t, ht, hmin⟩ := hSc.exists_isLeast hSn
  have hlt : ∀ s, 0 ≤ s → s < t → l s ∉ closure D := fun s hs hst hsD =>
    absurd (hmin ⟨⟨hs, hst.le.trans ht.1.2⟩, hsD⟩) (not_le.2 hst)
  have htD : l t ∉ D := by
    intro h
    have h0 : 0 < t := by
      rcases ht.1.1.eq_or_lt with h0 | h0
      · refine absurd ?_ hy
        rw [← h0] at h
        simpa [hl] using h
      · exact h0
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 (ho.preimage hlc) t h
    have h1 : max 0 (t - ε / 2) < t := max_lt h0 (by linarith)
    refine hlt _ (le_max_left _ _) h1 (subset_closure (hεD ?_))
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · linarith [le_max_right 0 (t - ε / 2)]
  refine ⟨l t, by rw [ho.frontier_eq]; exact ⟨ht.2, htD⟩, ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨s, hs, rfl⟩
  have e : y + s • (l t - y) = l (s * t) := by
    simp only [hl, add_sub_cancel_left, smul_smul]
  change y + s • (l t - y) ∉ D
  rw [e]
  rcases hs.2.eq_or_lt with h1 | h1
  · rwa [h1, one_mul]
  rcases ht.1.1.eq_or_lt with h0 | h0
  · rw [← h0] at htD ⊢
    rwa [mul_zero]
  · exact fun h => hlt (s * t) (mul_nonneg hs.1 h0.le) (by nlinarith) (subset_closure h)

private lemma isConnected_compl_onePoint {D : Set ℂ} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hne : D.Nonempty) (hfr : IsPreconnected (frontier D)) :
    IsConnected (((↑) : ℂ → OnePoint ℂ) '' D)ᶜ := by
  obtain ⟨z₀, hz₀⟩ := hne
  have h1 : IsPreconnected Dᶜ := by
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    obtain ⟨p, hp, hps⟩ := exists_segment_to_frontier ho hz₀ hx
    obtain ⟨q, hq, hqs⟩ := exists_segment_to_frontier ho hz₀ hy
    have hfD : frontier D ⊆ Dᶜ := by
      rw [ho.frontier_eq]
      exact fun z hz => hz.2
    refine ⟨segment ℝ x p ∪ frontier D ∪ segment ℝ y q,
      union_subset (union_subset hps hfD) hqs, Or.inl (Or.inl (left_mem_segment _ _ _)),
      Or.inr (left_mem_segment _ _ _), ?_⟩
    refine IsPreconnected.union q (Or.inr hq) (right_mem_segment _ _ _) ?_
      (convex_segment _ _).isPreconnected
    exact IsPreconnected.union p (right_mem_segment _ _ _) hp
      (convex_segment _ _).isPreconnected hfr
  have hinf : (∞ : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' D := by
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  refine ⟨⟨∞, hinf⟩, (h1.image _ OnePoint.continuous_coe.continuousOn).subset_closure ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [OnePoint.coe_injective hwz] at hw
    exact hz hw
  · intro x hx
    induction x using OnePoint.rec with
    | infty =>
      refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty (X := ℂ)) ?_
      have h2 : Dᶜ ∈ coclosedCompact ℂ := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact Bornology.isBounded_def.1 hb
      exact Filter.mem_of_superset h2 fun z hz => ⟨z, hz, rfl⟩
    | coe z => exact subset_closure ⟨z, fun h => hx ⟨z, h, rfl⟩, rfl⟩

private lemma curveIntegral_comp_real {D : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f D)
    (L : ℂ →L[ℝ] ℝ) {x : ℂ} (p : Path x x) (hp : p.IsPiecewiseC1) (hpD : range p ⊆ D) :
    curveIntegral (fun z => L ∘L (f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) p =
      L (curveIntegral (fun z => f z • ContinuousLinearMap.id ℂ ℂ) p) := by
  have hcont : ∀ M : ℂ →L[ℝ] ℝ, ContinuousOn
      (fun z => M ∘L (f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) D := fun M => by
    have h1 : ContinuousOn (fun z => (f z • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)) D :=
      hf.fun_smul continuousOn_const
    have h2 : Continuous fun T : ℂ →L[ℂ] ℂ => M ∘L T.restrictScalars ℝ :=
      (continuous_const.clm_comp continuous_id).comp
        (ContinuousLinearMap.continuous_restrictScalars ℝ)
    exact h2.comp_continuousOn h1
  have hint : ∀ M : ℂ →L[ℝ] ℝ, IntervalIntegrable (fun t => M (curveIntegralFun
      (fun z => f z • ContinuousLinearMap.id ℂ ℂ) p t)) MeasureTheory.volume 0 1 := fun M => by
    have := curveIntegrable_of_isPiecewiseC1
      hp hpD (hcont M)
    refine IntervalIntegrable.congr (fun t _ => ?_) this
    simp only [curveIntegralFun_def]
    rfl
  have hI : IntervalIntegrable (curveIntegralFun (fun z => f z • ContinuousLinearMap.id ℂ ℂ) p)
      MeasureTheory.volume 0 1 := by
    have hof : ∀ {u : ℝ → ℝ}, IntervalIntegrable u MeasureTheory.volume 0 1 →
        IntervalIntegrable (fun t => (u t : ℂ)) MeasureTheory.volume 0 1 :=
      fun hu => ⟨hu.1.ofReal, hu.2.ofReal⟩
    have h1 := hof (hint Complex.reCLM)
    have h2 := (hof (hint Complex.imCLM)).mul_const Complex.I
    refine IntervalIntegrable.congr (fun t _ => ?_) (h1.add h2)
    exact Complex.re_add_im _
  rw [curveIntegral_def, curveIntegral_def, ← L.intervalIntegral_comp_comm hI]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [curveIntegralFun_def]
  rfl

/-- Holomorphic functions on a bounded connected open set with preconnected frontier have
primitives. -/
private lemma exists_primitive {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : IsConnected D) (hfr : IsPreconnected (frontier D)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) : ∃ F : ℂ → ℂ, ∀ z ∈ D, HasDerivAt F (f z) z := by
  have hzero : ∀ {x : ℂ} (p : Path x x), p.IsPiecewiseC1 → range p ⊆ D →
      curveIntegral (fun z => f z • ContinuousLinearMap.id ℂ ℂ) p = 0 := fun p hp hpD =>
    (Complex.curveIntegral_eq_zero_of_differentiableOn ho hf).2
      (isConnected_compl_onePoint ho hb hc.nonempty hfr) p hp hpD
  have hpot : ∀ L : ℂ →L[ℝ] ℝ, ∃ F : ℂ → ℝ, ∀ z ∈ D,
      HasFDerivAt F (L ∘L (f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := fun L => by
    have hcont : ContinuousOn
        (fun z => L ∘L (f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) D := by
      have h1 : ContinuousOn (fun z => (f z • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)) D :=
        hf.continuousOn.fun_smul continuousOn_const
      have h2 : Continuous fun T : ℂ →L[ℂ] ℂ => L ∘L T.restrictScalars ℝ :=
        (continuous_const.clm_comp continuous_id).comp
          (ContinuousLinearMap.continuous_restrictScalars ℝ)
      exact h2.comp_continuousOn h1
    obtain ⟨F, _, hF⟩ :=
      (closed_path_integrals_zero_iff_exists_potential
        ho hcont).1 fun x p hp hpD => by
          rw [curveIntegral_comp_real hf.continuousOn L p hp hpD, hzero p hp hpD, map_zero]
    exact ⟨F, hF⟩
  obtain ⟨F₁, h₁⟩ := hpot Complex.reCLM
  obtain ⟨F₂, h₂⟩ := hpot Complex.imCLM
  refine ⟨fun z => (F₁ z : ℂ) + (F₂ z : ℂ) * Complex.I, fun z hz => ?_⟩
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp z (h₁ z hz)).fun_add
    ((Complex.ofRealCLM.hasFDerivAt.comp z (h₂ z hz)).mul_const Complex.I)
  refine HasFDerivAt.hasDerivAt (f' := f z • ContinuousLinearMap.id ℂ ℂ)
    (hasFDerivAt_of_restrictScalars ℝ h3 ?_) |>.congr_deriv (by simp)
  ext w
  apply Complex.ext <;> simp

private lemma exists_sqrt {D : Set ℂ} (ho : IsOpen D) (hc : IsConnected D)
    (hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → ∃ F : ℂ → ℂ, ∀ z ∈ D, HasDerivAt F (f z) z)
    {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h D) (h0 : ∀ z ∈ D, h z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s D ∧ ∀ z ∈ D, s z ^ 2 = h z := by
  obtain ⟨F, hF⟩ := hprim (fun z => deriv h z / h z) ((hd.deriv ho).fun_div hd h0)
  obtain ⟨z₀, hz₀⟩ := hc.nonempty
  have hcst : ∀ z ∈ D, HasDerivAt (fun w => Complex.exp (-F w) * h w) 0 z := fun z hz => by
    have h1 := (hF z hz).fun_neg.cexp.fun_mul (hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    refine h1.congr_deriv ?_
    have := h0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ D, Complex.exp (-F z) * h z = Complex.exp (-F z₀) * h z₀ := fun z hz =>
    ho.is_const_of_deriv_eq_zero hc.isPreconnected
      (fun w hw => (hcst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hcst w hw).deriv) hz hz₀
  set c := Complex.exp (-F z₀) * h z₀ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (h0 z₀ hz₀)
  refine ⟨fun z => Complex.exp ((F z + Complex.log c) / 2), fun z hz => ?_, fun z hz => ?_⟩
  · exact (((hF z hz).differentiableAt.add_const _).div_const _).cexp.differentiableWithinAt
  · rw [← Complex.exp_nat_mul]
    have e : ((2 : ℕ) : ℂ) * ((F z + Complex.log c) / 2) = F z + Complex.log c := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_log hc0, ← hconst z hz, ← mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]

/-! ### The Riemann map of a Jordan domain -/

/-- The Riemann map of a bounded domain bounded by a simple closed curve, with a prescribed image of
the origin. -/
private lemma exists_discMap {D : Set ℂ} (ho : IsOpen D) (hc : IsConnected D)
    (hb : Bornology.IsBounded D) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hi : InjOn γ (Ico 0 (2 * Real.pi)))
    (hr : range γ = frontier D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ g φ : ℂ → ℂ, DiscMap D g φ γ ∧ g 0 = z₀ := by
  obtain ⟨ρ, hρ, hDρ⟩ := hb.subset_ball_lt 0 z₀
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hfr : IsPreconnected (frontier D) := by
    rw [← hr]
    exact isPreconnected_range hγ
  set B : ℂ → ℂ := fun z => (z - z₀) / ρ with hB
  set A : ℂ → ℂ := fun z => ρ * z + z₀ with hA
  have hAB : ∀ z, A (B z) = z := fun z => by
    simp only [hA, hB]
    field_simp
    ring
  have hBA : ∀ z, B (A z) = z := fun z => by
    simp only [hA, hB]
    field_simp
    ring
  have hBd : Differentiable ℂ B := by fun_prop
  have hAd : Differentiable ℂ A := by fun_prop
  have hΩ : B '' D = A ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, hAB]
      exact hw
    · exact fun hz => ⟨A z, hz, hBA z⟩
  have hsub : B '' D ⊆ ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have := mem_ball_iff_norm.1 (hDρ hw)
    rw [mem_ball_zero_iff, hB, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_lt_one hρ]
    exact this
  have hAm : MapsTo A (B '' D) D := fun z hz => by rwa [hΩ] at hz
  obtain ⟨f, hfd, hfb, hf0⟩ := exists_riemann_core (Ω := B '' D)
    (by rw [hΩ]; exact ho.preimage hAd.continuous) (hc.image _ hBd.continuous.continuousOn)
    ⟨z₀, hz₀, by simp [hB]⟩ hsub (fun h hd h0 => by
      obtain ⟨s, hsd, hs⟩ := exists_sqrt ho hc (fun f hf => exists_primitive ho hb hc hfr hf)
        (hd.comp hBd.differentiableOn (mapsTo_image B D)) (fun z hz => h0 _ ⟨z, hz, rfl⟩)
      refine ⟨s ∘ A, hsd.comp hAd.differentiableOn hAm, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [Function.comp_apply, hAB, hs z hz, Function.comp_apply])
  have hφd : DifferentiableOn ℂ (f ∘ B) D := hfd.comp hBd.differentiableOn (mapsTo_image B D)
  have hBb : BijOn B D (B '' D) := InjOn.bijOn_image fun x _ y _ h => by rw [← hAB x, h, hAB]
  have hφb : BijOn (f ∘ B) D (ball 0 1) := hfb.comp hBb
  have hgd : DifferentiableOn ℂ (Function.invFunOn (f ∘ B) D) (ball 0 1) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hφb.surjOn hy
    exact (Complex.hasDerivAt_invFunOn ho hφd hφb.injOn hx).differentiableAt
      |>.differentiableWithinAt
  have h0 : (f ∘ B) z₀ = 0 := by
    have : B z₀ = 0 := by simp [hB]
    rw [Function.comp_apply, this, hf0]
  refine ⟨Function.invFunOn (f ∘ B) D, f ∘ B, ⟨ho, hc.isPreconnected, hb, hgd,
    fun y hy => Function.invFunOn_mem (hφb.surjOn hy), hφd.continuousOn, hφb.mapsTo,
    fun y hy => Function.invFunOn_eq (hφb.surjOn hy), fun x hx => hφb.injOn.leftInvOn_invFunOn hx,
    hγ, hp, hi, hr⟩, ?_⟩
  rw [← h0]
  exact hφb.injOn.leftInvOn_invFunOn hz₀

/-! ### Boundary marks on the circle -/

/-- A continuous bijection from a compact set onto a subset of a Hausdorff space has a continuous
inverse. -/
private lemma continuousOn_invFunOn_of_compact {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {L : Set Y} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hb : BijOn f K L) : ContinuousOn (Function.invFunOn f K) L := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (K ∩ t),
    ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyL⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem (hb.surjOn hyL), hy⟩,
      Function.invFunOn_eq (hb.surjOn hyL)⟩, hyL⟩
  · rintro ⟨⟨x, ⟨hxK, hxt⟩, rfl⟩, hyL⟩
    refine ⟨?_, hyL⟩
    rw [mem_preimage, hb.injOn.leftInvOn_invFunOn hxK]
    exact hxt

/-- A continuous function without zeros on the closed disc has a continuous logarithm. -/
private lemma exists_log_closedBall {H : ℂ → ℂ} (hH : ContinuousOn H (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, H z ≠ 0) :
    ∃ q : ℂ → ℂ, ContinuousOn q (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (q z) = H z := by
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hH.norm
  have hm : 0 < ‖H z₁‖ := norm_pos_iff.2 (h0 z₁ hz₁)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hH) _ hm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hscale : ∀ n : ℕ, n ≤ N + 1 → ∀ z ∈ closedBall (0 : ℂ) 1,
      ((n / (N + 1) : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun n hn z hz => by
    have h1 : (n : ℝ) / (N + 1) ≤ 1 := by
      rw [div_le_one hN0]
      exact_mod_cast hn
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
  have key : ∀ n : ℕ, n ≤ N + 1 → ∃ q : ℂ → ℂ, ContinuousOn q (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (q z) = H (((n / (N + 1) : ℝ) : ℂ) * z) := by
    intro n
    induction n with
    | zero =>
      refine fun _ => ⟨fun _ => Complex.log (H 0), continuousOn_const, fun z _ => ?_⟩
      rw [Complex.exp_log (h0 0 (mem_closedBall_self zero_le_one))]
      simp
    | succ n ih =>
      intro hn
      obtain ⟨q, hq, hqe⟩ := ih (by omega)
      have hs1 := hscale n (by omega)
      have hs2 := hscale (n + 1) hn
      set a : ℂ → ℂ := fun z => ((n / (N + 1) : ℝ) : ℂ) * z with ha
      set b : ℂ → ℂ := fun z => (((n + 1 : ℕ) / (N + 1) : ℝ) : ℂ) * z with hb
      have hac : ContinuousOn (fun z => H (a z)) (closedBall 0 1) :=
        hH.comp (Continuous.continuousOn (by fun_prop)) hs1
      have hbc : ContinuousOn (fun z => H (b z)) (closedBall 0 1) :=
        hH.comp (Continuous.continuousOn (by fun_prop)) hs2
      have hslit : ∀ z ∈ closedBall (0 : ℂ) 1, H (b z) / H (a z) ∈ Complex.slitPlane := by
        intro z hz
        have h1 : H (a z) ≠ 0 := h0 _ (hs1 z hz)
        have h2 : dist (b z) (a z) < δ := by
          have e : b z - a z = ((1 / (N + 1) : ℝ) : ℂ) * z := by
            simp only [ha, hb]
            push_cast
            ring
          rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hz)).trans_lt hN
        have h3 := hu _ (hs2 z hz) _ (hs1 z hz) h2
        rw [dist_eq_norm] at h3
        have h4 : H (b z) / H (a z) = 1 + (H (b z) - H (a z)) / H (a z) := by
          rw [sub_div, div_self h1]
          ring
        rw [h4]
        refine Complex.mem_slitPlane_of_norm_lt_one ?_
        rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
        exact h3.trans_le (hmin (hs1 z hz))
      refine ⟨fun z => q z + Complex.log (H (b z) / H (a z)), hq.fun_add
        ((hbc.div hac fun z hz => h0 _ (hs1 z hz)).clog hslit), fun z hz => ?_⟩
      have h1 : H (a z) ≠ 0 := h0 _ (hs1 z hz)
      rw [Complex.exp_add, hqe z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
        mul_div_cancel₀ _ h1]
  obtain ⟨q, hq, hqe⟩ := key (N + 1) le_rfl
  refine ⟨q, hq, fun z hz => ?_⟩
  rw [hqe z hz]
  congr 1
  have : (((N + 1 : ℕ) / (N + 1) : ℝ) : ℂ) = 1 := by
    rw [Nat.cast_add_one, div_self hN0.ne', Complex.ofReal_one]
  rw [this, one_mul]

/-- A conformal parametrization of a marked Jordan domain by the closed disc, with the marks in
counterclockwise order on the circle. -/
private lemma exists_circle_marks {D : Set ℂ} {a b c d : ℂ} (hq : IsJordanQuad D a b c d) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ BijOn G (ball 0 1) D ∧
      ContinuousOn G (closedBall 0 1) ∧ BijOn G (closedBall 0 1) (closure D) ∧
      ∃ α β κ δ : ℝ, α < β ∧ β < κ ∧ κ < δ ∧ δ < α + 2 * Real.pi ∧
        G (Complex.exp (α * Complex.I)) = a ∧ G (Complex.exp (β * Complex.I)) = b ∧
        G (Complex.exp (κ * Complex.I)) = c ∧ G (Complex.exp (δ * Complex.I)) = d := by
  obtain ⟨ho, hc, hb, γ, hγ, hp, hi, hr, ⟨z₀, hz₀, θ, hθ, hθe, hθ2⟩, tb, tc, td, h0b, hbc, hcd,
    hd2, rfl, rfl, rfl, rfl⟩ := hq
  have hpi := Real.pi_pos
  obtain ⟨g, φ, h, hg0⟩ := exists_discMap ho hc hb hγ hp hi hr hz₀
  obtain ⟨G, hG, hGg⟩ := h.exists_extension
  have hbij := h.bijOn_closedBall hG hGg
  have h0B : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0C : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hGd : DifferentiableOn ℂ G (ball 0 1) := h.diff.congr hGg
  have hGb : BijOn G (ball 0 1) D := by
    refine ⟨fun z hz => ?_, hbij.injOn.mono ball_subset_closedBall, fun w hw => ?_⟩
    · rw [hGg hz]
      exact h.maps hz
    · exact ⟨φ w, h.mapsInv hw, by rw [hGg (h.mapsInv hw), h.right w hw]⟩
  have hG0 : G 0 = z₀ := by rw [hGg h0B, hg0]
  refine ⟨G, hGd, hGb, hG, hbij, ?_⟩
  -- a continuous logarithm of `(G ζ - z₀) / ζ`
  have hHc : ContinuousOn (dslope G 0) (closedBall 0 1) :=
    (continuousOn_dslope (closedBall_mem_nhds _ one_pos)).2
      ⟨hG, hGd.differentiableAt (ball_mem_nhds _ one_pos)⟩
  have hHe : ∀ ζ : ℂ, G ζ - z₀ = ζ * dslope G 0 ζ := fun ζ => by
    have := sub_smul_dslope G 0 ζ
    rw [sub_zero, smul_eq_mul, hG0] at this
    exact this.symm
  obtain ⟨q, hqc, hqe⟩ := exists_log_closedBall hHc fun ζ hζ hzero => by
    by_cases h1 : ζ = 0
    · rw [h1, dslope_same] at hzero
      exact Complex.deriv_ne_zero_of_injOn isOpen_ball hGd hGb.injOn h0B hzero
    · refine h1 (hbij.injOn hζ h0C ?_)
      have := hHe ζ
      rw [hzero, mul_zero, sub_eq_zero] at this
      rw [this, hG0]
  -- the boundary parameter on the circle
  set Z : ℝ → ℂ := fun t => Function.invFunOn G (closedBall 0 1) (γ t) with hZ
  have hγc : ∀ t, γ t ∈ closure D := fun t =>
    frontier_subset_closure (hr ▸ mem_range_self t)
  have hZm : ∀ t, Z t ∈ closedBall (0 : ℂ) 1 := fun t => Function.invFunOn_mem (hbij.surjOn (hγc t))
  have hGZ : ∀ t, G (Z t) = γ t := fun t => Function.invFunOn_eq (hbij.surjOn (hγc t))
  have hZ1 : ∀ t, ‖Z t‖ = 1 := fun t => by
    refine le_antisymm (mem_closedBall_zero_iff.1 (hZm t)) (not_lt.1 fun hlt => ?_)
    have h1 := hGb.mapsTo (mem_ball_zero_iff.2 hlt)
    have h2 : γ t ∈ frontier D := hr ▸ mem_range_self t
    rw [hGZ] at h1
    rw [ho.frontier_eq] at h2
    exact h2.2 h1
  have hZc : Continuous Z :=
    (continuousOn_invFunOn_of_compact (isCompact_closedBall (0 : ℂ) 1) hG hbij).comp_continuous hγ
      hγc
  set ψ : ℝ → ℝ := fun t => θ t - (q (Z t)).im with hψ
  have hψc : ContinuousOn ψ (Icc 0 (2 * Real.pi)) :=
    hθ.fun_sub (Complex.continuous_im.comp (hqc.comp_continuous hZc hZm)).continuousOn
  have hψe : ∀ t ∈ Icc 0 (2 * Real.pi), Complex.exp (ψ t * Complex.I) = Z t := by
    intro t ht
    have h1 := hθe t ht
    have h2 : γ t - z₀ = Z t * Complex.exp (q (Z t)) := by rw [← hGZ t, hHe, hqe _ (hZm t)]
    have h3 : ‖γ t - z₀‖ = Real.exp (q (Z t)).re := by
      rw [h2, norm_mul, hZ1, one_mul, Complex.norm_exp]
    have h4 : Complex.exp (q (Z t)) =
        Complex.exp ((q (Z t)).re : ℂ) * Complex.exp ((q (Z t)).im * Complex.I) := by
      rw [← Complex.exp_add, Complex.re_add_im]
    rw [h3, h2, h4, Complex.ofReal_exp] at h1
    have h5 := Complex.exp_ne_zero ((q (Z t)).re : ℂ)
    have h6 : Complex.exp (θ t * Complex.I) = Z t * Complex.exp ((q (Z t)).im * Complex.I) := by
      rw [h1]
      field_simp
    have h7 : ((ψ t : ℝ) : ℂ) * Complex.I = θ t * Complex.I - (q (Z t)).im * Complex.I := by
      simp only [hψ]
      push_cast
      ring
    rw [h7, Complex.exp_sub, h6, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hZ2 : Z (2 * Real.pi) = Z 0 := by
    simp only [hZ]
    rw [show γ (2 * Real.pi) = γ 0 by simpa using hp 0]
  have hψ2 : ψ (2 * Real.pi) = ψ 0 + 2 * Real.pi := by
    simp only [hψ, hZ2, hθ2]
    ring
  have h2pi : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have hinj : InjOn ψ (Ico 0 (2 * Real.pi)) := fun s hs t ht hst => by
    refine hi hs ht ?_
    rw [← hGZ, ← hGZ, ← hψe s (Ico_subset_Icc_self hs), ← hψe t (Ico_subset_Icc_self ht), hst]
  have h00 : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have hlow : ∀ t ∈ Ioo 0 (2 * Real.pi), ψ 0 < ψ t := by
    intro t ht
    by_contra hcon
    have h1 : ψ t < ψ 0 := lt_of_le_of_ne (not_lt.1 hcon) fun e =>
      ht.1.ne' (hinj ⟨ht.1.le, ht.2⟩ h00 e)
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht.2.le
      (hψc.mono (Icc_subset_Icc_left ht.1.le)) (⟨h1.le, by linarith⟩ :
        ψ 0 ∈ Icc (ψ t) (ψ (2 * Real.pi)))
    have hs2 : s < 2 * Real.pi := lt_of_le_of_ne hs.2 fun e => by
      rw [e, hψ2] at hse
      linarith
    have := hinj ⟨ht.1.le.trans hs.1, hs2⟩ h00 hse
    linarith [hs.1, ht.1]
  have hup : ∀ t ∈ Ioo 0 (2 * Real.pi), ψ t < ψ 0 + 2 * Real.pi := by
    intro t ht
    by_contra hcon
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht.1.le
      (hψc.mono (Icc_subset_Icc_right ht.2.le)) (⟨by linarith, not_lt.1 hcon⟩ :
        ψ 0 + 2 * Real.pi ∈ Icc (ψ 0) (ψ t))
    have hsI : s ∈ Ico 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h1 : γ s = γ 0 := by
      rw [← hGZ, ← hGZ, ← hψe s (Ico_subset_Icc_self hsI), hse, ← hψ2, hψe _ h2pi, hZ2]
    have h2 := hi hsI h00 h1
    rw [h2] at hse
    linarith
  have htd : td ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, hd2⟩
  have hmono : StrictMonoOn ψ (Icc 0 td) := by
    rcases (hψc.mono (Icc_subset_Icc_right htd.2.le)).strictMonoOn_of_injOn_Icc' htd.1.le
      (hinj.mono (Icc_subset_Ico_right hd2)) with h1 | h1
    · exact h1
    · have := h1 (left_mem_Icc.2 htd.1.le) (right_mem_Icc.2 htd.1.le) htd.1
      exact absurd this (not_lt.2 (hlow td htd).le)
  have hval : ∀ t ∈ Icc 0 (2 * Real.pi), G (Complex.exp (ψ t * Complex.I)) = γ t := fun t ht => by
    rw [hψe t ht, hGZ]
  refine ⟨ψ 0, ψ tb, ψ tc, ψ td, hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ h0b,
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hbc,
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hcd, hup td htd,
    hval _ ⟨le_rfl, by positivity⟩, hval _ ⟨by linarith, by linarith⟩,
    hval _ ⟨by linarith, by linarith⟩, hval _ ⟨by linarith, by linarith⟩⟩

/-! ### Affine coordinates of the triangle -/

private lemma triangleVertex_re : triangleVertex.re = 1 / 2 := by
  rw [triangleVertex, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

private lemma triangleVertex_im : triangleVertex.im = √3 / 2 := by
  rw [triangleVertex, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

private lemma triangleVertex_sq : triangleVertex ^ 2 = triangleVertex - 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, triangleVertex_re, triangleVertex_im, Complex.sub_re,
      Complex.one_re]
    linarith
  · simp only [sq, Complex.mul_im, triangleVertex_re, triangleVertex_im, Complex.sub_im,
      Complex.one_im]
    ring

private lemma triangleVertex_norm : ‖triangleVertex‖ = 1 := by
  rw [triangleVertex, Complex.norm_exp_ofReal_mul_I]

/-- First affine coordinate of the triangle. -/
private noncomputable def triU (w : ℂ) : ℝ := w.re - w.im / √3

/-- Second affine coordinate of the triangle. -/
private noncomputable def triV (w : ℂ) : ℝ := 2 * w.im / √3

private lemma triU_add (x y : ℂ) : triU (x + y) = triU x + triU y := by
  simp only [triU, Complex.add_re, Complex.add_im]
  ring

private lemma triV_add (x y : ℂ) : triV (x + y) = triV x + triV y := by
  simp only [triV, Complex.add_im]
  ring

private lemma triU_mul (r : ℝ) (x : ℂ) : triU (r * x) = r * triU x := by
  simp only [triU, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

private lemma triV_mul (r : ℝ) (x : ℂ) : triV (r * x) = r * triV x := by
  simp only [triV, Complex.im_ofReal_mul]
  ring

private lemma triU_one : triU 1 = 1 := by simp [triU]

private lemma triV_one : triV 1 = 0 := by simp [triV]

private lemma triU_vertex : triU triangleVertex = 0 := by
  have h3 : √3 ≠ 0 := by positivity
  rw [triU, triangleVertex_re, triangleVertex_im]
  field_simp
  ring

private lemma triV_vertex : triV triangleVertex = 1 := by
  have h3 : √3 ≠ 0 := by positivity
  rw [triV, triangleVertex_im]
  field_simp

private lemma tri_eq (w : ℂ) : w = (triU w : ℂ) + (triV w : ℂ) * triangleVertex := by
  have h3 : √3 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, triangleVertex_re, triU,
      triV]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, triangleVertex_im, triV]
    field_simp
    ring

private lemma continuous_triU : Continuous triU := by unfold triU; fun_prop

private lemma continuous_triV : Continuous triV := by unfold triV; fun_prop

private lemma convexHull_triangle : convexHull ℝ {0, 1, triangleVertex} =
    {w | 0 ≤ triU w ∧ 0 ≤ triV w ∧ triU w + triV w ≤ 1} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro w (rfl | rfl | rfl)
    · simp [triU, triV]
    · simp [triU_one, triV_one]
    · simp [triU_vertex, triV_vertex]
  · rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ r s hr hs hrs
    simp only [mem_ofPred_eq, Complex.real_smul, triU_add, triV_add, triU_mul, triV_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hx3 hr, mul_le_mul_of_nonneg_left hy3 hs]
  · rintro w ⟨h1, h2, h3⟩
    have hc := convex_convexHull ℝ ({0, 1, triangleVertex} : Set ℂ)
    have hs := subset_convexHull ℝ ({0, 1, triangleVertex} : Set ℂ)
    have := hc.sum_mem (t := Finset.univ) (w := ![1 - triU w - triV w, triU w, triV w])
      (z := ![0, 1, triangleVertex])
      (by
        intro i _
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linarith
        · exact h1
        · exact h2)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
      (by
        intro i _
        fin_cases i
        · exact hs (Or.inl rfl)
        · exact hs (Or.inr (Or.inl rfl))
        · exact hs (Or.inr (Or.inr rfl)))
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.real_smul, mul_one, mul_zero, zero_add] at this
    rwa [← tri_eq] at this

private lemma triangle_eq :
    triangle = {w | 0 < triU w ∧ 0 < triV w ∧ triU w + triV w < 1} := by
  rw [triangle, convexHull_triangle]
  refine Subset.antisymm (fun w hw => ?_) (interior_maximal ?_ ?_)
  · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
    have hmem : ∀ (r : ℝ) (v : ℂ), ‖v‖ = 1 → |r| < ε → 0 ≤ triU w + r * triU v ∧
        0 ≤ triV w + r * triV v ∧ triU w + r * triU v + (triV w + r * triV v) ≤ 1 := by
      intro r v hv hr
      have h1 : w + r * v ∈ ball w ε := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hv, mul_one, Complex.norm_real]
        exact hr
      have h2 := interior_subset (hsub h1)
      simpa only [mem_ofPred_eq, triU_add, triV_add, triU_mul, triV_mul] using h2
    have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have hε3 : |-(ε / 2)| < ε := by rwa [abs_neg]
    have a1 := (hmem _ 1 norm_one hε3).1
    have a2 := (hmem _ _ triangleVertex_norm hε3).2.1
    have a3 := (hmem _ 1 norm_one hε2).2.2
    rw [triU_one] at a1 a3
    rw [triV_one] at a3
    rw [triV_vertex] at a2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro w ⟨h1, h2, h3⟩
    exact ⟨h1.le, h2.le, h3.le⟩
  · have o1 : IsOpen {w | 0 < triU w} := isOpen_lt continuous_const continuous_triU
    have o2 : IsOpen {w | 0 < triV w} := isOpen_lt continuous_const continuous_triV
    have o3 : IsOpen {w | triU w + triV w < 1} :=
      isOpen_lt (continuous_triU.fun_add continuous_triV) continuous_const
    exact o1.inter (o2.inter o3)

private lemma triangle_nonempty : (triangle : Set ℂ).Nonempty := by
  refine ⟨((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * triangleVertex, ?_⟩
  rw [triangle_eq]
  simp only [mem_ofPred_eq, triU_add, triV_add, triU_mul, triV_mul, triU_one, triV_one, triU_vertex,
    triV_vertex]
  norm_num

private lemma closure_triangle : closure triangle =
    {w | 0 ≤ triU w ∧ 0 ≤ triV w ∧ triU w + triV w ≤ 1} := by
  have hc := convex_convexHull ℝ ({0, 1, triangleVertex} : Set ℂ)
  have h1 := hc.closure_interior_eq_closure_of_nonempty_interior triangle_nonempty
  have o1 : IsClosed {w | 0 ≤ triU w} := isClosed_le continuous_const continuous_triU
  have o2 : IsClosed {w | 0 ≤ triV w} := isClosed_le continuous_const continuous_triV
  have o3 : IsClosed {w | triU w + triV w ≤ 1} :=
    isClosed_le (continuous_triU.fun_add continuous_triV) continuous_const
  have h2 : IsClosed {w | 0 ≤ triU w ∧ 0 ≤ triV w ∧ triU w + triV w ≤ 1} :=
    o1.inter (o2.inter o3)
  rw [triangle, h1, convexHull_triangle, h2.closure_eq]

private lemma isPreconnected_triangle : IsPreconnected triangle :=
  (convex_convexHull ℝ ({0, 1, triangleVertex} : Set ℂ)).interior.isPreconnected

private lemma isBounded_triangle : Bornology.IsBounded triangle := by
  refine Bornology.IsBounded.subset ?_ interior_subset
  exact isBounded_convexHull.2 (Set.toFinite _).isBounded

/-! ### Cayley maps -/

private lemma mem_upperHalfPlaneClosure {x : OnePoint ℂ} :
    x ∈ upperHalfPlaneClosure ↔ x = ∞ ∨ ∃ w : ℂ, 0 ≤ w.im ∧ x = (w : OnePoint ℂ) := by
  constructor
  · intro hx
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    have hw : w.im < 0 := not_le.1 fun h => h2 w h rfl
    have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | z.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨y, ⟨z, hz, hzy⟩, ⟨z', hz', hzy'⟩⟩ := mem_closure_iff.1 hx _ hopen ⟨w, hw, rfl⟩
    have e : z = z' := OnePoint.coe_injective (hzy.trans hzy'.symm)
    have h3 : z.im < 0 := hz
    have h4 : 0 < z'.im := hz'
    rw [e] at h3
    exact lt_asymm h3 h4
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · refine mem_closure_of_tendsto (f := fun n : ℕ => (((n + 1 : ℝ) * Complex.I : ℂ) : OnePoint ℂ))
        (b := atTop) ?_ (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
      · refine (OnePoint.tendsto_coe_infty (X := ℂ)).comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        have h1 : (fun n : ℕ => ‖((n + 1 : ℝ) * Complex.I : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
          ext n
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [h1]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      · change 0 < ((n + 1 : ℝ) * Complex.I : ℂ).im
        have : ((n + 1 : ℝ) * Complex.I : ℂ).im = n + 1 := by simp
        rw [this]
        positivity
    · have h1 : w ∈ closure {z : ℂ | 0 < z.im} := by
        rw [Complex.closure_setOfPred_lt_im]
        exact hw
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩

/-- The finite part of the Cayley map of the disc with pole `p` and parameter `k`. -/
private noncomputable def cayF (p k z : ℂ) : ℂ := (k * z - p * starRingEnd ℂ k) / (p - z)

/-- The inverse Cayley map on finite points. -/
private noncomputable def cayG (p k w : ℂ) : ℂ := p * (w + starRingEnd ℂ k) / (w + k)

open Classical in
/-- The Cayley map `cay p k` into the Riemann sphere; when `‖p‖ = 1` and `0 < k.im` it maps the
closed unit disc bijectively onto the closed upper half-plane (with `p ↦ ∞`). -/
private noncomputable def cay (p k z : ℂ) : OnePoint ℂ :=
  if z = p then ∞ else (cayF p k z : OnePoint ℂ)

private lemma cay_of_ne {p k z : ℂ} (h : z ≠ p) : cay p k z = (cayF p k z : OnePoint ℂ) := by
  rw [cay, ite_eq_right h]

private lemma cay_self (p k : ℂ) : cay p k p = ∞ := by rw [cay, ite_eq_left rfl]

private lemma cayF_im (p k z : ℂ) (hp : ‖p‖ = 1) :
    (cayF p k z).im * Complex.normSq (p - z) = k.im * (1 - Complex.normSq z) := by
  have h1 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
  by_cases h0 : p - z = 0
  · have : z = p := by linear_combination -h0
    rw [h0, this, h1]
    simp
  have h2 : cayF p k z * Complex.normSq (p - z) =
      (k * z - p * starRingEnd ℂ k) * starRingEnd ℂ (p - z) := by
    rw [cayF, ← Complex.mul_conj]
    field_simp
  have h3 := congrArg Complex.im h2
  rw [Complex.im_mul_ofReal] at h3
  rw [h3]
  rw [Complex.normSq_apply] at h1 ⊢
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, map_sub]
  linear_combination k.im * h1

private lemma add_ne_zero_of_im {k w : ℂ} (hk : 0 < k.im) (hw : 0 ≤ w.im) : w + k ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, Complex.zero_im] at this
  linarith

private lemma normSq_cayG {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 ≤ w.im) :
    (1 - Complex.normSq (cayG p k w)) * Complex.normSq (w + k) = 4 * w.im * k.im := by
  have h0 := Complex.normSq_pos.2 (add_ne_zero_of_im hk hw)
  have h1 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
  rw [cayG, Complex.normSq_div, Complex.normSq_mul, h1, one_mul, sub_mul, div_mul_cancel₀ _ h0.ne',
    one_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma cayG_ne {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 ≤ w.im) :
    cayG p k w ≠ p := by
  intro h
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  rw [cayG, div_eq_iff (add_ne_zero_of_im hk hw)] at h
  have := congrArg Complex.im (mul_left_cancel₀ hp0 h)
  rw [Complex.add_im, Complex.add_im, Complex.conj_im] at this
  linarith

private lemma cayF_cayG {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 ≤ w.im) :
    cayF p k (cayG p k w) = w := by
  have h0 := add_ne_zero_of_im hk hw
  have h1 : p - cayG p k w ≠ 0 := sub_ne_zero.2 (cayG_ne hp hk hw).symm
  rw [cayF, div_eq_iff h1, cayG]
  field_simp
  ring

private lemma cayG_cayF {p k z : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hz : z ≠ p) :
    cayG p k (cayF p k z) = z := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have h1 : p - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : k - starRingEnd ℂ k ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h3 : cayF p k z + k = p * (k - starRingEnd ℂ k) / (p - z) := by
    rw [cayF, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  have h4 : cayF p k z + starRingEnd ℂ k = z * (k - starRingEnd ℂ k) / (p - z) := by
    rw [cayF, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  rw [cayG, h3, h4]
  field_simp

private lemma cayF_im_pos {p k z : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hz : ‖z‖ < 1) :
    0 < (cayF p k z).im := by
  have hzp : p - z ≠ 0 := sub_ne_zero.2 fun h => by
    rw [← h, hp] at hz
    exact lt_irrefl _ hz
  have h1 := cayF_im p k z hp
  have h2 := Complex.normSq_pos.2 hzp
  have h3 : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  by_contra hcon
  nlinarith [mul_pos hk h3, mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) h2.le]

private lemma cayF_im_nonneg {p k z : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hz : ‖z‖ ≤ 1)
    (hne : z ≠ p) : 0 ≤ (cayF p k z).im := by
  have hzp : p - z ≠ 0 := sub_ne_zero.2 hne.symm
  have h1 := cayF_im p k z hp
  have h2 := Complex.normSq_pos.2 hzp
  have h3 : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  by_contra hcon
  nlinarith [mul_nonneg hk.le h3, mul_pos (neg_pos.2 (not_le.1 hcon)) h2]

private lemma norm_cayG_le {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 ≤ w.im) :
    ‖cayG p k w‖ ≤ 1 := by
  have h1 := normSq_cayG hp hk hw
  have h2 := Complex.normSq_pos.2 (add_ne_zero_of_im hk hw)
  rw [Complex.normSq_eq_norm_sq (cayG p k w)] at h1
  by_contra hcon
  have h3 : 0 < ‖cayG p k w‖ ^ 2 - 1 := by nlinarith [not_le.1 hcon]
  nlinarith [mul_pos h3 h2, mul_nonneg hw hk.le]

private lemma norm_cayG_lt {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 < w.im) :
    ‖cayG p k w‖ < 1 := by
  have h1 := normSq_cayG hp hk hw.le
  have h2 := Complex.normSq_pos.2 (add_ne_zero_of_im hk hw.le)
  rw [Complex.normSq_eq_norm_sq (cayG p k w)] at h1
  by_contra hcon
  have h3 : 0 ≤ ‖cayG p k w‖ ^ 2 - 1 := by nlinarith [not_lt.1 hcon]
  nlinarith [mul_nonneg h3 h2.le, mul_pos hw hk]

private lemma bijOn_cayF {p k : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) :
    BijOn (cayF p k) (ball 0 1) UpperHalfPlane.upperHalfPlaneSet := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ p := fun z hz h => by
    rw [h, mem_ball_zero_iff, hp] at hz
    exact lt_irrefl _ hz
  refine InvOn.bijOn (f' := cayG p k) ⟨fun z hz => cayG_cayF hp hk (hne z hz),
    fun w hw => cayF_cayG hp hk (le_of_lt hw)⟩ (fun z hz => ?_) (fun w hw => ?_)
  · exact cayF_im_pos hp hk (mem_ball_zero_iff.1 hz)
  · exact mem_ball_zero_iff.2 (norm_cayG_lt hp hk hw)

private lemma bijOn_cay {p k : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) :
    BijOn (cay p k) (closedBall 0 1) upperHalfPlaneClosure := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun x hx => ?_⟩
  · by_cases hne : z = p
    · rw [hne, cay_self]
      exact mem_upperHalfPlaneClosure.2 (Or.inl rfl)
    · rw [cay_of_ne hne]
      exact mem_upperHalfPlaneClosure.2 (Or.inr ⟨_, cayF_im_nonneg hp hk
        (mem_closedBall_zero_iff.1 hz) hne, rfl⟩)
  · by_cases hne : z = p
    · by_cases hne' : z' = p
      · rw [hne, hne']
      · rw [hne, cay_self, cay_of_ne hne'] at h
        exact absurd h.symm (OnePoint.coe_ne_infty _)
    · by_cases hne' : z' = p
      · rw [hne', cay_self, cay_of_ne hne] at h
        exact absurd h (OnePoint.coe_ne_infty _)
      · rw [cay_of_ne hne, cay_of_ne hne'] at h
        rw [← cayG_cayF hp hk hne, OnePoint.coe_injective h, cayG_cayF hp hk hne']
  · rcases mem_upperHalfPlaneClosure.1 hx with rfl | ⟨w, hw, rfl⟩
    · exact ⟨p, by rw [mem_closedBall_zero_iff, hp], cay_self p k⟩
    · exact ⟨cayG p k w, mem_closedBall_zero_iff.2 (norm_cayG_le hp hk hw), by
        rw [cay_of_ne (cayG_ne hp hk hw), cayF_cayG hp hk hw]⟩

private lemma continuous_cay {p k : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) : Continuous (cay p k) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  by_cases hz : z = p
  · subst hz
    rw [continuousAt_iff_punctured_nhds, cay_self]
    have h1 : Tendsto (cayF z k) (𝓝[≠] z) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      have h2 : Tendsto (fun x => ‖k * x - z * starRingEnd ℂ k‖) (𝓝[≠] z)
          (𝓝 ‖k * z - z * starRingEnd ℂ k‖) :=
        ((Continuous.norm (by fun_prop)).tendsto z).mono_left nhdsWithin_le_nhds
      have h3 : 0 < ‖k * z - z * starRingEnd ℂ k‖ := by
        rw [norm_pos_iff]
        intro h
        have h4 : k - starRingEnd ℂ k = 0 := mul_left_cancel₀ hp0 (by linear_combination h)
        have := congrArg Complex.im h4
        rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
        linarith
      have h4 : Tendsto (fun x => ‖z - x‖⁻¹) (𝓝[≠] z) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Tendsto (fun x => ‖z - x‖) (𝓝 z) (𝓝 ‖z - z‖) :=
            (Continuous.norm (by fun_prop)).tendsto z
          rw [sub_self, norm_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx))
      refine (h2.pos_mul_atTop h3 h4).congr fun x => ?_
      rw [cayF, norm_div, div_eq_mul_inv]
    refine (OnePoint.tendsto_coe_infty.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [cay_of_ne hx, Function.comp_apply]
  · have h0 : p - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have h1 : ContinuousAt (fun x => (k * x - p * starRingEnd ℂ k) / (p - x)) z := by
      fun_prop (disch := assumption)
    replace h1 : ContinuousAt (cayF p k) z := h1
    have h2 : ContinuousAt (fun x => (cayF p k x : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp h1
    refine h2.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    rw [cay_of_ne hx]

private lemma differentiableOn_cayF {p k : ℂ} (hp : ‖p‖ = 1) :
    DifferentiableOn ℂ (cayF p k) (ball 0 1) := fun z hz => by
  have hzp : p - z ≠ 0 := sub_ne_zero.2 fun h => by
    rw [← h, mem_ball_zero_iff, hp] at hz
    exact lt_irrefl _ hz
  have h1 : DifferentiableAt ℂ (fun x => (k * x - p * starRingEnd ℂ k) / (p - x)) z :=
    DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hzp
  exact h1.differentiableWithinAt

private lemma differentiableOn_cayG {p k : ℂ} (hk : 0 < k.im) :
    DifferentiableOn ℂ (cayG p k) UpperHalfPlane.upperHalfPlaneSet := fun w hw => by
  have h1 : DifferentiableAt ℂ (fun x => p * (x + starRingEnd ℂ k) / (x + k)) w :=
    DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (add_ne_zero_of_im hk (le_of_lt hw))
  exact h1.differentiableWithinAt

/-- The Cayley map in angular coordinates on the circle. -/
private lemma cayF_exp (α δ t m : ℝ) (h : Real.sin ((δ - t) / 2) ≠ 0) :
    cayF (Complex.exp (δ * Complex.I)) (m * Complex.exp (((δ - α) / 2 : ℝ) * Complex.I))
      (Complex.exp (t * Complex.I)) =
      ((m * (Real.sin ((t - α) / 2) / Real.sin ((δ - t) / 2)) : ℝ) : ℂ) := by
  have hs : ∀ x y : ℝ, Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      2 * Complex.I * Complex.exp (((x + y) / 2 : ℝ) * Complex.I) *
        (Real.sin ((x - y) / 2) : ℂ) := fun x y => by
    have e1 : (x : ℂ) * Complex.I =
        ((x + y) / 2 : ℝ) * Complex.I + ((x - y) / 2 : ℝ) * Complex.I := by push_cast; ring
    have e2 : (y : ℂ) * Complex.I =
        ((x + y) / 2 : ℝ) * Complex.I + (-((x - y) / 2) : ℝ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I (((x - y) / 2 : ℝ) : ℂ),
      Complex.exp_mul_I ((-((x - y) / 2) : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hc : starRingEnd ℂ (m * Complex.exp (((δ - α) / 2 : ℝ) * Complex.I)) =
      m * Complex.exp ((-((δ - α) / 2) : ℝ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2
    push_cast
    ring
  have hE := Complex.exp_ne_zero (((δ + t) / 2 : ℝ) * Complex.I)
  have hsc : (Real.sin ((δ - t) / 2) : ℂ) ≠ 0 := by exact_mod_cast h
  have hd := hs δ t
  have hden : Complex.exp (δ * Complex.I) - Complex.exp (t * Complex.I) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hE) hsc
  have hnum : m * Complex.exp (((δ - α) / 2 : ℝ) * Complex.I) * Complex.exp (t * Complex.I) -
      Complex.exp (δ * Complex.I) * (m * Complex.exp ((-((δ - α) / 2) : ℝ) * Complex.I)) =
      m * (2 * Complex.I * Complex.exp (((δ + t) / 2 : ℝ) * Complex.I) *
        (Real.sin ((t - α) / 2) : ℂ)) := by
    have := hs ((δ - α) / 2 + t) ((δ + α) / 2)
    have e1 : ((δ - α) / 2 + t + (δ + α) / 2) / 2 = (δ + t) / 2 := by ring
    have e2 : ((δ - α) / 2 + t - (δ + α) / 2) / 2 = (t - α) / 2 := by ring
    rw [e1, e2] at this
    rw [← this, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add, ← mul_sub]
    congr 3
    · push_cast
      ring
    · push_cast
      ring
  rw [cayF, hc, hnum, div_eq_iff hden, hd, Complex.ofReal_mul,
    Complex.ofReal_div (Real.sin _)]
  linear_combination -(m * (2 * Complex.I * Complex.exp (((δ + t) / 2 : ℝ) * Complex.I))) *
    div_mul_cancel₀ (Real.sin ((t - α) / 2) : ℂ) hsc

/-! ### The Schwarz–Christoffel integral -/

/-- The Schwarz–Christoffel integral of the disc with prevertices at the cube roots of unity. -/
private noncomputable def scMap (ζ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)

private lemma scMap_measurable (ζ : ℂ) :
    Measurable fun t : ℝ => ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ ((-2 / 3 : ℝ) : ℂ) := by
  fun_prop

private lemma re_one_sub_cube_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z ^ 3).re := by
  have h1 : ‖z ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz three_ne_zero
  have h2 := (Complex.re_le_norm (z ^ 3)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma scMap_bound {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)‖ ≤ (1 - t) ^ (-2 / 3 : ℝ) := by
  have h2 : 1 - t ≤ ‖1 - ((t : ℂ) * ζ) ^ 3‖ := by
    have h3 : ‖((t : ℂ) * ζ) ^ 3‖ ≤ t := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      have h4 : t * ‖ζ‖ ≤ t := mul_le_of_le_one_right h0.le hζ
      have h5 : 0 ≤ t * ‖ζ‖ := by positivity
      calc (t * ‖ζ‖) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ h5 h4 3
        _ ≤ t := pow_le_of_le_one h0.le h1.le three_ne_zero
    have h6 := norm_sub_norm_le (1 : ℂ) (((t : ℂ) * ζ) ^ 3)
    rw [norm_one] at h6
    linarith
  rw [norm_mul, Complex.norm_cpow_real]
  calc ‖ζ‖ * ‖1 - ((t : ℂ) * ζ) ^ 3‖ ^ (-2 / 3 : ℝ)
      ≤ 1 * ‖1 - ((t : ℂ) * ζ) ^ 3‖ ^ (-2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hζ (by positivity)
    _ ≤ (1 - t) ^ (-2 / 3 : ℝ) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)

private lemma intervalIntegrable_one_sub_rpow :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-2 / 3 : ℝ)) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -2 / 3)
    (by norm_num)).comp_sub_left 1
  simp only [sub_zero, sub_self] at h
  exact h.symm

private lemma continuousOn_scMap : ContinuousOn scMap (closedBall 0 1) := by
  intro ζ₀ hζ₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t => (1 - t) ^ (-2 / 3 : ℝ))
    (Eventually.of_forall fun ζ => (scMap_measurable ζ).aestronglyMeasurable) ?_
    intervalIntegrable_one_sub_rpow ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with t ht ht'
    rw [uIoc_of_le zero_le_one] at ht'
    exact scMap_bound (mem_closedBall_zero_iff.1 hζ) ht'.1 (lt_of_le_of_ne ht'.2 ht)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with t ht ht'
    rw [uIoc_of_le zero_le_one] at ht'
    have ht1 : t < 1 := lt_of_le_of_ne ht'.2 ht
    have h1 : ‖(t : ℂ) * ζ₀‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1.le]
      exact (mul_le_of_le_one_right ht'.1.le (mem_closedBall_zero_iff.1 hζ₀)).trans_lt ht1
    have h2 : 1 - ((t : ℂ) * ζ₀) ^ 3 ∈ Complex.slitPlane := Or.inl (re_one_sub_cube_pos h1)
    have h3 : ContinuousAt (fun ζ : ℂ => ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)) ζ₀ :=
      continuousAt_id.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const h2)
    exact h3.continuousWithinAt

/-- The partial derivative of the Schwarz–Christoffel kernel. -/
private noncomputable def scDer (e ζ : ℂ) (t : ℝ) : ℂ :=
  (1 - ((t : ℂ) * ζ) ^ 3) ^ e +
    ζ * (e * (1 - ((t : ℂ) * ζ) ^ 3) ^ (e - 1) *
      (-(3 * ((t : ℂ) * ζ) ^ 2 * t)))

private lemma continuousOn_scDer (e : ℂ) {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, 1 - ((p.1 : ℂ) * p.2) ^ 3 ∈ Complex.slitPlane) :
    ContinuousOn (fun p : ℝ × ℂ => scDer e p.2 p.1) s := by
  have hb : ContinuousOn (fun p : ℝ × ℂ => 1 - ((p.1 : ℂ) * p.2) ^ 3) s :=
    Continuous.continuousOn (by fun_prop)
  have h1 := hb.cpow (g := fun _ => e) continuousOn_const hs
  have h2 := hb.cpow (g := fun _ => e - 1) continuousOn_const hs
  have h3 : ContinuousOn (fun p : ℝ × ℂ => (-(3 * ((p.1 : ℂ) * p.2) ^ 2 * p.1))) s :=
    Continuous.continuousOn (by fun_prop)
  exact h1.fun_add (continuousOn_snd.fun_mul ((continuousOn_const.fun_mul h2).fun_mul h3))

private lemma hasDerivAt_scKernel (e : ℂ) {t : ℝ} {ζ : ℂ}
    (h : 1 - ((t : ℂ) * ζ) ^ 3 ∈ Complex.slitPlane) :
    HasDerivAt (fun ζ : ℂ => ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ e) (scDer e ζ t) ζ := by
  have h1 : HasDerivAt (fun ζ : ℂ => 1 - ((t : ℂ) * ζ) ^ 3) (-(3 * ((t : ℂ) * ζ) ^ 2 * t)) ζ := by
    have h2 := (((hasDerivAt_id ζ).const_mul (t : ℂ)).fun_pow 3).const_sub 1
    refine h2.congr_deriv ?_
    simp
  refine ((hasDerivAt_id ζ).fun_mul (h1.cpow_const h)).congr_deriv ?_
  simp only [scDer, id, one_mul]

private lemma hasDerivAt_scKernel_time (e : ℂ) {t : ℝ} {ζ : ℂ}
    (h : 1 - ((t : ℂ) * ζ) ^ 3 ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * (1 - ((t : ℂ) * ζ) ^ 3) ^ e)
      (scDer e ζ t) t := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - (w * ζ) ^ 3) (-(3 * ((t : ℂ) * ζ) ^ 2 * ζ)) (t : ℂ) := by
    have h2 := (((hasDerivAt_id (t : ℂ)).mul_const ζ).fun_pow 3).const_sub 1
    refine h2.congr_deriv ?_
    simp
  refine (((hasDerivAt_id (t : ℂ)).fun_mul (h1.cpow_const h)).comp_ofReal).congr_deriv ?_
  simp only [scDer, id, one_mul]
  ring

private lemma integral_scDer (e : ℂ) {ζ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ((t : ℂ) * ζ) ^ 3 ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1, scDer e ζ t = (1 - ζ ^ 3) ^ e := by
  have hc : ContinuousOn (scDer e ζ) (Icc 0 1) :=
    (continuousOn_scDer e (s := Icc 0 1 ×ˢ {ζ}) (by
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      rw [mem_singleton_iff] at hw
      simp only at ht hw ⊢
      rw [hw]
      exact h t ht)).comp (f := fun t : ℝ => (t, ζ)) (by fun_prop) fun t ht => ⟨ht, rfl⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (t : ℂ) * (1 - ((t : ℂ) * ζ) ^ 3) ^ e)
    (fun t ht => hasDerivAt_scKernel_time e (h t (by rwa [uIcc_of_le zero_le_one] at ht)))
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]

/-- Uniform bound of the kernel derivative near an admissible point. -/
private lemma exists_scDer_bound (e : ℂ) {ζ₀ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ((t : ℂ) * ζ₀) ^ 3 ∈ Complex.slitPlane) :
    ∃ s ∈ 𝓝 ζ₀, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ s,
      1 - ((t : ℂ) * ζ) ^ 3 ∈ Complex.slitPlane ∧ ‖scDer e ζ t‖ ≤ M := by
  set W : Set (ℝ × ℂ) := {p | 1 - ((p.1 : ℂ) * p.2) ^ 3 ∈ Complex.slitPlane} with hW
  have hWo : IsOpen W := Complex.isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := ζ₀)) hWo (by
      rintro ⟨t, ζ⟩ ⟨ht, hζ⟩
      rw [mem_singleton_iff] at hζ
      simp only at ht hζ
      rw [hζ]
      exact h t ht)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hv.mem_nhds (hv' (mem_singleton ζ₀)))
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall ζ₀ ε,
      1 - ((p.1 : ℂ) * p.2) ^ 3 ∈ Complex.slitPlane := fun p hp =>
    huv (mk_mem_prod (hu' hp.1) (hεv hp.2))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall ζ₀ ε)).exists_bound_of_continuousOn
    (continuousOn_scDer e hmem)
  exact ⟨_, closedBall_mem_nhds ζ₀ hε, M, fun t ht ζ hζ => ⟨hmem (t, ζ) ⟨ht, hζ⟩,
    hM (t, ζ) ⟨ht, hζ⟩⟩⟩

/-- Differentiation under the integral sign for the Schwarz–Christoffel integral. -/
private lemma hasDerivAt_scIntegral (e : ℂ) {ζ₀ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ((t : ℂ) * ζ₀) ^ 3 ∈ Complex.slitPlane) :
    HasDerivAt (fun ζ : ℂ => ∫ t in (0 : ℝ)..1, ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ e)
      ((1 - ζ₀ ^ 3) ^ e) ζ₀ := by
  obtain ⟨s, hs, M, hM⟩ := exists_scDer_bound e h
  have hF0 : ContinuousOn (fun t : ℝ => ζ₀ * (1 - ((t : ℂ) * ζ₀) ^ 3) ^ e)
      (Icc 0 1) :=
    continuousOn_const.fun_mul
      (ContinuousOn.cpow (Continuous.continuousOn (by fun_prop)) continuousOn_const h)
  have huI : ∀ t, t ∈ uIoc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hm : Measurable (scDer e ζ₀) := by
    unfold scDer
    fun_prop
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ζ t => ζ * (1 - ((t : ℂ) * ζ) ^ 3) ^ e) (F' := scDer e) (μ := volume)
    (bound := fun _ => M) hs
    (Eventually.of_forall fun ζ => Measurable.aestronglyMeasurable (by fun_prop))
    (hF0.intervalIntegrable_of_Icc zero_le_one) hm.aestronglyMeasurable
    (Eventually.of_forall fun t ht ζ hζ => (hM t (huI t ht) ζ hζ).2)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht ζ hζ => hasDerivAt_scKernel e (hM t (huI t ht) ζ hζ).1)).2
  exact hmain.congr_deriv (integral_scDer e h)

private lemma hasDerivAt_scMap {ζ₀ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ((t : ℂ) * ζ₀) ^ 3 ∈ Complex.slitPlane) :
    HasDerivAt scMap ((1 - ζ₀ ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)) ζ₀ :=
  hasDerivAt_scIntegral _ h

private lemma scMap_rot {ω : ℂ} (hω : ω ^ 3 = 1) (ζ : ℂ) : scMap (ω * ζ) = ω * scMap ζ := by
  rw [scMap, scMap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ((t : ℂ) * (ω * ζ)) ^ 3 = ((t : ℂ) * ζ) ^ 3 := by
    linear_combination ((t : ℂ) * ζ) ^ 3 * hω
  simp only [h1, mul_assoc]

private lemma scMap_zero : scMap 0 = 0 := by simp [scMap]

private lemma hasDerivAt_scMap_ball {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasDerivAt scMap ((1 - ζ ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)) ζ := by
  refine hasDerivAt_scMap fun t ht => Or.inl (re_one_sub_cube_pos ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hζ

private lemma re_deriv_scMap_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    0 < ((1 - ζ ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)).re := by
  have h1 := re_one_sub_cube_pos hζ
  have h0 : 1 - ζ ^ 3 ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have := Real.pi_pos
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [Complex.im_mul_ofReal, Complex.log_im]
  constructor <;> linarith [h2.1, h2.2]

private lemma injOn_scMap : InjOn scMap (closedBall 0 1) := by
  intro ζ₁ h₁ ζ₂ h₂ h12
  by_contra hne
  set v := ζ₂ - ζ₁ with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set l : ℝ → ℂ := fun s => ζ₁ + s * v with hl
  have hlball : ∀ s ∈ Ioo (0 : ℝ) 1, ‖l s‖ < 1 := fun s hs => by
    have h3 : l s ∈ openSegment ℝ ζ₁ ζ₂ := by
      refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
      simp only [hl, hv, Complex.real_smul]
      push_cast
      ring
    exact mem_ball_zero_iff.1 (openSegment_subset_ball_of_ne h₁ h₂ hne h3)
  have hlcl : MapsTo l (Icc 0 1) (closedBall 0 1) := fun s hs => by
    refine (convex_closedBall (0 : ℂ) 1).segment_subset h₁ h₂ ⟨1 - s, s, by linarith [hs.2],
      hs.1, by ring, ?_⟩
    simp only [hl, hv, Complex.real_smul]
    push_cast
    ring
  have hcont : ContinuousOn (fun s => (scMap (l s) * (starRingEnd ℂ) v).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn
      ((continuousOn_scMap.comp (by fun_prop) hlcl).fun_mul continuousOn_const)
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => (scMap (l s) * (starRingEnd ℂ) v).re)
      (((1 - l s ^ 3) ^ ((-2 / 3 : ℝ) : ℂ)).re * Complex.normSq v) s := fun s hs => by
    have h3 : HasDerivAt l v s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v).const_add ζ₁
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using this
    have h4 := (((hasDerivAt_scMap_ball (hlball s hs)).comp s h3).mul_const
      ((starRingEnd ℂ) v))
    have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h4
    refine h5.congr_deriv ?_
    rw [Complex.reCLM_apply, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal]
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcont fun s hs => by
    rw [interior_Icc] at hs
    rw [(hder s hs).deriv]
    exact mul_pos (re_deriv_scMap_pos (hlball s hs)) (Complex.normSq_pos.2 hv0)
  have h6 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have h7 : l 0 = ζ₁ := by simp [hl]
  have h8 : l 1 = ζ₂ := by simp [hl, hv]
  simp only [h7, h8, h12] at h6
  exact lt_irrefl _ h6

/-! ### The boundary arc between two prevertices -/

private lemma vertex_conj : starRingEnd ℂ (triangleVertex - 1) = -triangleVertex := by
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.sub_re, Complex.one_re, Complex.neg_re, triangleVertex_re]
    norm_num
  · simp only [Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.neg_im, sub_zero]

private lemma omega_cube : (triangleVertex - 1) ^ 3 = 1 := by
  linear_combination (triangleVertex - 2) * triangleVertex_sq

private lemma omega_im : 0 < (triangleVertex - 1).im := by
  rw [Complex.sub_im, Complex.one_im, sub_zero, triangleVertex_im]
  positivity

private lemma omega_norm : ‖triangleVertex - 1‖ = 1 := by
  have h : ‖triangleVertex - 1‖ ^ 3 = 1 := by rw [← norm_pow, omega_cube, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 h

/-- The arc of the unit circle between two cube roots of unity, by its half-plane coordinate. -/
private noncomputable def arcPt (x : ℂ) : ℂ := cayG (triangleVertex - 1) (triangleVertex - 1) x

private lemma arcPt_eq (x : ℂ) :
    arcPt x = ((triangleVertex - 1) * x + 1) / (x + (triangleVertex - 1)) := by
  rw [arcPt, cayG, vertex_conj]
  congr 1
  linear_combination -triangleVertex_sq

private lemma arc_den (x : ℝ) : (x : ℂ) + (triangleVertex - 1) ≠ 0 :=
  add_ne_zero_of_im omega_im (by rw [Complex.ofReal_im])

private lemma arcPt_norm (x : ℝ) : ‖arcPt x‖ ≤ 1 :=
  norm_cayG_le omega_norm omega_im (by rw [Complex.ofReal_im])

private lemma arcPt_zero : arcPt 0 = -triangleVertex := by
  have h := arc_den 0
  rw [Complex.ofReal_zero] at h
  rw [arcPt_eq, div_eq_iff h]
  linear_combination triangleVertex_sq

private lemma arcPt_one : arcPt 1 = 1 := by
  have h := arc_den 1
  rw [Complex.ofReal_one] at h
  rw [arcPt_eq, div_eq_one_iff_eq h]
  ring

private lemma hasDerivAt_arcPt (x : ℝ) : HasDerivAt (fun t : ℝ => arcPt t)
    (-(1 + triangleVertex) / ((x : ℂ) + (triangleVertex - 1)) ^ 2) x := by
  have h1 : HasDerivAt (fun w : ℂ => ((triangleVertex - 1) * w + 1)) (triangleVertex - 1)
      (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul (triangleVertex - 1)).add_const 1
  have h2 : HasDerivAt (fun w : ℂ => w + (triangleVertex - 1)) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const _
  have h3 := (h1.fun_div h2 (arc_den x)).comp_ofReal
  have h4 : (fun t : ℝ => arcPt t) = fun t : ℝ =>
      ((triangleVertex - 1) * (t : ℂ) + 1) / ((t : ℂ) + (triangleVertex - 1)) :=
    funext fun t => arcPt_eq t
  rw [h4]
  refine h3.congr_deriv ?_
  congr 1
  linear_combination triangleVertex_sq

private lemma one_sub_arcPt_cube (x : ℝ) : 1 - arcPt x ^ 3 =
    -(3 * (2 * triangleVertex - 1) * x * (1 - x)) / ((x : ℂ) + (triangleVertex - 1)) ^ 3 := by
  have h := arc_den x
  rw [arcPt_eq, div_pow, eq_div_iff (pow_ne_zero 3 h), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 3 h)]
  linear_combination ((triangleVertex - 2) * (1 - (x : ℂ) ^ 3) + 3 * ((x : ℂ) - (x : ℂ) ^ 2)) *
    triangleVertex_sq

private lemma two_mul_vertex_sub_one : 2 * triangleVertex - 1 = Complex.I * √3 := by
  apply Complex.ext
  · simp [triangleVertex_re]
  · simp [triangleVertex_im]
    ring

/-- Every point of the circle is, up to a rotation by a cube root of unity, on the arc. -/
private lemma exists_arcPt {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ u ∈ Icc (0 : ℝ) 1, arcPt u = ζ ∨
    arcPt u = (triangleVertex - 1) * ζ ∨ arcPt u = (triangleVertex - 1) ^ 2 * ζ := by
  by_cases h1 : ζ = triangleVertex - 1
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inr ?_)⟩
    rw [Complex.ofReal_one, arcPt_one, h1]
    linear_combination -omega_cube
  set w := cayF (triangleVertex - 1) (triangleVertex - 1) ζ with hw
  have him : w.im = 0 := by
    have h2 := cayF_im (triangleVertex - 1) (triangleVertex - 1) ζ omega_norm
    rw [Complex.normSq_eq_norm_sq ζ, hζ, one_pow, sub_self, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right
      (Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h1))).ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, w = x := ⟨w.re, Complex.ext rfl him⟩
  have h3 : arcPt x = ζ := by
    rw [← hx]
    exact cayG_cayF omega_norm omega_im h1
  rcases lt_or_ge x 0 with h4 | h4
  · have h5 : 0 < 1 - x := by linarith
    refine ⟨1 / (1 - x), ⟨by positivity, by rw [div_le_one h5]; linarith⟩, Or.inr (Or.inl ?_)⟩
    have h6 : ((1 / (1 - x) : ℝ) : ℂ) * (1 - x) = 1 := by
      have : (1 / (1 - x)) * (1 - x) = 1 := div_mul_cancel₀ _ h5.ne'
      exact_mod_cast this
    have h7 := arc_den (1 / (1 - x))
    set u : ℂ := ((1 / (1 - x) : ℝ) : ℂ) with hu
    rw [← h3, arcPt_eq, arcPt_eq, ← mul_div_assoc, div_eq_div_iff h7 (arc_den x)]
    linear_combination -((triangleVertex - 1) * (2 - triangleVertex)) * h6 -
      (triangleVertex - 2) * x * triangleVertex_sq
  · rcases le_or_gt x 1 with h5 | h5
    · exact ⟨x, ⟨h4, h5⟩, Or.inl h3⟩
    · have h6 : 0 < x := by linarith
      refine ⟨(x - 1) / x, ⟨div_nonneg (by linarith) h6.le, by rw [div_le_one h6]; linarith⟩,
        Or.inr (Or.inr ?_)⟩
      have h7 : (((x - 1) / x : ℝ) : ℂ) * x = x - 1 := by
        have : (x - 1) / x * x = x - 1 := div_mul_cancel₀ _ h6.ne'
        exact_mod_cast this
      have h8 := arc_den ((x - 1) / x)
      set u : ℂ := (((x - 1) / x : ℝ) : ℂ) with hu
      rw [← h3, arcPt_eq, arcPt_eq, ← mul_div_assoc, div_eq_div_iff h8 (arc_den x)]
      linear_combination -((triangleVertex - 1) ^ 3 - (triangleVertex - 1)) * h7 -
        triangleVertex * (triangleVertex - 2) * x * triangleVertex_sq

private lemma abs_arg_lt_pi_div_three {y : ℂ} (h1 : 0 < y.re) (h2 : |y.im| < √3 * y.re) :
    |y.arg| < Real.pi / 3 := by
  have hpi := Real.pi_pos
  have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have h4 := abs_lt.1 h2
  have h5 : Real.tan y.arg = y.im / y.re := Complex.tan_arg y
  have hmem : Real.pi / 3 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmem' : -(Real.pi / 3) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  rw [abs_lt]
  constructor
  · refine (Real.strictMonoOn_tan.lt_iff_lt hmem' h3).1 ?_
    rw [Real.tan_neg, Real.tan_pi_div_three, h5, lt_div_iff₀ h1]
    linarith
  · refine (Real.strictMonoOn_tan.lt_iff_lt h3 hmem).1 ?_
    rw [Real.tan_pi_div_three, h5, div_lt_iff₀ h1]
    linarith

/-- Explicit factorization of the Schwarz–Christoffel density on `arcPt x` (its product with the
arc tangent `deriv arcPt x` then has constant direction). -/
private lemma density_arcPt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (1 - arcPt x ^ 3) ^ ((-2 / 3 : ℝ) : ℂ) =
      -(((x * (1 - x)) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) / 3 * ((x : ℂ) + (triangleVertex - 1)) ^ 2 := by
  have hx : 0 < x * (1 - x) := mul_pos h0 (by linarith)
  set s : ℝ := (x * (1 - x)) ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx _
  have hs3 : s ^ 3 = x * (1 - x) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hs2 : (x * (1 - x)) ^ (-2 / 3 : ℝ) = (s ^ 2)⁻¹ := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    norm_num
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (√3 : ℂ) * √3 = 3 := by exact_mod_cast h3
  have h30 : 0 < √3 := by positivity
  have hd := arc_den x
  set w : ℂ := (x : ℂ) + (triangleVertex - 1) with hw
  have hwre : w.re = x - 1 / 2 := by
    rw [hw, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re, triangleVertex_re]
    ring
  have hwim : w.im = √3 / 2 := by
    rw [hw, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im, triangleVertex_im]
    ring
  have hN := Complex.normSq_pos.2 hd
  set y : ℂ := Complex.I * ((√3 * s : ℝ) : ℂ) / w with hy
  have hyre : y.re = √3 * s * (√3 / 2) / Complex.normSq w := by
    rw [hy, Complex.div_re, hwre, hwim]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hyim : y.im = √3 * s * (x - 1 / 2) / Complex.normSq w := by
    rw [hy, Complex.div_im, hwre, hwim]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have harg : |y.arg| < Real.pi / 3 := by
    refine abs_arg_lt_pi_div_three (by rw [hyre]; positivity) ?_
    rw [hyre, hyim, abs_div, abs_of_pos hN, ← mul_div_assoc, div_lt_div_iff_of_pos_right hN,
      abs_mul, abs_of_pos (mul_pos h30 hs0)]
    have h4 : |x - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_lt_mul_of_pos_left h4 (mul_pos h30 hs0), mul_pos h30 hs0]
  have hcube : 1 - arcPt x ^ 3 = y ^ 3 := by
    rw [one_sub_arcPt_cube, two_mul_vertex_sub_one, ← hw, hy, div_pow]
    congr 1
    have e1 : (x : ℂ) * (1 - x) = (s : ℂ) ^ 3 := by exact_mod_cast hs3.symm
    push_cast
    linear_combination (-3 * Complex.I * (√3 : ℂ)) * e1 + Complex.I * (√3 : ℂ) * (s : ℂ) ^ 3 * h3' -
      Complex.I * (√3 : ℂ) ^ 3 * (s : ℂ) ^ 3 * Complex.I_sq
  have ha := abs_lt.1 harg
  have h5 : y ^ (((3 : ℕ) : ℂ) * ((-2 / 3 : ℝ) : ℂ)) = (y ^ 3) ^ ((-2 / 3 : ℝ) : ℂ) :=
    Complex.cpow_nat_mul' (by push_cast; linarith) (by push_cast; linarith) _
  have h6 : ((3 : ℕ) : ℂ) * ((-2 / 3 : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hcube, ← h5, h6, Complex.cpow_intCast, zpow_neg, hs2]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have h30C : (√3 : ℂ) ≠ 0 := by exact_mod_cast h30.ne'
  have e2 : y ^ (2 : ℤ) = -(3 * (s : ℂ) ^ 2) / w ^ 2 := by
    rw [zpow_ofNat, hy, div_pow]
    congr 1
    push_cast
    linear_combination (s : ℂ) ^ 2 * (√3 : ℂ) ^ 2 * Complex.I_sq - (s : ℂ) ^ 2 * h3'
  rw [e2]
  push_cast
  field_simp

private lemma hasDerivAt_scMap_arc {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun t : ℝ => scMap (arcPt t))
      ((1 + triangleVertex) / 3 * (((x * (1 - x)) ^ (-2 / 3 : ℝ) : ℝ) : ℂ)) x := by
  have hd := arc_den x
  have hz := arcPt_norm x
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ((t : ℂ) * arcPt x) ^ 3 ∈ Complex.slitPlane := by
    intro t ht
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, Complex.ofReal_one, one_mul, Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      have h3 : ‖arcPt x ^ 3‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hz
      have h4 := (Complex.re_le_norm (arcPt x ^ 3)).trans h3
      have h5 : 1 - arcPt x ^ 3 = 0 := Complex.ext (by
        have := hcon.1
        rw [Complex.sub_re, Complex.one_re] at this ⊢
        rw [Complex.zero_re]
        linarith) hcon.2
      rw [one_sub_arcPt_cube, two_mul_vertex_sub_one, div_eq_zero_iff] at h5
      have h6 : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have h7 : (1 - x : ℂ) ≠ 0 := by
        have : (1 - x : ℝ) ≠ 0 := by linarith
        exact_mod_cast this
      have h8 : (√3 : ℂ) ≠ 0 := by
        have : √3 ≠ 0 := by positivity
        exact_mod_cast this
      refine h5.elim (neg_ne_zero.2 ?_) (pow_ne_zero 3 hd)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero
        (mul_ne_zero Complex.I_ne_zero h8)) h6) h7
    · refine Or.inl (re_one_sub_cube_pos ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_right ht.1 hz).trans_lt h2
  have hcomp := HasDerivAt.comp x (h₂ := scMap) (h := fun t : ℝ => arcPt t)
    (hasDerivAt_scMap hslit) (hasDerivAt_arcPt x)
  rw [density_arcPt h0 h1] at hcomp
  refine hcomp.congr_deriv ?_
  generalize (((x * (1 - x)) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) = r
  field_simp

/-! ### Cardy's integral -/

private lemma cardyKernel_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((Real.rpow (x * (1 - x)) (-2 / 3) : ℝ) : ℂ) =
      (x : ℂ) ^ ((1 / 3 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 3 : ℂ) - 1) := by
  have h2 : 0 ≤ 1 - x := by linarith
  have e : ((1 / 3 : ℂ) - 1) = ((-2 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [Real.rpow_eq_pow, Real.mul_rpow h0 h2, Complex.ofReal_mul, Complex.ofReal_cpow h0,
    Complex.ofReal_cpow h2, e]
  push_cast
  ring_nf

private lemma cardyKernel_integrable : IntervalIntegrable
    (fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3)) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := 1 / 3) (v := 1 / 3) (by norm_num)
    (by norm_num)).norm
  refine h.congr fun x hx => ?_
  rw [uIoc_of_le zero_le_one] at hx
  rw [← cardyKernel_ofReal hx.1.le hx.2, Complex.norm_real, Real.norm_of_nonneg]
  exact Real.rpow_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) _

private lemma cardyKernel_integral : ∫ u in (0 : ℝ)..1, Real.rpow (u * (1 - u)) (-2 / 3) =
    Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) := by
  have h1 := Complex.betaIntegral_eq_Gamma_mul_div (1 / 3) (1 / 3) (by norm_num) (by norm_num)
  have h2 : Complex.betaIntegral (1 / 3) (1 / 3) =
      ((∫ u in (0 : ℝ)..1, Real.rpow (u * (1 - u)) (-2 / 3) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact (cardyKernel_ofReal hx.1 hx.2).symm
  have h3 : Complex.Gamma (1 / 3) = (Real.Gamma (1 / 3) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h4 : Complex.Gamma (1 / 3 + 1 / 3) = (Real.Gamma (2 / 3) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  rw [h2, h3, h4] at h1
  have h5 : ((∫ u in (0 : ℝ)..1, Real.rpow (u * (1 - u)) (-2 / 3) : ℝ) : ℂ) =
      ((Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    rw [h1]
    push_cast
    ring
  exact_mod_cast h5

private lemma cardyConst_pos : 0 < Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 :=
  div_pos (Real.Gamma_pos_of_pos (by norm_num)) (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 2)

private lemma cardyIntegral_zero : cardyIntegral 0 = 0 := by
  rw [cardyIntegral, intervalIntegral.integral_same, mul_zero]

private lemma cardyIntegral_one : cardyIntegral 1 = 1 := by
  have h1 := (Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)).ne'
  have h2 := (Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)).ne'
  rw [cardyIntegral, cardyKernel_integral]
  field_simp

private lemma continuousOn_cardyIntegral : ContinuousOn cardyIntegral (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval' cardyKernel_integrable
    (left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at h
  exact continuousOn_const.fun_mul h

private lemma hasDerivAt_cardyIntegral {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt cardyIntegral (Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 *
      (x * (1 - x)) ^ (-2 / 3 : ℝ)) x := by
  have hx : 0 < x * (1 - x) := mul_pos h0 (by linarith)
  have hint : IntervalIntegrable (fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3)) volume 0 x :=
    cardyKernel_integrable.mono_set (by
      rw [uIcc_of_le h0.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right h1.le)
  have hmeas : Measurable fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3) := by
    simp only [Real.rpow_eq_pow]
    fun_prop
  have hcont : ContinuousAt (fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3)) x := by
    have h2 : ContinuousAt (fun u : ℝ => u * (1 - u)) x := by fun_prop
    exact h2.rpow_const (Or.inl hx.ne')
  exact (intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).const_mul _

private lemma strictMonoOn_cardyIntegral : StrictMonoOn cardyIntegral (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_cardyIntegral fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_cardyIntegral hx.1 hx.2).deriv]
  exact mul_pos cardyConst_pos
    (Real.rpow_pos_of_pos (mul_pos hx.1 (by linarith [hx.2])) _)

private lemma eqOn_of_hasDerivAt_eq {f g f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (f' x) x) (h0 : f 0 = g 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := by
  intro x hx
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, h0]
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (f x - g x) = 0 := fun L => by
    have hsub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun t => L (f t - g t)) (fun _ => 0) hx0
      (L.continuous.comp_continuousOn ((hf.mono hsub).fun_sub (hg.mono hsub))) fun t ht => by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
        have := L.hasFDerivAt.comp_hasDerivAt t ((hf' t ht').fun_sub (hg' t ht'))
        rwa [sub_self, map_zero] at this
    rw [h0, sub_self, map_zero, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
    exact hc.resolve_right hx0.ne'
  exact sub_eq_zero.1 (Complex.ext (key Complex.reCLM) (key Complex.imCLM))

private lemma scMap_arc : scMap 1 ≠ 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, scMap (arcPt u) =
    scMap 1 * (-triangleVertex + (1 + triangleVertex) * (cardyIntegral u : ℂ)) := by
  set K := Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 with hK
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast cardyConst_pos.ne'
  have hv : 1 + triangleVertex ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, zero_add, triangleVertex_im, Complex.zero_im] at this
    have h3 : 0 < √3 := by positivity
    linarith
  have harc : ContinuousOn (fun t : ℝ => arcPt t) (Icc 0 1) := fun t _ =>
    (hasDerivAt_arcPt t).continuousAt.continuousWithinAt
  have hrot : scMap (-triangleVertex) = -triangleVertex * scMap 1 := by
    have h3 : (-triangleVertex) ^ 3 = 1 := by
      linear_combination -(triangleVertex + 1) * triangleVertex_sq
    have := scMap_rot h3 1
    rwa [mul_one] at this
  have hmain := eqOn_of_hasDerivAt_eq (f := fun t : ℝ => scMap (arcPt t))
    (g := fun t : ℝ => scMap (-triangleVertex) + (1 + triangleVertex) / (3 * K) *
      (cardyIntegral t : ℂ))
    (f' := fun x => (1 + triangleVertex) / 3 * (((x * (1 - x)) ^ (-2 / 3 : ℝ) : ℝ) : ℂ))
    (continuousOn_scMap.comp harc fun t _ => mem_closedBall_zero_iff.2 (arcPt_norm t))
    (continuousOn_const.fun_add (continuousOn_const.fun_mul
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_cardyIntegral)))
    (fun x hx => hasDerivAt_scMap_arc hx.1 hx.2)
    (fun x hx => by
      refine (((hasDerivAt_cardyIntegral hx.1 hx.2).ofReal_comp.const_mul _).const_add
        _).congr_deriv ?_
      rw [← hK, Complex.ofReal_mul]
      field_simp)
    (by simp only [Complex.ofReal_zero, arcPt_zero, cardyIntegral_zero, mul_zero, add_zero])
  have h1 := hmain 1 ⟨zero_le_one, le_rfl⟩
  simp only [Complex.ofReal_one, arcPt_one, cardyIntegral_one, mul_one, hrot] at h1
  have h2 : scMap 1 = 1 / (3 * K) := by
    refine mul_left_cancel₀ hv ?_
    linear_combination h1
  refine ⟨?_, fun u hu => ?_⟩
  · rw [h2]
    exact one_div_ne_zero (mul_ne_zero three_ne_zero hK0)
  · have h3 := hmain u hu
    simp only [hrot] at h3
    rw [h3, h2]
    ring

/-! ### The disc map onto the triangle -/

private lemma vertex_sub_two : triangleVertex - 2 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [Complex.sub_re, triangleVertex_re, Complex.re_ofNat, Complex.zero_re] at this
  norm_num at this

/-- The conformal map of the disc onto the triangle taking `1`, `exp (2iπ/3)`, `exp (-2iπ/3)` to
`0`, `1`, `exp (iπ/3)`. -/
private noncomputable def discTri (ζ : ℂ) : ℂ := (scMap ζ / scMap 1 - 1) / (triangleVertex - 2)

private lemma discTri_rot (ζ : ℂ) :
    discTri ((triangleVertex - 1) * ζ) = (triangleVertex - 1) * discTri ζ + 1 := by
  have h := vertex_sub_two
  rw [discTri, discTri, scMap_rot omega_cube, mul_div_assoc]
  field_simp
  ring

private lemma discTri_arc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    discTri (arcPt u) = ((1 - cardyIntegral u : ℝ) : ℂ) * triangleVertex := by
  rw [discTri, scMap_arc.2 u hu, mul_div_cancel_left₀ _ scMap_arc.1, div_eq_iff vertex_sub_two]
  push_cast
  linear_combination ((cardyIntegral u : ℂ) - 1) * triangleVertex_sq

private lemma discTri_one : discTri 1 = 0 := by
  rw [discTri, div_self scMap_arc.1, sub_self, zero_div]

private lemma discTri_omega : discTri (triangleVertex - 1) = 1 := by
  have := discTri_rot 1
  rwa [mul_one, discTri_one, mul_zero, zero_add] at this

private lemma discTri_neg_vertex : discTri (-triangleVertex) = triangleVertex := by
  have := discTri_arc (u := 0) ⟨le_rfl, zero_le_one⟩
  rwa [Complex.ofReal_zero, arcPt_zero, cardyIntegral_zero, sub_zero, Complex.ofReal_one,
    one_mul] at this

private lemma triU_rot (w : ℂ) : triU ((triangleVertex - 1) * w + 1) = 1 - triU w - triV w := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  simp only [triU, triV, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, triangleVertex_re,
    triangleVertex_im]
  field_simp
  linear_combination (-w.im) * h3

private lemma triV_rot (w : ℂ) : triV ((triangleVertex - 1) * w + 1) = triU w := by
  have h0 : √3 ≠ 0 := by positivity
  simp only [triU, triV, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, triangleVertex_re, triangleVertex_im]
  field_simp
  ring

/-- The boundary of the triangle in its affine coordinates. -/
private def triBd : Set ℂ :=
  {w | 0 ≤ triU w ∧ 0 ≤ triV w ∧ triU w + triV w ≤ 1 ∧
    (triU w = 0 ∨ triV w = 0 ∨ triU w + triV w = 1)}

private lemma mem_triBd_of_rot {w : ℂ} (h : (triangleVertex - 1) * w + 1 ∈ triBd) : w ∈ triBd := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [triU_rot] at h1 h3 h4
  rw [triV_rot] at h2 h3 h4
  refine ⟨h2, by linarith, by linarith, ?_⟩
  rcases h4 with h | h | h
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl h
  · exact Or.inr (Or.inl (by linarith))

private lemma arcPt_mem_sphere (x : ℝ) : ‖arcPt x‖ = 1 := by
  have h := normSq_cayG (w := (x : ℂ)) omega_norm omega_im (by rw [Complex.ofReal_im])
  rw [Complex.ofReal_im, mul_zero, zero_mul] at h
  have h1 := (mul_eq_zero.1 h).resolve_right (Complex.normSq_pos.2 (arc_den x)).ne'
  rw [Complex.normSq_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [arcPt]; linarith)

private lemma cardyIntegral_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    cardyIntegral u ∈ Icc (0 : ℝ) 1 := by
  have h := strictMonoOn_cardyIntegral.monotoneOn
  have h0 := h ⟨le_rfl, zero_le_one⟩ hu hu.1
  have h1 := h hu ⟨zero_le_one, le_rfl⟩ hu.2
  rw [cardyIntegral_zero] at h0
  rw [cardyIntegral_one] at h1
  exact ⟨h0, h1⟩

private lemma discTri_mem_triBd {ζ : ℂ} (hζ : ‖ζ‖ = 1) : discTri ζ ∈ triBd := by
  obtain ⟨u, hu, h⟩ := exists_arcPt hζ
  have h1 : discTri (arcPt u) ∈ triBd := by
    have h2 := cardyIntegral_mem hu
    rw [discTri_arc hu]
    simp only [triBd, mem_ofPred_eq, triU_mul, triV_mul, triU_vertex, triV_vertex, mul_zero,
      mul_one, zero_add, true_or, and_true, le_refl, true_and]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  rcases h with h | h | h
  · rwa [h] at h1
  · rw [h, discTri_rot] at h1
    exact mem_triBd_of_rot h1
  · rw [h, sq, mul_assoc, discTri_rot, discTri_rot] at h1
    exact mem_triBd_of_rot (mem_triBd_of_rot h1)

private lemma triBd_subset : triBd ⊆ discTri '' sphere 0 1 := by
  have hrot : ∀ w, w ∈ discTri '' sphere 0 1 →
      (triangleVertex - 1) * w + 1 ∈ discTri '' sphere 0 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨(triangleVertex - 1) * ζ, ?_, discTri_rot ζ⟩
    rw [mem_sphere_zero_iff_norm] at hζ ⊢
    rw [norm_mul, omega_norm, hζ, one_mul]
  have hside : ∀ w, triU w = 0 → 0 ≤ triV w → triV w ≤ 1 → w ∈ discTri '' sphere 0 1 := by
    intro w h0 h1 h2
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc zero_le_one continuousOn_cardyIntegral
      (show 1 - triV w ∈ Icc (cardyIntegral 0) (cardyIntegral 1) by
        rw [cardyIntegral_zero, cardyIntegral_one]
        exact ⟨by linarith, by linarith⟩)
    refine ⟨arcPt u, mem_sphere_zero_iff_norm.2 (arcPt_mem_sphere u), ?_⟩
    rw [discTri_arc hu, hue, sub_sub_cancel]
    conv_rhs => rw [tri_eq w, h0, Complex.ofReal_zero, zero_add]
  have hcube : ∀ w : ℂ, (triangleVertex - 1) * ((triangleVertex - 1) *
      ((triangleVertex - 1) * w + 1) + 1) + 1 = w := fun w => by
    linear_combination w * omega_cube + triangleVertex_sq
  rintro w ⟨h1, h2, h3, h | h | h⟩
  · exact hside w h h2 (by linarith)
  · have h4 := hside ((triangleVertex - 1) * ((triangleVertex - 1) * w + 1) + 1)
      (by rw [triU_rot, triU_rot, triV_rot]; linarith)
      (by rw [triV_rot, triU_rot]; linarith) (by rw [triV_rot, triU_rot]; linarith)
    rw [← hcube w]
    exact hrot _ h4
  · have h4 := hside ((triangleVertex - 1) * w + 1) (by rw [triU_rot]; linarith)
      (by rwa [triV_rot]) (by rw [triV_rot]; linarith)
    rw [← hcube w]
    exact hrot _ (hrot _ h4)

private lemma closure_triangle_eq_union : closure triangle = triangle ∪ triBd := by
  rw [closure_triangle, triangle_eq]
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases h1.eq_or_lt with h | h1'
    · exact Or.inr ⟨h1, h2, h3, Or.inl h.symm⟩
    rcases h2.eq_or_lt with h | h2'
    · exact Or.inr ⟨h1, h2, h3, Or.inr (Or.inl h.symm)⟩
    rcases h3.eq_or_lt with h | h3'
    · exact Or.inr ⟨h1, h2, h3, Or.inr (Or.inr h)⟩
    exact Or.inl ⟨h1', h2', h3'⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩)
    · exact ⟨h1.le, h2.le, h3.le⟩
    · exact ⟨h1, h2, h3⟩

private lemma disjoint_triangle_triBd : Disjoint triangle triBd := by
  rw [triangle_eq]
  refine disjoint_left.2 ?_
  rintro w ⟨h1, h2, h3⟩ ⟨-, -, -, h | h | h⟩ <;> linarith

private lemma continuousOn_discTri : ContinuousOn discTri (closedBall 0 1) :=
  ((continuousOn_scMap.div_const _).sub continuousOn_const).div_const _

private lemma injOn_discTri : InjOn discTri (closedBall 0 1) := fun x hx y hy h => by
  refine injOn_scMap hx hy ?_
  rw [discTri, discTri, div_left_inj₀ vertex_sub_two, sub_left_inj, div_left_inj₀ scMap_arc.1] at h
  exact h

private lemma differentiableOn_discTri : DifferentiableOn ℂ discTri (ball 0 1) := fun _ hζ =>
  (((hasDerivAt_scMap_ball (mem_ball_zero_iff.1 hζ)).differentiableAt.div_const _).sub_const
    _).div_const _ |>.differentiableWithinAt

private lemma discTri_image_ball : discTri '' ball 0 1 = triangle := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hO : IsOpen (discTri '' ball 0 1) := Complex.isOpen_image_of_injOn isOpen_ball
    differentiableOn_discTri (injOn_discTri.mono ball_subset_closedBall)
  have hT : IsOpen triangle := isOpen_interior
  have hc : discTri 0 ∈ triangle := by
    have e : discTri 0 = ((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * triangleVertex := by
      rw [discTri, scMap_zero, zero_div, div_eq_iff vertex_sub_two]
      push_cast
      linear_combination (-1 / 3 : ℂ) * triangleVertex_sq
    rw [e, triangle_eq]
    simp only [mem_ofPred_eq, triU_add, triV_add, triU_mul, triV_mul, triU_one, triV_one,
      triU_vertex, triV_vertex]
    norm_num
  have hd : Disjoint (discTri '' ball 0 1) triBd := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ h
    obtain ⟨ξ, hξ, he⟩ := triBd_subset h
    have := injOn_discTri (sphere_subset_closedBall hξ) (ball_subset_closedBall hζ) he
    rw [this, mem_sphere_zero_iff_norm] at hξ
    exact (mem_ball_zero_iff.1 hζ).ne hξ
  refine Subset.antisymm ?_ ?_
  · refine subset_of_disjoint_frontier hT ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      (continuousOn_discTri.mono ball_subset_closedBall)) (hd.mono_right ?_) ⟨0, h0, rfl⟩ hc
    rw [hT.frontier_eq, closure_triangle_eq_union]
    exact fun z hz => hz.1.resolve_left hz.2
  · refine subset_of_disjoint_frontier hO isPreconnected_triangle
      (disjoint_triangle_triBd.mono_right ?_) hc ⟨0, h0, rfl⟩
    rw [hO.frontier_eq]
    rintro z ⟨hz, hzO⟩
    have hcl : closure (discTri '' ball 0 1) ⊆ discTri '' closedBall 0 1 :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn continuousOn_discTri).isClosed
    obtain ⟨ζ, hζ, rfl⟩ := hcl hz
    refine discTri_mem_triBd (le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_))
    exact hzO ⟨ζ, mem_ball_zero_iff.2 hlt, rfl⟩

private lemma bijOn_discTri : BijOn discTri (closedBall 0 1) (closure triangle) := by
  rw [closure_triangle_eq_union]
  refine ⟨fun ζ hζ => ?_, injOn_discTri, ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h | h
    · exact Or.inl (discTri_image_ball ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 h))
    · exact Or.inr (discTri_mem_triBd h)
  · rintro w (h | h)
    · rw [← discTri_image_ball] at h
      exact image_mono ball_subset_closedBall h
    · exact image_mono sphere_subset_closedBall (triBd_subset h)

/-! ### Rigidity of disc automorphisms -/

/-- A disc automorphism (holomorphic bijection of the open unit disc onto itself), continuous on
the closed disc, with three distinct fixed points in the closed disc is the identity. -/
private lemma disc_rigid {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hc : ContinuousOn h (closedBall 0 1)) (hb : BijOn h (ball 0 1) (ball 0 1)) {a b c : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hb' : b ∈ closedBall (0 : ℂ) 1)
    (hc' : c ∈ closedBall (0 : ℂ) 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : h a = a) (eb : h b = b) (ec : h c = c) : EqOn h id (closedBall 0 1) := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set w := h 0 with hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo h0b)
  have hwn : ‖-w‖ < 1 := by rwa [norm_neg]
  have hhn : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hb.mapsTo hz)
  have hinv : ∀ t : ℂ, ‖t‖ < 1 → mob w (mob (-w) t) = t := fun t ht => by
    have := mob_neg_mob hwn ht.le
    rwa [neg_neg] at this
  set k : ℂ → ℂ := fun z => mob (-w) (h z) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (differentiableOn_mob hwn).comp hd hb.mapsTo
  have hkm : MapsTo k (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_mob_lt hwn (hhn z hz))
  have hki : InjOn k (ball 0 1) := fun x hx y hy hxy => hb.injOn hx hy (by
    rw [← hinv _ (hhn x hx), ← hinv _ (hhn y hy)]
    exact congrArg (mob w) hxy)
  have hks : SurjOn k (ball 0 1) (ball 0 1) := fun y hy => by
    have hy1 := mem_ball_zero_iff.1 hy
    obtain ⟨x, hx, hxy⟩ := hb.surjOn (mem_ball_zero_iff.2 (norm_mob_lt hw1 hy1))
    exact ⟨x, hx, by rw [hk]; simp only; rw [hxy, mob_neg_mob hw1 hy1.le]⟩
  have hk0 : k 0 = 0 := mob_neg_self w
  have himg : k '' ball 0 1 = ball 0 1 := (BijOn.mk hkm hki hks).image_eq
  set j := Function.invFunOn k (ball 0 1) with hj
  have hjd : DifferentiableOn ℂ j (ball 0 1) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hks hy
    exact (Complex.hasDerivAt_invFunOn isOpen_ball hkd hki hx).differentiableAt
      |>.differentiableWithinAt
  have hjm : MapsTo j (ball 0 1) (ball 0 1) := fun y hy => Function.invFunOn_mem (hks hy)
  have hj0 : j 0 = 0 := by
    have := hki.leftInvOn_invFunOn h0b
    rwa [hk0] at this
  have h1 : ‖deriv k 0‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hkd
    (by rw [hk0]; exact hkm.mono_right ball_subset_closedBall) one_pos
  have h2 : ‖deriv j 0‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hjd
    (by rw [hj0]; exact hjm.mono_right ball_subset_closedBall) one_pos
  have h3 : deriv j 0 = (deriv k 0)⁻¹ := by
    have := (Complex.hasDerivAt_invFunOn isOpen_ball hkd hki h0b).deriv
    rwa [hk0] at this
  have h4 : ‖deriv k 0‖ = 1 := by
    have h5 := norm_pos_iff.2 (Complex.deriv_ne_zero_of_injOn isOpen_ball hkd hki h0b)
    rw [h3, norm_inv] at h2
    exact le_antisymm h1 ((inv_le_one₀ h5).1 h2)
  obtain ⟨C, hC, hEq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hkd
    (by rw [hk0]; exact hkm.mono_right ball_subset_closedBall)
    ⟨0, h0b, by rw [dslope_same, h4, div_one]⟩
  have hC1 : ‖C‖ = 1 := by rw [hC, div_one]
  have hC0 : C ≠ 0 := norm_ne_zero_iff.1 (by rw [hC1]; exact one_ne_zero)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, h z * (1 + starRingEnd ℂ w * (z * C)) = z * C + w := by
    intro z hz
    have e1 : k z = z * C := by
      have := hEq hz
      simpa only [hk0, zero_add, sub_zero, smul_eq_mul] using this
    have e2 : h z = mob w (z * C) := by rw [← e1, hk]; simp only; rw [hinv _ (hhn z hz)]
    have e3 : ‖z * C‖ ≤ 1 := by
      rw [norm_mul, hC1, mul_one]
      exact (mem_ball_zero_iff.1 hz).le
    rw [e2, mob, div_mul_cancel₀ _ (mob_den hw1 e3)]
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1,
      h z * (1 + starRingEnd ℂ w * (z * C)) = z * C + w := by
    have hsub : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := (closure_ball 0 one_ne_zero).ge
    exact Set.EqOn.of_subset_closure (s := ball 0 1) (t := closedBall 0 1) hball
      (hc.fun_mul (by fun_prop)) (by fun_prop) ball_subset_closedBall hsub
  have qa := hcl a ha
  have qb := hcl b hb'
  have qc := hcl c hc'
  rw [ea] at qa
  rw [eb] at qb
  rw [ec] at qc
  have r1 : starRingEnd ℂ w * C * (a + b) + (1 - C) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination qa - qb)
  have r2 : starRingEnd ℂ w * C * (a + c) + (1 - C) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hac) (by linear_combination qa - qc)
  have r3 : starRingEnd ℂ w * C = 0 :=
    mul_right_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination r1 - r2)
  have r4 : starRingEnd ℂ w = 0 := (mul_eq_zero.1 r3).resolve_right hC0
  have r5 : w = 0 := by simpa using r4
  have r6 : C = 1 := by
    rw [r3] at r1
    linear_combination -r1
  intro z hz
  have := hcl z hz
  rw [r4, r5, r6] at this
  simpa using this

/-! ### Conformal closure homeomorphisms -/

private lemma bijOn_invFunOn {X Y : Type*} [Nonempty X] {f : X → Y} {s : Set X} {t : Set Y}
    (h : BijOn f s t) : BijOn (Function.invFunOn f s) t s :=
  h.symm h.invOn_invFunOn.symm

private lemma conf_mk {D E : Set ℂ} {f : ℂ → ℂ} (hb : Bornology.IsBounded D)
    (hd : DifferentiableOn ℂ f D) (h1 : BijOn f D E) (hc : ContinuousOn f (closure D))
    (h2 : BijOn f (closure D) (closure E)) : IsConformalHomeomorph D E f :=
  ⟨hd, h1, hc, h2, continuousOn_invFunOn_of_compact hb.isCompact_closure hc h2⟩

private lemma conf_symm {D E : Set ℂ} {f : ℂ → ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded E)
    (h : IsConformalHomeomorph D E f) :
    IsConformalHomeomorph E D (Function.invFunOn f (closure D)) := by
  obtain ⟨hd, h1, hc, h2, hi⟩ := h
  have hl : ∀ x ∈ D, Function.invFunOn f (closure D) (f x) = x := fun x hx =>
    h2.injOn.leftInvOn_invFunOn (subset_closure hx)
  have he : EqOn (Function.invFunOn f (closure D)) (Function.invFunOn f D) E := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h1.surjOn hy
    rw [hl x hx, h1.injOn.leftInvOn_invFunOn hx]
  refine conf_mk hb (DifferentiableOn.congr (fun y hy => ?_) he) ?_ hi (bijOn_invFunOn h2)
  · obtain ⟨x, hx, rfl⟩ := h1.surjOn hy
    exact (Complex.hasDerivAt_invFunOn ho hd h1.injOn hx).differentiableAt
      |>.differentiableWithinAt
  · exact (bijOn_invFunOn h1).congr he.symm

private lemma conf_comp {D E T : Set ℂ} {f g : ℂ → ℂ} (hb : Bornology.IsBounded D)
    (hf : IsConformalHomeomorph D E f) (hg : IsConformalHomeomorph E T g) :
    IsConformalHomeomorph D T (g ∘ f) :=
  conf_mk hb (hg.1.comp hf.1 hf.2.1.mapsTo) (hg.2.1.comp hf.2.1)
    (hg.2.2.1.comp hf.2.2.1 hf.2.2.2.1.mapsTo) (hg.2.2.2.1.comp hf.2.2.2.1)

private lemma conf_discTri : IsConformalHomeomorph (ball 0 1) triangle discTri := by
  have h := closure_ball (0 : ℂ) one_ne_zero
  refine conf_mk isBounded_ball differentiableOn_discTri ?_ ?_ ?_
  · rw [← discTri_image_ball]
    exact (injOn_discTri.mono ball_subset_closedBall).bijOn_image
  · rw [h]
    exact continuousOn_discTri
  · rw [h]
    exact bijOn_discTri

/-- Two normalized conformal maps of the same marked domain onto the triangle agree. -/
private lemma normalized_unique {D : Set ℂ} {a b c : ℂ} {Φ ψ : ℂ → ℂ} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (ha : a ∈ closure D) (hb' : b ∈ closure D) (hc : c ∈ closure D)
    (hΦ : IsNormalizedTriangleMap D a b c Φ) (hψ : IsNormalizedTriangleMap D a b c ψ) :
    EqOn Φ ψ (closure D) := by
  have hcl := closure_ball (0 : ℂ) one_ne_zero
  obtain ⟨h1, ha1, hb1, hc1⟩ := hΦ
  obtain ⟨h2, ha2, hb2, hc2⟩ := hψ
  have hP := conf_symm ho isBounded_triangle h1
  have hS := conf_symm isOpen_ball isBounded_triangle conf_discTri
  set P := Function.invFunOn Φ (closure D) with hPdef
  set S := Function.invFunOn discTri (closure (ball 0 1)) with hSdef
  have hSl : ∀ z ∈ closedBall (0 : ℂ) 1, S (discTri z) = z := fun z hz =>
    conf_discTri.2.2.2.1.injOn.leftInvOn_invFunOn (by rwa [hcl])
  have hPl : ∀ z ∈ closure D, P (Φ z) = z := fun z hz => h1.2.2.2.1.injOn.leftInvOn_invFunOn hz
  have hh := conf_comp isBounded_ball conf_discTri (conf_comp isBounded_triangle hP
    (conf_comp hb h2 hS))
  have m1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have m2 : triangleVertex - 1 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, omega_norm]
  have m3 : -triangleVertex ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, triangleVertex_norm]
  have key : ∀ (x ζ : ℂ), x ∈ closure D → ζ ∈ closedBall (0 : ℂ) 1 → discTri ζ = Φ x →
      Φ x = ψ x → ((S ∘ ψ) ∘ P) (discTri ζ) = ζ := fun x ζ hx hζ e1 e2 => by
    rw [Function.comp_apply, Function.comp_apply, e1, hPl x hx, ← e2, ← e1, hSl ζ hζ]
  have hid := disc_rigid hh.1 (by rw [← hcl]; exact hh.2.2.1) hh.2.1 m1 m2 m3
    (fun h => by
      have := congrArg Complex.re h
      rw [Complex.sub_re, Complex.one_re, triangleVertex_re] at this
      norm_num at this)
    (fun h => by
      have := congrArg Complex.re h
      rw [Complex.neg_re, Complex.one_re, triangleVertex_re] at this
      norm_num at this)
    (fun h => by
      have h3 : 0 < √3 := by positivity
      have := congrArg Complex.im h
      rw [Complex.sub_im, Complex.neg_im, Complex.one_im, triangleVertex_im] at this
      linarith)
    (key a 1 ha m1 (by rw [discTri_one, ha1]) (by rw [ha1, ha2]))
    (key b _ hb' m2 (by rw [discTri_omega, hb1]) (by rw [hb1, hb2]))
    (key c _ hc m3 (by rw [discTri_neg_vertex, hc1]) (by rw [hc1, hc2]))
  intro z hz
  obtain ⟨ζ, hζ, he⟩ := bijOn_discTri.surjOn (h1.2.2.2.1.mapsTo hz)
  obtain ⟨ξ, hξ, he'⟩ := bijOn_discTri.surjOn (h2.2.2.2.1.mapsTo hz)
  have h3 := hid hζ
  simp only [Function.comp_apply, id] at h3
  rw [he, hPl z hz, ← he', hSl ξ hξ] at h3
  rw [← he, ← he', h3]

/-! ### Half-plane normalizations -/

private lemma cay_cayG {p k w : ℂ} (hp : ‖p‖ = 1) (hk : 0 < k.im) (hw : 0 ≤ w.im) :
    cay p k (cayG p k w) = (w : OnePoint ℂ) := by
  rw [cay_of_ne (cayG_ne hp hk hw), cayF_cayG hp hk hw]

/-- For a bounded set `D`, a half-plane normalization with cross-ratio `η ∈ (0, 1)` yields a
normalized map onto the triangle whose value at the fourth mark is given by Cardy's integral. -/
private lemma exists_normalized_of_halfPlane {D : Set ℂ} {a b c d : ℂ} {η : ℝ}
    {F : ℂ → OnePoint ℂ} (hb : Bornology.IsBounded D) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hF : IsHalfPlaneNormalization D a b c d η F) :
    ∃ Φ : ℂ → ℂ, IsNormalizedTriangleMap D a b c Φ ∧
      Φ d = ((1 - cardyIntegral η : ℝ) : ℂ) * triangleVertex := by
  obtain ⟨hFc, hFb, -, ⟨f, hfd, hfb, hFf⟩, hFa, hFb', hFc', hFd⟩ := hF
  have hcl := closure_ball (0 : ℂ) one_ne_zero
  have hden : (η : ℂ) + (triangleVertex - 1) ≠ 0 := arc_den η
  have hN := Complex.normSq_pos.2 hden
  obtain ⟨p, hpdef⟩ : ∃ p : ℂ, p = arcPt η := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℂ, k = -(η * triangleVertex) / (η + (triangleVertex - 1)) := ⟨_, rfl⟩
  have hp : ‖p‖ = 1 := by rw [hpdef, arcPt_mem_sphere]
  have hk : 0 < k.im := by
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h30 : 0 < √3 := by positivity
    have e : k.im = η * (1 - η) * (√3 / 2) / Complex.normSq (η + (triangleVertex - 1)) := by
      rw [hkdef, Complex.div_im]
      simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, triangleVertex_re, triangleVertex_im]
      ring
    rw [e]
    have := hη.1
    have : 0 < 1 - η := by linarith [hη.2]
    positivity
  have hk0 : k ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hk
    exact lt_irrefl _ hk
  have hkc : p * starRingEnd ℂ k = k := by
    have e1 : starRingEnd ℂ triangleVertex = 1 - triangleVertex := by
      have := vertex_conj
      rw [map_sub, map_one] at this
      linear_combination this
    have h1 : (η : ℂ) + (1 - triangleVertex - 1) ≠ 0 := by
      have := (map_ne_zero (starRingEnd ℂ)).2 hden
      rwa [map_add, map_sub, map_one, Complex.conj_ofReal, e1] at this
    rw [hpdef, hkdef, arcPt_eq, map_div₀, map_neg, map_mul, map_add, map_sub, map_one,
      Complex.conj_ofReal, e1, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden h1) hden]
    linear_combination (η : ℂ) * (η - 1) * (η + (triangleVertex - 1)) * triangleVertex_sq
  have g0 : cayG p k 0 = 1 := by
    rw [cayG, zero_add, zero_add, hkc, div_self hk0]
  have hη1 : (1 - η : ℂ) ≠ 0 := by
    have : (1 - η : ℝ) ≠ 0 := by linarith [hη.2]
    exact_mod_cast this
  have hform : ∀ x : ℝ, cayG p k x * ((η + (triangleVertex - 1)) * x - η * triangleVertex) =
      ((triangleVertex - 1) * η + 1) * x - η * triangleVertex := by
    intro x
    have h1 : (x : ℂ) + k ≠ 0 := add_ne_zero_of_im hk (by rw [Complex.ofReal_im])
    have h2 : k * (η + (triangleVertex - 1)) = -(η * triangleVertex) := by
      rw [hkdef, div_mul_cancel₀ _ hden]
    have h3 : p * (η + (triangleVertex - 1)) = (triangleVertex - 1) * η + 1 := by
      rw [hpdef, arcPt_eq, div_mul_cancel₀ _ hden]
    have h4 : cayG p k x * (x + k) = p * x + k := by
      rw [cayG, div_mul_cancel₀ _ h1, mul_add, hkc]
    linear_combination (η + (triangleVertex - 1)) * h4 + (1 - cayG p k x) * h2 + (x : ℂ) * h3
  have gη : cayG p k η = triangleVertex - 1 := by
    have h1 := hform η
    have h2 : (η : ℂ) * η + (triangleVertex - 1) * η - η * triangleVertex ≠ 0 := by
      have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.1.ne'
      have e : (η : ℂ) * η + (triangleVertex - 1) * η - η * triangleVertex = -(η * (1 - η)) := by
        ring
      rw [e]
      exact neg_ne_zero.2 (mul_ne_zero h0 hη1)
    refine mul_right_cancel₀ h2 ?_
    linear_combination h1
  have g1 : cayG p k 1 = -triangleVertex := by
    have h1 := hform 1
    rw [Complex.ofReal_one] at h1
    have h2 : (triangleVertex - 1) * (1 - η : ℂ) ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.1 (by rw [omega_norm]; exact one_ne_zero)) hη1
    refine mul_right_cancel₀ h2 ?_
    linear_combination h1 + (1 - η : ℂ) * triangleVertex_sq
  have hcb := bijOn_cay hp hk
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = Function.invFunOn (cay p k) (closedBall 0 1) ∘ F := ⟨_, rfl⟩
  have hEv : ∀ x : ℂ, ∀ w : ℂ, 0 ≤ w.im → F x = (w : OnePoint ℂ) → E x = cayG p k w :=
    fun x w hw hx => by
      rw [hE, Function.comp_apply, hx, ← cay_cayG hp hk hw]
      exact hcb.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 (norm_cayG_le hp hk hw))
  have hEd : E d = p := by
    rw [hE, Function.comp_apply, hFd, ← cay_self p k]
    exact hcb.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hp.le)
  have hEf : EqOn E (cayG p k ∘ f) D := fun z hz =>
    hEv z (f z) (le_of_lt (hfb.mapsTo hz)) (hFf z hz)
  have hGb : BijOn (cayG p k) UpperHalfPlane.upperHalfPlaneSet (ball 0 1) := by
    refine (bijOn_cayF hp hk).symm ⟨fun w hw => cayF_cayG hp hk (le_of_lt hw), fun z hz => ?_⟩
    refine cayG_cayF hp hk fun h => ?_
    rw [h, mem_ball_zero_iff, hp] at hz
    exact lt_irrefl _ hz
  have hEc : IsConformalHomeomorph D (ball 0 1) E := by
    refine conf_mk hb (((differentiableOn_cayG hk).comp hfd hfb.mapsTo).congr hEf)
      ((hGb.comp hfb).congr hEf.symm) ?_ ?_
    · rw [hE]
      exact (continuousOn_invFunOn_of_compact (isCompact_closedBall (0 : ℂ) 1)
        (continuous_cay hp hk).continuousOn hcb).comp hFc hFb.mapsTo
    · rw [hE, hcl]
      exact (bijOn_invFunOn hcb).comp hFb
  refine ⟨discTri ∘ E, ⟨conf_comp hb hEc conf_discTri, ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.comp_apply, hEv a 0 (by rw [Complex.zero_im]) hFa, g0, discTri_one]
  · rw [Function.comp_apply, hEv b η (by rw [Complex.ofReal_im]) hFb', gη, discTri_omega]
  · rw [Function.comp_apply, hEv c 1 (by rw [Complex.one_im]) hFc', g1, discTri_neg_vertex]
  · rw [Function.comp_apply, hEd, hpdef, discTri_arc (Ioo_subset_Icc_self hη)]

private lemma exp_ne_exp {t δ : ℝ} (h : Real.sin ((δ - t) / 2) ≠ 0) :
    Complex.exp (t * Complex.I) ≠ Complex.exp (δ * Complex.I) := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : (t : ℂ) = ((δ + n * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hn]
    push_cast
    ring
  have h2 : t = δ + n * (2 * Real.pi) := by exact_mod_cast h1
  refine h ?_
  have e : (δ - t) / 2 = ((-n : ℤ) : ℝ) * Real.pi := by
    rw [h2]
    push_cast
    ring
  rw [e, Real.sin_int_mul_pi]

/-- Every marked Jordan domain has a half-plane normalization with cross-ratio in `(0, 1)`. -/
private lemma exists_halfPlane {D : Set ℂ} {a b c d : ℂ} (hq : IsJordanQuad D a b c d) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ F : ℂ → OnePoint ℂ, IsHalfPlaneNormalization D a b c d η F := by
  obtain ⟨G, hGd, hGb, hGc, hGB, α, β, κ, δ, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩ :=
    exists_circle_marks hq
  have hcl := closure_ball (0 : ℂ) one_ne_zero
  have hbd : Bornology.IsBounded D := hq.2.2.1
  have hGC : IsConformalHomeomorph (ball 0 1) D G :=
    conf_mk isBounded_ball hGd hGb (by rwa [hcl]) (by rwa [hcl])
  have hI := conf_symm isOpen_ball hbd hGC
  rw [hcl] at hI
  set J := Function.invFunOn G (closedBall 0 1) with hJ
  have hJl : ∀ t : ℝ, J (G (Complex.exp (t * Complex.I))) = Complex.exp (t * Complex.I) :=
    fun t => hGB.injOn.leftInvOn_invFunOn (by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
  have s : ∀ x : ℝ, 0 < x → x < Real.pi → 0 < Real.sin x := fun x hx hx' =>
    Real.sin_pos_of_pos_of_lt_pi hx hx'
  have s1 := s ((δ - α) / 2) (by linarith) (by linarith)
  have s2 := s ((δ - β) / 2) (by linarith) (by linarith)
  have s3 := s ((δ - κ) / 2) (by linarith) (by linarith)
  have s4 := s ((β - α) / 2) (by linarith) (by linarith)
  have s5 := s ((κ - α) / 2) (by linarith) (by linarith)
  have s6 := s ((κ - β) / 2) (by linarith) (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sin ((δ - κ) / 2) / Real.sin ((κ - α) / 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact div_pos s3 s5
  obtain ⟨p, hp⟩ : ∃ p, p = Complex.exp (δ * Complex.I) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = m * Complex.exp (((δ - α) / 2 : ℝ) * Complex.I) := ⟨_, rfl⟩
  have hp1 : ‖p‖ = 1 := by rw [hp, Complex.norm_exp_ofReal_mul_I]
  have hki : 0 < k.im := by
    rw [hk, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hm0 s1
  have hval : ∀ t : ℝ, 0 < Real.sin ((δ - t) / 2) →
      cay p k (J (G (Complex.exp (t * Complex.I)))) =
        (((m * (Real.sin ((t - α) / 2) / Real.sin ((δ - t) / 2)) : ℝ) : ℂ) : OnePoint ℂ) := by
    intro t ht
    rw [hJl, cay_of_ne (by rw [hp]; exact exp_ne_exp ht.ne'), hp, hk, cayF_exp α δ t m ht.ne']
  have hη0 : 0 < m * (Real.sin ((β - α) / 2) / Real.sin ((δ - β) / 2)) :=
    mul_pos hm0 (div_pos s4 s2)
  have hη1 : m * (Real.sin ((β - α) / 2) / Real.sin ((δ - β) / 2)) < 1 := by
    rw [hm, div_mul_div_comm, div_lt_one (mul_pos s5 s2)]
    have e : Real.sin ((κ - α) / 2) * Real.sin ((δ - β) / 2) -
        Real.sin ((δ - κ) / 2) * Real.sin ((β - α) / 2) =
        Real.sin ((κ - β) / 2) * Real.sin ((δ - α) / 2) := by
      have e1 : (κ - α) / 2 = (β - α) / 2 + (κ - β) / 2 := by ring
      have e2 : (δ - β) / 2 = (κ - β) / 2 + (δ - κ) / 2 := by ring
      have e3 : (δ - α) / 2 = (β - α) / 2 + ((κ - β) / 2 + (δ - κ) / 2) := by ring
      rw [e1, e2, e3]
      simp only [Real.sin_add, Real.cos_add]
      linear_combination (Real.sin ((β - α) / 2) * Real.sin ((δ - κ) / 2)) *
        Real.sin_sq_add_cos_sq ((κ - β) / 2)
    linarith [mul_pos s6 s1]
  refine ⟨_, ⟨hη0, hη1⟩, cay p k ∘ J, (continuous_cay hp1 hki).comp_continuousOn hI.2.2.1, ?_, ?_,
    ⟨cayF p k ∘ J, (differentiableOn_cayF hp1).comp hI.1 hI.2.1.mapsTo,
      (bijOn_cayF hp1 hki).comp hI.2.1, fun z hz => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := hI.2.2.2.1
    rw [hcl] at this
    exact (bijOn_cay hp1 hki).comp this
  · have := hI.2.2.2.1
    rw [hcl] at this
    exact continuousOn_invFunOn_of_compact hbd.isCompact_closure
      ((continuous_cay hp1 hki).comp_continuousOn hI.2.2.1) ((bijOn_cay hp1 hki).comp this)
  · refine cay_of_ne fun h => ?_
    have := hI.2.1.mapsTo hz
    rw [h, mem_ball_zero_iff, hp1] at this
    exact lt_irrefl _ this
  · rw [Function.comp_apply, hval α s1, sub_self, zero_div, Real.sin_zero, zero_div, mul_zero,
      Complex.ofReal_zero]
  · rw [Function.comp_apply, hval β s2]
  · have e : m * (Real.sin ((κ - α) / 2) / Real.sin ((δ - κ) / 2)) = 1 := by
      rw [hm]
      field_simp
    rw [Function.comp_apply, hval κ s3, e, Complex.ofReal_one]
  · rw [Function.comp_apply, hJl, ← hp, cay_self]

private lemma mem_closure_of_quad {D : Set ℂ} {a b c d : ℂ} (hq : IsJordanQuad D a b c d) :
    a ∈ closure D ∧ b ∈ closure D ∧ c ∈ closure D ∧ d ∈ closure D := by
  obtain ⟨-, -, -, γ, -, -, -, hr, -, tb, tc, td, -, -, -, -, rfl, rfl, rfl, rfl⟩ := hq
  have h : ∀ t, γ t ∈ closure D := fun t => frontier_subset_closure (hr ▸ mem_range_self t)
  exact ⟨h _, h _, h _, h _⟩

end Helpers

/-- Cardy's conformally invariant crossing functional in Carleson's coordinates. For every bounded
Jordan quad, the selected map is the unique conformal closure homeomorphism taking `(a, b, c)` to
`(0, 1, exp (iπ/3))`; the fourth mark lies on the remaining side and its distance from the third
vertex lies in `(0, 1)`. This distance is invariant under conformal maps of marked Jordan domains.
There is an upper-half-plane normalization `(a, b, c, d) ↦ (0, η, 1, ∞)` with `0 < η < 1`, and every
such normalization gives the Gamma-weighted integral `cardyIntegral η`. The integral is integrable
at its endpoint singularity.

Sources: J. L. Cardy, *Critical percolation in finite geometries*, J. Phys. A 25 (1992), L201–L206,
https://doi.org/10.1088/0305-4470/25/4/009; W. Werner, *Lectures on two-dimensional critical
percolation*, IAS/Park City Math. Ser. 16 (2009), Section 2, https://doi.org/10.1090/pcms/016.
-/
public theorem cardyConformalCrossing (D : Set ℂ) (a b c d : ℂ)
    (hquad : IsJordanQuad D a b c d) :
    let Φ := triangleMap D a b c
    IsNormalizedTriangleMap D a b c Φ ∧
      (∀ ψ : ℂ → ℂ, IsNormalizedTriangleMap D a b c ψ → EqOn Φ ψ (closure D)) ∧
      Φ d ∈ segment ℝ triangleVertex 0 ∧
      cardyCrossing D a b c d = ‖Φ d - triangleVertex‖ ∧
      cardyCrossing D a b c d ∈ Ioo 0 1 ∧
      (∀ (E : Set ℂ) (g : ℂ → ℂ), IsJordanQuad E (g a) (g b) (g c) (g d) →
        IsConformalHomeomorph D E g →
        cardyCrossing D a b c d = cardyCrossing E (g a) (g b) (g c) (g d)) ∧
      (∃ η ∈ Ioo (0 : ℝ) 1, ∃ F : ℂ → OnePoint ℂ,
        IsHalfPlaneNormalization D a b c d η F) ∧
      (∀ (η : ℝ) (F : ℂ → OnePoint ℂ), η ∈ Ioo 0 1 →
        IsHalfPlaneNormalization D a b c d η F →
        IntervalIntegrable (fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3))
          MeasureTheory.volume 0 η ∧ cardyCrossing D a b c d = cardyIntegral η)
    := by
  intro Φ
  have hex : ∀ {E : Set ℂ} {a b c d : ℂ}, IsJordanQuad E a b c d →
      IsNormalizedTriangleMap E a b c (triangleMap E a b c) := fun {E a b c d} hq => by
    obtain ⟨η, hη, F, hF⟩ := exists_halfPlane hq
    obtain ⟨ψ, hψ, -⟩ := exists_normalized_of_halfPlane hq.2.2.1 hη hF
    exact Classical.epsilon_spec (p := IsNormalizedTriangleMap E a b c) ⟨ψ, hψ⟩
  have huniq : ∀ {E : Set ℂ} {a b c d : ℂ}, IsJordanQuad E a b c d → ∀ ψ : ℂ → ℂ,
      IsNormalizedTriangleMap E a b c ψ → EqOn (triangleMap E a b c) ψ (closure E) :=
    fun {E a b c d} hq ψ hψ => by
      obtain ⟨ha, hb, hc, -⟩ := mem_closure_of_quad hq
      exact normalized_unique hq.1 hq.2.2.1 ha hb hc (hex hq) hψ
  obtain ⟨ha, hb, hc, hd⟩ := mem_closure_of_quad hquad
  have hval : ∀ (η : ℝ) (F : ℂ → OnePoint ℂ), η ∈ Ioo (0 : ℝ) 1 →
      IsHalfPlaneNormalization D a b c d η F →
      Φ d = ((1 - cardyIntegral η : ℝ) : ℂ) * triangleVertex := fun η F hη hF => by
    obtain ⟨ψ, hψ, hψd⟩ := exists_normalized_of_halfPlane hquad.2.2.1 hη hF
    rw [← hψd]
    exact huniq hquad ψ hψ hd
  have hI : ∀ η ∈ Ioo (0 : ℝ) 1, cardyIntegral η ∈ Ioo (0 : ℝ) 1 := fun η hη => by
    have h0 := strictMonoOn_cardyIntegral ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hη) hη.1
    have h1 := strictMonoOn_cardyIntegral (Ioo_subset_Icc_self hη) ⟨zero_le_one, le_rfl⟩ hη.2
    rw [cardyIntegral_zero] at h0
    rw [cardyIntegral_one] at h1
    exact ⟨h0, h1⟩
  have hcross : ∀ (η : ℝ) (F : ℂ → OnePoint ℂ), η ∈ Ioo (0 : ℝ) 1 →
      IsHalfPlaneNormalization D a b c d η F → cardyCrossing D a b c d = cardyIntegral η :=
    fun η F hη hF => by
      have h1 : triangleMap D a b c d - triangleVertex =
          ((-cardyIntegral η : ℝ) : ℂ) * triangleVertex := by
        rw [show triangleMap D a b c d = _ from hval η F hη hF]
        push_cast
        ring
      rw [cardyCrossing, h1, norm_mul, triangleVertex_norm, mul_one, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (hI η hη).1.le]
  obtain ⟨η, hη, F, hF⟩ := exists_halfPlane hquad
  refine ⟨hex hquad, huniq hquad, ?_, rfl, ?_, fun E g hE hg => ?_, ⟨η, hη, F, hF⟩,
    fun η' F' hη' hF' => ⟨?_, hcross η' F' hη' hF'⟩⟩
  · rw [hval η F hη hF]
    have h1 := hI η hη
    refine ⟨1 - cardyIntegral η, cardyIntegral η, by linarith [h1.2], h1.1.le, by ring, ?_⟩
    rw [smul_zero, add_zero, Complex.real_smul]
  · rw [hcross η F hη hF]
    exact hI η hη
  · obtain ⟨hg1, hg2, hg3, hg4⟩ := hex hE
    have h1 := huniq hquad (triangleMap E (g a) (g b) (g c) ∘ g)
      ⟨conf_comp hquad.2.2.1 hg hg1, hg2, hg3, hg4⟩ hd
    rw [cardyCrossing, cardyCrossing, h1, Function.comp_apply]
  · refine cardyKernel_integrable.mono_set ?_
    rw [uIcc_of_le hη'.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hη'.2.le

end MathlibExt.Probability.CardyConformalCrossingWanted
