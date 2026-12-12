/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary vanishing for Newton's minimal-resistance problem

For a compact convex subset of the complex plane with nonempty interior and a positive
height bound, the resistance functional integrates `f (gradient u x)` over the domain.
The admissible functions are concave on the domain and take values between zero and the
height bound. With a continuous positive integrand satisfying the Newton resistance growth
condition, every minimizer vanishes at each frontier point whose unit outer normal is
unique and whose support face is a segment with unique unit outer normals at both endpoints.

Together with continuity and positivity, the growth condition bounds `f`. On a compact
domain this makes the Bochner integral finite. The gradient is Mathlib's total
`gradient`; concave functions are differentiable almost everywhere on the convex body.

Adapted from a prior formalization of Alexander Plakhov's paper
*A note on Newton's problem of minimal resistance for convex bodies*,
arXiv:1908.01042v2, Theorem 1, in
`FormalizedPapers/Analysis/Plakhov2019/NewtonMinimalResistance/BoundaryVanishing.lean`.
The producer of the supplied legacy Lean formalization is unknown.
-/

@[expose] public noncomputable section

namespace Complex

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

/-- An admissible Newton resistance profile is concave on `Ω` with values in `[0, M]`. -/
def IsNewtonResistanceAdmissible (Ω : Set ℂ) (M : ℝ) (u : ℂ → ℝ) : Prop :=
  ConcaveOn ℝ Ω u ∧ ∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ M

/-- The Newton resistance functional, integrating `f (gradient u x)` over `Ω` with respect
to planar Lebesgue measure. -/
noncomputable def newtonResistance (Ω : Set ℂ) (f : ℂ → ℝ) (u : ℂ → ℝ) : ℝ :=
  ∫ x in Ω, f (gradient u x)

/-- The Newton resistance growth condition. The quotient
`((1 + ‖x‖) * f x) / (‖y‖ * f y)` is uniformly larger than any positive threshold once
`(1 + ‖x‖) / ‖y‖` is sufficiently small and `y ≠ 0`. -/
def HasNewtonResistanceGrowth (f : ℂ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : ℂ, y ≠ 0 → (1 + ‖x‖) / ‖y‖ < δ →
      N < ((1 + ‖x‖) * f x) / (‖y‖ * f y)

/-- `n` has unit norm and the line through `p` normal to `n` bounds a closed half-plane
containing `Ω`, with `n` pointing outwards. Membership of `p` in `Ω` is a separate condition. -/
def IsUnitSupportNormal (Ω : Set ℂ) (p n : ℂ) : Prop :=
  ‖n‖ = 1 ∧ ∀ x ∈ Ω, ⟪n, x - p⟫ ≤ 0

/-- There is exactly one unit outer support normal for `Ω` at `p`. At a boundary point of a
convex body this is regularity of that point. -/
def HasUniqueUnitSupportNormal (Ω : Set ℂ) (p : ℂ) : Prop :=
  ∃! n : ℂ, IsUnitSupportNormal Ω p n

/-- There is a unique unit outer support normal at `p`, and for some such normal the
intersection of its line through `p` with `Ω` is a segment whose endpoints each have a unique
unit outer support normal. The segment may be a singleton. -/
def HasRegularSupportFace (Ω : Set ℂ) (p : ℂ) : Prop :=
  HasUniqueUnitSupportNormal Ω p ∧ ∃ n a b : ℂ, IsUnitSupportNormal Ω p n ∧
    {x ∈ Ω | ⟪n, x - p⟫ = 0} = segment ℝ a b ∧
    HasUniqueUnitSupportNormal Ω a ∧ HasUniqueUnitSupportNormal Ω b

/-- `u` is admissible and minimizes the Newton resistance functional over all admissible
profiles on the same domain with the same height bound. -/
def MinimizesNewtonResistance (Ω : Set ℂ) (M : ℝ) (f : ℂ → ℝ) (u : ℂ → ℝ) : Prop :=
  IsNewtonResistanceAdmissible Ω M u ∧
    IsMinOn (newtonResistance Ω f) {v | IsNewtonResistanceAdmissible Ω M v} u

/-- Admissibility holds iff the profile is concave on the domain and maps it to the height
interval: concavity and the range condition give admissibility, and admissibility gives both. -/
theorem isNewtonResistanceAdmissible_iff {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ} :
    IsNewtonResistanceAdmissible Ω M u ↔ ConcaveOn ℝ Ω u ∧ MapsTo u Ω (Icc 0 M) :=
  Iff.rfl

/-- A unit outer support normal yields an inner-product functional whose value at `p`
is at least its value at every point of `Ω`. -/
theorem isUnitSupportNormal_iff {Ω : Set ℂ} {p n : ℂ} :
    IsUnitSupportNormal Ω p n ↔ ‖n‖ = 1 ∧ IsMaxOn (fun x => ⟪n, x⟫) Ω p := by
  simp only [IsUnitSupportNormal, isMaxOn_iff, inner_sub_right, sub_nonpos]

/-- An admissible profile minimizes Newton resistance iff it is admissible and its cost is no
greater than that of every admissible competitor; both directions are the definition. -/
theorem minimizesNewtonResistance_iff {Ω : Set ℂ} {M : ℝ} {f u : ℂ → ℝ} :
    MinimizesNewtonResistance Ω M f u ↔ IsNewtonResistanceAdmissible Ω M u ∧
      ∀ v, IsNewtonResistanceAdmissible Ω M v → newtonResistance Ω f u ≤ newtonResistance Ω f v :=
  Iff.rfl

private lemma plane_inner (v w : ℂ) : ⟪v, w⟫ = v.re * w.re + v.im * w.im := by
  simp [Complex.inner, Complex.mul_re, mul_comm]

private lemma concave_support {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u)
    {x : ℂ} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    {y : ℂ} (hy : y ∈ Ω) : u y ≤ u x + ⟪gradient u x, y - x⟫ := by
  let g : ℝ → ℝ := fun t => u (x + t • (y - x))
  have hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb r s hr hs hrs
    have hax : x + a • (y - x) ∈ Ω := hu.1.add_smul_sub_mem hx hy ha
    have hbx : x + b • (y - x) ∈ Ω := hu.1.add_smul_sub_mem hx hy hb
    have H := hu.2 hax hbx hr hs hrs
    have heq : r • (x + a • (y - x)) + s • (x + b • (y - x)) =
        x + (r * a + s * b) • (y - x) := by
      calc
        _ = (r + s) • x + (r * a + s * b) • (y - x) := by module
        _ = _ := by rw [hrs, one_smul]
    simpa only [g, smul_eq_mul, heq] using H
  have hg' : HasDerivAt g (fderiv ℝ u x (y - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hd' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • (y - x)) := by simpa using hd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (x := 0) hd' hline
  have H := hg.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) zero_lt_one hg'
  simp [slope, g] at H
  rw [inner_gradient_left, map_sub]
  linarith

private lemma measurable_gradient (u : ℂ → ℝ) : Measurable (gradient u) := by
  exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ u)

private lemma conditionA_bounded {f : ℂ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hA : HasNewtonResistanceGrowth f) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨δ, hδ, hδf⟩ := hA 1 zero_lt_one
  let R : ℝ := max 1 (2 / δ)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R).image hf).isBounded.exists_norm_le
  refine ⟨max (C + 1) (f 0 + 1), lt_of_lt_of_le (by linarith [hp 0]) (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ R
  · exact (hC _ (mem_image_of_mem f (by simpa using hx))).trans
      ((by linarith : C ≤ C + 1).trans (le_max_left _ _))
  · have hxR : R < ‖x‖ := lt_of_not_ge hx
    have hx1 : 1 < ‖x‖ := (le_max_left _ _).trans_lt hxR
    have hxδ : 2 / δ < ‖x‖ := (le_max_right _ _).trans_lt hxR
    have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hx1
    have hsmall : (1 + ‖(0 : ℂ)‖) / ‖x‖ < δ := by
      rw [norm_zero, add_zero, div_lt_iff₀ hx0]
      have := (div_lt_iff₀ hδ).mp hxδ
      nlinarith
    have H := hδf 0 x (norm_pos_iff.mp hx0) hsmall
    simp only [norm_zero, add_zero, one_mul] at H
    have H' := (lt_div_iff₀ (mul_pos hx0 (hp x))).mp H
    rw [Real.norm_eq_abs, abs_of_pos (hp x)]
    apply le_trans _ (le_max_right _ _)
    nlinarith [hp x]

private lemma resistance_integrable {Ω : Set ℂ} (hΩ : IsCompact Ω) {f : ℂ → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (hA : HasNewtonResistanceGrowth f) (u : ℂ → ℝ) :
    IntegrableOn (fun x => f (gradient u x)) Ω := by
  obtain ⟨C, hC, hbound⟩ := conditionA_bounded hf hp hA
  exact Integrable.mono' (integrableOn_const hΩ.measure_lt_top.ne (C := C))
    (hf.measurable.comp (measurable_gradient u)).aestronglyMeasurable
    (Eventually.of_forall fun x => hbound (gradient u x))

private lemma dual_unit {Ω : Set ℂ} {p : ℂ} {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0)
    (h : ∀ x ∈ Ω, L x ≤ L p) :
    IsUnitSupportNormal Ω p (‖L‖⁻¹ • (InnerProductSpace.toDual ℝ ℂ).symm L) := by
  have hnorm : 0 < ‖L‖ := norm_pos_iff.mpr hL
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hnorm.ne']
  · intro x hx
    rw [real_inner_smul_left, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm.le) (sub_nonpos.mpr (h x hx))

private lemma supports_not_interior {Ω : Set ℂ} {p n : ℂ} (hn : IsUnitSupportNormal Ω p n) :
    p ∉ interior Ω := by
  intro hp
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hpt : p + (r / 2) • n ∈ Ω := by
    apply hrΩ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hr), hn.1, mul_one]
    exact half_lt_self hr
  have H := hn.2 _ hpt
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1] at H
  norm_num at H
  linarith

private lemma regular_inward_ray {Ω : Set ℂ} (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) {p n v : ℂ} (hp : p ∈ Ω)
    (hr : HasUniqueUnitSupportNormal Ω p) (hn : IsUnitSupportNormal Ω p n) (hv : ⟪n, v⟫ < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior Ω := by
  by_contra! hbad
  let R : Set ℂ := {x | ∃ t : ℝ, 0 ≤ t ∧ x = p + t • v}
  have hR : Convex ℝ R := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ r s hr hs hrs
    refine ⟨r * a + s * b, by positivity, ?_⟩
    calc
      _ = (r + s) • p + (r * a + s * b) • v := by module
      _ = _ := by rw [hrs, one_smul]
  have hpR : p ∈ R := ⟨0, le_rfl, by simp⟩
  have hdis : Disjoint (interior Ω) R := by
    rw [disjoint_left]
    rintro x hx ⟨t, ht, rfl⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact supports_not_interior hn (by simpa using hx)
    · exact hbad t ht hx
  obtain ⟨L, c, hL, hLΩ, hLR⟩ := geometric_hahn_banach_of_nonempty_interior
    hΩ hR hdis hΩi ⟨p, hpR⟩
  have hcp : c = L p := le_antisymm (hLR p hpR) (hLΩ p hp)
  have hsp : ∀ x ∈ Ω, L x ≤ L p := by simpa [hcp] using hLΩ
  have hLv : 0 ≤ L v := by
    have H := hLR (p + v) ⟨1, zero_le_one, by simp⟩
    simpa [hcp] using H
  have hn' := dual_unit hL hsp
  obtain ⟨m, hm, hmuniq⟩ := hr
  have hEq : ‖L‖⁻¹ • (InnerProductSpace.toDual ℝ ℂ).symm L = n :=
    (hmuniq _ hn').trans (hmuniq _ hn).symm
  have H : 0 ≤ ⟪n, v⟫ := by
    rw [← hEq, real_inner_smul_left, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hLv
  exact hv.not_ge H

private lemma supports_shift {Ω : Set ℂ} {p q n : ℂ} (hn : IsUnitSupportNormal Ω p n)
    (h : ⟪n, q - p⟫ = 0) : IsUnitSupportNormal Ω q n := by
  refine ⟨hn.1, fun x hx => ?_⟩
  have H := hn.2 x hx
  simp only [inner_sub_right] at h H ⊢
  linarith

private lemma regular_on_face {Ω : Set ℂ} {p n a b : ℂ} (hn : IsUnitSupportNormal Ω p n)
    (hface : {x ∈ Ω | ⟪n, x - p⟫ = 0} = segment ℝ a b)
    (ha : HasUniqueUnitSupportNormal Ω a) (hb : HasUniqueUnitSupportNormal Ω b) {q : ℂ}
    (hq : q ∈ Ω) (hqn : ⟪n, q - p⟫ = 0) : HasUniqueUnitSupportNormal Ω q := by
  have haq : a ∈ Ω ∧ ⟪n, a - p⟫ = 0 := by
    change a ∈ {x ∈ Ω | ⟪n, x - p⟫ = 0}
    rw [hface]
    exact left_mem_segment ℝ a b
  have hbq : b ∈ Ω ∧ ⟪n, b - p⟫ = 0 := by
    change b ∈ {x ∈ Ω | ⟪n, x - p⟫ = 0}
    rw [hface]
    exact right_mem_segment ℝ a b
  refine ⟨n, supports_shift hn hqn, ?_⟩
  intro m hm
  have hseg : q ∈ segment ℝ a b := hface ▸ (show q ∈ {x ∈ Ω | ⟪n, x - p⟫ = 0} from ⟨hq, hqn⟩)
  obtain ⟨r, s, hr, hs, hrs, heq⟩ := hseg
  by_cases hr0 : r = 0
  · have hqb : q = b := by
      have hs1 : s = 1 := by linarith
      simpa [hr0, hs1] using heq.symm
    obtain ⟨m₀, hm₀, huniq⟩ := hb
    exact (huniq m (hqb ▸ hm)).trans (huniq n (supports_shift hn hbq.2)).symm
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have H1 := hm.2 a haq.1
    have H2 := hm.2 b hbq.1
    have H3 : r * ⟪m, a - q⟫ + s * ⟪m, b - q⟫ = 0 := by
      have H := congrArg (fun z : ℂ => ⟪m, z⟫) heq
      simp only [inner_add_right, real_inner_smul_right] at H
      simp only [inner_sub_right]
      calc
        _ = (r * ⟪m, a⟫ + s * ⟪m, b⟫) - (r + s) * ⟪m, q⟫ := by ring
        _ = 0 := by rw [H, hrs]; ring
    have hma : ⟪m, a - q⟫ = 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hs H2
      nlinarith
    obtain ⟨m₀, hm₀, huniq⟩ := ha
    exact (huniq m (supports_shift hm hma)).trans (huniq n (supports_shift hn haq.2)).symm

private lemma compact_strip_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hgpos : ∀ x ∈ S, 0 ≤ g x) {c ε : ℝ}
    (hface : ∀ x ∈ S, g x = 0 → h x ≤ c) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S, g x ≤ η → h x < c + ε := by
  let B : Set X := S ∩ h ⁻¹' Ici (c + ε)
  have hB : IsCompact B := hS.inter_right (isClosed_Ici.preimage hh)
  by_cases hne : B.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn hne hg.continuousOn
    have hxg : 0 < g x := by
      have hx0 := hgpos x hx.1
      by_contra! hxneg
      have hxzero : g x = 0 := le_antisymm hxneg hx0
      have hxc := hface x hx.1 hxzero
      have hxhc : c + ε ≤ h x := hx.2
      linarith
    refine ⟨g x / 2, half_pos hxg, ?_⟩
    intro y hy hyη
    by_contra! hyh
    have H := hmin (show y ∈ B from ⟨hy, hyh⟩)
    dsimp [Function.onFun] at H
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx _
    by_contra! hxc
    exact hne ⟨x, hx, hxc⟩

private def graphBody (Ω : Set ℂ) (u : ℂ → ℝ) : Set (ℂ × ℝ) :=
  closure {q | q.1 ∈ Ω ∧ 0 ≤ q.2 ∧ q.2 ≤ u q.1}

private lemma graphBody_subset {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hΩ : IsClosed Ω) (hu : IsNewtonResistanceAdmissible Ω M u) :
    graphBody Ω u ⊆ Ω ×ˢ Icc (0 : ℝ) M := by
  apply closure_minimal _ (hΩ.prod isClosed_Icc)
  intro q hq
  exact ⟨hq.1, hq.2.1, hq.2.2.trans (hu.2 _ hq.1).2⟩

private lemma graphBody_compact {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hΩ : IsCompact Ω) (hu : IsNewtonResistanceAdmissible Ω M u) : IsCompact (graphBody Ω u) := by
  exact (hΩ.prod isCompact_Icc).of_isClosed_subset isClosed_closure (graphBody_subset hΩ.isClosed hu)

private lemma graphBody_convex {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) : Convex ℝ (graphBody Ω u) := by
  apply Convex.closure
  intro x hx y hy a b ha hb hab
  refine ⟨hu.1.1 hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · change 0 ≤ a * x.2 + b * y.2
    exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
  · have H := hu.1.2 hx.1 hy.1 ha hb hab
    change a * x.2 + b * y.2 ≤ u (a • x.1 + b • y.1)
    calc
      _ ≤ a * u x.1 + b * u y.1 := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
        (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ ≤ _ := H

private lemma mem_graphBody {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) {x : ℂ} (hx : x ∈ Ω) : (x, u x) ∈ graphBody Ω u :=
  subset_closure ⟨hx, (hu.2 x hx).1, le_rfl⟩

private lemma graphBody_height_le {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u)
    {x : ℂ} (hx : x ∈ interior Ω) {z : ℝ} (hz : (x, z) ∈ graphBody Ω u) : z ≤ u x := by
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  have hcont : ContinuousAt u x := hu.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  exact le_of_tendsto_of_tendsto' (continuous_snd.tendsto _ |>.comp hlim)
    (hcont.tendsto.comp (continuous_fst.tendsto _ |>.comp hlim)) (fun n => (hq n).2.2)

private lemma graphBody_support {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u)
    {x : ℂ} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    {q : ℂ × ℝ} (hq : q ∈ graphBody Ω u) :
    q.2 ≤ u x + ⟪gradient u x, q.1 - x⟫ := by
  apply closure_minimal (t := {q : ℂ × ℝ | q.2 ≤ u x + ⟪gradient u x, q.1 - x⟫}) ?_ ?_ hq
  · intro q hq
    exact hq.2.2.trans (concave_support hu hx hd hq.1)
  · exact isClosed_le continuous_snd (continuous_const.add (continuous_const.inner
      (continuous_fst.sub continuous_const)))

private def cutSet (Ω : Set ℂ) (u : ℂ → ℝ) (k : ℝ) : Set ℂ :=
  {x ∈ interior Ω | k * x.re < u x}

private def truncate (u : ℂ → ℝ) (k : ℝ) (x : ℂ) : ℝ := min (u x) (k * x.re)

private lemma cutSet_convex {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u) (k : ℝ) :
    Convex ℝ (cutSet Ω u k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hu.1.interior hx.1 hy.1 ha hb hab, ?_⟩
  have H := hu.2 (interior_subset hx.1) (interior_subset hy.1) ha hb hab
  have Heq : k * (a • x + b • y).re = a * (k * x.re) + b * (k * y.re) := by
    simp; ring
  rw [Heq]
  have habpos : 0 < a ∨ 0 < b := by by_contra! h; linarith
  rcases habpos with hap | hbp
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hap)
      (mul_le_mul_of_nonneg_left hy.2.le hb)).trans_le H
  · exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.le ha)
      (mul_lt_mul_of_pos_left hy.2 hbp)).trans_le H

private lemma cutSet_open {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u) (k : ℝ) :
    IsOpen (cutSet Ω u k) := by
  have hcont : ContinuousOn (fun x => u x - k * x.re) (interior Ω) :=
    hu.continuousOn_interior.sub ((continuous_const.mul Complex.continuous_re).continuousOn)
  convert hcont.isOpen_inter_preimage isOpen_interior (isOpen_Ioi (a := (0 : ℝ))) using 1
  ext x
  simp [cutSet, sub_pos]

private lemma gradient_affine_re (k : ℝ) (x : ℂ) : gradient (fun y : ℂ => k * y.re) x = (k : ℂ) := by
  apply HasGradientAt.gradient
  change HasFDerivAt _ (InnerProductSpace.toDual ℝ ℂ (k : ℂ)) x
  have h := (Complex.reCLM.hasFDerivAt (x := x)).const_mul k
  have heq : InnerProductSpace.toDual ℝ ℂ (k : ℂ) = k • Complex.reCLM := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, mul_comm]
  rw [heq]
  exact h

private lemma truncate_admissible {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) (hΩ : ∀ x ∈ Ω, 0 ≤ x.re) {k : ℝ} (hk : 0 ≤ k) :
    IsNewtonResistanceAdmissible Ω M (truncate u k) := by
  refine ⟨hu.1.inf ((k • Complex.reCLM.toLinearMap).concaveOn hu.1.1), ?_⟩
  intro x hx
  exact ⟨le_min (hu.2 _ hx).1 (mul_nonneg hk (hΩ _ hx)), (min_le_left _ _).trans (hu.2 _ hx).2⟩

private lemma truncate_gradient_on {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u)
    (k : ℝ) {x : ℂ} (hx : x ∈ cutSet Ω u k) : gradient (truncate u k) x = (k : ℂ) := by
  have Heq : truncate u k =ᶠ[𝓝 x] (fun y : ℂ => k * y.re) := by
    filter_upwards [(cutSet_open hu k).mem_nhds hx] with y hy
    exact min_eq_right hy.2.le
  rw [Heq.gradient_eq, gradient_affine_re]

private lemma truncate_gradient_off {Ω : Set ℂ} {u : ℂ → ℝ} (hu : ConcaveOn ℝ Ω u)
    (k : ℝ) : ∀ᵐ x ∂volume, x ∈ Ω \ cutSet Ω u k →
      gradient (truncate u k) x = gradient u x := by
  have HΩ : ∀ᵐ x ∂volume, x ∉ frontier Ω := by
    rw [ae_iff]
    simpa using hu.1.addHaar_frontier volume
  have HK : ∀ᵐ x ∂volume, x ∉ frontier (cutSet Ω u k) := by
    rw [ae_iff]
    simpa using (cutSet_convex hu k).addHaar_frontier volume
  filter_upwards [HΩ, HK] with x hxΩ hxK hx
  have hxint : x ∈ interior Ω := by
    by_contra h
    exact hxΩ ⟨subset_closure hx.1, h⟩
  have hxcl : x ∉ closure (cutSet Ω u k) := by
    intro hc
    exact hxK ⟨hc, fun hi => hx.2 (interior_subset hi)⟩
  have Heq : truncate u k =ᶠ[𝓝 x] u := by
    filter_upwards [isOpen_interior.mem_nhds hxint, isClosed_closure.isOpen_compl.mem_nhds hxcl]
      with y hy hyK
    have H : u y ≤ k * y.re := by
      by_contra! H
      exact hyK (subset_closure ⟨hy, H⟩)
    exact min_eq_left H
  exact Heq.gradient_eq

private lemma resistance_cut_identity {Ω : Set ℂ} (hΩ : IsCompact Ω) {M : ℝ} {u f : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) (hf : Continuous f) (hp : ∀ x, 0 < f x) (hA : HasNewtonResistanceGrowth f)
    (k : ℝ) :
    newtonResistance Ω f u - newtonResistance Ω f (truncate u k) =
      (∫ x in cutSet Ω u k, f (gradient u x)) -
        volume.real (cutSet Ω u k) * f (k : ℂ) := by
  let K := cutSet Ω u k
  have hK : MeasurableSet K := (cutSet_open hu.1 k).measurableSet
  have hKΩ : K ⊆ Ω := fun x hx => interior_subset hx.1
  have hui := resistance_integrable hΩ hf hp hA u
  have hvi := resistance_integrable hΩ hf hp hA (truncate u k)
  have hsame : (∫ x in Ω \ K, f (gradient (truncate u k) x)) =
      ∫ x in Ω \ K, f (gradient u x) := by
    apply setIntegral_congr_ae (hΩ.measurableSet.diff hK)
    filter_upwards [truncate_gradient_off hu.1 k] with x hx hxK
    rw [hx hxK]
  have hconst : (∫ x in K, f (gradient (truncate u k) x)) = volume.real K * f (k : ℂ) := by
    calc
      _ = ∫ x in K, f (k : ℂ) := setIntegral_congr_fun hK (fun x hx => by rw [truncate_gradient_on hu.1 k hx])
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have H1 := setIntegral_sdiff hK hui hKΩ
  have H2 := setIntegral_sdiff hK hvi hKΩ
  unfold newtonResistance
  linarith

private def planarBox (l r a b : ℝ) : Set ℂ :=
  {x | l ≤ x.re ∧ x.re ≤ r ∧ a ≤ x.im ∧ x.im ≤ b}

private lemma planarBox_volume {l r a b : ℝ} (hlr : l ≤ r) (hab : a ≤ b) :
    volume.real (planarBox l r a b) = (r - l) * (b - a) := by
  have heq : planarBox l r a b = Complex.measurableEquivRealProd ⁻¹' (Icc l r ×ˢ Icc a b) := by
    ext x
    simp [planarBox, and_assoc, and_left_comm]
  rw [Measure.real, heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlr), ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma planarBox_compact (l r a b : ℝ) : IsCompact (planarBox l r a b) := by
  have heq : planarBox l r a b = Complex.measurableEquivRealProd.symm '' (Icc l r ×ˢ Icc a b) := by
    rw [MeasurableEquiv.image_symm]
    ext x
    simp [planarBox, and_assoc, and_left_comm]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private lemma vertical_segment_mem {S : Set ℂ} (hS : Convex ℝ S) {t a b s : ℝ}
    (ha : (⟨t, a⟩ : ℂ) ∈ S) (hb : (⟨t, b⟩ : ℂ) ∈ S) (hs : a ≤ s ∧ s ≤ b) :
    (⟨t, s⟩ : ℂ) ∈ S := by
  by_cases hab : a = b
  · have : s = a := by linarith [hs.1, hs.2]
    simpa [this] using ha
  have habp : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hs.1.trans hs.2) hab)
  let q : ℝ := (s - a) / (b - a)
  have hq : q ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1) habp.le,
      (div_le_one habp).mpr (by linarith [hs.2])⟩
  have H := hS.add_smul_sub_mem ha hb hq
  have heq : (⟨t, a⟩ : ℂ) + q • ((⟨t, b⟩ : ℂ) - (⟨t, a⟩ : ℂ)) = (⟨t, s⟩ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      dsimp [q]
      rw [div_mul_cancel₀ _ habp.ne']
      ring
  rwa [heq] at H

private lemma horizontal_segment_mem {S : Set ℂ} (hS : Convex ℝ S) {t a b s : ℝ}
    (ha : (⟨a, t⟩ : ℂ) ∈ S) (hb : (⟨b, t⟩ : ℂ) ∈ S) (hs : a ≤ s ∧ s ≤ b) :
    (⟨s, t⟩ : ℂ) ∈ S := by
  by_cases hab : a = b
  · have : s = a := by linarith [hs.1, hs.2]
    simpa [this] using ha
  have habp : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hs.1.trans hs.2) hab)
  let q := (s - a) / (b - a)
  have hq : q ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hs.1) habp.le
    · exact (div_le_one habp).mpr (by linarith [hs.2])
  have H := hS.add_smul_sub_mem ha hb hq
  have heq : (⟨a, t⟩ : ℂ) + q • ((⟨b, t⟩ : ℂ) - (⟨a, t⟩ : ℂ)) = (⟨s, t⟩ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      dsimp [q]
      rw [div_mul_cancel₀ _ habp.ne']
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      ring
  rwa [heq] at H

private lemma box_mem_of_corners {S : Set ℂ} (hS : Convex ℝ S) {l r a b : ℝ}
    (h1 : (⟨l, a⟩ : ℂ) ∈ S) (h2 : (⟨l, b⟩ : ℂ) ∈ S)
    (h3 : (⟨r, a⟩ : ℂ) ∈ S) (h4 : (⟨r, b⟩ : ℂ) ∈ S) :
    planarBox l r a b ⊆ S := by
  intro x hx
  have hleft := vertical_segment_mem hS h1 h2 ⟨hx.2.2.1, hx.2.2.2⟩
  have hright := vertical_segment_mem hS h3 h4 ⟨hx.2.2.1, hx.2.2.2⟩
  exact horizontal_segment_mem hS hleft hright ⟨hx.1, hx.2.1⟩

private lemma normal_re_support {Ω : Set ℂ} (hΩ : ∀ x ∈ Ω, 0 ≤ x.re) {p : ℂ}
    (hp : p.re = 0) : IsUnitSupportNormal Ω p (-1) := by
  refine ⟨by simp, ?_⟩
  intro x hx
  simpa [plane_inner, hp] using hΩ x hx

private lemma regular_re_ray {Ω : Set ℂ} (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (hhalf : ∀ x ∈ Ω, 0 ≤ x.re)
    {p : ℂ} (hp : p ∈ Ω) (hp0 : p.re = 0) (hr : HasUniqueUnitSupportNormal Ω p) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ (⟨t, p.im + t * B⟩ : ℂ) ∈ interior Ω := by
  obtain ⟨t, ht, htm⟩ := regular_inward_ray hΩ hΩi hp hr (normal_re_support hhalf hp0)
    (v := (⟨1, B⟩ : ℂ)) (by simp)
  refine ⟨t, ht, ?_⟩
  have heq : p + t • (⟨1, B⟩ : ℂ) = (⟨t, p.im + t * B⟩ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp0, mul_one, zero_add]
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  rwa [heq] at htm

private lemma inward_small {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {p : ℂ} (hp : p ∈ Ω)
    {t : ℝ} {v : ℂ} (ht : 0 < t) (hpt : p + t • v ∈ interior Ω)
    {s : ℝ} (hs : 0 < s) (hst : s ≤ t) : p + s • v ∈ interior Ω := by
  have H := hΩ.add_smul_sub_mem_interior hp hpt
    (show s / t ∈ Ioc (0 : ℝ) 1 from ⟨div_pos hs ht, (div_le_one ht).mpr hst⟩)
  simpa only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne'] using H

private lemma re_strip_endpoints {Ω : Set ℂ} (hΩ : IsCompact Ω) (hc : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (hhalf : ∀ x ∈ Ω, 0 ≤ x.re)
    {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (ha0 : a.re = 0) (hb0 : b.re = 0)
    (hra : HasUniqueUnitSupportNormal Ω a) (hrb : HasUniqueUnitSupportNormal Ω b)
    (_hface : ∀ x ∈ Ω, x.re = 0 → a.im ≤ x.im ∧ x.im ≤ b.im) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ t : ℝ, 0 < t → t ≤ τ →
        (⟨t, a.im⟩ : ℂ) ∈ interior Ω ∧ (⟨t, b.im⟩ : ℂ) ∈ interior Ω ∧
        ∃ A B : ℝ, A < a.im ∧ b.im < B ∧
          (⟨t, A⟩ : ℂ) ∈ Ω ∧ (⟨t, B⟩ : ℂ) ∈ Ω ∧
          ∀ x ∈ Ω, x.re = t → A ≤ x.im ∧ x.im ≤ B := by
  obtain ⟨ta, hta, ham⟩ := regular_re_ray hc hΩi hhalf ha ha0 hra (-1)
  obtain ⟨tb, htb, hbm⟩ := regular_re_ray hc hΩi hhalf hb hb0 hrb 1
  obtain ⟨ta0, hta0, ha0m⟩ := regular_re_ray hc hΩi hhalf ha ha0 hra 0
  obtain ⟨tb0, htb0, hb0m⟩ := regular_re_ray hc hΩi hhalf hb hb0 hrb 0
  refine ⟨min (min ta tb) (min ta0 tb0), lt_min (lt_min hta htb) (lt_min hta0 htb0), ?_⟩
  intro t ht htτ
  have hsmall (p : ℂ) (hp : p ∈ Ω) (hp0 : p.re = 0) (T D : ℝ)
      (hT : 0 < T) (hm : (⟨T, p.im + T * D⟩ : ℂ) ∈ interior Ω) (htT : t ≤ T) :
      (⟨t, p.im + t * D⟩ : ℂ) ∈ interior Ω := by
    have hpm : p + T • (⟨1, D⟩ : ℂ) ∈ interior Ω := by
      have heq : p + T • (⟨1, D⟩ : ℂ) = (⟨T, p.im + T * D⟩ : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp0, mul_one, zero_add]
        · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      rwa [heq]
    have H := inward_small hc hp hT hpm ht htT
    have heq : p + t • (⟨1, D⟩ : ℂ) = (⟨t, p.im + t * D⟩ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp0, mul_one, zero_add]
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rwa [heq] at H
  have ha' := hsmall a ha ha0 ta0 0 hta0 ha0m (htτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb' := hsmall b hb hb0 tb0 0 htb0 hb0m (htτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨by simpa using ha', by simpa using hb', ?_⟩
  let S : Set ℂ := Ω ∩ {x | x.re = t}
  have hS : IsCompact S := hΩ.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hSne : S.Nonempty := ⟨⟨t, a.im⟩, interior_subset (by simpa using ha'), rfl⟩
  obtain ⟨x, hx, hxmin⟩ := hS.exists_isMinOn hSne Complex.continuous_im.continuousOn
  obtain ⟨y, hy, hymax⟩ := hS.exists_isMaxOn hSne Complex.continuous_im.continuousOn
  have hlow := hsmall a ha ha0 ta (-1) hta ham (htτ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hhigh := hsmall b hb hb0 tb 1 htb hbm (htτ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlow' := hxmin (show (⟨t, a.im + t * (-1)⟩ : ℂ) ∈ S from ⟨interior_subset hlow, rfl⟩)
  have hhigh' := hymax (show (⟨t, b.im + t * 1⟩ : ℂ) ∈ S from ⟨interior_subset hhigh, rfl⟩)
  refine ⟨x.im, y.im, by dsimp at hlow'; linarith, by dsimp at hhigh'; linarith, ?_, ?_, ?_⟩
  · convert hx.1 using 1
    exact Complex.ext hx.2.symm rfl
  · convert hy.1 using 1
    exact Complex.ext hy.2.symm rfl
  · intro z hz hzt
    exact ⟨hxmin ⟨hz, hzt⟩, hymax ⟨hz, hzt⟩⟩

private lemma gradient_box_estimate {g x : ℂ} {U z M t T θ A B : ℝ}
    (_hM : 0 ≤ M) (ht : 0 < t) (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (_hT : 0 < T) (hA : A < 0) (hB : 0 < B)
    (hx1 : t ≤ x.re) (hx2 : x.re ≤ T / 2)
    (hxy1 : θ * A ≤ x.im) (hxy2 : x.im ≤ θ * B)
    (htA : t ≤ θ * (-A)) (htB : t ≤ θ * B) (htT : t ≤ θ * T) (htt : t ≤ θ)
    (hU : U ≤ M) (hUz : U ≤ z + θ)
    (hleft : 0 ≤ U + g.im * (A - x.im))
    (hright : 0 ≤ U + g.im * (B - x.im))
    (hfar : 0 ≤ U + g.re * (T - x.re))
    (horigin : z ≤ U - g.re * x.re - g.im * x.im) :
    t * (1 + ‖g‖) ≤ (2 + 4 * M) * θ := by
  have hy : t * |g.im| ≤ 2 * M * θ ∧ -(2 * M * θ) ≤ g.im * x.im := by
    by_cases hg : 0 ≤ g.im
    · have hxA : -A / 2 ≤ x.im - A := by nlinarith
      have H0 : (-A) * g.im ≤ 2 * M := by
        have H := mul_le_mul_of_nonneg_left hxA hg
        nlinarith
      have Hθ := mul_le_mul_of_nonneg_left H0 hθ.le
      constructor
      · rw [abs_of_nonneg hg]
        calc
          t * g.im ≤ θ * (-A) * g.im := mul_le_mul_of_nonneg_right htA hg
          _ = θ * ((-A) * g.im) := by ring
          _ ≤ θ * (2 * M) := Hθ
          _ = _ := by ring
      · have H := mul_le_mul_of_nonneg_left hxy1 hg
        nlinarith
    · have hgn : g.im ≤ 0 := le_of_not_ge hg
      have hxB : B / 2 ≤ B - x.im := by nlinarith
      have H0 : B * (-g.im) ≤ 2 * M := by
        have H := mul_le_mul_of_nonneg_left hxB (neg_nonneg.mpr hgn)
        nlinarith
      have Hθ := mul_le_mul_of_nonneg_left H0 hθ.le
      constructor
      · rw [abs_of_nonpos hgn]
        calc
          t * (-g.im) ≤ θ * B * (-g.im) := mul_le_mul_of_nonneg_right htB (neg_nonneg.mpr hgn)
          _ = θ * (B * (-g.im)) := by ring
          _ ≤ θ * (2 * M) := Hθ
          _ = _ := by ring
      · have H := mul_le_mul_of_nonpos_left hxy2 hgn
        nlinarith
  have hx : t * |g.re| ≤ (1 + 2 * M) * θ := by
    by_cases hg : 0 ≤ g.re
    · rw [abs_of_nonneg hg]
      have H := mul_le_mul_of_nonneg_left hx1 hg
      nlinarith [hy.2]
    · have hgn : g.re ≤ 0 := le_of_not_ge hg
      have H0 : T * (-g.re) ≤ 2 * M := by
        have H := mul_le_mul_of_nonneg_left hx2 (neg_nonneg.mpr hgn)
        nlinarith
      rw [abs_of_nonpos hgn]
      calc
        t * (-g.re) ≤ θ * T * (-g.re) := mul_le_mul_of_nonneg_right htT (neg_nonneg.mpr hgn)
        _ = θ * (T * (-g.re)) := by ring
        _ ≤ θ * (2 * M) := mul_le_mul_of_nonneg_left H0 hθ.le
        _ ≤ _ := by nlinarith
  have H := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im g) ht.le
  nlinarith [hy.1]

private lemma slice_strip_bound {Ω : Set ℂ} (hc : Convex ℝ Ω) {t T Q A B A₀ B₀ : ℝ}
    (ht : 0 < t) (htT : t < T) (hQ : 1 ≤ Q) (hA : A ≤ 0) (hB : 0 ≤ B)
    (hfarA : (⟨T, A₀⟩ : ℂ) ∈ Ω) (hfarB : (⟨T, B₀⟩ : ℂ) ∈ Ω)
    (h0 : (0 : ℂ) ∈ Ω)
    (hslice : ∀ x ∈ Ω, x.re = t → A ≤ x.im ∧ x.im ≤ B)
    {x : ℂ} (hx : x ∈ Ω) (_hx0 : 0 ≤ x.re) (hxQ : x.re ≤ Q * t)
    (hxA : A₀ ≤ x.im) (hxB : x.im ≤ B₀) : Q * A ≤ x.im ∧ x.im ≤ Q * B := by
  by_cases hxt : t ≤ x.re
  · have hxpos : 0 < x.re := ht.trans_le hxt
    have hr : t / x.re ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.le hxpos.le, (div_le_one hxpos).mpr hxt⟩
    have hy := hc.smul_mem_of_zero_mem h0 hx hr
    have hyr : ((t / x.re) • x).re = t := by
      simp only [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ hxpos.ne']
    have hyb := hslice _ hy hyr
    simp only [Complex.smul_im, smul_eq_mul] at hyb
    have H1 := mul_le_mul_of_nonneg_right hyb.1 hxpos.le
    have H2 := mul_le_mul_of_nonneg_right hyb.2 hxpos.le
    have heq : t / x.re * x.im * x.re = t * x.im := by field_simp
    rw [heq] at H1 H2
    have HQ1 := mul_le_mul_of_nonpos_right hxQ hA
    have HQ2 := mul_le_mul_of_nonneg_right hxQ hB
    constructor <;> nlinarith
  · have hxt' : x.re < t := lt_of_not_ge hxt
    let r : ℝ := (t - x.re) / (T - x.re)
    have hden : 0 < T - x.re := by linarith
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have Hre (v : ℝ) : (x + r • ((⟨T, v⟩ : ℂ) - x)).re = t := by
      simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      dsimp [r]
      rw [div_mul_cancel₀ _ hden.ne']
      ring
    have HA := (hslice _ (hc.add_smul_sub_mem hx hfarA hr) (Hre A₀)).1
    have HB := (hslice _ (hc.add_smul_sub_mem hx hfarB hr) (Hre B₀)).2
    simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul] at HA HB
    have HAn := mul_nonpos_of_nonneg_of_nonpos hr.1 (sub_nonpos.mpr hxA)
    have HBn := mul_nonneg hr.1 (sub_nonneg.mpr hxB)
    have HQA : Q * A ≤ A := by nlinarith
    have HQB : B ≤ Q * B := by nlinarith
    constructor <;> linarith

private lemma planarBox_interior {l r a b : ℝ} {x : ℂ}
    (hx : l < x.re ∧ x.re < r ∧ a < x.im ∧ x.im < b) :
    x ∈ interior (planarBox l r a b) := by
  let S : Set ℂ := {x | l < x.re ∧ x.re < r ∧ a < x.im ∧ x.im < b}
  have hS : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))
  exact interior_mono (show S ⊆ planarBox l r a b from
    fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩)
    (mem_interior_iff_mem_nhds.mpr (hS.mem_nhds hx))

private lemma scaled_box_height {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) (hΩ : IsClosed Ω) {z t T θ A B : ℝ}
    (_hz : 0 < z) (h0 : ((0 : ℂ), z) ∈ graphBody Ω u)
    (ht : 0 < t) (hT : 8 * t < T) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    (hA : A < 0) (hB : 0 < B)
    (hrect : planarBox t T A B ⊆ Ω) {x : ℂ}
    (hx : x ∈ planarBox t (2 * t) (θ * A) (θ * B)) :
    x ∈ interior Ω ∧ 3 * z / 4 ≤ u x := by
  have hx4 : (4 : ℝ) • x ∈ interior Ω := by
    apply interior_mono hrect
    apply planarBox_interior
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have h0Ω : (0 : ℂ) ∈ Ω := (graphBody_subset hΩ hu h0).1
  have hxi : x ∈ interior Ω := by
    have H := hu.1.1.combo_self_interior_mem_interior h0Ω hx4
      (a := (3 : ℝ) / 4) (b := (1 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_zero, zero_add, smul_smul, show (1 : ℝ) / 4 * 4 = 1 by norm_num, one_smul] using H
  have hxg : (((4 : ℝ) • x), (0 : ℝ)) ∈ graphBody Ω u :=
    subset_closure ⟨interior_subset hx4, le_rfl, (hu.2 _ (interior_subset hx4)).1⟩
  have H := graphBody_convex hu h0 hxg (a := (3 : ℝ) / 4) (b := (1 : ℝ) / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have H' : (x, 3 * z / 4) ∈ graphBody Ω u := by
    convert H using 1
    apply Prod.ext
    · change x = (3 / 4 : ℝ) • (0 : ℂ) + (1 / 4 : ℝ) • ((4 : ℝ) • x)
      simp only [smul_zero, zero_add, smul_smul]
      norm_num
    · change 3 * z / 4 = (3 / 4 : ℝ) * z + (1 / 4 : ℝ) * 0
      ring
  exact ⟨hxi, graphBody_height_le hu.1 hxi H'⟩

private lemma gradient_on_box {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) (hM : 0 < M) (hΩ : IsClosed Ω) {z t T θ A B : ℝ}
    (hz : 0 < z) (h0 : ((0 : ℂ), z) ∈ graphBody Ω u)
    (ht : 0 < t) (hT : 8 * t < T) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    (hA : A < 0) (hB : 0 < B)
    (htA : t ≤ θ * (-A)) (htB : t ≤ θ * B) (htT : t ≤ θ * T) (htt : t ≤ θ)
    (hrect : planarBox t T A B ⊆ Ω)
    (hupper : ∀ x ∈ Ω, x.re ≤ 2 * t → u x ≤ z + θ) {x : ℂ}
    (hx : x ∈ planarBox t (2 * t) (θ * A) (θ * B)) :
    t * (1 + ‖gradient u x‖) ≤ (2 + 4 * M) * θ := by
  by_cases hd : DifferentiableAt ℝ u x
  · have hxi := (scaled_box_height hu hΩ hz h0 ht hT hθ hθ1 hA hB hrect hx).1
    have hxm := interior_subset hxi
    have hxy : A ≤ x.im ∧ x.im ≤ B := by
      constructor <;> nlinarith [hx.2.2.1, hx.2.2.2]
    have hxT : x.re ≤ T := by linarith [hx.2.1]
    have hyA : (⟨x.re, A⟩ : ℂ) ∈ Ω := hrect ⟨hx.1, hxT, le_rfl, hA.le.trans hB.le⟩
    have hyB : (⟨x.re, B⟩ : ℂ) ∈ Ω := hrect ⟨hx.1, hxT, hA.le.trans hB.le, le_rfl⟩
    have hyT : (⟨T, x.im⟩ : ℂ) ∈ Ω := hrect ⟨by linarith, le_rfl, hxy.1, hxy.2⟩
    have HA := (hu.2 _ hyA).1.trans (concave_support hu.1 hxm hd hyA)
    have HB := (hu.2 _ hyB).1.trans (concave_support hu.1 hxm hd hyB)
    have HT := (hu.2 _ hyT).1.trans (concave_support hu.1 hxm hd hyT)
    have H0 := graphBody_support hu.1 hxm hd h0
    simp only [plane_inner, Complex.sub_re, Complex.sub_im, sub_self, mul_zero, zero_add,
      add_zero, zero_sub, Complex.neg_re, Complex.neg_im, mul_neg] at HA HB HT H0
    apply gradient_box_estimate hM.le ht hθ (by linarith) (by linarith) hA hB
      hx.1 (by linarith [hx.2.1]) hx.2.2.1 hx.2.2.2 htA htB htT htt
      (hu.2 _ hxm).2 (hupper _ hxm hx.2.1) HA HB HT
    linarith
  · rw [gradient_eq_zero_of_not_differentiableAt hd, norm_zero, add_zero, mul_one]
    calc
      t ≤ θ := htt
      _ ≤ (2 + 4 * M) * θ := by nlinarith

private lemma conditionA_box_lower {f : ℂ → ℝ} (hp : ∀ x, 0 < f x)
    {δ N C Q z θ t k : ℝ} (hδ : 0 < δ) (hC : 0 < C) (_hQ : 0 < Q)
    (hz : 0 < z) (hθ : 0 < θ) (ht : 0 < t) (hk : 0 < k)
    (hkt : k * t = z / 8) (hN : N * z = 16 * C * Q ^ 2)
    (hsmall : 16 * C * θ < δ * z)
    (hA : ∀ x y : ℂ, y ≠ 0 → (1 + ‖x‖) / ‖y‖ < δ →
      N < ((1 + ‖x‖) * f x) / (‖y‖ * f y))
    {g : ℂ} (hg : t * (1 + ‖g‖) ≤ C * θ) :
    2 * Q ^ 2 / θ * f (k : ℂ) ≤ f g := by
  have hnormk : ‖(k : ℂ)‖ = k := by simp [abs_of_pos hk]
  have hg0 : 0 < 1 + ‖g‖ := by positivity
  have hratio : (1 + ‖g‖) / ‖(k : ℂ)‖ < δ := by
    rw [hnormk, div_lt_iff₀ hk]
    have HH : C * θ < δ * (z / 8) := by nlinarith
    rw [← hkt] at HH
    have HH' : t * (1 + ‖g‖) < t * (δ * k) := by nlinarith
    exact (mul_lt_mul_iff_right₀ ht).mp HH'
  have H := hA g (k : ℂ) (by exact_mod_cast hk.ne') hratio
  rw [hnormk] at H
  have H' := (lt_div_iff₀ (mul_pos hk (hp _))).mp H
  have H'' := mul_lt_mul_of_pos_left H' ht
  have H''' := mul_le_mul_of_nonneg_right hg (hp g).le
  have hident : t * (N * (k * f (k : ℂ))) = 2 * C * Q ^ 2 * f (k : ℂ) := by
    calc
      _ = (N * (k * t)) * f (k : ℂ) := by ring
      _ = (N * z / 8) * f (k : ℂ) := by rw [hkt]; ring
      _ = _ := by rw [hN]; ring
  rw [hident] at H''
  have HC : C * (2 * Q ^ 2 * f (k : ℂ)) ≤ C * (θ * f g) := by nlinarith
  have Hθ := (mul_le_mul_iff_right₀ hC).mp HC
  rw [div_mul_eq_mul_div, div_le_iff₀ hθ]
  nlinarith

private lemma box_improves_resistance {Ω : Set ℂ} (hΩ : IsCompact Ω) {M z Q C δ N θ t k A B : ℝ}
    {u f : ℂ → ℝ} (hu : IsNewtonResistanceAdmissible Ω M u) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hA : HasNewtonResistanceGrowth f) (hδ : 0 < δ) (hC : 0 < C) (hQ : 0 < Q) (hz : 0 < z)
    (hθ : 0 < θ) (ht : 0 < t) (hk : 0 < k) (hAB : A < B)
    (hkt : k * t = z / 8) (hN : N * z = 16 * C * Q ^ 2)
    (hsmall : 16 * C * θ < δ * z)
    (hδA : ∀ x y : ℂ, y ≠ 0 → (1 + ‖x‖) / ‖y‖ < δ →
      N < ((1 + ‖x‖) * f x) / (‖y‖ * f y))
    (hbox : planarBox t (2 * t) (θ * A) (θ * B) ⊆ cutSet Ω u k)
    (hcut : cutSet Ω u k ⊆ planarBox 0 (Q * t) (Q * A) (Q * B))
    (hgrad : ∀ x ∈ planarBox t (2 * t) (θ * A) (θ * B),
      t * (1 + ‖gradient u x‖) ≤ C * θ) :
    newtonResistance Ω f (truncate u k) < newtonResistance Ω f u := by
  let S := planarBox t (2 * t) (θ * A) (θ * B)
  let K := cutSet Ω u k
  have hS : IsCompact S := planarBox_compact _ _ _ _
  have hKΩ : K ⊆ Ω := fun x hx => interior_subset hx.1
  have hint := resistance_integrable hΩ hf hp hA u
  have hintK := hint.mono_set hKΩ
  have hintS := hintK.mono_set hbox
  have Hlower : (2 * Q ^ 2 / θ * f (k : ℂ)) * volume.real S ≤
      ∫ x in S, f (gradient u x) := by
    apply setIntegral_ge_of_const_le_real hS.measurableSet hS.measure_lt_top.ne _ hintS
    intro x hx
    exact conditionA_box_lower hp hδ hC hQ hz hθ ht hk hkt hN hsmall hδA (hgrad x hx)
  have Hmono : (∫ x in S, f (gradient u x)) ≤ ∫ x in K, f (gradient u x) :=
    setIntegral_mono_set hintK (Eventually.of_forall (fun x => (hp _).le))
      (Eventually.of_forall (fun x hx => hbox hx))
  have Harea := measureReal_mono (μ := volume) hcut (planarBox_compact _ _ _ _).measure_lt_top.ne
  have HSarea : volume.real S = t * θ * (B - A) := by
    rw [planarBox_volume (by linarith) (mul_le_mul_of_nonneg_left hAB.le hθ.le)]
    ring
  have HKarea : volume.real K ≤ Q ^ 2 * t * (B - A) := by
    rw [planarBox_volume (by positivity) (mul_le_mul_of_nonneg_left hAB.le hQ.le)] at Harea
    convert Harea using 1
    ring
  have Hpositive : 0 < Q ^ 2 * t * (B - A) * f (k : ℂ) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos hQ) ht) (sub_pos.mpr hAB)) (hp _)
  rw [HSarea] at Hlower
  have Heq : (2 * Q ^ 2 / θ * f (k : ℂ)) * (t * θ * (B - A)) =
      2 * (Q ^ 2 * t * (B - A) * f (k : ℂ)) := by field_simp
  rw [Heq] at Hlower
  have Hcost := mul_le_mul_of_nonneg_right HKarea (hp (k : ℂ)).le
  have Hdiff := resistance_cut_identity hΩ hu hf hp hA k
  change newtonResistance Ω f u - newtonResistance Ω f (truncate u k) =
    (∫ x in K, f (gradient u x)) - volume.real K * f (k : ℂ) at Hdiff
  linarith

private lemma axis_mem_small {Ω : Set ℂ} (hc : Convex ℝ Ω) {p : ℂ}
    (hp : p ∈ Ω) (hp0 : p.re = 0) {T D : ℝ} (hT : 0 < T)
    (hm : (⟨T, p.im + T * D⟩ : ℂ) ∈ interior Ω)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    (⟨t, p.im + t * D⟩ : ℂ) ∈ interior Ω := by
  have heq (s : ℝ) : p + s • (⟨1, D⟩ : ℂ) = (⟨s, p.im + s * D⟩ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp0, mul_one, zero_add]
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  have H := inward_small hc hp (v := (⟨1, D⟩ : ℂ)) hT (by simpa only [heq] using hm) ht htT
  rwa [heq] at H

private lemma geometric_rectangle {Ω : Set ℂ} (hΩ : IsCompact Ω) (hc : Convex ℝ Ω)
    (hi : (interior Ω).Nonempty) (hhalf : ∀ x ∈ Ω, 0 ≤ x.re)
    (h0 : (0 : ℂ) ∈ Ω) (hr0 : HasUniqueUnitSupportNormal Ω 0)
    {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (ha0 : a.re = 0) (hb0 : b.re = 0)
    (hra : HasUniqueUnitSupportNormal Ω a) (hrb : HasUniqueUnitSupportNormal Ω b)
    (hface : ∀ x ∈ Ω, x.re = 0 → a.im ≤ x.im ∧ x.im ≤ b.im)
    {Q θ : ℝ} (hQ : 1 ≤ Q) (hθ : 0 < θ) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
      ∀ t : ℝ, 0 < t → t ≤ η → ∃ A B : ℝ,
        A < 0 ∧ 0 < B ∧ 8 * t < T ∧ t ≤ θ * (-A) ∧ t ≤ θ * B ∧
        t ≤ θ * T ∧ t ≤ θ ∧
        planarBox t T A B ⊆ Ω ∧
        ∀ x ∈ Ω, x.re ≤ Q * t → Q * A ≤ x.im ∧ x.im ≤ Q * B := by
  have haim : a.im ≤ 0 := by simpa using (hface 0 h0 rfl).1
  have hbim : 0 ≤ b.im := by simpa using (hface 0 h0 rfl).2
  obtain ⟨τ, hτ, hslice⟩ := re_strip_endpoints hΩ hc hi hhalf ha hb ha0 hb0 hra hrb hface
  let T : ℝ := τ / 2
  have hT : 0 < T := half_pos hτ
  obtain ⟨haT, hbT, A₀, B₀, hA₀a, hbB₀, hA₀, hB₀, hbds⟩ :=
    hslice T hT (by dsimp [T]; linarith)
  have hA₀B₀ : A₀ < B₀ := lt_of_lt_of_le hA₀a (haim.trans (hbim.trans hbB₀.le))
  obtain ⟨ηA, hηA, hAbound⟩ := compact_strip_bound hΩ Complex.continuous_re
    Complex.continuous_im.neg hhalf (c := -a.im) (ε := a.im - A₀)
    (fun x hx hxr => by dsimp; linarith [(hface x hx hxr).1]) (sub_pos.mpr hA₀a)
  obtain ⟨ηB, hηB, hBbound⟩ := compact_strip_bound hΩ Complex.continuous_re
    Complex.continuous_im hhalf (c := b.im) (ε := B₀ - b.im)
    (fun x hx hxr => (hface x hx hxr).2) (sub_pos.mpr hbB₀)
  obtain ⟨ta, hta, hma⟩ := regular_re_ray hc hi hhalf h0 rfl hr0 (-1 / θ)
  obtain ⟨tb, htb, hmb⟩ := regular_re_ray hc hi hhalf h0 rfl hr0 (1 / θ)
  let η : ℝ := min (min (min (T / 16) (ηA / Q)) (min (ηB / Q) τ))
    (min (min ta tb) (min (θ * T) θ))
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (lt_min (lt_min (by positivity) (div_pos hηA hQ0))
      (lt_min (div_pos hηB hQ0) hτ)) (lt_min (lt_min hta htb) (lt_min (mul_pos hθ hT) hθ))
  refine ⟨T, η, hT, hη, ?_⟩
  intro t ht htη
  have hbounds : t ≤ T / 16 ∧ t ≤ ηA / Q ∧ t ≤ ηB / Q ∧ t ≤ τ ∧
      t ≤ ta ∧ t ≤ tb ∧ t ≤ θ * T ∧ t ≤ θ := by
    simpa only [η, le_min_iff, and_assoc] using htη
  obtain ⟨_, _, A, B, hAa, hbB, hAm, hBm, hAB⟩ := hslice t ht hbounds.2.2.2.1
  have hA : A < 0 := hAa.trans_le haim
  have hB : 0 < B := hbim.trans_lt hbB
  have htT : 8 * t < T := by linarith [hbounds.1]
  have htQT_A : Q * t ≤ ηA := by
    have H := (le_div_iff₀ hQ0).mp hbounds.2.1
    nlinarith
  have htQT_B : Q * t ≤ ηB := by
    have H := (le_div_iff₀ hQ0).mp hbounds.2.2.1
    nlinarith
  have hxAB : ∀ x ∈ Ω, x.re ≤ Q * t → A₀ ≤ x.im ∧ x.im ≤ B₀ := by
    intro x hx hxr
    have HA := hAbound x hx (hxr.trans htQT_A)
    have HB := hBbound x hx (hxr.trans htQT_B)
    dsimp at HA HB
    constructor <;> linarith
  have htQ : t ≤ Q * t := by nlinarith
  have hA₀A : A₀ ≤ A := (hxAB _ hAm htQ).1
  have hBB₀ : B ≤ B₀ := (hxAB _ hBm htQ).2
  have hTA : (⟨T, A⟩ : ℂ) ∈ Ω := vertical_segment_mem hc hA₀ hB₀ ⟨hA₀A, hA.le.trans (hB.le.trans hBB₀)⟩
  have hTB : (⟨T, B⟩ : ℂ) ∈ Ω := vertical_segment_mem hc hA₀ hB₀ ⟨hA₀A.trans (hA.le.trans hB.le), hBB₀⟩
  have Hma := axis_mem_small hc h0 rfl hta hma ht hbounds.2.2.2.2.1
  have Hmb := axis_mem_small hc h0 rfl htb hmb ht hbounds.2.2.2.2.2.1
  have HA := (hAB _ (interior_subset Hma) rfl).1
  have HB := (hAB _ (interior_subset Hmb) rfl).2
  simp only [Complex.zero_im, zero_add] at HA HB
  have hmulA := mul_le_mul_of_nonneg_left HA hθ.le
  have hmulB := mul_le_mul_of_nonneg_left HB hθ.le
  have hidA : θ * (t * (-1 / θ)) = -t := by field_simp
  have hidB : θ * (t * (1 / θ)) = t := by field_simp
  rw [hidA] at hmulA
  rw [hidB] at hmulB
  refine ⟨A, B, hA, hB, htT, by linarith, hmulB, hbounds.2.2.2.2.2.2.1,
    hbounds.2.2.2.2.2.2.2, box_mem_of_corners hc hAm hBm hTA hTB, ?_⟩
  intro x hx hxQt
  exact slice_strip_bound hc ht (by linarith) hQ hA.le hB.le hA₀ hB₀ h0 hAB hx
    (hhalf x hx) hxQt (hxAB x hx hxQt).1 (hxAB x hx hxQt).2

private lemma normalized_no_positive {Ω : Set ℂ} (hΩ : IsCompact Ω) (hc : Convex ℝ Ω)
    (hi : (interior Ω).Nonempty) (hhalf : ∀ x ∈ Ω, 0 ≤ x.re)
    {M : ℝ} (hM : 0 < M) {u f : ℂ → ℝ}
    (hu : MinimizesNewtonResistance Ω M f u) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hA : HasNewtonResistanceGrowth f) (hr0 : HasUniqueUnitSupportNormal Ω 0)
    {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (ha0 : a.re = 0) (hb0 : b.re = 0)
    (hra : HasUniqueUnitSupportNormal Ω a) (hrb : HasUniqueUnitSupportNormal Ω b)
    (hface : ∀ x ∈ Ω, x.re = 0 → a.im ≤ x.im ∧ x.im ≤ b.im)
    {z : ℝ} (hz : 0 < z) (h0 : ((0 : ℂ), z) ∈ graphBody Ω u)
    (hmax : ∀ q ∈ graphBody Ω u, q.1.re = 0 → q.2 ≤ z) : False := by
  have h0Ω : (0 : ℂ) ∈ Ω := (graphBody_subset hΩ.isClosed hu.1 h0).1
  have hzM : z ≤ M := (graphBody_subset hΩ.isClosed hu.1 h0).2.2
  let C : ℝ := 2 + 4 * M
  let Q : ℝ := 16
  let N : ℝ := 16 * C * Q ^ 2 / z
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ : 0 < Q := by norm_num [Q]
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨δ, hδ, hδA⟩ := hA N hN
  let θ : ℝ := min (1 / 16) (δ * z / (64 * C))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hδ hz) (by positivity))
  have hθ1 : θ ≤ 1 / 8 := (min_le_left _ _).trans (by norm_num)
  have hsmall : 16 * C * θ < δ * z := by
    have H : θ ≤ δ * z / (64 * C) := min_le_right _ _
    have H' := (le_div_iff₀ (show 0 < 64 * C by positivity)).mp H
    nlinarith [mul_pos hδ hz]
  obtain ⟨T, η, hT, hη, hgeom⟩ := geometric_rectangle hΩ hc hi hhalf h0Ω hr0
    ha hb ha0 hb0 hra hrb hface (show 1 ≤ Q by norm_num [Q]) hθ
  obtain ⟨ε, hε, hεbound⟩ := compact_strip_bound (graphBody_compact hΩ hu.1)
    (Complex.continuous_re.comp continuous_fst) continuous_snd
    (fun q hq => hhalf q.1 (graphBody_subset hΩ.isClosed hu.1 hq).1)
    hmax (lt_min hz hθ)
  let t : ℝ := min η (ε / (2 * Q)) / 2
  have ht : 0 < t := half_pos (lt_min hη (div_pos hε (by positivity)))
  have htη : t ≤ η := (half_le_self (le_of_lt (lt_min hη (div_pos hε (by positivity))))).trans (min_le_left _ _)
  have htε : Q * t ≤ ε := by
    have H : 2 * t ≤ ε / (2 * Q) := by dsimp [t]; nlinarith [min_le_right η (ε / (2 * Q))]
    have H' := (le_div_iff₀ (show 0 < 2 * Q by positivity)).mp H
    nlinarith
  obtain ⟨A, B, hAa, hBb, htT, htA, htB, httT, htt, hrect, hstrip⟩ := hgeom t ht htη
  let k : ℝ := z / (8 * t)
  have hk : 0 < k := div_pos hz (by positivity)
  have hkt : k * t = z / 8 := by dsimp [k]; field_simp
  have hupper : ∀ x ∈ Ω, x.re ≤ 2 * t → u x ≤ z + θ := by
    intro x hx hxt
    have hxr : x.re ≤ ε := hxt.trans ((show 2 * t ≤ Q * t by dsimp [Q]; linarith).trans htε)
    have H := hεbound (x, u x) (mem_graphBody hu.1 hx) hxr
    dsimp at H
    exact H.le.trans (add_le_add_right (min_le_right _ _) _)
  have hcut : cutSet Ω u k ⊆ planarBox 0 (Q * t) (Q * A) (Q * B) := by
    intro x hx
    have hxΩ := interior_subset hx.1
    have hxQ : x.re ≤ Q * t := by
      by_contra! hxQ
      have Hx := hx.2
      have hzupper : u x ≤ 2 * z := by
        by_cases hxe : x.re ≤ ε
        · have H := hεbound (x, u x) (mem_graphBody hu.1 hxΩ) hxe
          dsimp at H
          linarith [min_le_left z θ]
        · have hscale : 0 < ε / x.re := div_pos hε ((mul_pos hQ ht).trans hxQ)
          have hscale1 : ε / x.re ≤ 1 := (div_le_one ((mul_pos hQ ht).trans hxQ)).mpr (le_of_not_ge hxe)
          have G := graphBody_convex hu.1 h0 (mem_graphBody hu.1 hxΩ)
            (a := 1 - ε / x.re) (b := ε / x.re) (by linarith) hscale.le (by ring)
          have Gx : ((1 - ε / x.re) • ((0 : ℂ), z) + (ε / x.re) • (x, u x)).1.re ≤ ε := by
            simp only [Prod.fst_add]
            change ((1 - ε / x.re) • (0 : ℂ) + (ε / x.re) • x).re ≤ ε
            simp only [smul_zero, zero_add, Complex.smul_re, smul_eq_mul]
            rw [div_mul_cancel₀ _ (ne_of_gt ((mul_pos hQ ht).trans hxQ))]
          have GH := hεbound _ G Gx
          change (1 - ε / x.re) * z + ε / x.re * u x < z + min z θ at GH
          have Hcutscaled := mul_lt_mul_of_pos_left hx.2 hscale
          have Heq : ε / x.re * (k * x.re) = k * ε := by
            have hxr : x.re ≠ 0 := (lt_of_lt_of_le hε (le_of_not_ge hxe)).ne'
            field_simp
          rw [Heq] at Hcutscaled
          have Hke : 2 * z ≤ k * ε := by
            have HH := mul_le_mul_of_nonneg_left htε hk.le
            dsimp [Q] at HH
            nlinarith [hkt]
          nlinarith [mul_nonneg (sub_nonneg.mpr hscale1) hz.le, min_le_left z θ]
      have HkQ := mul_lt_mul_of_pos_left hxQ hk
      dsimp [Q] at HkQ
      nlinarith [hkt]
    exact ⟨hhalf x hxΩ, hxQ, (hstrip x hxΩ hxQ).1, (hstrip x hxΩ hxQ).2⟩
  have hbox : planarBox t (2 * t) (θ * A) (θ * B) ⊆ cutSet Ω u k := by
    intro x hx
    have H := scaled_box_height hu.1 hΩ.isClosed hz h0 ht htT hθ hθ1 hAa hBb hrect hx
    refine ⟨H.1, ?_⟩
    have Hx := mul_le_mul_of_nonneg_left hx.2.1 hk.le
    nlinarith [H.2, hkt]
  have Himp := box_improves_resistance hΩ hu.1 hf hp hA hδ hC hQ hz hθ ht hk
    (hAa.trans hBb) hkt (by dsimp [N]; field_simp) hsmall hδA hbox hcut
    (fun x hx => gradient_on_box hu.1 hM hΩ.isClosed hz h0 ht htT hθ hθ1 hAa hBb
      htA htB httT htt hrect hupper hx)
  exact Himp.not_ge ((minimizesNewtonResistance_iff.mp hu).2 _ (truncate_admissible hu.1 hhalf hk.le))

private lemma affine_difference (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (x y : ℂ) :
    e x - e y = e.linearIsometryEquiv (x - y) := by
  exact (e.map_vsub x y).symm

private lemma affine_at_zero (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (x : ℂ) :
    e x = e 0 + e.linearIsometryEquiv x := by
  have H := affine_difference e x 0
  rw [sub_zero] at H
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

private lemma affine_preserves_volume (e : ℂ ≃ᵃⁱ[ℝ] ℂ) : MeasurePreserving e volume volume := by
  have heq : (e : ℂ → ℂ) = (fun x => e 0 + x) ∘ e.linearIsometryEquiv :=
    funext (affine_at_zero e)
  rw [heq]
  exact (measurePreserving_add_left volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private lemma affine_gradient (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (u : ℂ → ℝ) (x : ℂ) :
    gradient (u ∘ e) x = e.linearIsometryEquiv.symm (gradient u (e x)) := by
  apply e.linearIsometryEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply ext_inner_right ℝ
  intro y
  have hy : y = e.linearIsometryEquiv (e.linearIsometryEquiv.symm y) := by simp
  rw [hy, e.linearIsometryEquiv.inner_map_map, inner_gradient_left]
  have heq : u ∘ e = (fun z => u (e 0 + z)) ∘ e.linearIsometryEquiv := by
    funext z
    simp only [Function.comp_apply, affine_at_zero e z]
  have H := e.linearIsometryEquiv.toContinuousLinearEquiv.comp_right_fderiv
    (f := fun z => u (e 0 + z)) (x := x)
  change fderiv ℝ ((fun z => u (e 0 + z)) ∘ e.linearIsometryEquiv) x =
    (fderiv ℝ (fun z => u (e 0 + z)) (e.linearIsometryEquiv x)).comp
      e.linearIsometryEquiv.toContinuousLinearMap at H
  rw [heq, H, fderiv_comp_add_left, ContinuousLinearMap.comp_apply]
  rw [← inner_gradient_left]
  simp only [← affine_at_zero e x]
  rfl

private lemma affine_conditionA (e : ℂ ≃ₗᵢ[ℝ] ℂ) {f : ℂ → ℝ} (hA : HasNewtonResistanceGrowth f) :
    HasNewtonResistanceGrowth (f ∘ e) := by
  intro N hN
  obtain ⟨δ, hδ, hδA⟩ := hA N hN
  refine ⟨δ, hδ, ?_⟩
  intro x y hy hxy
  have hy' : e y ≠ 0 := by simpa using hy
  simpa only [e.norm_map, Function.comp_apply] using hδA (e x) (e y) hy' (by simpa using hxy)

private lemma affine_admissible (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {Ω : Set ℂ} {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) : IsNewtonResistanceAdmissible (e ⁻¹' Ω) M (u ∘ e) := by
  exact ⟨hu.1.comp_affineMap e.toAffineEquiv.toAffineMap, fun x hx => hu.2 _ hx⟩

private lemma affine_resistance (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (Ω : Set ℂ) (f u : ℂ → ℝ) :
    newtonResistance (e ⁻¹' Ω) (f ∘ e.linearIsometryEquiv) (u ∘ e) = newtonResistance Ω f u := by
  unfold newtonResistance
  have heq : (fun x => (f ∘ e.linearIsometryEquiv) (gradient (u ∘ e) x)) =
      (fun x => f (gradient u (e x))) := by
    funext x
    rw [affine_gradient]
    simp
  rw [heq]
  exact (affine_preserves_volume e).setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun x : ℂ => f (gradient u x)) Ω

private lemma affine_minimizer (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {Ω : Set ℂ} {M : ℝ} {f u : ℂ → ℝ}
    (hu : MinimizesNewtonResistance Ω M f u) :
    MinimizesNewtonResistance (e ⁻¹' Ω) M (f ∘ e.linearIsometryEquiv) (u ∘ e) := by
  refine minimizesNewtonResistance_iff.mpr ⟨affine_admissible e hu.1, ?_⟩
  intro v hv
  have hv' : IsNewtonResistanceAdmissible Ω M (v ∘ e.symm) := by
    have H := affine_admissible e.symm hv
    have hset : e.symm ⁻¹' (e ⁻¹' Ω) = Ω := by ext x; simp
    rwa [hset] at H
  have H := (minimizesNewtonResistance_iff.mp hu).2 _ hv'
  rw [affine_resistance e Ω f u]
  have Hback := affine_resistance e Ω f (v ∘ e.symm)
  have hfun : (v ∘ e.symm) ∘ e = v := by funext x; simp
  rw [hfun] at Hback
  rwa [← Hback] at H

private lemma affine_support_iff (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (Ω : Set ℂ) (p n : ℂ) :
    IsUnitSupportNormal (e ⁻¹' Ω) p n ↔ IsUnitSupportNormal Ω (e p) (e.linearIsometryEquiv n) := by
  constructor
  · intro h
    refine ⟨by simpa using h.1, ?_⟩
    intro y hy
    have H := h.2 (e.symm y) (by simpa using hy)
    have heq : y - e p = e.linearIsometryEquiv (e.symm y - p) := by
      simpa using affine_difference e (e.symm y) p
    rwa [heq, e.linearIsometryEquiv.inner_map_map]
  · intro h
    refine ⟨by simpa using h.1, ?_⟩
    intro x hx
    have H := h.2 (e x) hx
    rwa [affine_difference e x p, e.linearIsometryEquiv.inner_map_map] at H

private lemma affine_regular (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {Ω : Set ℂ} {p : ℂ} (hp : HasUniqueUnitSupportNormal Ω (e p)) :
    HasUniqueUnitSupportNormal (e ⁻¹' Ω) p := by
  obtain ⟨n, hn, huniq⟩ := hp
  refine ⟨e.linearIsometryEquiv.symm n, (affine_support_iff e Ω p _).mpr (by simpa using hn), ?_⟩
  intro m hm
  apply e.linearIsometryEquiv.injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact huniq _ ((affine_support_iff e Ω p m).mp hm)

private lemma affine_graphBody (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (Ω : Set ℂ) (u : ℂ → ℝ) (x : ℂ) (z : ℝ) :
    (x, z) ∈ graphBody (e ⁻¹' Ω) (u ∘ e) ↔ (e x, z) ∈ graphBody Ω u := by
  let E := e.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have heq : {q : ℂ × ℝ | q.1 ∈ e ⁻¹' Ω ∧ 0 ≤ q.2 ∧ q.2 ≤ (u ∘ e) q.1} =
      E ⁻¹' {q : ℂ × ℝ | q.1 ∈ Ω ∧ 0 ≤ q.2 ∧ q.2 ≤ u q.1} := by rfl
  unfold graphBody
  rw [heq, ← E.preimage_closure]
  rfl

private lemma affine_interior (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (Ω : Set ℂ) :
    interior (e ⁻¹' Ω) = e ⁻¹' interior Ω := (e.toHomeomorph.preimage_interior Ω).symm

private lemma affine_compact (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {Ω : Set ℂ} (hΩ : IsCompact Ω) :
    IsCompact (e ⁻¹' Ω) := by
  have heq : e ⁻¹' Ω = e.symm '' Ω := (congrFun e.toHomeomorph.image_symm Ω).symm
  rw [heq]
  exact hΩ.image e.symm.continuous

private lemma maximal_face_point {Ω : Set ℂ} (hΩ : IsCompact Ω) {M : ℝ} {u : ℂ → ℝ}
    (hu : IsNewtonResistanceAdmissible Ω M u) {p n : ℂ} (hp : p ∈ Ω) (_hn : IsUnitSupportNormal Ω p n)
    (hup : 0 < u p) : ∃ q : ℂ × ℝ,
      q ∈ graphBody Ω u ∧ ⟪n, q.1 - p⟫ = 0 ∧ 0 < q.2 ∧
      ∀ r ∈ graphBody Ω u, ⟪n, r.1 - p⟫ = 0 → r.2 ≤ q.2 := by
  let S : Set (ℂ × ℝ) := graphBody Ω u ∩ {q | ⟪n, q.1 - p⟫ = 0}
  have hS : IsCompact S := (graphBody_compact hΩ hu).inter_right
    (isClosed_eq (continuous_const.inner (continuous_fst.sub continuous_const)) continuous_const)
  have hpS : (p, u p) ∈ S := ⟨mem_graphBody hu hp, by simp⟩
  obtain ⟨q, hq, hqmax⟩ := hS.exists_isMaxOn ⟨_, hpS⟩ continuous_snd.continuousOn
  refine ⟨q, hq.1, hq.2, ?_, ?_⟩
  · exact hup.trans_le (hqmax hpS)
  · intro r hr hrn
    exact hqmax ⟨hr, hrn⟩

private noncomputable def normalCoordinates (p n : ℂ) (hn : ‖n‖ = 1) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  (rotation (⟨-n, mem_sphere_zero_iff_norm.mpr (by simpa using hn)⟩ : Circle)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ ℂ p)

private lemma normalCoordinates_apply (p n : ℂ) (hn : ‖n‖ = 1) (x : ℂ) :
    normalCoordinates p n hn x = p + (-n) * x := rfl

private lemma normalCoordinates_zero (p n : ℂ) (hn : ‖n‖ = 1) : normalCoordinates p n hn 0 = p := by
  rw [normalCoordinates_apply]; simp

private lemma normalCoordinates_inner (p n : ℂ) (hn : ‖n‖ = 1) (x : ℂ) :
    ⟪n, normalCoordinates p n hn x - p⟫ = -x.re := by
  rw [normalCoordinates_apply, add_sub_cancel_left, plane_inner]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
  have H : n.re * n.re + n.im * n.im = 1 := by
    have H := Complex.sq_norm n
    rw [hn] at H
    simpa [Complex.normSq_apply] using H.symm
  calc
    _ = -(n.re * n.re + n.im * n.im) * x.re := by ring
    _ = _ := by rw [H]; ring

private lemma linear_image_segment_bound (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {a b x : ℂ}
    (hx : e x ∈ segment ℝ a b) :
    min (e.symm a).im (e.symm b).im ≤ x.im ∧
      x.im ≤ max (e.symm a).im (e.symm b).im := by
  obtain ⟨r, s, hr, hs, hrs, heq⟩ := hx
  have He : r • e.symm a + s • e.symm b = x := by
    apply e.injective
    change e.toAffineEquiv.toAffineMap (r • e.symm a + s • e.symm b) = e x
    rw [Convex.combo_affine_apply hrs]
    simpa using heq
  have H := congrArg Complex.im He
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at H
  constructor
  · calc
      min (e.symm a).im (e.symm b).im = (r + s) * min (e.symm a).im (e.symm b).im := by rw [hrs, one_mul]
      _ = r * min (e.symm a).im (e.symm b).im + s * min (e.symm a).im (e.symm b).im := by ring
      _ ≤ r * (e.symm a).im + s * (e.symm b).im := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
      _ = x.im := H
  · calc
      x.im = r * (e.symm a).im + s * (e.symm b).im := H.symm
      _ ≤ r * max (e.symm a).im (e.symm b).im + s * max (e.symm a).im (e.symm b).im := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
      _ = (r + s) * max (e.symm a).im (e.symm b).im := by ring
      _ = _ := by rw [hrs, one_mul]

/-- A Newton resistance minimizer vanishes at a frontier point with a regular support face.
The domain is compact, bounded and convex with nonempty interior, the height bound is
positive, and the integrand is continuous, positive and satisfies the Newton resistance
growth condition. -/
theorem MinimizesNewtonResistance.eq_zero_of_mem_frontier
    {Ω : Set ℂ} {M : ℝ} {f u : ℂ → ℝ} (hu : MinimizesNewtonResistance Ω M f u)
    (hΩcompact : IsCompact Ω) (hΩbounded : Bornology.IsBounded Ω) (hΩconvex : Convex ℝ Ω)
    (hΩinterior : (interior Ω).Nonempty) (hM : 0 < M)
    (hfcontinuous : Continuous f) (hfpositive : ∀ x, 0 < f x) (hfA : HasNewtonResistanceGrowth f)
    {x₀ : ℂ} (hx₀ : x₀ ∈ frontier Ω) (hx₀B : HasRegularSupportFace Ω x₀) :
    u x₀ = 0 := by
  have hxΩ : x₀ ∈ Ω := hΩcompact.isClosed.closure_subset hx₀.1
  apply le_antisymm _ (hu.1.2 x₀ hxΩ).1
  by_contra! hpos
  obtain ⟨_, n, a, b, hn, hface, hra, hrb⟩ := hx₀B
  obtain ⟨q, hq, hqn, hqpos, hqmax⟩ := maximal_face_point hΩcompact hu.1 hxΩ hn hpos
  have hqΩ : q.1 ∈ Ω := (graphBody_subset hΩcompact.isClosed hu.1 hq).1
  have hqr : HasUniqueUnitSupportNormal Ω q.1 := regular_on_face hn hface hra hrb hqΩ hqn
  have hnq : IsUnitSupportNormal Ω q.1 n := supports_shift hn hqn
  let e := normalCoordinates q.1 n hn.1
  have he0 : e 0 = q.1 := normalCoordinates_zero _ _ _
  let Ω' := e ⁻¹' Ω
  let u' := u ∘ e
  let f' := f ∘ e.linearIsometryEquiv
  have hΩ' : IsCompact Ω' := affine_compact e
    (Metric.isCompact_of_isClosed_isBounded hΩcompact.isClosed hΩbounded)
  have hu' : MinimizesNewtonResistance Ω' M f' u' := affine_minimizer e hu
  have hc' : Convex ℝ Ω' := hΩconvex.affine_preimage e.toAffineEquiv.toAffineMap
  have hi' : (interior Ω').Nonempty := by
    obtain ⟨x, hx⟩ := hΩinterior
    refine ⟨e.symm x, ?_⟩
    rw [affine_interior]
    simpa using hx
  have hhalf : ∀ x ∈ Ω', 0 ≤ x.re := by
    intro x hx
    have H := hnq.2 (e x) hx
    rw [normalCoordinates_inner] at H
    linarith
  have hr0 : HasUniqueUnitSupportNormal Ω' 0 := affine_regular e (by rwa [he0])
  have ha : a ∈ Ω ∧ ⟪n, a - x₀⟫ = 0 := by
    change a ∈ {x ∈ Ω | ⟪n, x - x₀⟫ = 0}
    rw [hface]
    exact left_mem_segment ℝ a b
  have hb : b ∈ Ω ∧ ⟪n, b - x₀⟫ = 0 := by
    change b ∈ {x ∈ Ω | ⟪n, x - x₀⟫ = 0}
    rw [hface]
    exact right_mem_segment ℝ a b
  have hcoord (p : ℂ) (hp : ⟪n, p - x₀⟫ = 0) : (e.symm p).re = 0 := by
    have H := normalCoordinates_inner q.1 n hn.1 (e.symm p)
    change ⟪n, e (e.symm p) - q.1⟫ = -(e.symm p).re at H
    rw [AffineIsometryEquiv.apply_symm_apply] at H
    simp only [inner_sub_right] at hp hqn H
    linarith
  have ha' : e.symm a ∈ Ω' := by simpa [Ω'] using ha.1
  have hb' : e.symm b ∈ Ω' := by simpa [Ω'] using hb.1
  have ha0 : (e.symm a).re = 0 := hcoord a ha.2
  have hb0 : (e.symm b).re = 0 := hcoord b hb.2
  have hra' : HasUniqueUnitSupportNormal Ω' (e.symm a) := affine_regular e (by simpa using hra)
  have hrb' : HasUniqueUnitSupportNormal Ω' (e.symm b) := affine_regular e (by simpa using hrb)
  have hbounds : ∀ x ∈ Ω', x.re = 0 →
      min (e.symm a).im (e.symm b).im ≤ x.im ∧ x.im ≤ max (e.symm a).im (e.symm b).im := by
    intro x hx hx0
    apply linear_image_segment_bound e
    rw [← hface]
    refine ⟨hx, ?_⟩
    have H := normalCoordinates_inner q.1 n hn.1 x
    change ⟪n, e x - q.1⟫ = -x.re at H
    simp only [inner_sub_right] at H hqn ⊢
    rw [hx0] at H
    linarith
  have h0 : ((0 : ℂ), q.2) ∈ graphBody Ω' u' := by
    rw [affine_graphBody, he0]
    exact hq
  have hmax : ∀ r ∈ graphBody Ω' u', r.1.re = 0 → r.2 ≤ q.2 := by
    intro r hr hr0
    apply hqmax (e r.1, r.2) ((affine_graphBody e Ω u r.1 r.2).mp hr)
    have H := normalCoordinates_inner q.1 n hn.1 r.1
    change ⟪n, e r.1 - q.1⟫ = -r.1.re at H
    simp only [inner_sub_right] at H hqn ⊢
    rw [hr0] at H
    linarith
  have hfc : Continuous f' := hfcontinuous.comp e.linearIsometryEquiv.continuous
  have hfp : ∀ x, 0 < f' x := fun x => hfpositive _
  have hfA' : HasNewtonResistanceGrowth f' := affine_conditionA e.linearIsometryEquiv hfA
  rcases le_total (e.symm a).im (e.symm b).im with hab | hba
  · exact normalized_no_positive hΩ' hc' hi' hhalf hM hu' hfc hfp hfA' hr0
      ha' hb' ha0 hb0 hra' hrb'
      (fun x hx hx0 => by simpa [min_eq_left hab, max_eq_right hab] using hbounds x hx hx0)
      hqpos h0 hmax
  · exact normalized_no_positive hΩ' hc' hi' hhalf hM hu' hfc hfp hfA' hr0
      hb' ha' hb0 ha0 hrb' hra'
      (fun x hx hx0 => by simpa [min_eq_right hba, max_eq_left hba] using hbounds x hx hx0)
      hqpos h0 hmax

end Complex
