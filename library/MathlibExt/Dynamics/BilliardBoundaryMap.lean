/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.BilliardTablesAndFlows
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module

/-!
# Boundary return map of a convex planar billiard

`BoundaryMap.collision` records the velocity immediately after the next regular impact.
It uses the straight flights and reflection law of `RegularPath` in `BilliardTablesAndFlows`,
but starts and ends on the boundary rather than in the interior phase space. `reflected`
shows that the result belongs to the outgoing section. `cylinder` identifies this section
in arclength and tangent-angle coordinates when the boundary has no singular points.
-/

@[expose] public noncomputable section

namespace BoundaryMap

open Set Real WantedExt.Dynamics.BilliardTablesAndFlows
open scoped InnerProductSpace

variable {B : Set Plane}

/-- At each regular point of the boundary of `B`, the first basis vector is the oriented
unit tangent and the second is the inward unit normal. The positive determinant puts `B`
on the left. Values away from the regular boundary do not specify collision data. -/
structure Frame (B : Set Plane) where
  /-- The ordered tangent and normal vectors, used only on regular arcs. -/
  basis : Plane → OrthonormalBasis (Fin 2) ℝ Plane
  /-- At regular points the second vector is the normal of a smooth defining function. -/
  inward : ∀ q ∈ frontier B \ singularPoints B, IsInwardUnitNormal B q (basis q 1)
  /-- The inward normal lies to the left of the tangent on each regular arc. -/
  oriented : ∀ q ∈ frontier B \ singularPoints B,
    0 < basis q 0 0 * basis q 1 1 - basis q 0 1 * basis q 1 0

variable (b : Frame B)

/-- An arclength coordinate of positive period `L` traverses the boundary once. Its lift to
`ℝ` has derivative the oriented unit tangent at every regular point, with no derivative
prescribed at corners. -/
structure Arclength (L : ℝ) where
  /-- The perimeter is positive. -/
  positive : 0 < L
  /-- Boundary point at the given arclength modulo `L`. -/
  q : AddCircle L → Plane
  /-- The parametrization is continuous, including at corners. -/
  continuous : Continuous q
  /-- Each boundary point occurs once per period. -/
  bijective : BijOn q univ (frontier B)
  /-- On regular arcs the lifted parametrization follows the oriented tangent at unit speed. -/
  tangent : ∀ s : ℝ, q s ∉ singularPoints B → HasDerivAt (fun u : ℝ => q u) (b.basis (q s) 0) s

/-- The velocity at angle `θ` from the oriented tangent towards the inward normal at `q`. -/
def velocity (q : Plane) (θ : ℝ) : Plane :=
  cos θ • b.basis q 0 + sin θ • b.basis q 1

/-- The outgoing collision section: a regular boundary point and a unit velocity with
strictly positive inward normal component. -/
def regular (z : Plane × Plane) : Prop :=
  z.1 ∈ frontier B \ singularPoints B ∧ ‖z.2‖ = 1 ∧ 0 < ⟪z.2, b.basis z.1 1⟫_ℝ

/-- The flight from `z` in the outgoing section meets a regular boundary point at time
`t > 0` and stays inside `B` at all intermediate times. -/
def hit (z : Plane × Plane) (t : ℝ) : Prop :=
  regular b z ∧ 0 < t ∧ (∀ s ∈ Ioo 0 t, z.1 + s • z.2 ∈ B) ∧
    z.1 + t • z.2 ∈ frontier B \ singularPoints B

/-- The position and specular reflection formula at time `t`, used only for a `hit`. -/
def bounce (z : Plane × Plane) (t : ℝ) : Plane × Plane :=
  let q := z.1 + t • z.2
  let n := b.basis q 1
  (q, z.2 - (2 * ⟪z.2, n⟫_ℝ) • n)

/-- **Boundary return map of a convex planar billiard.** From an outgoing unit velocity at a
regular boundary point, follow the straight flight until its first positive boundary hit.
Return the new position and the velocity with its normal component reversed. The map is
undefined unless both endpoints are regular and the open flight lies inside the table.

Source: [Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires*
(§2.5, pp. 12–13)][benoist2010systemes] (not read; unverified). -/
def collision (z : Plane × Plane) : Part (Plane × Plane) :=
  ⟨∃ t, hit b z t, fun h => bounce b z h.choose⟩

/-- In a billiard table the time of a regular hit from a given state is unique. -/
theorem unique (table : IsBilliardTable B) (z : Plane × Plane) {s t : ℝ}
    (hs : hit b z s) (ht : hit b z t) : s = t := by
  have disj := disjoint_frontier_iff_isOpen.mpr table.1
  rcases lt_trichotomy s t with h | h | h
  · exact (Set.disjoint_left.mp disj hs.2.2.2.1 (ht.2.2.1 _ ⟨hs.2.1, h⟩)).elim
  · exact h
  · exact (Set.disjoint_left.mp disj ht.2.2.2.1 (hs.2.2.1 _ ⟨ht.2.1, h⟩)).elim

/-- In a billiard table, the graph of the partial map consists exactly of regular flights
paired with their reflected endpoints. -/
theorem result (table : IsBilliardTable B) (z y : Plane × Plane) :
    y ∈ collision b z ↔ ∃ t, hit b z t ∧ y = bounce b z t := by
  rw [collision, Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, h.choose_spec, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have h : ∃ s, hit b z s := ⟨t, ht⟩
    exact ⟨h, congrArg (bounce b z) (unique b table z h.choose_spec ht)⟩

-- A regular inward normal strictly separates the open convex table from the tangent line.
private theorem support (ho : IsOpen B) (hc : Convex ℝ B) {q n y : Plane}
    (hn : IsInwardUnitNormal B q n) (hy : y ∈ B) : 0 < ⟪y - q, n⟫_ℝ := by
  obtain ⟨hq, hn, U, hU, hqU, f, hf, hfq, hB, c, hc', hD⟩ := hn
  have hmin : IsLocalMinOn f B q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU), self_mem_nhdsWithin]
      with x hx hxB
    rw [hfq]
    exact ((hB x hx).mp hxB).le
  have hd := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqU)
  -- Move slightly against the normal before applying the non-strict derivative inequality.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho y hy
  have hmem : y - (r / 2) • n ∈ interior B := by
    rw [ho.interior_eq]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hseg := hc.openSegment_closure_interior_subset_interior hq.1 hmem
  have h := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_openSegment_subset (hseg.trans interior_subset))
  rw [hD, sub_right_comm, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, real_inner_comm _ n] at h
  linarith [nonneg_of_mul_nonneg_right h hc']

/-- For a regular flight in a convex billiard table, the reflected state has unit speed,
points strictly inward at the new regular boundary point, and is the unique return value. -/
theorem reflected (table : IsBilliardTable B) (hc : Convex ℝ B) (z : Plane × Plane)
    (t : ℝ) (ht : hit b z t) :
    regular b (bounce b z t) ∧ ∀ y, y ∈ collision b z ↔ y = bounce b z t := by
  let q := z.1 + t • z.2
  let n := b.basis q 1
  have hq : q ∈ frontier B \ singularPoints B := ht.2.2.2
  have hn : ‖n‖ = 1 := (b.basis q).norm_eq_one 1
  have hmid := ht.2.2.1 (t / 2) ⟨half_pos ht.2.1, half_lt_self ht.2.1⟩
  have h := support table.1 hc (b.inward q hq) hmid
  rw [show z.1 + (t / 2) • z.2 - q = (-t / 2) • z.2 by unfold q; module,
    real_inner_smul_left] at h
  have hneg : ⟪z.2, n⟫_ℝ < 0 := by unfold n; nlinarith [ht.2.1]
  refine ⟨⟨hq, ?_, ?_⟩, ?_⟩
  · have hr := (Submodule.reflection (Submodule.span ℝ {n})ᗮ).norm_map z.2
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      neg_sub, hn, RCLike.ofReal_one, one_pow, div_one, real_inner_comm z.2, two_smul,
      ← add_smul, ← two_mul] at hr
    exact hr.trans ht.1.2.1
  · change 0 < ⟪z.2 - (2 * ⟪z.2, n⟫_ℝ) • n, n⟫_ℝ
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    linarith
  · intro y
    rw [result b table]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [unique b table z hs ht]
    · exact fun e => ⟨t, ht, e⟩

/-- At a regular point an angle strictly between zero and `π` gives an outgoing unit
velocity whose tangent component is the cosine of that angle. -/
theorem angle (q : Plane) (hq : q ∈ frontier B \ singularPoints B) (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    regular b (q, velocity b q θ) ∧ ⟪velocity b q θ, b.basis q 0⟫_ℝ = cos θ := by
  have hperp := (b.basis q).inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨⟨hq, ?_, ?_⟩, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [velocity, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hperp, Real.norm_eq_abs, sq_abs]
  · simpa [velocity, inner_add_left, real_inner_smul_left, hperp] using
      sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  · simp [velocity, inner_add_left, real_inner_smul_left, inner_eq_zero_symm.mp hperp]

/-- When the boundary has no singular points, the given arclength coordinate modulo `L`
and the tangent angle in `(0, π)` parametrize the whole outgoing section bijectively.
This applies in particular to a smooth strictly convex table; strict convexity is not needed. -/
theorem cylinder {L : ℝ} (a : Arclength b L) (hsmooth : singularPoints B = ∅) :
    BijOn (fun z : AddCircle L × ℝ => (a.q z.1, velocity b (a.q z.1) z.2))
      (univ ×ˢ Ioo 0 π) {z | regular b z} := by
  have reg (s) : a.q s ∈ frontier B \ singularPoints B :=
    ⟨a.bijective.mapsTo (mem_univ s), by simp [hsmooth]⟩
  refine ⟨fun z hz => (angle b _ (reg _) _ hz.2).1, ?_, ?_⟩
  · rintro ⟨s, θ⟩ hs ⟨r, φ⟩ hr eq
    obtain ⟨e, f⟩ := Prod.mk.inj eq
    have sr : s = r := a.bijective.injOn (mem_univ _) (mem_univ _) e
    subst r
    change velocity b (a.q s) θ = velocity b (a.q s) φ at f
    have h := (angle b _ (reg s) _ hs.2).2
    rw [f, (angle b _ (reg s) _ hr.2).2] at h
    exact Prod.ext rfl (injOn_cos (Ioo_subset_Icc_self hs.2) (Ioo_subset_Icc_self hr.2) h.symm)
  · rintro ⟨q, v⟩ ⟨hq, hv, h⟩
    obtain ⟨s, _, hs⟩ := a.bijective.surjOn hq.1
    change a.q s = q at hs
    subst q
    let x := ⟪v, b.basis (a.q s) 0⟫_ℝ
    let y := ⟪v, b.basis (a.q s) 1⟫_ℝ
    have hy : 0 < y := h
    have hv' : ‖v‖ = 1 := hv
    have sq : x ^ 2 + y ^ 2 = 1 := by
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hv', x, y] using
        (b.basis (a.q s)).sum_sq_norm_inner_left v
    have lo : -1 < x := by nlinarith
    have hi : x < 1 := by nlinarith
    refine ⟨(s, arccos x), ⟨mem_univ _, arccos_pos.mpr hi, arccos_lt_pi.mpr lo⟩, ?_⟩
    change (a.q s, velocity b (a.q s) (arccos x)) = (a.q s, v)
    rw [velocity, cos_arccos lo.le hi.le, sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith,
      sqrt_sq hy.le]
    exact Prod.ext rfl (by simpa [Fin.sum_univ_two, real_inner_comm v, x, y] using
      (b.basis (a.q s)).sum_repr' v)

end BoundaryMap
