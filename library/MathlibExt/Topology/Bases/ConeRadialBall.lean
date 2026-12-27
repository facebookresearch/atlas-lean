/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Bases.ConeApexCharacter
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

/-! # The radial comparison from the sphere cone to the closed ball -/
noncomputable section
open Set Filter Function Metric Topology
universe u
namespace ConeApex
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
local notation "Sph" T:arg => (sphere (0 : T) 1)
local notation "Disk" T:arg => (closedBall (0 : T) 1)
local notation "SphereCone" T:arg => TopCat.cone (TopCat.of (Sph T))
local notation "apex" T:arg => TopCat.conePoint (TopCat.of T) PUnit.unit

local instance : Nonempty (Sph E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

private def cyl : C((Sph E) × unitInterval, SphereCone E) :=
  ⟨uncurry mark, mark_quotient.continuous⟩

private def scale : C((Sph E) × unitInterval, Disk E) := ⟨fun p ↦
  ⟨(1 - (p.2 : ℝ)) • p.1.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.property.2),
      mem_sphere_zero_iff_norm.mp p.1.property, mul_one]; linarith [p.2.property.1])⟩,
  ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩

private lemma descends : FactorsThrough (scale (E := E)) cyl := by
  rintro ⟨v, s⟩ ⟨w, t⟩ eq
  rcases (mark_eq_iff v w s t).mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · apply Subtype.ext; simp [scale]

public def radial : C(SphereCone E, Disk E) :=
  (show IsQuotientMap (cyl (E := E)) from mark_quotient).lift scale descends

public theorem radial_mark (v : Sph E) (t : unitInterval) :
    (radial (mark v t)).val = (1 - (t : ℝ)) • v.val := by
  have eq := (show IsQuotientMap (cyl (E := E)) from mark_quotient).lift_comp scale descends
  exact congrArg Subtype.val (DFunLike.congr_fun eq (v, t))

public theorem radial_apex : (radial (apex (Sph E))).val = 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Sph E)); rw [← mark_top v, radial_mark]; simp

public theorem radial_norm (q : SphereCone E) : ‖(radial q).val‖ = 1 - (height (Sph E) q : ℝ) := by
  obtain ⟨⟨v, t⟩, rfl⟩ := mark_quotient.surjective q
  change ‖(radial (mark v t)).val‖ = 1 - (height _ (mark v t) : ℝ)
  rw [radial_mark, height_mark, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2),
    mem_sphere_zero_iff_norm.mp v.property, mul_one]

/-- **The radial cone map is bijective in every real normed dimension.**
For a nonzero real normed space, the radial map from the ordinary cone on its unit
sphere to its closed unit ball is bijective.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem radial_bijective : Bijective (radial (E := E)) := by
  constructor
  · intro p q eq
    obtain ⟨⟨v, s⟩, rfl⟩ := mark_quotient.surjective p
    obtain ⟨⟨w, t⟩, rfl⟩ := mark_quotient.surjective q
    change radial (mark v s) = radial (mark w t) at eq
    have normEq := congrArg (fun z : Disk E ↦ ‖z.val‖) eq
    change ‖(radial _).val‖ = ‖(radial _).val‖ at normEq
    simp only [radial_norm, height_mark] at normEq
    obtain rfl : s = t := Subtype.ext (by linarith)
    by_cases h : s = 1
    · subst s; exact (mark_top v).trans (mark_top w).symm
    · have ne : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (fun h' ↦ h (Subtype.ext h'.symm))
      have e := congrArg Subtype.val eq
      simp only [radial_mark] at e
      exact congrArg (fun a ↦ mark a s) (Subtype.ext ((smul_right_injective _ ne) e))
  · intro y
    by_cases h : y.val = 0
    · exact ⟨apex (Sph E), Subtype.ext (radial_apex.trans h.symm)⟩
    · let p := homeomorphUnitSphereProd E ⟨y.val, h⟩
      let t : unitInterval := ⟨1 - ‖y.val‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.property),
        by linarith [norm_nonneg y.val]⟩
      refine ⟨mark p.1 t, Subtype.ext ?_⟩; rw [radial_mark]
      change (1 - (1 - ‖y.val‖)) • p.1.val = _
      rw [sub_sub_cancel]
      have he := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply ⟨y.val, h⟩)
      simpa only [homeomorphUnitSphereProd_symm_apply_coe,
        homeomorphUnitSphereProd_apply_snd_coe] using he

public def polar : Disk E ≃ SphereCone E := (Equiv.ofBijective radial radial_bijective).symm

public theorem radial_polar (y : Disk E) : radial (polar y) = y :=
  (Equiv.ofBijective radial radial_bijective).apply_symm_apply y

public theorem polar_radial (z : SphereCone E) : polar (radial z) = z :=
  (Equiv.ofBijective radial radial_bijective).symm_apply_apply z

end ConeApex
end
