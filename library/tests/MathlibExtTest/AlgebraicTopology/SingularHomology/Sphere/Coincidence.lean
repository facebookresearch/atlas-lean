/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Coincidence
import Mathlib.Tactic

open CategoryTheory AlgebraicTopology AlgebraicTopology.SphereCoincidence
open scoped unitInterval

noncomputable section

-- The homotopy fixes the common endpoint on one component and actually moves on the other.
-- Halfway from 1 to i it points along the diagonal, not along either coordinate axis.
private abbrev S := Metric.sphere (0 : ℂ) 1
private def east : S := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
private def north : S := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
private def leftMap : C(Bool, S) := ContinuousMap.const _ east
private def rightMap : C(Bool, S) :=
  ⟨fun b ↦ if b then north else east, continuous_of_discreteTopology⟩
private lemma avoid (b : Bool) : rightMap b ≠ -leftMap b := by
  cases b
  · exact ne_neg_of_mem_unit_sphere ℝ east
  · intro he
    have h : Complex.I = -(1 : ℂ) := congrArg Subtype.val he
    have := congrArg Complex.re h
    norm_num at this

example :
    let H := chordHomotopyRel leftMap rightMap avoid
    (∀ t, H (t, false) = east) ∧
      ((H (⟨1 / 2, by constructor <;> norm_num⟩, true) : S) : ℂ) =
        NormedSpace.normalize (1 + Complex.I) := by
  intro H
  constructor
  · intro t; exact H.eq_fst t (x := false) rfl
  · rw [chordHomotopyRel_apply]
    change NormedSpace.normalize ((1 - 1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I) = _
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add,
      NormedSpace.normalize_smul_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]

-- In characteristic two the antipode of S⁰ and its identity have the same degree endomorphism,
-- yet one map has no fixed point. Equality of degrees does not force a coincidence.
example :
    let R := AddCommGrpCat.of (ZMod 2)
    reducedSphereDegreeEndomorphism R 0 (sphereAntipodalMap 0) =
        reducedSphereDegreeEndomorphism R 0 (𝟙 _) ∧
      ∀ x : TopCat.sphere.{0} 0, sphereAntipodalMap 0 x ≠ x := by
  intro R
  constructor
  · rw [reducedSphereDegreeEndomorphism_id]
    have h : reducedSphereDegreeEndomorphism R 0 (sphereAntipodalMap 0) = -𝟙 R :=
      sphereZeroReducedH0Iso_inv_comp_reducedAntipodal_comp_hom (C := AddCommGrpCat) R
    rw [h]; apply ConcreteCategory.hom_ext; intro a
    change -(a : ZMod 2) = a
    exact ZMod.neg_eq_self_mod_two a
  · intro x h
    exact ne_neg_of_mem_unit_sphere ℝ x.down (congrArg ULift.down h.symm)

-- The constant sphere map has both coincidences, even in dimension zero and over Z/2. Its
-- two forced points are the chosen pole and the opposite pole, not two copies of the same point.
example (n : ℕ) (q : TopCat.sphere.{0} n) :
    let f := TopCat.ofHom (ContinuousMap.const (TopCat.sphere.{0} n) q)
    ∃ x y, x ≠ y ∧ f x = x ∧ f y = sphereAntipodalMap n y ∧ x = q ∧ y = sphereAntipodalMap n q := by
  intro f
  let R := AddCommGrpCat.of (ZMod 2)
  let a := TopCat.ofHom (ContinuousMap.const (TopCat.sphere.{0} n) PUnit.unit)
  let b := TopCat.ofHom (ContinuousMap.const PUnit q)
  have hz := reducedSphereDegreeEndomorphism_eq_zero_of_factorization R n a b (f := f) rfl
    (isZero_reducedSingularHomology_of_contractible AddCommGrpCat R n PUnit)
  obtain ⟨x, y, hxy, hx, hy⟩ := fixed_and_antipodal_of_degree_zero R f hz
  refine ⟨x, y, hxy, hx, hy, hx.symm, ?_⟩
  change q = sphereAntipodalHomeo n y at hy
  rw [hy]; exact (sphereAntipodalHomeo_apply_apply n y).symm

-- On the disk the affine field x ↦ x + 2u (‖u‖ = 1) has no zeros. Its outward and inward
-- witnesses have lengths of the field exactly 3 and 1; merely finding tangent vectors fails.
private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev D := Metric.closedBall (0 : E) 1
private def shifted (u : E) : C(D, E) := ⟨fun x ↦ x.val + (2 : ℝ) • u, by fun_prop⟩

example (u : Metric.sphere (0 : E) 1) :
    ∃ x y : D, x ≠ y ∧ x.val = u.val ∧ y.val = -u.val ∧
      shifted u x = (3 : ℝ) • u.val ∧ shifted u y = u.val := by
  have hu := norm_eq_of_mem_sphere u
  have ray {x : D} {r : ℝ} (hx : ‖x.val‖ = 1) (he : shifted u x = r • x.val) :
      (2 : ℝ) • u.val = (r - 1) • x.val ∧ |r - 1| = 2 := by
    change x.val + (2 : ℝ) • u.val = r • x.val at he
    have hv : (2 : ℝ) • u.val = (r - 1) • x.val := by rw [sub_smul, one_smul, ← he]; abel
    refine ⟨hv, ?_⟩
    have := congrArg norm hv
    simpa [norm_smul, hu, hx, Real.norm_eq_abs] using this.symm
  have hn (x : D) : shifted u x ≠ 0 := by
    intro he
    have hv : x.val = -((2 : ℝ) • u.val) := add_eq_zero_iff_eq_neg.mp he
    have hx := mem_closedBall_zero_iff.mp x.prop
    rw [hv, norm_neg, norm_smul, hu] at hx; norm_num at hx
  obtain ⟨x, y, hxy, hx, hy, hf, hg⟩ := radial_boundary_values 1 (shifted u) hn
  obtain ⟨vx, mx⟩ := ray hx hf
  obtain ⟨vy, my⟩ := ray hy (hg.trans (neg_smul _ _).symm)
  have kx : ‖shifted u x‖ = 3 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp mx with hh | hh <;>
      linarith [norm_nonneg (shifted u x)]
  have ky : ‖shifted u y‖ = 1 := by
    rw [abs_of_nonpos (by linarith [norm_nonneg (shifted u y)])] at my; linarith
  rw [kx] at hf vx; rw [ky] at hg vy
  norm_num at vx vy
  have ex : x.val = u.val := vx.symm
  have ey : y.val = -u.val := by
    apply (smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0))
    change (2 : ℝ) • y.val = (2 : ℝ) • (-u.val)
    rw [smul_neg, vy, neg_neg]
  exact ⟨x, y, hxy, ex, ey, by rwa [ex] at hf, by simpa [ey] using hg⟩

end
