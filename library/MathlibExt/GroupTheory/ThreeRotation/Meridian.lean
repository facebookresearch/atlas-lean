/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import MathlibExt.Topology.Sphere.SuspensionQuotient
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DegreeSuspension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Equivariant maps of the sphere of rotation axes

A map commuting with rotations about a fixed axis is determined up to homotopy by
its values at the poles. Homotope the image of a meridian relative to its endpoints,
then rotate that homotopy and descend along the quotient parametrizing the sphere.
-/

open Metric
open scoped unitInterval

noncomputable section

namespace ThreeRotation

local notation "Axis" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 : Type)
local notation "Longitude" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 : Type)

/-- Corollary of `EuclideanSpace.real_norm_sq_eq`: the squares of the three coordinates of
an axis on the unit sphere in `ℝ³` sum to one. -/
public lemma axis_sq (x : Axis) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  rw [← Fin.sum_univ_three (fun i => x.val i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
    norm_eq_of_mem_sphere, one_pow]

/-- Corollary of `EuclideanSpace.norm_sq_eq`: the squares of the two coordinates of
a longitude on the unit circle in `ℝ²` sum to one. -/
public lemma longitude_sq (u : Longitude) : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u.val
  simpa [Fin.sum_univ_two] using h.symm

private lemma axis_mem {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : x ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h, one_pow]

/-- The pole on the positive first coordinate axis. -/
@[expose] public def north : Axis :=
  ⟨!₂[1, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- Rotation around the first coordinate axis by the unit pair `u`. -/
@[expose] public def turnVec (u : Longitude) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, u.val 0 * x 1 - u.val 1 * x 2, u.val 1 * x 1 + u.val 0 * x 2]

public lemma norm_turnVec (u : Longitude) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖turnVec u x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [turnVec]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * longitude_sq u

/-- Rotation by `u` on the sphere of axes. -/
@[expose] public def turn (u : Longitude) (x : Axis) : Axis :=
  ⟨turnVec u x.val, mem_sphere_zero_iff_norm.mpr ((norm_turnVec _ _).trans
    (norm_eq_of_mem_sphere x))⟩

public lemma turn_neg (u : Longitude) (x : Axis) : turn u (-x) = -turn u x := by
  apply Subtype.ext
  change turnVec u (-x.val) = -turnVec u x.val
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turnVec] <;> ring

public lemma turn_north (u : Longitude) : turn u north = north := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn, turnVec, north]

private lemma continuous_turn : Continuous fun p : Longitude × Axis => turn p.1 p.2 := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

open AlgebraicTopology

-- The standard suspension uses the last coordinate and starts at the south pole.
private def reaxis : Axis ≃ Axis where
  toFun x := ⟨!₂[-x.val 2, x.val 0, x.val 1], axis_mem (by simp; linarith [axis_sq x])⟩
  invFun x := ⟨!₂[x.val 1, x.val 2, -x.val 0], axis_mem (by simp; linarith [axis_sq x])⟩
  left_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  right_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

private def meridian (t : I) : Axis :=
  reaxis (sphereSuspensionQuotientMap 1 (⟨!₂[1, 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩, t))

private lemma continuous_meridian : Continuous meridian := by
  have hc : Continuous reaxis := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact hc.comp ((sphereSuspensionQuotientMap 1).continuous.comp
    (continuous_const.prodMk continuous_id))

private lemma meridian_zero : meridian 0 = north := by
  rw [meridian, sphereSuspensionQuotientMap_zero]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reaxis, north, southPt, EuclideanSpace.single, Fin.last]

private lemma meridian_one : meridian 1 = -north := by
  rw [meridian, sphereSuspensionQuotientMap_one]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reaxis, north, northPt, EuclideanSpace.single, Fin.last]

private lemma turn_meridian (u : Longitude) (t : I) :
    turn u (meridian t) = reaxis (sphereSuspensionQuotientMap 1 (u, t)) := by
  let r := 2 * Real.sqrt (t.val * (1 - t.val))
  have e (v : Longitude) : (reaxis (sphereSuspensionQuotientMap 1 (v, t))).val =
      !₂[-(2 * t.val - 1), r * v.val 0, r * v.val 1] := rfl
  apply Subtype.ext
  change turnVec u (meridian t).val = _
  rw [meridian, e, e]
  simp [turnVec, mul_comm]

private lemma cover (x : Axis) : ∃ t : I, ∃ u : Longitude, turn u (meridian t) = x := by
  obtain ⟨⟨u, t⟩, h⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective (reaxis.symm x)
  exact ⟨t, u, by rw [turn_meridian, h, Equiv.apply_symm_apply]⟩

private lemma fiber {t s : I} {u v : Longitude} (h : turn u (meridian t) = turn v (meridian s)) :
    t = s ∧ (t = 0 ∨ t = 1 ∨ u = v) := by
  rw [turn_meridian, turn_meridian] at h
  exact sphereSuspensionQuotientMap_eq 1 (u, t) (v, s) (reaxis.injective h)

private def cylinder : C(I × I × Longitude, I × Axis) where
  toFun p := (p.1, turn p.2.2 (meridian p.2.1))
  continuous_toFun := continuous_fst.prodMk (continuous_turn.comp
    ((continuous_snd.comp continuous_snd).prodMk
      (continuous_meridian.comp (continuous_fst.comp continuous_snd))))

private lemma quotient_cylinder : Topology.IsQuotientMap cylinder := by
  apply cylinder.continuous.isClosedMap.isQuotientMap cylinder.continuous
  rintro ⟨a, x⟩
  obtain ⟨t, u, rfl⟩ := cover x
  exact ⟨(a, t, u), rfl⟩

private lemma meridian_homotopy (f g : C(Axis, Axis))
    (hf : ∀ u x, f (turn u x) = turn u (f x))
    (hg : ∀ u x, g (turn u x) = turn u (g x))
    (hn : f north = g north) (hs : f (-north) = g (-north)) : f.Homotopic g := by
  let p : Path (f north) (f (-north)) := {
    toFun t := f (meridian t)
    continuous_toFun := f.continuous.comp continuous_meridian
    source' := by rw [meridian_zero]
    target' := by rw [meridian_one] }
  let q : Path (f north) (f (-north)) := {
    toFun t := g (meridian t)
    continuous_toFun := g.continuous.comp continuous_meridian
    source' := by rw [meridian_zero, hn]
    target' := by rw [meridian_one, hs] }
  have : SimplyConnectedSpace Axis := simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
  let F : C(I × I × Longitude, Axis) := {
    toFun x := turn x.2.2 (H (x.1, x.2.1))
    continuous_toFun := continuous_turn.comp ((continuous_snd.comp continuous_snd).prodMk
      (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))) }
  have hF : Function.FactorsThrough F cylinder := by
    rintro ⟨a, t, u⟩ ⟨b, s, v⟩ e
    change (a, turn u (meridian t)) = (b, turn v (meridian s)) at e
    obtain ⟨rfl, he⟩ := Prod.mk.inj e
    obtain ⟨rfl, h⟩ := fiber he
    change turn u (H (a, t)) = turn v (H (a, t))
    rcases h with rfl | rfl | rfl
    · rw [H.source, ← hf, ← hf, turn_north, turn_north]
    · rw [H.target, ← hf, ← hf, turn_neg, turn_neg, turn_north, turn_north]
    · rfl
  let L := quotient_cylinder.lift F hF
  have hL (a t : I) (u : Longitude) : L (a, turn u (meridian t)) = turn u (H (a, t)) :=
    ContinuousMap.congr_fun (quotient_cylinder.lift_comp F hF) (a, t, u)
  refine ⟨{ toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    obtain ⟨t, u, rfl⟩ := cover x
    exact (hL 0 t u).trans ((congrArg (turn u) (H.toHomotopy.apply_zero t)).trans (hf u _).symm)
  · intro x
    obtain ⟨t, u, rfl⟩ := cover x
    exact (hL 1 t u).trans ((congrArg (turn u) (H.toHomotopy.apply_one t)).trans (hg u _).symm)

open AlgebraicTopology CategoryTheory in
private lemma id_not_homotopic_neg :
    ¬ (ContinuousMap.id Axis).Homotopic (⟨fun x => -x, continuous_neg⟩ : C(Axis, Axis)) := by
  rintro ⟨H⟩
  have K : TopCat.Homotopy (𝟙 (TopCat.sphere.{0} 2)) (sphereAntipodalMap 2) := {
    toFun := fun x => ULift.up (H (x.1, x.2.down))
    continuous_toFun := continuous_uliftUp.comp (H.continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
    map_zero_left := fun x => congrArg ULift.up (H.apply_zero x.down)
    map_one_left := fun x => congrArg ULift.up (H.apply_one x.down) }
  have e := reducedSphereDegreeEndomorphism_eq_of_homotopy (AddCommGrpCat.of ℤ) 2 K
  rw [reducedSphereDegreeEndomorphism_id, reducedSphereDegreeEndomorphism_sphereAntipodalMap] at e
  have k := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f (1 : ℤ)) e
  change (1 : ℤ) = (-1 : ℤ) ^ (2 + 1) • (1 : ℤ) at k
  norm_num at k

/-- Two self-maps of the two-sphere commuting with rotations about the first axis
cannot be homotopic if one fixes the poles and the other swaps them. -/
public theorem incompatible_poles {f g : C(Axis, Axis)}
    (hf : ∀ u x, f (turn u x) = turn u (f x))
    (hg : ∀ u x, g (turn u x) = turn u (g x))
    (fn : f north = north) (fs : f (-north) = -north)
    (gn : g north = -north) (gs : g (-north) = north) : ¬ f.Homotopic g := by
  intro h
  apply id_not_homotopic_neg
  let i : C(Axis, Axis) := ContinuousMap.id Axis
  let n : C(Axis, Axis) := ⟨fun x => -x, continuous_neg⟩
  exact ((meridian_homotopy i f (fun _ _ => rfl) hf fn.symm fs.symm).trans h).trans
    (meridian_homotopy g n hg (fun u x => (turn_neg u x).symm) gn (gs.trans (neg_neg _).symm))

end ThreeRotation
