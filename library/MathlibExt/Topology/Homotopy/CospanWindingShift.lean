/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.CospanTrackTransport
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # Winding detects the chosen track of a cospan -/
noncomputable section
open CategoryTheory ContinuousMap TopCat Function

namespace CospanTracks
local notation "B" => TopCat.of UnitAddCircle
local notation "mark" => (TopCat.const (0 : UnitAddCircle) : TopCat.of PUnit ⟶ B)
local notation "F" => homotopyPullback mark mark

private def loop (k : ℤ) : Path (0 : UnitAddCircle) 0 :=
  (AddCircle.zsmulLoop 1 0 k).cast (by simp) (by simp)

private def wind (p : Path (0 : UnitAddCircle) 0) : ℤ := AddCircle.windingNumber (.of (.mk p))

private lemma wind_loop (k : ℤ) : wind (loop k) = k :=
  AddCircle.windingNumber_zsmulLoop 0 k

private lemma wind_trans (p q : Path (0 : UnitAddCircle) 0) : wind
    (p.trans q) = wind q + wind p := by
  let P : FundamentalGroup UnitAddCircle 0 := .of (.mk p)
  let Q : FundamentalGroup UnitAddCircle 0 := .of (.mk q)
  have eq : CategoryTheory.End.of (Path.Homotopic.Quotient.mk (p.trans q)) = Q * P := rfl
  unfold wind AddCircle.windingNumber; rw [eq]
  rw [map_mul]; rfl

private lemma wind_symm (p : Path (0 : UnitAddCircle) 0) : wind p.symm = -wind p := by
  change ((AddCircle.windingNumberIso (0 : UnitAddCircle)) ((CategoryTheory.End.of (.mk p) :
    FundamentalGroup UnitAddCircle 0)⁻¹)).toAdd = _
  rw [map_inv]; rfl

private lemma wind_refl : wind (Path.refl 0) = 0 := by
  change ((AddCircle.windingNumberIso (0 : UnitAddCircle)) 1).toAdd = 0; rw [map_one]; rfl

private lemma wind_eq (p q : Path (0 : UnitAddCircle) 0) : wind p = wind q ↔ p.Homotopic q := by
  change ((AddCircle.windingNumberIso (0 : UnitAddCircle)) _).toAdd = ((AddCircle.windingNumberIso
    (0 : UnitAddCircle)) _).toAdd ↔ _
  constructor
  · intro h; exact Path.Homotopic.Quotient.exact (congrArg CategoryTheory.End.asHom
      ((AddCircle.windingNumberIso (0 : UnitAddCircle)).injective (congrArg
      Multiplicative.ofAdd h)))
  · intro h; exact congrArg (fun c : FundamentalGroup UnitAddCircle 0 ↦ AddCircle.windingNumber c)
      (congrArg CategoryTheory.End.of
      (show Path.Homotopic.Quotient.mk p = .mk q from Quotient.sound h))

private lemma joined_path {Z : Type*} [TopologicalSpace Z] {x y : Z}
    (p q : Path x y) : Joined p q ↔ p.Homotopic q := by
  constructor
  · rintro ⟨h⟩
    have c := continuous_induced_dom.comp h.continuous
    refine ⟨{ toFun := fun v ↦ h v.1 v.2
              continuous_toFun :=
                continuous_eval.comp
                ((c.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := fun t ↦ congrArg (fun w : Path x y ↦ w t) h.source
              map_one_left := fun t ↦ congrArg (fun w : Path x y ↦ w t) h.target
              prop' := ?_ }⟩
    rintro s t (rfl | ht)
    · exact (h s).source.trans p.source.symm
    · obtain rfl : t = 1 := ht; exact (h s).target.trans p.target.symm
  · rintro ⟨h⟩; exact ⟨⟨⟨h.eval, continuous_induced_rng.mpr h.toHomotopy.curry.continuous⟩,
      h.eval_zero, h.eval_one⟩⟩

/-- **The winding-`k` track of the constant point map into the circle.** It is the homotopy from
the constant map at `0` of the circle to itself whose track is the loop `t ↦ k t` at `0`, of
winding number `k`. -/
public def circleTrack (k : ℤ) : (mark).hom.Homotopy (mark).hom := (loop k).toHomotopyConst

/-- **The winding number of a point of the homotopy pullback.** It is the winding number of the
stored loop of `z` at `0` of the circle. -/
public def winding (z : F) : ℤ := wind (pointPaths B 0 0 z)

public theorem circleTrack_eval (k : ℤ) (x : PUnit) :
    ((circleTrack k).evalAt x).toContinuousMap = (AddCircle.zsmulLoop 1 0 k).toContinuousMap := by
  rfl

public theorem winding_eq (z : F) : winding z =
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk (pointPaths B 0 0 z))) := by rfl

public theorem winding_onto : Surjective winding :=
  fun k ↦ ⟨(pointPaths B 0 0).symm (loop k), by simp [winding, wind_loop]⟩

/-- **Winding distinguishes the components of the homotopy pullback of two circle points.**
Two points in the homotopy pullback of the two singleton maps to zero on the circle
are joined precisely when their stored loops have equal integer winding.

Source: Derived here from the path-space construction in A. Hatcher, *Algebraic Topology*, Cambridge
University Press (2002), online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)) (not read; unverified); the online edition's
date could not be verified. -/
public theorem joined_iff (z v : F) : Joined z v ↔ winding z = winding v := by
  let e := pointPaths B 0 0
  change Joined z v ↔ wind (e z) = wind (e v); rw [wind_eq, ← joined_path]
  exact ⟨fun h ↦ h.map e.continuous, fun h ↦ by simpa using h.map e.symm.continuous⟩

/-- **A winding track translates the path components of a homotopy fiber.**
For the two singleton maps selecting zero on the unit additive circle, run an integer winding
track on the left and the constant homotopy on the right. The resulting map subtracts the
integer from the winding of every stored loop. Different integers give nonhomotopic maps.

Source: Derived here to distinguish the choice of homotopy in A. Hatcher, *Algebraic Topology*,
Cambridge University Press (2002), online edition, §4.3, Exercise 12, p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)) (not read; unverified); the online edition's
date could not be verified. -/
public theorem translate (k : ℤ) (z : F) :
    winding (transport (circleTrack k) (Homotopy.refl (mark).hom) z) = winding z - k := by
  let H := circleTrack k; let K := Homotopy.refl (mark).hom
  have h : pointPaths B 0 0 (transport H K z) = (((loop k).symm.trans (pointPaths B 0 0 z)).trans
    (Path.refl 0)) := by
    rw [pointPaths_apply B 0 0 (transport H K z), pointPaths_apply B 0 0 z]
    apply Path.ext; funext t
    exact DFunLike.congr_fun (path H K z) t
  change wind (pointPaths B 0 0 (transport H K z)) = _
  rw [h, wind_trans, wind_trans, wind_refl, wind_symm, wind_loop]; unfold winding; omega

public theorem distinct {k j : ℤ} (hne : k ≠ j) :
    ¬(transport (circleTrack k) (Homotopy.refl (mark).hom)).Homotopic
      (transport (circleTrack j) (Homotopy.refl (mark).hom)) := by
  rintro ⟨H⟩; obtain ⟨z, hz⟩ := winding_onto 0
  have h := (joined_iff _ _).mp ⟨H.evalAt z⟩; rw [translate, translate] at h; omega

end CospanTracks
end
