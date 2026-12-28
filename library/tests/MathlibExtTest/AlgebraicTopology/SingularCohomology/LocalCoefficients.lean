/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.LocalCoefficients
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! # Direction of first-edge transport and degree-zero sections -/

open CategoryTheory Convexity LocalCoefficientSystem LocalCoefficientSystem.SingularCochains
open scoped Simplicial

noncomputable section

namespace LocalCochainTest

private abbrev A := ZMod 5

private def timesTwo : A ≃+ A :=
  ((Units.mulLeftLinearEquiv A A) (⟨2, 3, by decide, by decide⟩ : Aˣ)).toAddEquiv

private def frame (x : unitInterval) : A ≃+ A := if x = 0 then .refl _ else timesTwo

private abbrev L : LocalCoefficientSystem unitInterval where
  obj _ := AddCommGrpCat.of A
  map {x y} _ := AddCommGrpCat.ofHom (((frame x.as).symm.trans (frame y.as)).toAddMonoidHom)
  map_id x := by ext a; exact (frame x.as).apply_symm_apply a
  map_comp {x y z} _ _ := by
    ext a; exact congrArg (frame z.as) ((frame y.as).symm_apply_apply _).symm

private def oneCochain : Cochains L ⦋0⦌ := (coordinates L 0).symm (fun _ => (1 : A))
private abbrev edge : C(Simplex ⦋1⦌, unitInterval) :=
  ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩

-- Moving forward from 0 to 1 multiplies by 2, moving back multiplies by 3.
-- Equal coordinate values at the endpoints therefore give coboundary 3 - 1, not 2 - 1.
example : coordinates L 1 ((complex L).d 0 1 oneCochain) edge = (2 : A) := by
  let p (i : Fin 2) := PathConnectedSpace.somePath (face i (first _)) (first ⦋1⦌)
  rw [coboundary_at_first L oneCochain edge p, Fin.sum_univ_two]
  have val (s : C(Simplex ⦋0⦌, unitInterval)) : coordinates L 0 oneCochain s = (1 : A) :=
    congrFun ((coordinates L 0).apply_symm_apply _) s
  rw [val, val]
  change (-1 : ℤ) ^ (0 : Fin 2).val • frame (edge (first _))
      ((frame (edge (face 0 (first _)))).symm 1) +
    (-1 : ℤ) ^ (1 : Fin 2).val • frame (edge (first _))
      ((frame (edge (face 1 (first _)))).symm 1) = 2
  rw [first_omitted, first_retained (by decide : (1 : Fin 2) ≠ 0)]
  rw [show edge (first ⦋1⦌) = 0 from StdSimplex.homeomorphI_single_zero,
    show edge (StdSimplex.single 1) = 1 from StdSimplex.homeomorphI_single_one]
  simp only [frame, one_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, AddEquiv.refl_apply]
  change (3 : A) * 1 + -1 = 2
  decide

-- Every actual H⁰ class has compatible endpoint values, and the nonconstant pair (1,2)
-- is realized. Here the coordinates of the class, not just the abstract groups, are checked.
example : (∀ h : cohomology L 0, ((zeroIso L).hom h).val ⟨1⟩ =
    (2 : A) * ((zeroIso L).hom h).val ⟨0⟩) ∧
    ∃ h : cohomology L 0, ((zeroIso L).hom h).val ⟨0⟩ = (1 : A) ∧
      ((zeroIso L).hom h).val ⟨1⟩ = (2 : A) := by
  have tr (t : parallel L) : t.val ⟨1⟩ = (2 : A) * t.val ⟨0⟩ := by
    let q : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
    have h := t.property (Path.Homotopic.Quotient.mk q)
    change frame 1 ((frame 0).symm (t.val ⟨0⟩)) = t.val ⟨1⟩ at h
    simp only [frame, one_ne_zero, ↓reduceIte] at h
    exact h.symm
  refine ⟨fun h => tr _, ?_⟩
  let t : parallel L := ⟨fun x => frame x.as 1, fun {x y} _ =>
    congrArg (frame y.as) ((frame x.as).symm_apply_apply 1)⟩
  use (zeroIso L).inv t
  have h := ConcreteCategory.congr_hom (zeroIso L).inv_hom_id t
  change (zeroIso L).hom ((zeroIso L).inv t) = t at h
  rw [h]
  constructor
  · change frame 0 1 = (1 : A); simp [frame]
  · change frame 1 1 = (2 : A); simp only [frame, one_ne_zero, ↓reduceIte]; decide

-- Over two isolated points the two values of an H⁰ class are independent.
example : Nonempty (cohomology (constant (AddCommGrpCat.of ℤ) (X := Bool)) 0 ≅
    AddCommGrpCat.of (Bool → ℤ)) := by
  let K := constant (AddCommGrpCat.of ℤ) (X := Bool)
  let e : parallel K ≃+ (Bool → ℤ) :=
    { toFun := fun t x => t.val ⟨x⟩
      invFun := fun f => ⟨fun x => f x.as, fun {x y} g => by
        obtain ⟨p⟩ := g
        have hc := (IsLocallyConstant.iff_continuous _).mpr p.continuous
        have h : x.as = y.as := p.source.symm.trans
          ((hc.apply_eq_of_preconnectedSpace 0 1).trans p.target)
        exact congrArg f h⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact ⟨zeroIso K ≪≫ e.toAddCommGrpIso⟩

end LocalCochainTest
