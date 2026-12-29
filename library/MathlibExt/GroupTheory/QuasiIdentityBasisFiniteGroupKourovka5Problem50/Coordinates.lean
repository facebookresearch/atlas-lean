/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Alternating
public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Ambient
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Group

/-!
# Vector coordinates on a class-two group of exponent three

Correct the product by its central commutator to obtain an abelian group. Its exponent divides
three, so it is a vector space. Splitting its center gives alternating coordinates for the
original group without choosing a presentation.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted
open scoped commutatorElement

local notation "𝔽" => ZMod 3

variable {K : Type} [Group K] (hK : Models (↑ambientLaws) K)

private def corrected (x y : K) := x * y * ⁅x,y⁆

section Laws

include hK

private lemma cen (x y z : K) : Commute ⁅x,y⁆ z := (models_ambient_iff.1 hK).2 x y z

private lemma bracket_mul_left (x y z : K) : ⁅x * y, z⁆ = ⁅x,z⁆ * ⁅y,z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, ← (cen hK y z x).eq, mul_inv_cancel_right,
    (cen hK y z ⁅x,z⁆).eq]

private lemma bracket_mul_right (x y z : K) : ⁅x, y * z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x,y⁆ y, ← (cen hK x z y).eq]
  group

private lemma comm_corrected (x y : K) : corrected x y = corrected y x := by
  let c := ⁅x,y⁆
  have hc : c * c = c⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_succ, pow_zero, one_mul] using (models_ambient_iff.1 hK).1 c
  have swap : x * y = y * x * c := by
    rw [← (cen hK x y (y * x)).eq, commutatorElement_def]
    group
  change x * y * c = y * x * ⁅y,x⁆
  rw [swap, mul_assoc, hc, commutatorElement_inv]

private lemma assoc_corrected (x y z : K) :
    corrected (corrected x y) z = corrected x (corrected y z) := by
  unfold corrected
  simp only [bracket_mul_left hK, bracket_mul_right hK,
    commutatorElement_eq_one_iff_commute.mpr (cen hK x y z),
    commutatorElement_eq_one_iff_commute.mpr (cen hK y z x).symm, mul_one]
  simp only [mul_assoc]
  rw [(cen hK x y z).left_comm, (cen hK y z ⁅x,y⁆).left_comm, (cen hK y z ⁅x,z⁆).eq]

end Laws

private structure Log (hK : Models (↑ambientLaws) K) where
  val : K

private lemma log_inj : Function.Injective (@Log.val K _ hK) := by rintro ⟨x⟩ ⟨y⟩ rfl; rfl

private instance logZero : Zero (Log hK) := ⟨⟨1⟩⟩
private instance logPlus : Add (Log hK) := ⟨fun a b => ⟨corrected a.val b.val⟩⟩
private instance logNeg : Neg (Log hK) := ⟨fun a => ⟨a.val⁻¹⟩⟩

private instance logAdd : AddCommGroup (Log hK) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := log_inj hK (assoc_corrected hK _ _ _)
  add_comm a b := log_inj hK (comm_corrected hK _ _)
  zero_add a := log_inj hK (by change corrected 1 _ = _; simp [corrected])
  add_zero a := log_inj hK (by change corrected _ 1 = _; simp [corrected])
  neg_add_cancel a := log_inj hK (by
    change corrected a.val⁻¹ a.val = 1
    simp [corrected, commutatorElement_def])

private instance logModule : Module 𝔽 (Log hK) := AddCommGroup.zmodModule fun x => by
  apply log_inj hK
  rw [show 3 = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  change corrected (corrected x.val x.val) x.val = 1
  simpa [corrected, bracket_mul_left hK, pow_succ] using (models_ambient_iff.1 hK).1 x.val

private abbrev centralSpace : Submodule 𝔽 (Log hK) :=
  AddSubgroup.toZModSubmodule 3
    { carrier := {x | x.val ∈ Subgroup.center K}
      zero_mem' := (Subgroup.center K).one_mem
      add_mem' := by
        intro a b ha hb
        change a.val * b.val * ⁅a.val,b.val⁆ ∈ Subgroup.center K
        exact (Subgroup.center K).mul_mem ((Subgroup.center K).mul_mem ha hb)
          (Subgroup.mem_center_iff.mpr fun t => (cen hK _ _ t).eq.symm)
      neg_mem' := fun ha => (Subgroup.center K).inv_mem ha }

private def term (x y : Log hK) : centralSpace hK :=
  ⟨⟨⁅y.val,x.val⁆⟩, Subgroup.mem_center_iff.mpr fun t => (cen hK _ _ t).eq.symm⟩

private lemma term_add_left (x y z : Log hK) : term hK (x + y) z = term hK x z + term hK y z := by
  apply Subtype.ext
  apply log_inj hK
  change ⁅z.val,corrected x.val y.val⁆ = corrected ⁅z.val,x.val⁆ ⁅z.val,y.val⁆
  simp only [corrected, bracket_mul_right hK,
    commutatorElement_eq_one_iff_commute.mpr (cen hK _ _ _).symm, mul_one]

private lemma term_add_right (x y z : Log hK) : term hK x (y + z) = term hK x y + term hK x z := by
  apply Subtype.ext
  apply log_inj hK
  change ⁅corrected y.val z.val,x.val⁆ = corrected ⁅y.val,x.val⁆ ⁅z.val,x.val⁆
  simp only [corrected, bracket_mul_left hK,
    commutatorElement_eq_one_iff_commute.mpr (cen hK _ _ _), mul_one]

private def bil (U : Submodule 𝔽 (Log hK)) : Twist U (centralSpace hK) where
  op := AddMonoidHom.toZModLinearMap 3 (AddMonoidHom.mk'
    (fun x : U => AddMonoidHom.toZModLinearMap 3 (AddMonoidHom.mk' (fun y : U => term hK x y)
      fun a b => term_add_right hK x a b))
    (fun x y => LinearMap.ext fun z => term_add_left hK x y z))
  alt x := Subtype.ext (log_inj hK (by change ⁅x.val.val,x.val.val⁆ = 1; simp))

private lemma term_central (x : Log hK) (z : centralSpace hK) :
    term hK x z = 0 ∧ term hK z x = 0 := by
  have hc : Commute x.val z.val.val := Subgroup.mem_center_iff.mp z.property _
  exact ⟨Subtype.ext (log_inj hK (commutatorElement_eq_one_iff_commute.mpr hc.symm)),
    Subtype.ext (log_inj hK (commutatorElement_eq_one_iff_commute.mpr hc))⟩

private lemma recover (x y : Log hK) : (x + y + (term hK x y).val).val = x.val * y.val := by
  change corrected (corrected x.val y.val) ⁅y.val,x.val⁆ = _
  rw [corrected, commutatorElement_eq_one_iff_commute.mpr (cen hK _ _ _).symm, mul_one, corrected,
    ← commutatorElement_inv x.val y.val, mul_inv_cancel_right]

include hK in
/-- **Alternating coordinates for a finite group.** Every finite group of exponent dividing three
with central commutators is isomorphic to a group on two finite vector spaces over the field of
three elements with product $(v,z)(u,t)=(v+u,z+t+b(v,u))$ for an alternating bilinear map $b$. -/
public theorem exists_twist [Finite K] : ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module 𝔽 V)
    (_ : AddCommGroup W) (_ : Module 𝔽 W) (_ : Finite V) (_ : Finite W) (B : Twist V W),
    Nonempty (B.Space ≃* K) := by
  classical
  let Z := centralSpace hK
  obtain ⟨U, hU⟩ := Z.exists_isCompl
  let B := bil hK U
  let e := Submodule.prodEquivOfIsCompl U Z hU.symm
  let l : Log hK ≃ K := ⟨Log.val, Log.mk, fun _ => rfl, fun _ => rfl⟩
  have finL : Finite (Log hK) := Finite.of_injective Log.val (log_inj hK)
  refine ⟨U, Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, B, ⟨{ toEquiv := ((Twist.coords B).trans e.toEquiv).trans l, map_mul' := ?_ }⟩⟩
  rintro ⟨v, z⟩ ⟨u, t⟩
  change ((v.val + u.val) + (z.val + t.val + (term hK v u).val)).val =
    (v.val + z.val).val * (u.val + t.val).val
  rw [← recover hK, term_add_left, term_add_right, term_add_right, (term_central hK _ t).1,
    (term_central hK _ z).2, (term_central hK _ t).1, add_zero, zero_add, add_zero]
  apply congrArg Log.val
  abel

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
