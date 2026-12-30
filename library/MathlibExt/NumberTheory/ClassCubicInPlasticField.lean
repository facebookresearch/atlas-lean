/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MazurClassCubic
open Polynomial Matrix
noncomputable section
public def f (R : Type*) [CommRing R] : R[X] := X^3-X-1
public def H (R : Type*) [CommRing R] : R[X] := X^3+3491750*X^2-5151296875*X+12771880859375
public def U {R : Type*} [Ring R] (z : R) := -616750-1084125*z-820750*z^2
public def V {R : Type*} [Field R] (z : R) := (-1315515781250+467159625*z+134*z^2)/1466223171875
private lemma smallIrr : Irreducible (f ℚ) := by
  have mo : (f ℤ).Monic := by unfold f; monicity!
  have mod : Irreducible (f (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (f (ZMod 2)).natDegree=3 := by unfold f; compute_degree!
      rw [deg]; decide
    · intro x; change Polynomial.eval x _≠0; simp only [f,eval_sub,eval_pow,eval_X,eval_one]
      revert x; decide +kernel
  have iz : Irreducible (f ℤ) := by
    apply mo.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    simpa [f,map_ofNat] using mod
  simpa [f,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp iz
private lemma largeIrr : Irreducible (H ℚ) := by
  have mo : (H ℤ).Monic := by unfold H; monicity!
  have mod : Irreducible (H (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (H (ZMod 2)).natDegree=3 := by unfold H; compute_degree!
      rw [deg]; decide
    · intro x; change Polynomial.eval x _≠0
      simp only [H,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat]; revert x; decide +kernel
  have iz : Irreducible (H ℤ) := by
    apply mo.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    simpa [H,map_ofNat] using mod
  simpa [H,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp iz
private lemma forward {R : Type*} [Field R] [CharZero R] (z : R) (h : z ^ 3 - z - 1 = 0) :
    (U z)^3+3491750*(U z)^2-5151296875*U z+12771880859375=0 := by
  dsimp only [U]
  linear_combination ((-1096783951416015625) + (-2341066660050781250)*z +
     (-2190899200710937500)*z^2 + (-552882284171875000)*z^3)*h
private lemma backward {R : Type*} [Field R] [CharZero R] (z : R)
    (h : z ^ 3 + 3491750 * z ^ 2 - 5151296875 * z + 12771880859375 = 0) :
      (V z) ^ 3 - V z - 1 = 0 := by
  dsimp only [V]; field_simp
  linear_combination ((-203619182870047849609375) + 29139507431737656250*z +
    16763441037500*z^2 + 2406104*z^3)*h
private lemma backF {R : Type*} [Field R] [CharZero R] (z : R)
    (h : z ^ 3 - z - 1 = 0) : V (U z) = z := by
  dsimp only [U,V]; field_simp; linear_combination (238465219125000 + 90266495375000*z)*h
private lemma backH {R : Type*} [Field R] [CharZero R] (z : R)
    (h : z ^ 3 + 3491750 * z ^ 2 - 5151296875 * z + 12771880859375 = 0) : U (V z) = z := by
  dsimp only [U,V]; field_simp; linear_combination ((-51297627217375000) + (-14737387000)*z)*h
private local instance pf : Fact (Irreducible (f ℚ)) := ⟨smallIrr⟩
private local instance pH : Fact (Irreducible (H ℚ)) := ⟨largeIrr⟩
public abbrev K := AdjoinRoot (f ℚ)
public abbrev L := AdjoinRoot (H ℚ)
public def t : K := AdjoinRoot.root _
public def j : L := AdjoinRoot.root _
private lemma ft : t^3-t-1=0 := by
  have h := AdjoinRoot.mk_self (f:=(f ℚ)); change (AdjoinRoot.mk (f ℚ)) (X^3-X-1)=0 at h
  simpa only [map_sub,map_pow,map_one,AdjoinRoot.mk_X,t] using h
private lemma Hj : j^3+3491750*j^2-5151296875*j+12771880859375=0 := by
  have h := AdjoinRoot.mk_self (f:=(H ℚ))
  change (AdjoinRoot.mk (H ℚ)) (X^3+3491750*X^2-5151296875*X+12771880859375)=0 at h
  simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,AdjoinRoot.mk_X,j] using h
private def hToF : L →ₐ[ℚ] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) (U t) (by
  simpa [H] using forward t ft)
private def fToH : K →ₐ[ℚ] L := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ L) (V j) (by
  simpa [f] using backward j Hj)
private lemma map1 : hToF j=U t := AdjoinRoot.liftAlgHom_root ..
private lemma map2 : fToH t=V j := AdjoinRoot.liftAlgHom_root ..
/-- The field identification taking the class-polynomial generator to its exact quadratic
  expression. -/
public def equiv : L ≃ₐ[ℚ] K := AlgEquiv.ofAlgHom hToF fToH (by
  apply AdjoinRoot.algHom_ext; change hToF (fToH t)=t; rw [map2]
  simpa only [V,map_div₀,map_add,map_mul,map_neg,map_ofNat,map_pow,map1] using backF t ft) (by
  apply AdjoinRoot.algHom_ext; change fToH (hToF j)=j; rw [map1]
  simpa only [U,map_sub,map_mul,map_neg,map_ofNat,map_pow,map2] using backH j Hj)
/-- Coordinates in the power basis of the smaller defining polynomial. -/
public def val (v : Fin 3 → ℤ) : K := v 0+v 1*t+v 2*t^2
public def coeff : Matrix (Fin 3) (Fin 3) ℤ := !![1, -616750, 2159971750000; 0, -1084125,
    3790489937500; 0, -820750, 2861352703125]
private lemma evalCoeff (v : Fin 3 → ℤ) : val (coeff.mulVec v)=(v 0:K)+v 1*U t+v 2*(U t)^2 := by
  dsimp [val,coeff,Matrix.mulVec,dotProduct,U]; simp only [Fin.sum_univ_three]; dsimp; push_cast
  linear_combination -(v 2:K)*(1779591187500 + 673630562500*t)*ft
private lemma dt : coeff.det= -8980616927734375 ∨ coeff.det=8980616927734375 := by
  norm_num [coeff,Matrix.det_fin_three]
private lemma index : Nat.card ((Fin 3 → ℤ) ⧸ (Matrix.toLin' coeff).range)=8980616927734375 := by
  let a := Matrix.toLin' coeff
  have inj : Function.Injective a := Matrix.mulVec_injective_of_det_ne_zero
    (by rcases dt with h|h <;> rw [h] <;> decide)
  let e := LinearEquiv.ofInjective a inj
  have h := Submodule.natAbs_det_equiv a.range e.toAddEquiv
  change (LinearMap.det a).natAbs=Nat.card ((Fin 3→ℤ) ⧸ a.range) at h
  rw [←h,LinearMap.det_toLin']; rcases dt with z|z <;> rw [z] <;> decide
public def inverseGenerator : L := V j
end
end MazurClassCubic
open MazurClassCubic Matrix

/-- **The discriminant minus twenty-three class cubic in the plastic cubic field.**
Let t³−t−1=0 and H(J)=J³+3491750J²−5151296875J+12771880859375. Both cubics are irreducible
because their reductions modulo two are irreducible. The class cubic has root
u=−616750−1084125t−820750t². Conversely,
1466223171875t=−1315515781250+467159625u+134u². These identities give inverse isomorphisms
of the rational cubic fields. Relative to 1,t,t² the lattice spanned by 1,u,u² has index
8980616927734375. Thus disc(H)=−23·8980616927734375². The powers are integral bases of the
respective power orders, not necessarily of the maximal order.

Source: Barry Mazur, *Algebraic Numbers*,
[pp. 13 and 16–17](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Algebraic-Numbers.pdf#page=13).
The statement that j at discriminant −23 satisfies H is a complex multiplication input;
the rational change of generator uses only exact algebra and selects no complex embedding. -/
public theorem the_discriminant_minus_twenty_three_class_cubic_in_the_plastic_cubic_field :
    Irreducible (f ℚ) ∧ Irreducible (H ℚ) ∧ equiv j=U t ∧ equiv.symm t=inverseGenerator ∧
    (∀ v : Fin 3→ℤ,val (coeff.mulVec v)=(v 0:K)+v 1*U t+v 2*(U t)^2) ∧
    Nat.card ((Fin 3→ℤ) ⧸ (Matrix.toLin' coeff).range)=8980616927734375 ∧
    (Cubic.mk (1:ℤ) 3491750 (-5151296875) 12771880859375).discr= -23*8980616927734375^2 :=
  ⟨smallIrr,largeIrr,map1,map2,evalCoeff,index,by decide +kernel⟩
end MetaMathlibExt
