/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The two Galois behaviors of the pure cubic of radicand two

Modulo seven, 2 is not a cube, while 2 is a simple root of the third cyclotomic
polynomial. Thus the local cubic stays a field but acquires the missing conjugates.
Over the rationals the abstract root field embeds in the reals, which have only one
cube root of a given number.
-/

namespace MathlibExt.NumberTheory
open Polynomial AdjoinRoot

local instance sapcgInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma noCube (x : ℚ_[7]) : x^3≠2 := by
  intro h
  have le : ‖x‖≤1 := by
    have b := Padic.norm_int_le_one (p := 7) 2
    norm_num at b; rw [← h,norm_pow] at b
    by_contra! gt; nlinarith [mul_pos (sub_pos.mpr gt) (show 0<‖x‖^2+‖x‖+1 by positivity)]
  let y : ℤ_[7] := ⟨x,le⟩
  have eq : y^3=2 := Subtype.ext h
  have bad := congrArg PadicInt.toZMod eq
  rw [map_pow,map_ofNat] at bad
  exact (by decide : ∀ t : ZMod 7, t^3≠2) _ bad
private lemma third : ∃ z : ℤ_[7], PadicInt.toZMod z=2 ∧ IsPrimitiveRoot (z:ℚ_[7]) 3 := by
  let f : ℤ[X] := X^2+X+1
  have df : aeval (2:ℤ_[7]) f.derivative=5 := by
    norm_num [f,derivative_pow,aeval_def,eval₂_ofNat]
  have n5 : ‖(5:ℤ_[7])‖=1 := (PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 5)).mpr (by decide)
  have h : ‖aeval (2:ℤ_[7]) f‖ < ‖aeval (2:ℤ_[7]) f.derivative‖^2 := by
    rw [df,n5,one_pow,show aeval (2:ℤ_[7]) f=7 by norm_num [f]]
    exact (PadicInt.norm_natCast_lt_one_iff (p := 7) (n := 7)).mpr (by decide)
  obtain ⟨z,hz,dist,_,_⟩ := hensels_lemma h
  have close : ‖z-2‖<1 := by rwa [df,n5] at dist
  have modz : PadicInt.toZMod z=2 := by
    have dvd := (PadicInt.norm_lt_one_iff_dvd _).mp close
    obtain ⟨k,e⟩ := dvd; apply sub_eq_zero.mp
    have he := congrArg PadicInt.toZMod e; rw [map_sub,map_mul,map_ofNat,map_natCast] at he
    rw [ZMod.natCast_self,zero_mul] at he; exact he
  have zq : (z:ℚ_[7])^2+z+1=0 := by
    have b : z^2+z+1=0 := by simpa [f] using hz
    exact congrArg (fun t : ℤ_[7] ↦ (t:ℚ_[7])) b
  refine ⟨z,modz,IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime
    (by linear_combination ((z:ℚ_[7])-1)*zq) ?_)⟩
  intro e; have ez : z=1 := Subtype.ext e; rw [ez,map_one] at modz; contradiction

/-- **The pure cubic of radicand two is Galois over the seven-adics but not over the rationals.**
The polynomial $X^3-2$ is irreducible over both fields, so each quotient is a cubic
field. A primitive cube root of unity lifts the class of $2$ modulo seven; the local
root field is a splitting field, whereas the rational root field is not Galois.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 11,
Example 11.21, p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf>.
This is the contrast between the two root fields, not the subsequent global-base change. -/
public theorem seven_adic_pure_cubic_galois :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let f (F : Type) [Field F] : F[X] := (X^3-C (2:F))
    ∃ (h : Irreducible (f ℚ)) (k : Irreducible (f ℚ_[7])),
      letI : Fact (Irreducible (f ℚ)) := ⟨h⟩
      letI : Fact (Irreducible (f ℚ_[7])) := ⟨k⟩
      (¬IsGalois ℚ (AdjoinRoot (f ℚ))) ∧ IsGalois ℚ_[7] (AdjoinRoot (f ℚ_[7])) ∧
      (f ℚ_[7]).IsSplittingField ℚ_[7] (AdjoinRoot (f ℚ_[7])) ∧
      ∃ z : ℤ_[7], PadicInt.toZMod z=2 ∧ IsPrimitiveRoot (z:ℚ_[7]) 3 := by
  intro f
  have k : Irreducible (f ℚ_[7]) := irreducible_X_pow_sub_C_of_prime Nat.prime_three noCube
  have h : Irreducible (f ℚ) := irreducible_X_pow_sub_C_of_prime Nat.prime_three (fun x hx ↦
    noCube (x:ℚ_[7]) (by exact_mod_cast hx))
  let : Fact (Irreducible (f ℚ)) := ⟨h⟩; let : Fact (Irreducible (f ℚ_[7])) := ⟨k⟩
  obtain ⟨z,modz,hz⟩ := third
  have roots : (primitiveRoots 3 ℚ_[7]).Nonempty := ⟨z,(mem_primitiveRoots (by decide)).mpr hz⟩
  let sp : (f ℚ_[7]).IsSplittingField ℚ_[7] (AdjoinRoot (f ℚ_[7])) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C roots k
  refine ⟨h,k,?_,isGalois_of_isSplittingField_X_pow_sub_C roots k _,sp,z,modz,hz⟩
  intro gal
  let L := AdjoinRoot (f ℚ)
  let u := (2:ℝ)^(1/3:ℝ)
  have hu : u^3=2 := by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  let E : L →+* ℝ := AdjoinRoot.lift (Rat.castHom ℝ) u (by simp [f,hu])
  have sub : Subsingleton (L ≃ₐ[ℚ] L) := ⟨fun a b ↦ by
    apply AlgEquiv.coe_toAlgHom_injective; apply AdjoinRoot.algHom_ext; apply E.injective
    apply (show Odd 3 by decide).pow_injective
    have rr : (root (f ℚ))^3=(2:L) := by
      simpa [f] using root_X_pow_sub_C_pow 3 (2:ℚ)
    change (E (a (root (f ℚ))))^3=(E (b (root (f ℚ))))^3
    have A : a (2:L)=2 := map_ofNat a _
    have B : b (2:L)=2 := map_ofNat b _
    rw [← map_pow,← map_pow,← map_pow,← map_pow,rr,A,B]⟩
  let : IsGalois ℚ L := gal
  have ca : Nat.card (L ≃ₐ[ℚ] L)=Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
  rw [Nat.card_eq_one_iff_unique.mpr ⟨sub,inferInstance⟩] at ca
  have dim := Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux h.ne_zero)
  rw [Fintype.card_fin] at dim; change Module.finrank ℚ L=(f ℚ).natDegree at dim
  rw [dim] at ca; norm_num [f,natDegree_X_pow_sub_C] at ca

end MathlibExt.NumberTheory
