/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussFiveFactors
open Polynomial
noncomputable section
public abbrev R := ZMod (241^6)
public def F {A : Type*} [CommRing A] (x : A) := x^5-20*x^4-86*x^3-98*x^2+80*x+3
public def f : R[X] := F X
/-- The complete lifts, in order of their least residues modulo 241. -/
public def r : Fin 5 → R := ![182619324948980,113953945425346,83166101935904,24036768024583,
    184015642101530]
/-- Inverse derivatives at the five roots. -/
public def w : Fin 5 → R := ![78284310818010,173965171364766,157835525142041,132894469633338,
    44812305478168]
private def red : R →+* ZMod 241 := ZMod.castHom (by decide : 241 ∣ 241^6) _
private lemma unit {x : R} (h : red x ≠ 0) : IsUnit x := by
  rw [←ZMod.natCast_zmod_val x] at h ⊢; rw [map_natCast] at h
  have p : Nat.Prime 241 := by decide +kernel
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=x.val) p (by decide : 0<6)).mpr
    (fun k => h ((ZMod.natCast_eq_zero_iff x.val 241).mpr k))
private def diff {A : Type*} [CommRing A] (x y : A) :=
  x^4+x^3*y+x^2*y^2+x*y^3+y^4-20*(x^3+x^2*y+x*y^2+y^3)-86*(x^2+x*y+y^2)-98*(x+y)+80
private lemma values : ∀ i : Fin 5,F (r i)=0 := by decide +kernel
private lemma roots (x : R) : F x=0 ↔ ∃ i,x=r i := by
  constructor
  · intro fx
    have z := congrArg red fx; simp only [F,map_zero,map_pow,map_sub,map_add,map_mul,map_ofNat] at z
    have base : ∀ a : ZMod 241,F a=0 → ∃ i : Fin 5,a=red (r i) := by decide +kernel
    obtain ⟨i,hi⟩ := base _ z; refine ⟨i,sub_eq_zero.mp ?_⟩
    have e : red (diff x (r i))=diff (red (r i)) (red (r i)) := by simp [diff,hi,map_ofNat]
    have d : ∀ j : Fin 5,diff (red (r j)) (red (r j))≠0 := by decide +kernel
    apply (unit (e ▸ d i)).mul_left_eq_zero.mp
    calc
      _ = F x-F (r i) := by unfold diff F; ring
      _ = 0 := by rw [fx,values,sub_self]
  · rintro ⟨i,rfl⟩; exact values i
private lemma vanish (x : R) : f.eval x=F x := by simp [f,F]
private lemma prodDvd (p : R[X])
    (h : ∀ i, p.eval (r i) = 0) : (∏ i : Fin 5, (X - C (r i))) ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne; apply isCoprime_X_sub_C_of_isUnit_sub; apply unit
    rw [map_sub]; apply sub_ne_zero.mpr
    exact (by decide +kernel : ∀ i j : Fin 5,i≠j → red (r i)≠red (r j)) i j ne
  · exact fun i _ => dvd_iff_isRoot.mpr (h i)
private lemma factor : f=(∏ i : Fin 5, (X-C (r i))) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..)
  · unfold f F; monicity!
  · apply prodDvd; intro i; rw [vanish,values]
  · let nontriv : Nontrivial R := ⟨0,1,by decide +kernel⟩
    have deg : f.natDegree=5 := by unfold f F; compute_degree!
    rw [deg,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    exact le_rfl
/-- Polynomial taking value one at rᵢ and zero at the other four roots. -/
public def E (i : Fin 5) : R[X] := C (w i)*(∏ j ∈ Finset.univ.erase i, (X-C (r j)))
private lemma delta (i j : Fin 5) : (E i).eval (r j)=if i=j then 1 else 0 := by
  simp only [E,eval_mul,eval_C,eval_prod,eval_sub,eval_X]; revert i j; decide +kernel
public def interpol (b : Fin 5 → R) : R[X] := ∑ i,C (b i)*E i
private lemma hit (b : Fin 5 → R) (j : Fin 5) : (interpol b).eval (r j)=b j := by
  simp [interpol,eval_finsetSum,delta,mul_ite]
private def atRoot (i : Fin 5) : AdjoinRoot f →ₐ[R] R :=
  AdjoinRoot.liftAlgHom f (AlgHom.id R R) (r i) (by change f.eval (r i)=0; rw [vanish,values])
private def ev : AdjoinRoot f →ₐ[R] (Fin 5 → R) := AlgHom.pi atRoot
private lemma evalMk (p : R[X]) (i : Fin 5) : ev (AdjoinRoot.mk f p) i=p.eval (r i) :=
  rfl
private lemma inj : Function.Injective ev := by
  intro x y e; apply sub_eq_zero.mp
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (x-y)
  rw [←hp]; apply AdjoinRoot.mk_eq_zero.mpr; rw [factor]; apply prodDvd
  intro i; rw [←evalMk,hp,map_sub,e,sub_self]; rfl
/-- Evaluation at the five roots as an equivalence of algebras. -/
public def split : AdjoinRoot f ≃ₐ[R] (Fin 5 → R) := AlgEquiv.ofBijective ev ⟨inj,fun b =>
  ⟨AdjoinRoot.mk f (interpol b),funext fun i => (evalMk _ _).trans (hit b i)⟩⟩
end
end GaussFiveFactors
open GaussFiveFactors Polynomial

/-- **Five evaluation factors for a quintic modulo the sixth power of 241.**
Let R=ℤ/(241⁶), where 241⁶=195930594145441, and f=X⁵−20X⁴−86X³−98X²+80X+3. In order of
residues 2,3,4,5,6 modulo 241, the five roots in R are 182619324948980, 113953945425346,
83166101935904, 24036768024583 and 184015642101530. Each reduction is simple, so no second
root of the same residue is possible. The five base-241 expansions, starting at the units,
are (2,191,160,12,151,224), (3,238,16,29,40,140), (4,192,221,114,71,102), (5,65,17,91,136,29)
and (6,37,65,234,82,226).

Evaluation identifies R[X]/(f) with R⁵. The inverse sends b to the class of the polynomial
∑ᵢ bᵢwᵢ∏ⱼ≠ᵢ(X−rⱼ), where wᵢ=1/f′(rᵢ) equals respectively 78284310818010, 173965171364766,
157835525142041, 132894469633338 and 44812305478168. Unit differences between roots,
not a field assumption on R, give the five relatively prime factors.

Source: F. Lemmermeyer, *Gauss and p-adic numbers*,
[§2, pp. 6–7](https://arxiv.org/pdf/2510.11559#page=6). The lifts and evaluation algebra are computed modulo 241⁶. -/
public theorem five_evaluation_factors_for_a_quintic_modulo_the_sixth_power_of_241 :
    (∀ x : R,F x=0 ↔ ∃ i,x=r i) ∧ f=(∏ i : Fin 5, (X-C (r i))) ∧
    (∀ (p : R[X]) i,split (AdjoinRoot.mk f p) i=p.eval (r i)) ∧
    (∀ b,split.symm b=AdjoinRoot.mk f (interpol b)) ∧
    (∀ i : Fin 5,w i*(5*r i^4-80*r i^3-258*r i^2-196*r i+80)=1) := by
  refine ⟨roots,factor,evalMk,?_,by decide +kernel⟩; intro b; apply split.injective
  rw [AlgEquiv.apply_symm_apply]; exact funext fun i => (hit b i).symm
end MetaMathlibExt
