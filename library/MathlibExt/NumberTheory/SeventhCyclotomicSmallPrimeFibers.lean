/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SeventhCyclotomicTower
open Polynomial NumberField Module
open scoped Matrix

private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3+X^2-2*X-1
/-- The cubic field obtained by adjoining a root of the cubic with coefficients 1, 1, −2, −1. -/
public abbrev F := AdjoinRoot (X^3+X^2-2*X-1 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) := by
  let p2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (pol ℤ) (mon ℤ)
  simp only [pol,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have hdeg : (X^3+X^2-2*X-1 : (ZMod 2)[X]).natDegree=3 := deg _
    rw [hdeg]; decide
  · intro x; simp only [IsRoot,eval_sub,eval_add,eval_mul,eval_one,eval_pow,eval_X,eval_ofNat]
    exact (by decide +kernel : ∀ z : ZMod 2,z^3+z^2-2*z-1≠0) x
@[expose] public local instance cubicIrred : Fact (Irreducible (X^3+X^2-2*X-1 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance cubicField : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3+X^2-2*X-1 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : F := AdjoinRoot.root _
private lemma cube : t^3=1+2*t-t^2 := by
  have h := AdjoinRoot.mk_self (f:=(X^3+X^2-2*X-1:ℚ[X]))
  change AdjoinRoot.mk (X^3+X^2-2*X-1:ℚ[X]) (X^3+X^2-2*X-1)=0 at h
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] at h
  change t^3+t^2-2*t-1=0 at h; linear_combination h
private lemma intT : IsIntegral ℤ t := ⟨pol ℤ,mon ℤ,by simp [pol,cube]⟩
private noncomputable def pb : PowerBasis ℚ F := AdjoinRoot.powerBasis' (mon ℚ)
private noncomputable def bas : Basis (Fin 3) ℚ F := pb.basis.reindex (finCongr (deg ℚ))
private lemma basE (i : Fin 3) : bas i=t^i.val := by
  rw [bas,Basis.reindex_apply,pb.basis_eq_pow]; rfl
private def Xv (a b c : ℚ) : Fin 3 → ℚ := ![a,b,c]
private noncomputable def val (a b c : ℚ) : F := (a:F)+b*t+c*t^2
private lemma evalE (a b c : ℚ) : bas.equivFun.symm (Xv a b c)=val a b c := by
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]; simp [basE,Xv,val,Algebra.smul_def]
private lemma coord (a b c : ℚ) : bas.equivFun (val a b c)=Xv a b c := by
  rw [←evalE,LinearEquiv.apply_symm_apply]
private lemma vt (a b c : ℚ) : val a b c*t=val c (a+2*c) (b-c) := by
  unfold val; push_cast; linear_combination (c:F)*cube
private lemma vt2 (a b c : ℚ) : val a b c*t^2=val (b-c) (2*b-c) (a-b+3*c) := by
  rw [sq t,←mul_assoc,vt,vt]; congr 1 <;> ring
private lemma mat (a b c : ℚ) : Algebra.leftMulMatrix bas (val a b c)=
    !![a,c,b-c;b,a+2*c,2*b-c;c,b-c,a-b+3*c] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basE]; change bas.equivFun (_*t^j.val) i=_
  fin_cases j <;> simp only [pow_zero,pow_one,mul_one,vt,vt2,coord] <;> fin_cases i <;> rfl
private lemma tr (a b c : ℚ) : Algebra.trace ℚ F (val a b c)=3*a-b+5*c := by
  rw [Algebra.trace_eq_matrix_trace bas,mat,Matrix.trace,Fin.sum_univ_three]
  change a+(a+2*c)+(a-b+3*c)=_; ring
private def sn {R : Type*} [CommRing R] (a b c : R) := 3*a-b+5*c
private lemma mulVal (a b c d e f : ℚ) : val a b c*val d e f=
    val (a*d+b*f+c*e-c*f) (a*e+b*d+2*(b*f+c*e)-c*f) (a*f+b*e+c*d-b*f-c*e+3*c*f) := by
  unfold val; push_cast; linear_combination ((c:F)*f*t+(b:F)*f+(c:F)*e-(c:F)*f)*cube
private abbrev O := 𝓞 F
private noncomputable def tO : O := ⟨t,intT⟩
private noncomputable def elem (a b c : ℤ) : O := a+b*tO+c*tO^2
private lemma liftE (a b c : ℤ) : (elem a b c).val=val a b c := by unfold elem val; push_cast; rfl
private lemma mulE (a b c d e f : ℤ) : elem a b c*elem d e f=
    elem (a*d+b*f+c*e-c*f) (a*e+b*d+2*(b*f+c*e)-c*f) (a*f+b*e+c*d-b*f-c*e+3*c*f) := by
  apply Subtype.ext; change (elem a b c).val*(elem d e f).val=(elem _ _ _).val
  simp only [liftE,mulVal]; push_cast; rfl
private lemma gram : Algebra.discr ℤ (fun i : Fin 3 => tO^i.val)= 49 := by
  have trO (a b c : ℤ) : Algebra.trace ℤ O (elem a b c)=sn a b c := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_trace_int,liftE,tr]; simp [sn]
  let pow3 : Fin 3 → ℤ × ℤ × ℤ := ![(1,0,0),(0,1,0),(0,0,1)]
  have e (i : Fin 3) : tO^i.val=elem (pow3 i).1 (pow3 i).2.1 (pow3 i).2.2 := by
    fin_cases i <;> simp [elem,pow3]
  have m : Algebra.traceMatrix ℤ (fun i : Fin 3 => tO^i.val)=!![3,-1,5;-1,5,-4;5,-4,13] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,e,e,mulE,trO]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [Algebra.discr_def,m]; decide +kernel
private lemma rank : Module.finrank ℚ F=3 := pb.finrank.trans (deg ℚ)
private noncomputable def ib : Basis (Fin 3) ℤ O := (RingOfIntegers.basis F).reindex
  (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis (RingOfIntegers.basis F)).symm.trans
    ((RingOfIntegers.rank F).trans rank)))
private lemma spanF : Algebra.adjoin ℤ ({tO}:Set O)=⊤ := by
  let v (i : Fin 3) := tO^i.val; let d := (ib.toMatrix v).det
  have e : (49:ℤ)=d^2*NumberField.discr F := by
    rw [←gram,←NumberField.discr_eq_discr F ib]; change Algebra.discr ℤ v=_
    conv_lhs => rw [←ib.toMatrix_map_vecMul v]
    exact Algebra.discr_of_matrix_vecMul ..
  have h := NumberField.abs_discr_gt_two (K:=F) (by rw [rank]; decide)
  have pos : 0<NumberField.discr F := by
    by_contra! n; nlinarith only [e,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) n]
  rw [abs_of_pos pos] at h
  have B : d^2<25 := by by_contra! bad; nlinarith only [e,mul_nonneg (sub_nonneg.mpr bad) pos.le,h]
  have ab : |d|<5 := (sq_lt_sq₀ (abs_nonneg d) (by decide : (0:ℤ)≤5)).mp (by simpa [sq_abs] using B)
  obtain ⟨a,b⟩ := abs_lt.mp ab
  have u : IsUnit d := by
    generalize D : NumberField.discr F=m at e; clear D
    interval_cases d <;> first | decide | omega
  have sp := ((ib.is_basis_iff_det).mpr u).2
  apply Algebra.eq_top_iff.mpr; intro x
  have hx : x∈Submodule.span ℤ (Set.range v) := sp ▸ trivial
  exact (show Submodule.span ℤ (Set.range v)≤(Algebra.adjoin ℤ ({tO}:Set O)).toSubmodule from
    Submodule.span_le.mpr fun y ⟨i,e⟩ => e ▸ (Algebra.adjoin ℤ ({tO}:Set O)).pow_mem
      (Algebra.self_mem_adjoin_singleton ℤ tO) i.val) hx
private lemma minF : minpoly ℤ tO=pol ℤ := by
  rw [←NumberField.RingOfIntegers.minpoly_coe]; change minpoly ℤ t=pol ℤ
  have h : aeval t (pol ℤ)=0 := by
    simp only [pol,map_sub,map_add,map_pow,map_ofNat,map_mul,map_one,aeval_X]
    linear_combination cube
  exact eq_of_monic_of_associated (minpoly.monic intT) (mon ℤ)
    ((minpoly.irreducible intT).associated_of_dvd irr (minpoly.isIntegrallyClosed_dvd intT h))
/-- The seventh cyclotomic field. -/
public abbrev K := CyclotomicField 7 ℚ
@[expose] public local instance cyclo : IsCyclotomicExtension {7} ℚ K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ
private abbrev B := 𝓞 K
private noncomputable def z : K := IsCyclotomicExtension.zeta 7 ℚ K
private lemma hz : IsPrimitiveRoot z 7 := IsCyclotomicExtension.zeta_spec 7 ℚ K
private noncomputable def Z : B := hz.toInteger
private lemma minZ : minpoly ℤ Z=cyclotomic 7 ℤ := by
  rw [←NumberField.RingOfIntegers.minpoly_coe]; exact (cyclotomic_eq_minpoly hz (by decide)).symm
private lemma spanZ : Algebra.adjoin ℤ ({Z}:Set B)=⊤ :=
  IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz
local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private noncomputable def phi (R : Type*) [CommRing R] : R[X] := X^6+X^5+X^4+X^3+X^2+X+1
private lemma cyc (R : Type*) [CommRing R] : cyclotomic 7 R=phi R := by
  rw [cyclotomic_prime]; simp [Finset.sum_range_succ,phi]; ring
private lemma geom : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
  have eq : aeval z (phi ℤ)=0 := by
    rw [←cyc,cyclotomic_eq_minpoly hz (by decide)]; exact minpoly.aeval ℤ z
  simpa [phi] using eq
private lemma zpow7 : Z^7=1 := hz.toInteger_isPrimitiveRoot.pow_eq_one
private lemma eqT : (z+z^6)^3+(z+z^6)^2-2*(z+z^6)-1=0 := by
  linear_combination ((1)*z^12+(-1)*z^11+(3)*z^7+(-2)*z^6+(-1)*z^4+(3)*z^2+(-1)*z^1+(-1)*z^0)*geom
private noncomputable def embed : F →+* K := AdjoinRoot.lift (Rat.castHom K) (z+z^6) (by
  change (X^3+X^2-2*X-1:ℚ[X]).eval₂ _ (z+z^6)=0; simpa using eqT)
private lemma embedT : embed t=z+z^6 := AdjoinRoot.lift_root _
private noncomputable def incl : O →+* B := NumberField.RingOfIntegers.mapRingHom embed
private lemma incT : incl tO=Z+Z^6 := Subtype.ext embedT

open Ideal NumberField.RingOfIntegers NumberField.Ideal
private noncomputable def P {R : Type*} [CommRing R] (p : ℕ) : Ideal R := span {(p:R)}
private noncomputable def J {R : Type*} [CommRing R] (x : R) (p : ℕ) (g : ℤ[X]) : Ideal R :=
  span {(p:R),aeval x g}
private noncomputable def lin (r : ℕ) : ℤ[X] := X-(r:ℤ[X])
private noncomputable def quad (r : ℕ) : ℤ[X] := X^2-(r:ℤ[X])*X+1
private noncomputable def c₁ : ℤ[X] := X^3+X+1
private noncomputable def c₂ : ℤ[X] := X^3+X^2+1
private lemma normEq {L : Type*} [Field L] [NumberField L] {I H : Ideal (𝓞 L)} (le : I ≤ H)
    (nz : H.absNorm ≠ 0) (eq : I.absNorm = H.absNorm) : I=H := by
  obtain ⟨V,e⟩ := Ideal.dvd_iff_le.mpr le; rw [e,map_mul] at eq
  have one : V.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz)
    (eq.trans (mul_one _).symm)
  rw [e,(Ideal.absNorm_eq_one_iff.mp one),Ideal.mul_top]
private lemma JP {R : Type*} [CommRing R] (x : R) (p : ℕ) (g : ℤ[X]) : P p≤J x p g :=
  Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
private lemma Jfac {L : Type*} [Field L] [NumberField L] (x : 𝓞 L) {p : ℕ} [hp : Fact p.Prime]
    (top : Algebra.adjoin ℤ ({x} : Set (𝓞 L)) = ⊤) (g : ℤ[X]) (d : ℕ)
    (hg : g.map (Int.castRingHom (ZMod p)) ∈ monicFactorsMod x p)
    (hd : (g.map (Int.castRingHom (ZMod p))).natDegree = d) :
    (J x p g).IsMaximal ∧ (J x p g).absNorm=p^d := by
  have a : ¬p∣exponent x := by rw [exponent_eq_one_iff.mpr top]; exact hp.out.not_dvd_one
  let Q := (primesOverSpanEquivMonicFactorsMod a).symm ⟨_,hg⟩
  have e : Q.val=J x p g := primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span a hg
  have pr : Q.val.IsPrime := Q.property.1
  have ov : Q.val.LiesOver (span {(p:ℤ)}) := Q.property.2
  have mx : Q.val.IsMaximal := Ideal.primesOver.isMaximal Q
  rw [←e]; refine ⟨mx,?_⟩
  rw [←Ideal.pow_inertiaDeg p Q.val,
    inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply a hg,hd]
private lemma cubicI {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (d : f.natDegree = 3)
    (h : ∀ a : ZMod p, f.eval a≠0) : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot _ h
  rw [Finset.mem_Icc,d]; decide
private lemma quadraticI {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (d : f.natDegree = 2)
    (h : ∀ a : ZMod p,f.eval a≠0) : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot _ h
  rw [Finset.mem_Icc,d]; decide
private lemma normP {L : Type*} [Field L] [NumberField L] (p : ℕ) :
    (P p : Ideal (𝓞 L)).absNorm=p^Module.finrank ℚ L := by
  rw [P,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
private lemma Jself {L : Type*} [Field L] [NumberField L] (x : 𝓞 L) (p : ℕ) :
    J x p (minpoly ℤ x)=P p := by simp [J,P,minpoly.aeval]
private lemma rankB : Module.finrank ℚ K=6 := by
  rw [IsCyclotomicExtension.Rat.finrank 7 K]; decide +kernel
private lemma evalMinF : aeval tO (pol ℤ)=0 := minF ▸ minpoly.aeval ℤ tO
private lemma evalMinB : aeval Z (phi ℤ)=0 := (minZ.trans (cyc ℤ)) ▸ minpoly.aeval ℤ Z
private lemma pjoin {R : Type*} [CommRing R] (x : R) (p : ℕ) (g : ℤ[X]) :
    J x p g=P p ⊔ span {aeval x g} := by rw [J,P,Ideal.span_insert]
private lemma mulMod {R : Type*} [CommRing R] (x : R) (p : ℕ) (f g : ℤ[X]) :
    J x p f * J x p g ≤ J x p (f*g) := by
  rw [pjoin,pjoin,pjoin,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton,map_mul]
  exact sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left))
    (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)
private lemma prodMod {R : Type*} [CommRing R] (x : R) (p : ℕ) (l : List ℤ[X]) :
    (l.map (J x p)).prod ≤ J x p l.prod := by
  induction l with
  | nil => simp [pjoin,Ideal.span_singleton_one]
  | cons a l ih => simpa only [List.map_cons,List.prod_cons] using
      (Ideal.mul_mono_right ih).trans (mulMod x p a l.prod)
private lemma sameMod {R : Type*} [CommRing R] (x : R) (p : ℕ) (f g h : ℤ[X])
    (eq : f = g + p * h) : J x p f = J x p g := by
  have inc (a b t : ℤ[X]) (e : a=b+p*t) : J x p a≤J x p b := by
    apply Ideal.span_le.mpr; rintro y (rfl|hy)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    obtain rfl : y=aeval x a := hy
    rw [e,map_add,map_mul,map_natCast]
    apply Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  exact le_antisymm (inc _ _ _ eq) (inc _ _ (-h) (by rw [eq]; ring))
private lemma prodLe {R : Type*} [CommRing R] (x : R) (p : ℕ) (f h : ℤ[X]) (l : List ℤ[X])
    (zero : aeval x f = 0) (eq : l.prod = f + p * h) : (l.map (J x p)).prod ≤ P p := by
  have b := prodMod x p l; rw [sameMod x p _ f h eq,J,zero] at b; simpa [P] using b

local instance prime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

private lemma monLin (r : ℕ) : (lin r).Monic := by
  rw [lin,←C_eq_natCast]; exact monic_X_sub_C _
private noncomputable abbrev modp (p : ℕ) (g : ℤ[X]) := g.map (Int.castRingHom (ZMod p))
private def Atom (p : ℕ) [Fact p.Prime] (g : ℤ[X]) (d : ℕ) : Prop :=
  Irreducible (modp p g) ∧ g.Monic ∧ (modp p g).natDegree=d
private lemma linearAtom (p r : ℕ) [Fact p.Prime] : Atom p (lin r) 1 := by
  have eq : modp p (lin r)=X-C (r:ZMod p) := by
    simp only [modp,lin,Polynomial.map_sub,map_X,Polynomial.map_natCast,C_eq_natCast]
  exact ⟨eq ▸ irreducible_X_sub_C _,monLin _,eq ▸ natDegree_X_sub_C _⟩
private lemma cubicAtom (p : ℕ) [Fact p.Prime]
    (no : ∀ y : ZMod p,y^3+y^2-2*y-1≠0) : Atom p (pol ℤ) 3 := by
  have eq : modp p (pol ℤ)=pol (ZMod p) := by simp [modp,pol]
  refine ⟨eq ▸ cubicI _ (deg _) ?_,mon ℤ,eq ▸ deg _⟩
  intro y
  simpa only [pol,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one] using no y
private lemma quadAtom (r : ℕ) (no : ∀ y : ZMod 13,y^2-r*y+1≠0) : Atom 13 (quad r) 2 := by
  have eq : modp 13 (quad r)=X^2-(r:(ZMod 13)[X])*X+1 := by simp [modp,quad]
  have degree : (X^2-(r:(ZMod 13)[X])*X+1).natDegree=2 := by compute_degree!
  refine ⟨eq ▸ quadraticI _ degree ?_,?_,eq ▸ degree⟩
  · intro y; simpa using no y
  · unfold quad; apply monic_of_natDegree_le_of_coeff_eq_one 2 <;> compute_degree!
private lemma atom1 : Atom 2 c₁ 3 := by
  have eq : modp 2 c₁=X^3+X+1 := by simp [modp,c₁]
  have degree : (X^3+X+1 : (ZMod 2)[X]).natDegree=3 := by compute_degree!
  refine ⟨eq ▸ cubicI _ degree ?_,?_,eq ▸ degree⟩
  · intro y; simp only [eval_add,eval_pow,eval_X,eval_one]
    exact (by decide +kernel : ∀ y : ZMod 2,y^3+y+1≠0) y
  · unfold c₁; apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
private lemma atom2 : Atom 2 c₂ 3 := by
  have eq : modp 2 c₂=X^3+X^2+1 := by simp [modp,c₂]
  have degree : (X^3+X^2+1 : (ZMod 2)[X]).natDegree=3 := by compute_degree!
  refine ⟨eq ▸ cubicI _ degree ?_,?_,eq ▸ degree⟩
  · intro y; simp only [eval_add,eval_pow,eval_X,eval_one]
    exact (by decide +kernel : ∀ y : ZMod 2,y^3+y^2+1≠0) y
  · unfold c₂; apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
private lemma item {L : Type*} [Field L] [NumberField L] (x : 𝓞 L) {p : ℕ} [Fact p.Prime]
    (top : Algebra.adjoin ℤ ({x} : Set (𝓞 L)) = ⊤) {g f t : ℤ[X]} {l : List ℤ[X]} {d : ℕ}
    (atg : Atom p g d) (mem : g ∈ l) (eq : l.prod = f + p * t) (e : f = minpoly ℤ x) :
    (J x p g).IsMaximal ∧ (J x p g).absNorm=p^d := by
  apply Jfac x top g d _ atg.2.2; apply mem_monicFactorsMod_iff.mpr
  refine ⟨atg.1,atg.2.1.map _,?_⟩
  have dv := Polynomial.map_dvd (Int.castRingHom (ZMod p)) (List.dvd_prod mem)
  rw [eq,e] at dv; simpa using dv
private lemma inertA (p : ℕ) [Fact p.Prime] (no : ∀ y : ZMod p,y^3+y^2-2*y-1≠0) :
    (P p : Ideal O).IsMaximal ∧ (P p : Ideal O).absNorm=p^3 := by
  have h := item tO spanF (cubicAtom p no) (show pol ℤ∈[pol ℤ] by simp)
    (t:=0) (by simp) minF.symm
  rwa [←minF,Jself] at h
private lemma a7poly :
    ([lin 2,lin 2,lin 2] : List ℤ[X]).prod=(pol ℤ)+(7:ℤ[X])*(-(X^2-2*X+1)) := by
  simp only [List.prod_cons,List.prod_nil,lin,pol]; norm_num; ring
private lemma a7_2 : (J tO 7 (lin 2)).IsMaximal ∧ (J tO 7 (lin 2)).absNorm=7 :=
  item tO spanF (linearAtom 7 2) (by simp) a7poly (minF).symm
private lemma a7prod : ([lin 2,lin 2,lin 2].map (J tO 7)).prod=P 7 := by
  apply normEq (prodLe tO 7 (pol ℤ) _ _ evalMinF a7poly)
  · rw [normP,rank]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rank,a7_2.2]; decide
private lemma a13poly :
    ([lin 7,lin 8,lin 10] : List ℤ[X]).prod=(pol ℤ)+(13:ℤ[X])*(-(2*X^2-16*X+43)) := by
  simp only [List.prod_cons,List.prod_nil,lin,pol]; norm_num; ring
private lemma a13_7 : (J tO 13 (lin 7)).IsMaximal ∧ (J tO 13 (lin 7)).absNorm=13 :=
  item tO spanF (linearAtom 13 7) (by simp) a13poly (minF).symm
private lemma a13_8 : (J tO 13 (lin 8)).IsMaximal ∧ (J tO 13 (lin 8)).absNorm=13 :=
  item tO spanF (linearAtom 13 8) (by simp) a13poly (minF).symm
private lemma a13_10 : (J tO 13 (lin 10)).IsMaximal ∧ (J tO 13 (lin 10)).absNorm=13 :=
  item tO spanF (linearAtom 13 10) (by simp) a13poly (minF).symm
private lemma a13prod : ([lin 7,lin 8,lin 10].map (J tO 13)).prod=P 13 := by
  apply normEq (prodLe tO 13 (pol ℤ) _ _ evalMinF a13poly)
  · rw [normP,rank]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rank,a13_7.2,a13_8.2,a13_10.2]; decide
private lemma a29poly :
    ([lin 3,lin 7,lin 18] : List ℤ[X]).prod=(pol ℤ)+(29:ℤ[X])*(-(X^2-7*X+13)) := by
  simp only [List.prod_cons,List.prod_nil,lin,pol]; norm_num; ring
private lemma a29_3 : (J tO 29 (lin 3)).IsMaximal ∧ (J tO 29 (lin 3)).absNorm=29 :=
  item tO spanF (linearAtom 29 3) (by simp) a29poly (minF).symm
private lemma a29_7 : (J tO 29 (lin 7)).IsMaximal ∧ (J tO 29 (lin 7)).absNorm=29 :=
  item tO spanF (linearAtom 29 7) (by simp) a29poly (minF).symm
private lemma a29_18 : (J tO 29 (lin 18)).IsMaximal ∧ (J tO 29 (lin 18)).absNorm=29 :=
  item tO spanF (linearAtom 29 18) (by simp) a29poly (minF).symm
private lemma a29prod : ([lin 3,lin 7,lin 18].map (J tO 29)).prod=P 29 := by
  apply normEq (prodLe tO 29 (pol ℤ) _ _ evalMinF a29poly)
  · rw [normP,rank]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rank,a29_3.2,a29_7.2,a29_18.2]; decide
private lemma b2poly :
    ([c₁,c₂] : List ℤ[X]).prod=
      (phi ℤ)+(2:ℤ[X])*(-(-X^3)) := by
  simp only [List.prod_cons,List.prod_nil,phi,c₁,c₂]; norm_num; ring
private lemma b2_c1 : (J Z 2 (c₁)).IsMaximal ∧ (J Z 2 (c₁)).absNorm=8 :=
  item Z spanZ atom1 (by simp) b2poly (minZ.trans (cyc ℤ)).symm
private lemma b2_c2 : (J Z 2 (c₂)).IsMaximal ∧ (J Z 2 (c₂)).absNorm=8 :=
  item Z spanZ atom2 (by simp) b2poly (minZ.trans (cyc ℤ)).symm
private lemma b2prod : ([c₁,c₂].map (J Z 2)).prod=P 2 := by
  apply normEq (prodLe Z 2 (phi ℤ) _ _ evalMinB b2poly)
  · rw [normP,rankB]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rankB,b2_c1.2,b2_c2.2]; decide
private lemma b7poly :
    ([lin 1,lin 1,lin 1,lin 1,lin 1,lin 1] : List ℤ[X]).prod=
      (phi ℤ)+(7:ℤ[X])*(-(X^5-2*X^4+3*X^3-2*X^2+X)) := by
  simp only [List.prod_cons,List.prod_nil,lin,phi]; norm_num; ring
private lemma b7_1 : (J Z 7 (lin 1)).IsMaximal ∧ (J Z 7 (lin 1)).absNorm=7 :=
  item Z spanZ (linearAtom 7 1) (by simp) b7poly (minZ.trans (cyc ℤ)).symm
private lemma b7prod : ([lin 1,lin 1,lin 1,lin 1,lin 1,lin 1].map (J Z 7)).prod=P 7 := by
  apply normEq (prodLe Z 7 (phi ℤ) _ _ evalMinB b7poly)
  · rw [normP,rankB]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rankB,b7_1.2]; decide
private lemma b13poly :
    ([quad 7,quad 8,quad 10] : List ℤ[X]).prod=
      (phi ℤ)+(13:ℤ[X])*(-(2*X^5-16*X^4+47*X^3-16*X^2+2*X)) := by
  simp only [List.prod_cons,List.prod_nil,phi,quad]; norm_num; ring
private lemma b13_Q7 : (J Z 13 (quad 7)).IsMaximal ∧ (J Z 13 (quad 7)).absNorm=169 :=
  item Z spanZ (quadAtom 7 (by decide +kernel)) (by simp) b13poly (minZ.trans (cyc ℤ)).symm
private lemma b13_Q8 : (J Z 13 (quad 8)).IsMaximal ∧ (J Z 13 (quad 8)).absNorm=169 :=
  item Z spanZ (quadAtom 8 (by decide +kernel)) (by simp) b13poly (minZ.trans (cyc ℤ)).symm
private lemma b13_Q10 : (J Z 13 (quad 10)).IsMaximal ∧ (J Z 13 (quad 10)).absNorm=169 :=
  item Z spanZ (quadAtom 10 (by decide +kernel)) (by simp) b13poly (minZ.trans (cyc ℤ)).symm
private lemma b13prod : ([quad 7,quad 8,quad 10].map (J Z 13)).prod=P 13 := by
  apply normEq (prodLe Z 13 (phi ℤ) _ _ evalMinB b13poly)
  · rw [normP,rankB]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rankB,b13_Q7.2,b13_Q8.2,b13_Q10.2]; decide
private lemma b29poly :
    ([lin 7,lin 16,lin 20,lin 23,lin 24,lin 25] : List ℤ[X]).prod=
      (phi ℤ)+(29:ℤ[X])*(-(4*X^5-186*X^4+4534*X^3-60087*X^2+405589*X-1065931)) := by
  simp only [List.prod_cons,List.prod_nil,lin,phi]; norm_num; ring
private lemma b29_7 : (J Z 29 (lin 7)).IsMaximal ∧ (J Z 29 (lin 7)).absNorm=29 :=
  item Z spanZ (linearAtom 29 7) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29_16 : (J Z 29 (lin 16)).IsMaximal ∧ (J Z 29 (lin 16)).absNorm=29 :=
  item Z spanZ (linearAtom 29 16) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29_20 : (J Z 29 (lin 20)).IsMaximal ∧ (J Z 29 (lin 20)).absNorm=29 :=
  item Z spanZ (linearAtom 29 20) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29_23 : (J Z 29 (lin 23)).IsMaximal ∧ (J Z 29 (lin 23)).absNorm=29 :=
  item Z spanZ (linearAtom 29 23) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29_24 : (J Z 29 (lin 24)).IsMaximal ∧ (J Z 29 (lin 24)).absNorm=29 :=
  item Z spanZ (linearAtom 29 24) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29_25 : (J Z 29 (lin 25)).IsMaximal ∧ (J Z 29 (lin 25)).absNorm=29 :=
  item Z spanZ (linearAtom 29 25) (by simp) b29poly (minZ.trans (cyc ℤ)).symm
private lemma b29prod : ([lin 7,lin 16,lin 20,lin 23,lin 24,lin 25].map (J Z 29)).prod=P 29 := by
  apply normEq (prodLe Z 29 (phi ℤ) _ _ evalMinB b29poly)
  · rw [normP,rankB]; decide
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,map_one,
      normP,rankB,b29_7.2,b29_16.2,b29_20.2,b29_23.2,b29_24.2,b29_25.2]; decide

private lemma rational {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (I : Ideal R) (pr : I.IsPrime) (h : (p : R) ∈ I) : I.LiesOver (P p : Ideal ℤ) := by
  rw [Ideal.liesOver_iff]; apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le
  · exact (pr.comap (algebraMap ℤ R)).ne_top
  · apply (span_singleton_le_iff_mem _).mpr; simpa [Ideal.under] using h
private lemma bnorm {p : ℕ} [Fact p.Prime] (np : ¬p∣7) (I : Ideal B) (pr : I.IsPrime)
    (h : (p : B) ∈ I) : I.absNorm = p ^ orderOf (p : ZMod 7) := by
  have ov : I.LiesOver (Ideal.span {(p:ℤ)}) := rational I pr h
  rw [←Ideal.pow_inertiaDeg p I,IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K I np]
private lemma degOrder (a : ZMod 7) (d : ℕ) (hd : 0 < d) (full : a ^ d = 1)
    (none : ∀ i : Fin d, 0 < (i : ℕ) → a ^ (i : ℕ) ≠ 1) : orderOf a=d := by
  apply (orderOf_eq_iff hd).mpr; exact ⟨full,fun i hi => none ⟨i,hi⟩⟩
private lemma b3 : (P 3 : Ideal B).IsMaximal ∧ (P 3 : Ideal B).absNorm=729 := by
  have n : (P 3 : Ideal B).absNorm=729 := by rw [normP,rankB]; decide
  obtain ⟨I,h,le⟩ := Ideal.exists_le_maximal (P 3 : Ideal B) (by
    intro e; rw [e,Ideal.absNorm_top] at n; contradiction)
  have e := bnorm (p:=3) (by decide) I h.isPrime ((span_singleton_le_iff_mem _).mp le)
  rw [degOrder ((3:ℕ):ZMod 7) 6 (by decide) (by decide +kernel) (by decide +kernel)] at e
  exact ⟨normEq le (by rw [e]; decide) (n.trans e.symm) ▸ h,n⟩
private lemma chooseSmall {L : Type*} [Field L] [NumberField L] (I : Ideal (𝓞 L))
    (pr : I.IsPrime) (nz : I ≠ ⊥) (b : I.absNorm ≤ 30) :
    ∃ p : ℕ,p.Prime ∧ p≤30 ∧ (p:𝓞 L)∈I := by
  have mx := pr.isMaximal nz
  obtain ⟨p,n,hn,hm,hp,eq⟩ := I.exists_prime_and_absNorm_eq_pow
  exact ⟨p,hp,(Nat.le_self_pow hn.ne' _).trans (eq ▸ b),hm⟩
private lemma primeList {R : Type*} [CommRing R] (I : Ideal R) (pr : I.IsPrime)
    (l : List (Ideal R)) (h : l.prod ≤ I) (mx : ∀ Q ∈ l, Q.IsMaximal) : I ∈ l := by
  induction l with
  | nil => exact False.elim (pr.ne_top (top_unique (by simpa using h)))
  | cons a l ih =>
    rw [List.prod_cons] at h; rcases pr.mul_le.mp h with le|le
    · exact List.mem_cons.mpr (Or.inl ((mx a (by simp)).eq_of_le pr.ne_top le).symm)
    · exact List.mem_cons_of_mem _ (ih le (fun _ e => mx _ (List.mem_cons_of_mem _ e)))
private noncomputable abbrev lineA (p r : ℕ) := J tO p (lin r)
private noncomputable abbrev lineB (p r : ℕ) := J Z p (lin r)
private noncomputable def smallA : List (Ideal O) :=
  [P 2,P 3,lineA 7 2,lineA 13 7,lineA 13 8,lineA 13 10,lineA 29 3,lineA 29 7,lineA 29 18]
private noncomputable def smallB : List (Ideal B) :=
  [J Z 2 c₁,J Z 2 c₂,lineB 7 1,lineB 29 7,lineB 29 16,lineB 29 20,
    lineB 29 23,lineB 29 24,lineB 29 25]
private lemma ps {p : ℕ} (hp : p.Prime) (b : p ≤ 30) :
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 := by
  interval_cases p <;> first | decide | contradiction
private lemma a7mem (I : Ideal O) (pr : I.IsPrime) (h : (7 : O) ∈ I) :
    I∈[lin 2,lin 2,lin 2].map (J tO 7) := by
  apply primeList I pr _ (a7prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> first
  | exact a7_2.1
private lemma a13mem (I : Ideal O) (pr : I.IsPrime) (h : (13 : O) ∈ I) :
    I∈[lin 7,lin 8,lin 10].map (J tO 13) := by
  apply primeList I pr _ (a13prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> first
  | exact a13_7.1
  | exact a13_8.1
  | exact a13_10.1
private lemma a29mem (I : Ideal O) (pr : I.IsPrime) (h : (29 : O) ∈ I) :
    I∈[lin 3,lin 7,lin 18].map (J tO 29) := by
  apply primeList I pr _ (a29prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> first
  | exact a29_3.1
  | exact a29_7.1
  | exact a29_18.1
private lemma classifyA (I : Ideal O) (pr : I.IsPrime) (nz : I ≠ ⊥) (b : I.absNorm ≤ 30) :
    I∈smallA := by
  obtain ⟨p,hp,bound,h⟩ := chooseSmall I pr nz b
  rcases ps hp bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have H := inertA 2 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e]; simp [smallA]
  · have H := inertA 3 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e]; simp [smallA]
  · have H := inertA 5 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e,H.2] at b; contradiction
  · have mem := a7mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallA,lineA,List.mem_cons,List.not_mem_nil,or_false]; tauto
  · have H := inertA 11 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e,H.2] at b; contradiction
  · have mem := a13mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallA,lineA,List.mem_cons,List.not_mem_nil,or_false]; tauto
  · have H := inertA 17 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e,H.2] at b; contradiction
  · have H := inertA 19 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e,H.2] at b; contradiction
  · have H := inertA 23 (by decide +kernel)
    have e := H.1.eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr h)
    rw [←e,H.2] at b; contradiction
  · have mem := a29mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallA,lineA,List.mem_cons,List.not_mem_nil,or_false]; tauto
private lemma b2mem (I : Ideal B) (pr : I.IsPrime) (h : (2 : B) ∈ I) :
    I∈[c₁,c₂].map (J Z 2) := by
  apply primeList I pr _ (b2prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> first
  | exact b2_c1.1
  | exact b2_c2.1
private lemma b7mem (I : Ideal B) (pr : I.IsPrime) (h : (7 : B) ∈ I) :
    I∈[lin 1,lin 1,lin 1,lin 1,lin 1,lin 1].map (J Z 7) := by
  apply primeList I pr _ (b7prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first
  | exact b7_1.1
private lemma b29mem (I : Ideal B) (pr : I.IsPrime) (h : (29 : B) ∈ I) :
    I∈[lin 7,lin 16,lin 20,lin 23,lin 24,lin 25].map (J Z 29) := by
  apply primeList I pr _ (b29prod.le.trans ((span_singleton_le_iff_mem _).mpr h))
  intro Q mem; simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first
  | exact b29_7.1
  | exact b29_16.1
  | exact b29_20.1
  | exact b29_23.1
  | exact b29_24.1
  | exact b29_25.1
private lemma classifyB (I : Ideal B) (pr : I.IsPrime) (nz : I ≠ ⊥) (b : I.absNorm ≤ 30) :
    I∈smallB := by
  obtain ⟨p,hp,bound,h⟩ := chooseSmall I pr nz b
  rcases ps hp bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have mem := b2mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallB,lineB,List.mem_cons,List.not_mem_nil,or_false]; tauto
  · have e := bnorm (p:=3) (by decide) I pr h
    rw [e,degOrder ((3:ℕ):ZMod 7) 6 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have e := bnorm (p:=5) (by decide) I pr h
    rw [e,degOrder ((5:ℕ):ZMod 7) 6 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have mem := b7mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallB,lineB,List.mem_cons,List.not_mem_nil,or_false]; tauto
  · have e := bnorm (p:=11) (by decide) I pr h
    rw [e,degOrder ((11:ℕ):ZMod 7) 3 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have e := bnorm (p:=13) (by decide) I pr h
    rw [e,degOrder ((13:ℕ):ZMod 7) 2 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have e := bnorm (p:=17) (by decide) I pr h
    rw [e,degOrder ((17:ℕ):ZMod 7) 6 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have e := bnorm (p:=19) (by decide) I pr h
    rw [e,degOrder ((19:ℕ):ZMod 7) 6 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have e := bnorm (p:=23) (by decide) I pr h
    rw [e,degOrder ((23:ℕ):ZMod 7) 3 (by decide) (by decide +kernel) (by decide +kernel)] at b
    contradiction
  · have mem := b29mem I pr h
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [smallB,lineB,List.mem_cons,List.not_mem_nil,or_false]; tauto

private lemma zunit : IsUnit Z := ⟨⟨Z,Z^6,by rw [←pow_succ',zpow7],by rw [←pow_succ,zpow7]⟩,rfl⟩
private lemma pairMap (p r : ℕ) : (lineA p r).map incl=J Z p (quad r) := by
  have e : (Z+Z^6-r)*Z=Z^2-r*Z+1 := by linear_combination zpow7
  have eq : span {Z+Z^6-r}=span {Z^2-r*Z+1} := by
    rw [←e,Ideal.span_singleton_mul_right_unit zunit]
  simp only [lineA,pjoin,P,Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_natCast,
    lin,quad,map_sub,map_add,map_pow,map_one,aeval_X,map_mul,incT]; rw [eq]
private lemma prodPair (p : ℕ) (g h : ℤ[X]) (le : (P p : Ideal B) ≤ J Z p g * J Z p h) :
    J Z p (g*h)=J Z p g*J Z p h := by
  apply le_antisymm _ (mulMod ..); rw [pjoin]; apply sup_le le
  apply (span_singleton_le_iff_mem _).mpr; rw [map_mul]
  apply Ideal.mul_mem_mul <;> exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
private lemma twoAt29 (r a b : ℕ) (q : ℤ[X]) (e : quad r = lin a * lin b + 29 * q)
    (le : (P 29 : Ideal B) ≤ lineB 29 a * lineB 29 b) :
    (lineA 29 r).map incl=lineB 29 a*lineB 29 b := by
  rw [pairMap,sameMod Z 29 _ _ q e,prodPair 29 _ _ le]
private lemma selectPair {R : Type*} [CommRing R] (I J V : Ideal R) : I*J*V≤I*J := Ideal.mul_le_left
private lemma at29a : (lineA 29 3).map incl=lineB 29 7*lineB 29 25 := by
  apply twoAt29 _ _ _ (X-6) (by simp only [lin,quad]; norm_num; ring)
  rw [←b29prod]; simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply (le_of_eq _).trans
    (selectPair _ _ (lineB 29 16*lineB 29 20*lineB 29 23*lineB 29 24)); ac_rfl
private lemma at29b : (lineA 29 7).map incl=lineB 29 16*lineB 29 20 := by
  apply twoAt29 _ _ _ (X-11) (by simp only [lin,quad]; norm_num; ring)
  rw [←b29prod]; simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply (le_of_eq _).trans
    (selectPair _ _ (lineB 29 7*lineB 29 23*lineB 29 24*lineB 29 25)); ac_rfl
private lemma at29c : (lineA 29 18).map incl=lineB 29 23*lineB 29 24 := by
  apply twoAt29 _ _ _ (X-19) (by simp only [lin,quad]; norm_num; ring)
  rw [←b29prod]; simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply (le_of_eq _).trans
    (selectPair _ _ (lineB 29 7*lineB 29 16*lineB 29 20*lineB 29 25)); ac_rfl
private lemma at7 : (lineA 7 2).map incl=(lineB 7 1)^2 := by
  have eq : quad 2=lin 1*lin 1 := by simp only [quad,lin]; norm_num; ring
  rw [pairMap,eq,sq,prodPair]; rw [←b7prod]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply (le_of_eq _).trans (selectPair _ _ ((lineB 7 1)^4)); ring
private lemma principal7 : lineB 7 1=span {1-Z} := by
  let cp : IsCyclotomicExtension {7^(0+1)} ℚ K := by simpa using cyclo
  have h := IsCyclotomicExtension.Rat.p_mem_span_zeta_sub_one 7 0
    (show IsPrimitiveRoot z (7^(0+1)) from hz)
  have le : (P 7 : Ideal B)≤span {Z-1} := (span_singleton_le_iff_mem _).mpr h
  rw [lineB,pjoin]; simp only [lin,map_sub,aeval_X,map_one,Nat.cast_one]; rw [sup_eq_right.mpr le]
  rw [show 1-Z= -(Z-1) by ring,Ideal.span_singleton_neg]
private lemma mapP (p : ℕ) : (P p : Ideal O).map incl=P p := by simp [P,Ideal.map_span]

private lemma rel2 : (P 2 : Ideal O).map incl=J Z 2 c₁*J Z 2 c₂ := by
  simpa only [mapP,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    (mapP 2).trans b2prod.symm
private lemma dyadicDistinct : J Z 2 c₁ ≠ J Z 2 c₂ := by
  intro e; let Q := J Z 2 c₁
  have a : Z^3+Z+1 ∈ Q := by
    simpa [Q,c₁] using (show aeval Z c₁∈Q from Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have b : Z^3+Z^2+1∈Q := by
    change _∈J Z 2 c₁; rw [e]
    simpa [c₂] using (show aeval Z c₂∈J Z 2 c₂ from Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have two : (2:B)∈Q := Ideal.subset_span (Set.mem_insert _ _)
  have m := Q.sub_mem (Q.sub_mem a (Q.mul_mem_left (Z+1) (Q.sub_mem b a))) (Q.mul_mem_left Z two)
  apply b2_c1.1.ne_top; apply (Ideal.eq_top_iff_one _).mpr
  convert m using 1; ring
private lemma different {L : Type*} [Field L] [NumberField L] (x : 𝓞 L) (p a b : ℕ) [Fact p.Prime]
    (mx : (J x p (lin a)).IsMaximal) (ne : (a : ZMod p) ≠ b) : J x p (lin a) ≠ J x p (lin b) := by
  intro e; let I := J x p (lin a); have hp : (p:𝓞 L)∈I := Ideal.subset_span (Set.mem_insert _ _)
  have o := rational I mx.isPrime hp
  have h₁ : x-a∈I := by
    simpa [lin] using (show aeval x (lin a)∈I from Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have h₂ : x-b∈I := by
    change _∈J x p (lin a); rw [e]
    simpa [lin] using (show aeval x (lin b)∈J x p (lin b) from
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have h : (a:ℤ)-b∈I.under ℤ := by
    change algebraMap ℤ (𝓞 L) (_-_) ∈ I; rw [map_sub,map_natCast,map_natCast]
    convert I.sub_mem h₂ h₁ using 1; ring
  rw [←(Ideal.liesOver_iff _ _).mp o,P,Ideal.mem_span_singleton] at h
  apply ne
  rw [←sub_eq_zero,←Int.cast_natCast (R:=ZMod p) a,
    ←Int.cast_natCast (R:=ZMod p) b,←Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
private lemma linE {R : Type*} [CommRing R] (x : R) (p r : ℕ) :
    J x p (lin r)=span {(p:R),x-r} := by simp [J,lin]
private lemma quadE (p r : ℕ) : J Z p (quad r)=span {(p:B),Z^2-r*Z+1} := by simp [J,quad]
private lemma c1E : J Z 2 c₁=span {(2:B),Z^3+Z+1} := by simp [J,c₁]
private lemma c2E : J Z 2 c₂=span {(2:B),Z^3+Z^2+1} := by simp [J,c₂]
private lemma i2 : (P 2 : Ideal O).IsMaximal ∧ (P 2 : Ideal O).absNorm=8 :=
  inertA 2 (by decide +kernel)
private lemma i3 : (P 3 : Ideal O).IsMaximal ∧ (P 3 : Ideal O).absNorm=27 :=
  inertA 3 (by decide +kernel)
private lemma maxA (I : Ideal O) (h : I ∈ smallA) : I.IsMaximal := by
  simp only [smallA,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact i2.1
  · exact i3.1
  · exact a7_2.1
  · exact a13_7.1
  · exact a13_8.1
  · exact a13_10.1
  · exact a29_3.1
  · exact a29_7.1
  · exact a29_18.1
private lemma normsA : smallA.map (fun I => I.absNorm)=[8,27,7,13,13,13,29,29,29] := by
  simp only [smallA,lineA,List.map_cons,List.map_nil,
    i2.2,i3.2,a7_2.2,a13_7.2,a13_8.2,a13_10.2,a29_3.2,a29_7.2,a29_18.2]
private lemma diffNorm {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {I J : Ideal R} {a b : ℕ} (h : I.absNorm = a) (g : J.absNorm = b)
    (ne : a ≠ b) : I ≠ J := fun e => ne (h.symm.trans ((congrArg Ideal.absNorm e).trans g))
private lemma nodupA : smallA.Nodup := by
  simp only [smallA,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,or_false,
    not_or,and_true,not_false_eq_true]
  repeat' apply And.intro
  · exact diffNorm i2.2 i3.2 (by decide)
  · exact diffNorm i2.2 a7_2.2 (by decide)
  · exact diffNorm i2.2 a13_7.2 (by decide)
  · exact diffNorm i2.2 a13_8.2 (by decide)
  · exact diffNorm i2.2 a13_10.2 (by decide)
  · exact diffNorm i2.2 a29_3.2 (by decide)
  · exact diffNorm i2.2 a29_7.2 (by decide)
  · exact diffNorm i2.2 a29_18.2 (by decide)
  · exact diffNorm i3.2 a7_2.2 (by decide)
  · exact diffNorm i3.2 a13_7.2 (by decide)
  · exact diffNorm i3.2 a13_8.2 (by decide)
  · exact diffNorm i3.2 a13_10.2 (by decide)
  · exact diffNorm i3.2 a29_3.2 (by decide)
  · exact diffNorm i3.2 a29_7.2 (by decide)
  · exact diffNorm i3.2 a29_18.2 (by decide)
  · exact diffNorm a7_2.2 a13_7.2 (by decide)
  · exact diffNorm a7_2.2 a13_8.2 (by decide)
  · exact diffNorm a7_2.2 a13_10.2 (by decide)
  · exact diffNorm a7_2.2 a29_3.2 (by decide)
  · exact diffNorm a7_2.2 a29_7.2 (by decide)
  · exact diffNorm a7_2.2 a29_18.2 (by decide)
  · exact different tO 13 7 8 a13_7.1 (by decide +kernel)
  · exact different tO 13 7 10 a13_7.1 (by decide +kernel)
  · exact diffNorm a13_7.2 a29_3.2 (by decide)
  · exact diffNorm a13_7.2 a29_7.2 (by decide)
  · exact diffNorm a13_7.2 a29_18.2 (by decide)
  · exact different tO 13 8 10 a13_8.1 (by decide +kernel)
  · exact diffNorm a13_8.2 a29_3.2 (by decide)
  · exact diffNorm a13_8.2 a29_7.2 (by decide)
  · exact diffNorm a13_8.2 a29_18.2 (by decide)
  · exact diffNorm a13_10.2 a29_3.2 (by decide)
  · exact diffNorm a13_10.2 a29_7.2 (by decide)
  · exact diffNorm a13_10.2 a29_18.2 (by decide)
  · exact different tO 29 3 7 a29_3.1 (by decide +kernel)
  · exact different tO 29 3 18 a29_3.1 (by decide +kernel)
  · exact different tO 29 7 18 a29_7.1 (by decide +kernel)
private lemma maxB (I : Ideal B) (h : I ∈ smallB) : I.IsMaximal := by
  simp only [smallB,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b2_c1.1
  · exact b2_c2.1
  · exact b7_1.1
  · exact b29_7.1
  · exact b29_16.1
  · exact b29_20.1
  · exact b29_23.1
  · exact b29_24.1
  · exact b29_25.1
private lemma normsB : smallB.map (fun I => I.absNorm)=[8,8,7,29,29,29,29,29,29] := by
  simp only [smallB,lineB,List.map_cons,List.map_nil,
    b2_c1.2,b2_c2.2,b7_1.2,b29_7.2,b29_16.2,b29_20.2,b29_23.2,b29_24.2,b29_25.2]
private lemma nodupB : smallB.Nodup := by
  simp only [smallB,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,or_false,
    not_or,and_true,not_false_eq_true]
  repeat' apply And.intro
  · exact dyadicDistinct
  · exact diffNorm b2_c1.2 b7_1.2 (by decide)
  · exact diffNorm b2_c1.2 b29_7.2 (by decide)
  · exact diffNorm b2_c1.2 b29_16.2 (by decide)
  · exact diffNorm b2_c1.2 b29_20.2 (by decide)
  · exact diffNorm b2_c1.2 b29_23.2 (by decide)
  · exact diffNorm b2_c1.2 b29_24.2 (by decide)
  · exact diffNorm b2_c1.2 b29_25.2 (by decide)
  · exact diffNorm b2_c2.2 b7_1.2 (by decide)
  · exact diffNorm b2_c2.2 b29_7.2 (by decide)
  · exact diffNorm b2_c2.2 b29_16.2 (by decide)
  · exact diffNorm b2_c2.2 b29_20.2 (by decide)
  · exact diffNorm b2_c2.2 b29_23.2 (by decide)
  · exact diffNorm b2_c2.2 b29_24.2 (by decide)
  · exact diffNorm b2_c2.2 b29_25.2 (by decide)
  · exact diffNorm b7_1.2 b29_7.2 (by decide)
  · exact diffNorm b7_1.2 b29_16.2 (by decide)
  · exact diffNorm b7_1.2 b29_20.2 (by decide)
  · exact diffNorm b7_1.2 b29_23.2 (by decide)
  · exact diffNorm b7_1.2 b29_24.2 (by decide)
  · exact diffNorm b7_1.2 b29_25.2 (by decide)
  · exact different Z 29 7 16 b29_7.1 (by decide +kernel)
  · exact different Z 29 7 20 b29_7.1 (by decide +kernel)
  · exact different Z 29 7 23 b29_7.1 (by decide +kernel)
  · exact different Z 29 7 24 b29_7.1 (by decide +kernel)
  · exact different Z 29 7 25 b29_7.1 (by decide +kernel)
  · exact different Z 29 16 20 b29_16.1 (by decide +kernel)
  · exact different Z 29 16 23 b29_16.1 (by decide +kernel)
  · exact different Z 29 16 24 b29_16.1 (by decide +kernel)
  · exact different Z 29 16 25 b29_16.1 (by decide +kernel)
  · exact different Z 29 20 23 b29_20.1 (by decide +kernel)
  · exact different Z 29 20 24 b29_20.1 (by decide +kernel)
  · exact different Z 29 20 25 b29_20.1 (by decide +kernel)
  · exact different Z 29 23 24 b29_23.1 (by decide +kernel)
  · exact different Z 29 23 25 b29_23.1 (by decide +kernel)
  · exact different Z 29 24 25 b29_24.1 (by decide +kernel)
end SeventhCyclotomicTower
open NumberField SeventhCyclotomicTower Ideal
attribute [local instance] SeventhCyclotomicTower.cubicIrred SeventhCyclotomicTower.cubicField

/-- **Small prime ideals in the seventh cyclotomic field and its real cubic.**
Let z be a primitive seventh root of unity, T=z+z⁻¹, A=ℤ[T] and B=ℤ[z]. These are the two
full integer rings. In A the nonzero prime ideals of norm at most 30 are the inert primes
2 and 3 (norms 8 and 27), the prime (7,T−2), and the degree-one primes at 13 and 29.
At 13 the residues of T are 7, 8 and 10; at 29 they are 3, 7 and 18. In B the analogous list of
nonzero prime ideals consists of two primes of norm 8
from the cubics X³+X+1 and X³+X²+1 modulo 2, the prime (1−z),
and six primes of norm 29.
In the quadratic extension the prime at 2 splits, the primes at 3 and 13 stay prime, and the
prime at 7 becomes a square. At 29 the residues of z over T=3,7,18 are respectively the pairs
{7,25}, {16,20} and {23,24}.

Source: P. Stevenhagen, *Number Rings*, [Theorem 3.1, p. 30](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=30)
and [Exercise 12, p. 39](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=39).
The exercise asks for the small prime ideals; the relative products and residue pairs follow. -/
public theorem small_prime_ideals_in_the_seventh_cyclotomic_field_and_its_real_cubic :
    ∃ (u : 𝓞 F) (w : 𝓞 K) (ι : 𝓞 F →+* 𝓞 K),IsPrimitiveRoot w.val 7 ∧
    u.val=AdjoinRoot.root (Polynomial.X^3+Polynomial.X^2-2*Polynomial.X-1 : Polynomial ℚ) ∧
    ι u=w+w^6 ∧ Function.Injective ι ∧
    Algebra.adjoin ℤ ({u}:Set (𝓞 F))=⊤ ∧ Algebra.adjoin ℤ ({w}:Set (𝓞 K))=⊤ ∧
    let A (p r : ℕ) := span {(p:𝓞 F),u-r}; let B (p r : ℕ) := span {(p:𝓞 K),w-r}
    let D := span {(2:𝓞 K),w^3+w+1}; let E := span {(2:𝓞 K),w^3+w^2+1}
    let LA := [span {(2:𝓞 F)},span {(3:𝓞 F)},A 7 2,A 13 7,A 13 8,A 13 10,A 29 3,A 29 7,A 29 18]
    let LB := [D,E,span {1-w},B 29 7,B 29 16,B 29 20,B 29 23,B 29 24,B 29 25]
    LA.Nodup ∧ LB.Nodup ∧ (∀ I∈LA,I.IsMaximal) ∧ (∀ I∈LB,I.IsMaximal) ∧
    LA.map (fun I => I.absNorm)=[8,27,7,13,13,13,29,29,29] ∧
    LB.map (fun I => I.absNorm)=[8,8,7,29,29,29,29,29,29] ∧
    (∀ I : Ideal (𝓞 F),I.IsPrime → I≠⊥ → I.absNorm≤30 → I∈LA) ∧
    (∀ I : Ideal (𝓞 K),I.IsPrime → I≠⊥ → I.absNorm≤30 → I∈LB) ∧
    (span {(2:𝓞 F)}).map ι=D*E ∧
    (span {(3:𝓞 F)}).map ι=span {(3:𝓞 K)} ∧ (span {(3:𝓞 K)}).IsMaximal ∧
    (span {(3:𝓞 K)}).absNorm=729 ∧ span {(7:𝓞 F)}=(A 7 2)^3 ∧
    (A 7 2).map ι=(span {1-w})^2 ∧
    (∀ r∈[7,8,10],(A 13 r).map ι=span {(13:𝓞 K),w^2-(r:𝓞 K)*w+1} ∧
      ((A 13 r).map ι).IsMaximal ∧ ((A 13 r).map ι).absNorm=169) ∧
    (A 29 3).map ι=B 29 7*B 29 25 ∧ (A 29 7).map ι=B 29 16*B 29 20 ∧
    (A 29 18).map ι=B 29 23*B 29 24 := by
  refine ⟨tO,Z,incl,hz,rfl,incT,
    fun a b h => Subtype.ext (embed.injective (congrArg Subtype.val h)),spanF,spanZ,?_⟩
  dsimp only
  simp only [←linE,←c1E,←c2E,←principal7]
  refine ⟨nodupA,nodupB,maxA,maxB,normsA,normsB,classifyA,classifyB,
    rel2,mapP 3,b3.1,b3.2,?_,at7,?_,at29a,at29b,at29c⟩
  · simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_succ,
      pow_zero,one_mul,mul_assoc,P,Nat.cast_ofNat] using a7prod.symm
  intro r mem; rw [pairMap]; refine ⟨quadE 13 r,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl
  · exact b13_Q7
  · exact b13_Q8
  · exact b13_Q10

end MetaMathlibExt
