/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MordellHalves
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
/-- The Mordell curve y²=x³+2. -/
@[expose] public def curve (K : Type*) [CommRing K] : Affine K := ⟨0,0,0,0,2⟩
/-- The integral polynomial whose roots over an algebraic closure in characteristic other
than 2 or 3 give the four halves of (−1,1). -/
@[expose] public noncomputable def poly (K : Type*) [CommRing K] : K[X] := X^4+4*X^3-16*X+8
private def f {R : Type*} [CommRing R] (u : R) := u^4+4*u^3-16*u+8
private def g {R : Type*} [CommRing R] (u : R) := u^3+3*u^2-4
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly; monicity!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=4 := by
  unfold poly; compute_degree!
private lemma eval (R : Type*) [CommRing R] (x : R) : (poly R).eval x=f x := by
  simp [poly,f,eval_ofNat]
/-- The point (−1,1) is nonsingular in every characteristic. -/
public lemma point {K : Type*} [Field K] : (curve K).Nonsingular (-1) 1 := by
  rw [nonsingular_iff,equation_iff]; simp only [curve,zero_mul,add_zero,mul_zero]
  constructor
  · ring
  · by_contra! bad; obtain ⟨a,b⟩ := bad; apply one_ne_zero (α:=K); linear_combination -a-b
private lemma double {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (u v : K)
    (h : (curve K).Nonsingular u v) : (2:ℕ) • Point.some u v h=Point.some (-1) 1 point ↔
    f u=0 ∧ 2*v=g u := by
  have eq : v^2=u^3+2 := by simpa [curve,equation_iff] using h.1
  by_cases hv : v=0
  · subst v; rw [two_nsmul,Point.add_self_of_Y_eq (by simp [curve,negY])]
    constructor
    · exact fun h => False.elim (Point.some_ne_zero point h.symm)
    · rintro ⟨z,hg⟩; have u3 : u^3= -2 := by linear_combination -eq
      have ch : 0=3*u^2-6 := by unfold g at hg; linear_combination hg+u3
      by_cases pu : (3:K)=0
      · have z := (nonsingular_iff' ..).mp h |>.2
        simp [curve,pu] at z
      · have u2 : u^2=2 := by apply mul_left_cancel₀ pu; linear_combination -ch
        have u1 : u= -1 := by apply mul_left_cancel₀ h2; linear_combination u3-u*u2
        exfalso; apply one_ne_zero (α:=K); rw [u1] at u2; linear_combination -u2
  · have hn : v≠(curve K).negY u v := by
      intro z; simp [curve,negY] at z; apply hv; apply mul_left_cancel₀ h2; linear_combination z
    let l := 3*u^2/(2*v)
    have slope : (curve K).slope u u v v=l := by
      rw [slope_of_Y_ne rfl hn]; simp [curve,negY,l]; ring_nf
    have he : l*(2*v)=3*u^2 := div_mul_cancel₀ _ (mul_ne_zero h2 hv)
    rw [two_nsmul,Point.add_self_of_Y_ne hn,Point.some.injEq,slope]
    have ax : (curve K).addX u u l=l^2-2*u := by simp [curve,addX]; ring
    have ay : (curve K).addY u u v l= -(l*((curve K).addX u u l-u)+v) := by
      simp only [addY,negY,negAddY,curve,zero_mul,sub_zero]
    rw [ay,ax]; constructor
    · rintro ⟨hx,hy⟩; rw [hx] at hy; constructor
      · unfold f; linear_combination 4*v^2*hx-(l*(2*v)+3*u^2)*he+(8*u-4)*eq
      · unfold g; linear_combination -2*v*hy+(u+1)*he-2*eq
    · rintro ⟨hf,hg⟩; unfold f at hf; unfold g at hg
      have hx : l^2-2*u= -1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h2 hv)); linear_combination
          (l*(2*v)+3*u^2)*he+hf-(8*u-4)*eq
      refine ⟨hx,?_⟩; rw [hx]; apply mul_left_cancel₀ (mul_ne_zero h2 hv)
      linear_combination (u+1)*he-hg-2*eq
private lemma rootPoint {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 :
    (3 : K) ≠ 0) (u : K) (h : f u = 0) :
    (curve K).Nonsingular u (g u/2) := by
  have eq : (g u/2)^2=u^3+2 := by field_simp; unfold g f at *; linear_combination (u+1)^2*h
  have d : (curve K).Δ≠0 := by
    have z : (curve K).Δ= -(2^6*3^3) := by norm_num [curve,Δ,b₂,b₄,b₆,b₈]
    rw [z]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  apply (equation_iff_nonsingular_of_Δ_ne_zero d).mp; simpa [curve,equation_iff] using eq
private lemma transitiveFour {α : Type*} [Fintype α] [DecidableEq α] (h4 : Fintype.card α = 4)
    (H : Subgroup (Equiv.Perm α)) (a b : H) (ha : (a.val).cycleType = {4})
      (hb : b.val.cycleType = {3}) : H = ⊤ := by
  have four : 4∣Nat.card H := (Equiv.Perm.dvd_of_mem_cycleType
    (ha ▸ Multiset.mem_singleton_self _)).trans
    ((Subgroup.orderOf_coe a) ▸ orderOf_dvd_natCard a)
  have three : 3∣Nat.card H := (Equiv.Perm.dvd_of_mem_cycleType
    (hb ▸ Multiset.mem_singleton_self _)).trans
    ((Subgroup.orderOf_coe b) ▸ orderOf_dvd_natCard b)
  have size := H.index_mul_card; rw [Nat.card_eq_fintype_card (α:=Equiv.Perm α),
    Fintype.card_perm,h4] at size
  change H.index*Nat.card H=24 at size; have pos := Nat.card_pos (α:=H)
  have idx : H.index=1 ∨ H.index=2 := by
    have h12 : 12∣Nat.card H := by omega
    have hdiv : Nat.card H∣24 := ⟨H.index,by rw [mul_comm,size]⟩
    have le := Nat.le_of_dvd (by decide : 0<24) hdiv
    have cases : Nat.card H=12 ∨ Nat.card H=24 := by omega
    rcases cases with h|h <;> rw [h] at size <;> omega
  rcases idx with h|h
  · exact Subgroup.index_eq_one.mp h
  · have mem : (a.val)∈alternatingGroup α :=
    (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h).le a.prop
    rw [
      Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_of_cycleType,ha] at mem; norm_num at mem

private lemma quarticIrred : Irreducible (poly (ZMod 5)) := by
  let primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩; have hm := mon (ZMod 5)
  have hd := deg (ZMod 5)
  apply hm.irreducible_iff_lt_natDegree_lt (by intro he; rw [he] at hd; simp at hd) |>.mpr
  intro q hq hsmall hdiv; rw [Finset.mem_Ioc,hd] at hsmall
  by_cases h₁ : q.natDegree=1
  · let x := -q.coeff 0; have hc : q.coeff 1=1 := h₁ ▸ hq.coeff_natDegree
    have root : q.eval x=0 := by
      rw [q.as_sum_range_C_mul_X_pow' (n:=2) (by omega)]; simp [Finset.sum_range_succ,hc,x]
    have e := (Polynomial.evalRingHom x).map_dvd hdiv
    change q.eval x ∣ (poly (ZMod 5)).eval x at e; rw [root,zero_dvd_iff,eval] at e
    exact (by decide +kernel : ∀ t : ZMod 5,f t≠0) x e
  · have h₂ : q.natDegree=2 := by omega
    let a := q.coeff 1; let b := q.coeff 0
    let A := QuadraticAlgebra (ZMod 5) (-b) (-a); let w : A := QuadraticAlgebra.omega
    have hc : q.coeff 2=1 := h₂ ▸ hq.coeff_natDegree
    have he : q=C b+C a*X+X^2 := by
      nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]; simp [Finset.sum_range_succ,hc,a,b]
    have hz : aeval w q=0 := by
      rw [he]; simp only [map_add,map_mul,aeval_C,aeval_X,map_pow]
      change (⟨b,0⟩ : A)+⟨a,0⟩*⟨0,1⟩+(⟨0,1⟩ : A)^2=0
      apply QuadraticAlgebra.ext
      · change b+(a*0+(-b)*0*1)+(0*0+(-b)*1*1)=0; ring
      · change 0+(a*1+0*0+(-a)*0*1)+(0*1+1*0+(-a)*1*1)=0; ring
    have hh := (aeval w).toRingHom.map_dvd hdiv
    change aeval w q∣aeval w (poly (ZMod 5)) at hh; rw [hz,zero_dvd_iff] at hh
    apply (by decide +kernel : ∀ a b : ZMod 5,
      f (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 5) (-b) (-a))≠0) a b
    simpa [f,poly,map_ofNat] using hh
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma irr : Irreducible (poly ℚ) := by
  have h : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ (mon ℤ)
    simpa [poly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      map_ofNat]
      using quarticIrred
  simpa [poly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_ofNat]
    using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (mon ℤ).isPrimitive).mp h
/-- The primes illustrating the five factorization types of the halving polynomial. -/
@[expose] public def prime : Fin 5 → ℕ := ![5,7,29,31,127]
/-- The monic factors over each of the five residue fields. -/
public noncomputable def factors (i : Fin 5) : List (ZMod (prime i))[X] :=
  let x := (X : (ZMod (prime i))[X]); match i.val with
  | 0 => [poly _]
  | 1 => [x+1,x^3+3*x^2+4*x+1]
  | 2 => [x+3,x+16,x^2+14*x+5]
  | 3 => [x^2+19*x+2,x^2+16*x+4]
  | _ => [x+22,x+26,x+28,x+55]
private lemma data5 : ([poly (ZMod 5)] : List (ZMod 5)[X]).prod=poly (ZMod 5) ∧
    ∀ z∈([poly (ZMod 5)] : List (ZMod 5)[X]), z.Monic ∧ Irreducible z := by
  let instP : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · simp
  · intro z h; change z∈[poly (ZMod 5)] at h; simp only [List.mem_singleton] at h
    subst z; exact ⟨mon _,quarticIrred⟩
private lemma data7 : ([X+1,X^3+3*X^2+4*X+1] : List (ZMod 7)[X]).prod=poly (ZMod 7) ∧
    ∀ z∈([X+1,X^3+3*X^2+4*X+1] : List (ZMod 7)[X]), z.Monic ∧ Irreducible z := by
  let instP : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · simp only [List.prod_cons,List.prod_nil,mul_one,poly]
    have v : (7:(ZMod 7)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 7)) (by decide : (7:ZMod 7)=0)
    linear_combination ((-1)*X^0+(3)*X^1+(1)*X^2)*v
  · intro z h; change z∈([X+1,X^3+3*X^2+4*X+1] : List (ZMod 7)[X]) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply irreducible_of_degree_le_three_of_not_isRoot
        · have d : (X^3+3*X^2+4*X+1 : (ZMod 7)[X]).natDegree=3 := by compute_degree!
          rw [Finset.mem_Icc,d]; decide
        · intro x; rw [IsRoot.def]; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,
          eval_one]
          exact (by decide +kernel : ∀ x : ZMod 7,x^3+3*x^2+4*x+1≠0) x
private lemma data29 : ([X+3,X+16,X^2+14*X+5] : List (ZMod 29)[X]).prod=poly (ZMod 29) ∧
    ∀ z∈([X+3,X+16,X^2+14*X+5] : List (ZMod 29)[X]), z.Monic ∧ Irreducible z := by
  let instP : Fact (Nat.Prime 29) := ⟨by decide⟩
  constructor
  · simp only [List.prod_cons,List.prod_nil,mul_one,poly]
    have v : (29:(ZMod 29)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 29)) (by decide : (29:ZMod 29)=0)
    linear_combination ((8)*X^0+(27)*X^1+(11)*X^2+(1)*X^3)*v
  · intro z h; change z∈([X+3,X+16,X^2+14*X+5] : List (ZMod 29)[X]) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply irreducible_of_degree_le_three_of_not_isRoot
        · have d : (X^2+14*X+5 : (ZMod 29)[X]).natDegree=2 := by compute_degree!
          rw [Finset.mem_Icc,d]; decide
        · intro x; rw [IsRoot.def]; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
          exact (by decide +kernel : ∀ x : ZMod 29,x^2+14*x+5≠0) x
private lemma data31 : ([X^2+19*X+2,X^2+16*X+4] : List (ZMod 31)[X]).prod=poly (ZMod 31) ∧
    ∀ z∈([X^2+19*X+2,X^2+16*X+4] : List (ZMod 31)[X]), z.Monic ∧ Irreducible z := by
  let instP : Fact (Nat.Prime 31) := ⟨by decide⟩
  constructor
  · simp only [List.prod_cons,List.prod_nil,mul_one,poly]
    have v : (31:(ZMod 31)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 31)) (by decide : (31:ZMod 31)=0)
    linear_combination ((4)*X^1+(10)*X^2+(1)*X^3)*v
  · intro z h; change z∈([X^2+19*X+2,X^2+16*X+4] : List (ZMod 31)[X]) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · constructor
      · monicity!
      · apply irreducible_of_degree_le_three_of_not_isRoot
        · have d : (X^2+19*X+2 : (ZMod 31)[X]).natDegree=2 := by compute_degree!
          rw [Finset.mem_Icc,d]; decide
        · intro x; rw [IsRoot.def]; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
          exact (by decide +kernel : ∀ x : ZMod 31,x^2+19*x+2≠0) x
    · constructor
      · monicity!
      · apply irreducible_of_degree_le_three_of_not_isRoot
        · have d : (X^2+16*X+4 : (ZMod 31)[X]).natDegree=2 := by compute_degree!
          rw [Finset.mem_Icc,d]; decide
        · intro x; rw [IsRoot.def]; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
          exact (by decide +kernel : ∀ x : ZMod 31,x^2+16*x+4≠0) x
private lemma data127 : ([X+22,X+26,X+28,X+55] : List (ZMod 127)[X]).prod=poly (ZMod 127) ∧
    ∀ z∈([X+22,X+26,X+28,X+55] : List (ZMod 127)[X]), z.Monic ∧ Irreducible z := by
  let instP : Fact (Nat.Prime 127) := ⟨by decide⟩
  constructor
  · simp only [List.prod_cons,List.prod_nil,mul_one,poly]
    have v : (127:(ZMod 127)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 127)) (by decide :
        (127:ZMod 127)=0)
    linear_combination ((6936)*X^0+(956)*X^1+(48)*X^2+(1)*X^3)*v
  · intro z h; change z∈([X+22,X+26,X+28,X+55] : List (ZMod 127)[X]) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
    · constructor
      · monicity!
      · apply Polynomial.irreducible_of_degree_eq_one; compute_degree!
private lemma factorData (i : Fin 5) : (factors i).prod=poly (ZMod (prime i)) ∧
    ∀ z∈factors i, z.Monic ∧ Irreducible z := by
  fin_cases i
  · exact data5
  · exact data7
  · exact data29
  · exact data31
  · exact data127
private lemma degreeList0 : [(poly (ZMod 5) : (ZMod 5)[X]).natDegree]=[4] := by
  rw [deg]
private lemma degreeList1 :
    [(X+1 : (ZMod 7)[X]).natDegree,(X^3+3*X^2+4*X+1 : (ZMod 7)[X]).natDegree]=[1,3] := by
  rw [show (X+1 : (ZMod 7)[X]).natDegree=1 by compute_degree!,
          show (X^3+3*X^2+4*X+1 : (ZMod 7)[X]).natDegree=3 by compute_degree!]
private lemma degreeList2 :
    [(X+3 : (ZMod 29)[X]).natDegree,(X+16 : (ZMod 29)[X]).natDegree,
      (X^2+14*X+5 : (ZMod 29)[X]).natDegree]=[1,1,2] := by
  rw [show (X+3 : (ZMod 29)[X]).natDegree=1 by compute_degree!,
          show (X+16 : (ZMod 29)[X]).natDegree=1 by compute_degree!,
          show (X^2+14*X+5 : (ZMod 29)[X]).natDegree=2 by compute_degree!]
private lemma degreeList3 :
    [(X^2+19*X+2 : (ZMod 31)[X]).natDegree,(X^2+16*X+4 : (ZMod 31)[X]).natDegree]=[2,2] := by
  rw [show (X^2+19*X+2 : (ZMod 31)[X]).natDegree=2 by compute_degree!,
          show (X^2+16*X+4 : (ZMod 31)[X]).natDegree=2 by compute_degree!]
private lemma degreeList4 :
    [(X+22 : (ZMod 127)[X]).natDegree,(X+26 : (ZMod 127)[X]).natDegree,
      (X+28 : (ZMod 127)[X]).natDegree,(X+55 : (ZMod 127)[X]).natDegree]=[1,1,1,1] := by
  rw [show (X+22 : (ZMod 127)[X]).natDegree=1 by compute_degree!,
          show (X+26 : (ZMod 127)[X]).natDegree=1 by compute_degree!,
          show (X+28 : (ZMod 127)[X]).natDegree=1 by compute_degree!,
          show (X+55 : (ZMod 127)[X]).natDegree=1 by compute_degree!]
private lemma degrees (i : Fin 5) :
    (factors i).map natDegree=(![[4],[1,3],[1,1,2],[2,2],[1,1,1,1]] :
    Fin 5 → List ℕ) i := by
  fin_cases i
  · exact degreeList0
  · exact degreeList1
  · exact degreeList2
  · exact degreeList3
  · exact degreeList4
@[expose] public local instance splitFact :
    Fact (((poly ℚ).map (algebraMap ℚ (poly ℚ).SplittingField)).Splits) :=
  ⟨SplittingField.splits _⟩
private noncomputable abbrev act := Gal.galActionHom (poly ℚ) (poly ℚ).SplittingField
public noncomputable local instance decRoots :
    DecidableEq ((poly ℚ).rootSet (poly ℚ).SplittingField) := Classical.decEq _
private lemma group (lift : ∀ (p : ℕ) [Fact p.Prime], ¬p∣6 → ∀ l : List (ZMod p)[X],
    l.prod=poly (ZMod p) → (∀ z∈l,z.Monic ∧ Irreducible z) →
    ∃ σ : (poly ℚ).Gal, (act σ).cycleType=↑((l.map natDegree).filter (1<·))) :
    Function.Surjective act ∧ ∀ i : Fin 5,∃ σ : (poly ℚ).Gal,
      (act σ).cycleType=↑(((factors i).map natDegree).filter (1<·)) := by
  classical
  have atP (i) := @lift (prime i) ⟨(by decide : ∀ j, (prime j).Prime) i⟩
    ((by decide : ∀ j,¬prime j∣6) i) (factors i) (factorData i).1 (factorData i).2
  obtain ⟨s,hs⟩ := atP 0; obtain ⟨t,ht⟩ := atP 1; rw [degrees] at hs ht
  have h := transitiveFour ((card_rootSet_eq_natDegree irr.separable
    (SplittingField.splits _)).trans (deg ℚ))
    act.range ⟨_,s,rfl⟩ ⟨_,t,rfl⟩ (by exact hs) (by exact ht)
  exact ⟨MonoidHom.range_eq_top.mp h,atP⟩
private lemma fixCount (k : Fin 5) : Fintype.card {σ : Equiv.Perm (Fin 4) //
    (Finset.univ.filter (fun i => σ i=i)).card=k.val}=(![9,8,6,0,1] : Fin 5 → ℕ) k := by
  fin_cases k <;> decide +kernel


private lemma deriv (R : Type*) [CommRing R] : (poly R).derivative=4*((X-1)*(X+2)^2) := by
  simp [poly,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,←Polynomial.C_ofNat]; simp only [Polynomial.C_ofNat]; ring
private lemma disc : (poly ℤ).discr= -(2^14*3^3) := by
  let F := poly ℤ; have fd : F.natDegree=4 := deg _; have fm : F.Monic := mon _
  let a := (X-C (1:ℤ)); let b := (X-C (-2:ℤ))^2
  have da : a.natDegree=1 := by dsimp [a]; compute_degree!
  have db : b.natDegree=2 := by dsimp [b]; compute_degree!
  have dr : F.derivative=C (4:ℤ)*(a*b) := by
    change (poly ℤ).derivative=_; rw [deriv]; simp [a,b]
  have e := resultant_deriv (f:=F) (natDegree_pos_iff_degree_pos.mp (fd ▸ (by decide : 0<4)))
  rw [fd,fm.leadingCoeff,dr,resultant_C_mul_right] at e
  have mul := resultant_mul_right F a b 4 fd.le; rw [da,db] at mul
  change 4^4 * F.resultant (a*b) 4 3=1*1*F.discr at e
  rw [mul,resultant_X_sub_C_right F 4 1 fd.le,resultant_X_sub_C_pow_right F (-2) 4 2 fd.le] at e
  norm_num [F,eval,f] at e; exact e.symm
private lemma nz {p : ℕ} [hp : Fact p.Prime] (big : 3 < p) : (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 := by
  have go (n : ℕ) (hn : 0<n) (lt : n<p) : (n:ZMod p)≠0 := fun z => by
    have d := (ZMod.natCast_eq_zero_iff n p).mp z; exact (not_le.mpr lt) (Nat.le_of_dvd hn d)
  exact ⟨go 2 (by decide) (by omega),go 3 (by decide) big⟩
private lemma simpleRoot {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x : K) (hx : f x = 0) : 4 * ((x - 1) * (x + 2) ^ 2) ≠ 0 := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  apply mul_ne_zero h4; apply mul_ne_zero
  · intro z; have e : x=1 := sub_eq_zero.mp z; rw [e] at hx; apply h3; unfold f at hx
    linear_combination -hx
  · apply pow_ne_zero; intro z; have e : x= -2 := eq_neg_of_add_eq_zero_left z; rw [e] at hx
    have n := mul_ne_zero (pow_ne_zero 3 h2) h3; apply n; unfold f at hx; linear_combination hx
private lemma halves {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Nonempty ({u : K // f u=0} ≃ {Q : (curve K).Point // (2:ℕ) • Q=Point.some (-1) 1 point}) := by
  let toPt (u : {u : K // f u=0}) : {Q : (curve K).Point // (2:ℕ) • Q=Point.some (-1) 1 point} :=
    ⟨Point.some u.val (g u.val/2) (rootPoint h2 h3 u.val u.prop),
      (double h2 ..).mpr ⟨u.prop,by field_simp⟩⟩
  apply Nonempty.intro; apply Equiv.ofBijective toPt; constructor
  · intro u v h; apply Subtype.ext; exact (Point.some.inj (congrArg Subtype.val h)).1
  · rintro ⟨Q,H⟩; cases Q with
    | zero =>
      rw [←Point.zero_def,nsmul_zero] at H; exact False.elim (Point.some_ne_zero point H.symm)
    | some u v h => obtain ⟨a,b⟩ := (double h2 _ _ h).mp H
                    refine ⟨⟨u,a⟩,Subtype.ext ?_⟩; apply Point.some.injEq .. |>.mpr
                    exact ⟨rfl,by apply (div_eq_iff h2).mpr; linear_combination -b⟩
private lemma localRoots (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    Nonempty ({u : ℚ_[p] // f u=0} ≃ {u : ZMod p // f u=0}) := by
  classical
  let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have small (z : ℤ_[p]) : red z=0 ↔ ‖z‖<1 := by
    change z∈RingHom.ker (PadicInt.toZMod (p:=p)) ↔ _
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
      PadicInt.norm_lt_one_iff_dvd]
  have functor {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) (u : A) :
      r (f u)=f (r u) := by simp [f,map_ofNat]
  let cast : {u : ℤ_[p] // f u=0} → {u : ℚ_[p] // f u=0} := fun ⟨u,h⟩ =>
    ⟨(algebraMap ℤ_[p] ℚ_[p]) u,by rw [←functor (algebraMap ℤ_[p] ℚ_[p]) u,h,map_zero]⟩
  have liftK : Function.Surjective cast := by
    rintro ⟨u,h⟩; have hI : _root_.IsIntegral ℤ_[p] u := ⟨poly ℤ_[p],mon _,by simpa [poly,f,
      map_ofNat] using h⟩
    obtain ⟨v,hv⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hI
    have e : f v=0 := (IsFractionRing.injective ℤ_[p] ℚ_[p]) (by rw [functor
      (algebraMap ℤ_[p] ℚ_[p]) v,hv,h,map_zero])
    exact ⟨⟨v,e⟩,Subtype.ext hv⟩
  let e := Equiv.ofBijective cast ⟨fun a b h => Subtype.ext (PadicInt.coe_inj.mp (congrArg
    (fun v : {u : ℚ_[p] // f u=0} => v.val) h)),liftK⟩
  let redF : {u : ℤ_[p] // f u=0} → {u : ZMod p // f u=0} := fun ⟨u,h⟩ =>
    ⟨red u,by rw [←functor red u,h,map_zero]⟩
  have unique (x : {u : ZMod p // f u=0}) : ∃! y,redF y=x := by
    let a : ℤ_[p] := x.val.val; have ha : red a=x.val := by simp [a,red]
    have n := (small (f a)).mp (by rw [functor red a,ha,x.prop])
    let d := 4*((a-1)*(a+2)^2); have nd : ‖d‖=1 := by
      apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun sm => ?_)
      have eq := (small d).mpr sm; rw [show red d=4*((x.val-1)*(x.val+2)^2) by simp [d,ha,
        map_ofNat]] at eq
      exact simpleRoot (nz big).1 (nz big).2 _ x.prop eq
    have form (u : ℤ_[p]) : aeval u (poly ℤ_[p])=f u := by simp [poly,f]
    have df : aeval a (poly ℤ_[p]).derivative=d := by rw [deriv]; simp [d]
    obtain ⟨z,hz,close,_,uniq⟩ := hensels_lemma (F:=poly ℤ_[p]) (a:=a) (by
      rw [form,df,nd,one_pow]; exact n)
    rw [df,nd] at close uniq; have hz' := (small _).mpr close
    rw [map_sub,sub_eq_zero,ha] at hz'
    refine ⟨⟨z,(form z).symm.trans hz⟩,Subtype.ext hz',?_⟩
    intro y eq; apply Subtype.ext; apply uniq
    · exact (form _).trans y.prop
    · apply (small _).mp; rw [map_sub,ha]; exact sub_eq_zero.mpr (congrArg Subtype.val eq)
  exact ⟨e.symm.trans (Equiv.ofBijective redF
    ((Function.bijective_iff_existsUnique ..).mpr unique))⟩


private lemma twiceOn : (curve ℚ).Nonsingular (17/4) (-71/8) := by
  norm_num [nonsingular_iff,equation_iff,curve]
private lemma twice : (2:ℕ) • Point.some (-1:ℚ) 1 point=Point.some _ _ twiceOn := by decide +kernel
private lemma infinite (NL : ∀ x y : ℚ, ∀ h : (curve ℚ).Nonsingular x y,
    IsOfFinAddOrder (Point.some x y h) → ∃ z : ℤ,x=z) :
    ¬IsOfFinAddOrder (Point.some (-1:ℚ) 1 point) := by
  intro h; have k := h.nsmul (n:=2); rw [twice] at k
  obtain ⟨z,e⟩ := NL _ _ _ k; have e' : (17:ℚ)=4*z := by linear_combination 4*e
  have j : (17:ℤ)=4*z := by exact_mod_cast e'
  omega
/-- The inverse image of (−1,1) under multiplication by two. -/
public abbrev fiber (K : Type*) [Field K] [DecidableEq K] :=
  {Q : (curve K).Point // (2:ℕ) • Q=Point.some (-1) 1 point}
private lemma noQ : IsEmpty (fiber ℚ) := by
  obtain ⟨e⟩ := halves (by norm_num : (2:ℚ)≠0) (by norm_num : (3:ℚ)≠0)
  refine ⟨fun a => ?_⟩; obtain ⟨u,hu⟩ := e.symm a
  have d := (dvd_iff_isRoot).mpr ((eval ℚ u).trans hu)
  have h := (irreducible_X_sub_C u).associated_of_dvd irr d
  have k := Polynomial.eq_of_monic_of_associated (monic_X_sub_C _) (mon ℚ) h
  have eq := congrArg natDegree k; rw [natDegree_X_sub_C,deg] at eq; contradiction
private lemma finiteData (i : Fin 5) : Nat.card {u : ZMod (prime i) // f u=0}=
    (![0,1,2,0,4] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact (show Nat.card {u : ZMod 5 // f u=0}=0 by rw [Nat.card_eq_fintype_card]; decide +kernel)
  · exact (show Nat.card {u : ZMod 7 // f u=0}=1 by rw [Nat.card_eq_fintype_card]; decide +kernel)
  · exact (show Nat.card {u : ZMod 29 // f u=0}=2 by rw [Nat.card_eq_fintype_card]; decide +kernel)
  · exact (show Nat.card {u : ZMod 31 // f u=0}=0 by rw [Nat.card_eq_fintype_card]; decide +kernel)
  · exact (show Nat.card {u : ZMod 127 // f u=0}=4 by rw [Nat.card_eq_fintype_card]; decide +kernel)

public noncomputable local instance decPadic (p : ℕ) [Fact p.Prime] : DecidableEq ℚ_[p] :=
  Classical.decEq _
private noncomputable def localEquiv (p : ℕ) [hp : Fact p.Prime] (h : 3 < p) :
    fiber ℚ_[p] ≃ fiber (ZMod p) :=
  ((halves (by norm_num : (2:ℚ_[p])≠0) (by norm_num : (3:ℚ_[p])≠0)).some.symm.trans
    (localRoots p h).some).trans (halves (nz h).1 (nz h).2).some
public noncomputable local instance decSplit :
    DecidableEq (poly ℚ).SplittingField := Classical.decEq _
private lemma geometric : Nat.card (fiber (poly ℚ).SplittingField)=4 := by
  let K := (poly ℚ).SplittingField
  obtain ⟨e⟩ := halves (K:=K) (by norm_num) (by norm_num)
  have four := (card_rootSet_eq_natDegree irr.separable (SplittingField.splits _)).trans (deg ℚ)
  have re : (poly ℚ).rootSet K ≃ {u : K // f u=0} := Equiv.subtypeEquivRight fun u => by
    rw [mem_rootSet_of_ne irr.ne_zero]; simp [poly,f,map_ofNat]
  exact (Nat.card_congr (re.trans e)).symm.trans ((Nat.card_eq_fintype_card).trans four)
end MordellHalves
open MordellHalves WeierstrassCurve WeierstrassCurve.Affine Polynomial
attribute [local instance] splitFact decRoots decSplit decPadic

/-- **Four halves of a Mordell point and their five Frobenius types.**
On y²=x³+2 the point P=(−1,1) satisfies 2P=(17/4,−71/8). By the Nagell–Lutz integral-coordinate
criterion P has infinite order. Its four halves over the splitting field have coordinates
(u,(u³+3u²−4)/2), where f(u)=u⁴+4u³−16u+8 vanishes. None is rational. This is the field of
the halves of P rather than the field obtained by halving the identity.
The discriminant is −2¹⁴·3³. At 5 the quartic is irreducible; at 7 it factors as
(u+1)(u³+3u²+4u+1). At 29, 31 and 127 the respective factorizations are
(u+3)(u+16)(u²+14u+5), (u²+19u+2)(u²+16u+4) and (u+22)(u+26)(u+28)(u+55).
Use the factorization–Frobenius correspondence: at a prime not dividing the discriminant the
irreducible factor degrees give the Frobenius cycle lengths. The four-cycle and three-cycle
force the Galois action on the halves to be the full symmetric group. At every prime p>3
the halves over ℚₚ correspond bijectively to those over 𝔽ₚ. The five primes above give
0,1,2,0,4 halves. Assuming Chebotarev equidistribution of Frobenius, the densities for
0,1,2,3,4 local halves are 3/8,1/3,1/4,0,1/24 respectively.

Source: J. S. Milne, *Elliptic Curves* (2006),
[II, Exercise 5.12, p. 69](https://www.jmilne.org/math/Books/ectext6.pdf#page=77),
[II, Theorem 5.1 and Remark 5.2(c), pp. 64–65](https://www.jmilne.org/math/Books/ectext6.pdf#page=72)
and [IV, Lemma 3.5, p. 112](https://www.jmilne.org/math/Books/ectext6.pdf#page=120).
The halving equation, its Galois group and the local counts are deductions. -/
public theorem four_halves_of_a_mordell_point_and_their_five_frobenius_types :
    (∃ h : (curve ℚ).Nonsingular (17/4) (-71/8),
      (2:ℕ) • Point.some (-1:ℚ) 1 point=Point.some _ _ h) ∧
    ((∀ x y : ℚ, ∀ h : (curve ℚ).Nonsingular x y,IsOfFinAddOrder (Point.some x y h) →
      ∃ z : ℤ,x=z) → ¬IsOfFinAddOrder (Point.some (-1:ℚ) 1 point)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K],(2:K)≠0 → (3:K)≠0 →
      (∀ u v : K,∀ h : (curve K).Nonsingular u v, (2:ℕ) • Point.some u v h=Point.some (-1) 1 point ↔
        u^4+4*u^3-16*u+8=0 ∧ 2*v=u^3+3*u^2-4) ∧
      Nonempty ({u : K // u^4+4*u^3-16*u+8=0} ≃ fiber K)) ∧
    IsEmpty (fiber ℚ) ∧ Irreducible (poly ℚ) ∧ (poly ℤ).discr= -(2^14*3^3) ∧
    Nat.card (fiber (poly ℚ).SplittingField)=4 ∧
    (∀ i : Fin 5,(factors i).prod=poly (ZMod (prime i)) ∧ (∀ z∈factors i,z.Monic ∧ Irreducible z) ∧
      (factors i).map natDegree=(![[4],[1,3],[1,1,2],[2,2],[1,1,1,1]] : Fin 5 → List ℕ) i ∧
      Nat.card {u : ZMod (prime i) // u^4+4*u^3-16*u+8=0}=(![0,1,2,0,4] : Fin 5 → ℕ) i) ∧
    (∀ (p : ℕ) [Fact p.Prime],3<p → Nonempty (fiber ℚ_[p] ≃ fiber (ZMod p))) ∧
    (let ρ := Gal.galActionHom (poly ℚ) (poly ℚ).SplittingField
     (∀ (p : ℕ) [Fact p.Prime],¬p∣6 → ∀ l : List (ZMod p)[X],l.prod=poly (ZMod p) →
       (∀ z∈l,z.Monic ∧ Irreducible z) → ∃ σ : (poly ℚ).Gal,
         (ρ σ).cycleType=↑((l.map natDegree).filter (1<·))) →
       Function.Surjective ρ ∧ ∀ i : Fin 5, ∃ σ : (poly ℚ).Gal,
         (ρ σ).cycleType=↑(((factors i).map natDegree).filter (1<·))) ∧
    (∀ k : Fin 5,Fintype.card {σ : Equiv.Perm (Fin 4) //
      (Finset.univ.filter (fun i => σ i=i)).card=k.val}=(![9,8,6,0,1] : Fin 5 → ℕ) k ∧
      (Fintype.card {σ : Equiv.Perm (Fin 4) // (Finset.univ.filter (fun i => σ i=i)).card=k.val}:ℚ)/
        Fintype.card (Equiv.Perm (Fin 4))=(![3/8,1/3,1/4,0,1/24] : Fin 5 → ℚ) k) := by
  refine ⟨⟨_,twice⟩,infinite,?_,noQ,irr,disc,geometric,?_,?_,group,?_⟩
  · intro K _ _ h2 h3; exact ⟨double h2,halves h2 h3⟩
  · intro i; exact ⟨(factorData i).1,(factorData i).2,degrees i,finiteData i⟩
  · intro p hp h; exact ⟨localEquiv p h⟩
  · intro k; refine ⟨fixCount k,?_⟩; rw [fixCount,Fintype.card_perm,Fintype.card_fin]
    fin_cases k <;> decide +kernel

end MetaMathlibExt
