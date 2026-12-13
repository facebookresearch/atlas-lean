/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourRadicalFactors
open Polynomial Function QuadraticAlgebra
/-- The quadratic map and the zero fiber at depth n. -/
@[expose] public def f {K : Type*} [Field K] (x : K) := x^2-16/9
/-- The three successive quadratic adjunctions. -/
public abbrev Q7 := QuadraticAlgebra ℚ 7 0
public local instance ns7 : Fact (¬IsSquare (7:ℚ)) := ⟨by decide +kernel⟩
private lemma descend {K : Type*} [Field K] [CharZero K] (a d : K) (na : a ≠ 0)
    (h : IsSquare (⟨d, 0⟩ : QuadraticAlgebra K a 0)) : IsSquare d ∨ IsSquare (d / a) := by
  obtain ⟨⟨x,y⟩,e⟩ := h; have re := congrArg QuadraticAlgebra.re e
  have im := congrArg QuadraticAlgebra.im e
  change d=x*x+a*y*y at re; change 0=x*y+y*x+0*y*y at im
  rcases mul_eq_zero.mp (show x*y=0 by linear_combination -im/2) with hx|hy
  · right; refine ⟨y,(div_eq_iff na).mpr ?_⟩; rw [hx] at re; linear_combination re
  · left; refine ⟨x,?_⟩; rw [hy] at re; linear_combination re
public local instance ns10 : Fact (¬IsSquare (10:Q7)) := ⟨by
  intro h; rcases descend (7:ℚ) 10 (by decide) h with e|e <;>
    exact (by decide +kernel : ¬IsSquare _) e⟩
/-- The compositum of the quadratic fields of 7 and 10. -/
public abbrev Q710 := QuadraticAlgebra Q7 10 0
public local instance ns22 : Fact (¬IsSquare (22:Q710)) := ⟨by
  intro h; rcases descend (10:Q7) 22 (by decide +kernel) h with e|e
  · rcases descend (7:ℚ) 22 (by decide) e with v|v <;> exact (by decide +kernel : ¬IsSquare _) v
  · rw [show (22/10:Q7)=(⟨22/10,0⟩:Q7) by decide +kernel] at e
    rcases descend (7:ℚ) (22/10) (by decide) e with v|v <;>
      exact (by decide +kernel : ¬IsSquare _) v⟩
/-- The three-radical splitting field. -/
public abbrev L := QuadraticAlgebra Q710 22 0
/-- The three chosen radicals, in the order √7, √10, √22. -/
@[expose] public def rad : Fin 3 → L := ![⟨⟨⟨0,1⟩,0⟩,0⟩,⟨⟨0,1⟩,0⟩,⟨0,1⟩]
/-- The four quadratic factors of the third iterate in characteristic different from 3. -/
public def factor {K : Type*} [Field K] (i : Fin 4) (x : K) :=
  (![x^2-2*x+2/9,x^2+2*x+2/9,x^2-22/9,x^2-10/9]:Fin 4 → K) i
/-- The third-level leaves, grouped by their four quadratic factors. -/
@[expose] public def leaf : Fin 8 → L := ![1+rad 0/3,1-rad 0/3,-1+rad 0/3,-1-rad 0/3,
  rad 2/3,-rad 2/3,rad 1/3,-rad 1/3]
private lemma sizeL : Module.finrank ℚ L=8 := by
  let b : IsScalarTower ℚ Q7 Q710 := IsScalarTower.of_algebraMap_eq (fun q => by simp)
  let c : IsScalarTower ℚ Q710 L := IsScalarTower.of_algebraMap_eq (fun q => by simp)
  rw [←Module.finrank_mul_finrank ℚ Q710 L,←Module.finrank_mul_finrank ℚ Q7 Q710]
  simp only [QuadraticAlgebra.finrank_eq_two,Nat.reduceMul]
/-- The four parents in the second zero fiber. -/
@[expose] public def roots2 : Fin 4 → L := ![2*rad 0/3,-2*rad 0/3,2/3,-2/3]
private lemma parents :
    ∀ j : Fin 8,f (leaf j)=roots2 ((![0,1,1,0,2,2,3,3]:Fin 8 → Fin 4) j) := by
  decide +kernel
private lemma triple {K : Type*} [Field K] (non : (3 : K) ≠ 0) (x : K) :
    f^[3] x=∏ i : Fin 4,factor i x := by
  change f (f (f x))=_; simp [f,Fin.prod_univ_four,factor]
  have n9 : (9:K)≠0 := by convert mul_ne_zero non non using 1; ring
  field_simp [n9]; ring
private lemma roots {x : L} : f^[3] x=0 ↔ ∃ j : Fin 8,x=leaf j := by
  have lin (j : Fin 4) : factor j x=(x-leaf ⟨2*j.val,by omega⟩)*(x-leaf ⟨2*j.val+1,by omega⟩) := by
    have h : ∀ j : Fin 3,(rad j)^2=(![7,10,22]:Fin 3 → L) j := by decide +kernel
    fin_cases j <;> simp [leaf,factor] <;> ring_nf <;> simp [h] <;> ring
  rw [triple (by decide +kernel),Finset.prod_eq_zero_iff]; constructor
  · rintro ⟨j,_,z⟩; rw [lin] at z; rcases mul_eq_zero.mp z with e|e <;> exact ⟨_,sub_eq_zero.mp e⟩
  · rintro ⟨j,rfl⟩
    exact (by decide +kernel : ∀ j : Fin 8,∃ i∈(Finset.univ : Finset (Fin 4)),
      factor i (leaf j)=0) j
private lemma generate (F : IntermediateField ℚ L) : (∀ j,leaf j∈F) ↔ F=⊤ := by
  constructor
  · intro inc
    have r : ∀ j,rad j∈F := by
      have a := F.mul_mem (F.natCast_mem 3) (F.sub_mem (inc 0) F.one_mem)
      have b := F.mul_mem (F.natCast_mem 3) (inc 6); have c := F.mul_mem (F.natCast_mem 3) (inc 4)
      intro j; fin_cases j <;> first
      | exact (show 3*(leaf 0-1)=rad 0 by decide +kernel) ▸ a
      | exact (show 3*leaf 6=rad 1 by decide +kernel) ▸ b
      | exact (show 3*leaf 4=rad 2 by decide +kernel) ▸ c
    let rat := algebraMap ℚ L
    have all7 (v : Q7) : (⟨⟨v,0⟩,0⟩:L)∈F := by
      have e : (⟨⟨v,0⟩,0⟩:L)=rat v.re+rat v.im*rad 0 := by ext <;> simp [rat,rad]
      exact e ▸ F.add_mem (F.algebraMap_mem _) (F.mul_mem (F.algebraMap_mem _) (r 0))
    have all10 (u : Q710) : (⟨u,0⟩:L)∈F := by
      have e : (⟨u,0⟩:L)=(⟨⟨u.re,0⟩,0⟩:L)+(⟨⟨u.im,0⟩,0⟩:L)*rad 1 := by ext <;> simp [rad]
      exact e ▸ F.add_mem (all7 _) (F.mul_mem (all7 _) (r 1))
    apply top_unique; intro v _; have e : v=(⟨v.re,0⟩:L)+(⟨v.im,0⟩:L)*rad 2 := by ext <;> simp [rad]
    exact e ▸ F.add_mem (all10 _) (F.mul_mem (all10 _) (r 2))
  · rintro rfl; simp
private abbrev Sign := Multiplicative (ZMod 2)
/-- The rational sign of a class modulo two. -/
@[expose] public def eps (a : Multiplicative (ZMod 2)) : ℚ := if a.toAdd=0 then 1 else -1
private lemma eps_mul (a b : Sign) : eps (a*b)=eps a*eps b :=
  (by decide +kernel : ∀ a b : Sign,eps (a*b)=eps a*eps b) a b
private lemma eps_sq (a : Sign) : eps a*eps a=1 := (by decide +kernel : ∀ a : Sign,eps a*eps a=1) a
private def extendFlip {F : Type*} [Field F] [CharZero F] (n : ℕ) (σ : F →+* F) (e : Sign) :
    QuadraticAlgebra F n 0 →+* QuadraticAlgebra F n 0 where
  toFun z := ⟨σ z.re, (eps e:F)*σ z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; ring
  map_mul' x y := by
    have ee : (eps e:F)*(eps e:F)=1 := by exact_mod_cast eps_sq e
    ext <;> simp <;> ring_nf; rw [show (eps e:F)^2=1 from (pow_two _).trans ee,mul_one]
private abbrev S := Fin 3 → Sign
private def flip (i : S) : L →+* L :=
  extendFlip 22 (extendFlip 10 (extendFlip 7 (.id ℚ) (i 0)) (i 1)) (i 2)
private lemma extendComp {F : Type*} [Field F] [CharZero F] (n : ℕ) (a b c : F →+* F)
    (h : ∀ x, a (b x) = c x) (i j : Sign) (x : QuadraticAlgebra F n 0) :
    extendFlip n a i (extendFlip n b j x)=extendFlip n c (i*j) x := by
  ext <;> simp [extendFlip,h,eps_mul]; ring
private lemma flipComp (i j : S) (x : L) : flip i (flip j x)=flip (i*j) x :=
  extendComp _ _ _ _ (extendComp _ _ _ _ (extendComp _ _ _ _ (fun _ => rfl) _ _) _ _) _ _ _
private lemma extendOne {F : Type*} [Field F] [CharZero F] (n : ℕ) (a : F →+* F) (h : ∀ x, a x = x)
    (x : QuadraticAlgebra F n 0) : extendFlip n a 1 x=x := by ext <;> simp [extendFlip,h,eps]
private lemma flipOne (x : L) : flip 1 x=x :=
  extendOne _ _ (extendOne _ _ (extendOne _ _ (fun _ => rfl))) x
private def signHom : S →* (L ≃ₐ[ℚ] L) where
  toFun i :=
    { __ := flip i
      invFun := flip i⁻¹
      left_inv x := by change flip i⁻¹ (flip i x)=x; rw [flipComp,inv_mul_cancel,flipOne]
      right_inv x := by change flip i (flip i⁻¹ x)=x; rw [flipComp,mul_inv_cancel,flipOne]
      commutes' q := by simp }
  map_one' := AlgEquiv.ext flipOne
  map_mul' i j := AlgEquiv.ext fun x => (flipComp i j x).symm
private lemma sigOn (i : S) (k : Fin 3) : signHom i (rad k)=(eps (i k):L)*rad k :=
  (by decide +kernel : ∀ i : S,∀ k : Fin 3,
    signHom i (rad k)=(eps (i k):L)*rad k) i k
private lemma bij : Function.Bijective signHom := by
  have e : Function.Injective signHom := by
    intro a b h; funext i; have eq := congrArg (fun σ : L ≃ₐ[ℚ] L => σ (rad i)) h
    rw [sigOn,sigOn] at eq
    exact (by decide +kernel : ∀ a b : Sign,∀ i : Fin 3,
      (eps a:L)*rad i=(eps b:L)*rad i → a=b) _ _ _ eq
  have fin : Module.Finite ℚ L := Module.finite_of_finrank_pos (by rw [sizeL]; decide)
  have cap : Nat.card (L ≃ₐ[ℚ] L)≤Module.finrank ℚ L :=
    (Nat.card_le_card_of_injective _ (AlgEquiv.coe_toAlgHom_injective (R:=ℚ)
      (A₁:=L) (A₂:=L))).trans (by
      simpa only [Nat.card_eq_fintype_card] using card_algHom_le_finrank ℚ L L)
  apply (Nat.bijective_iff_injective_and_card (f:=signHom)).mpr
  refine ⟨e,le_antisymm (Nat.card_le_card_of_injective _ e) ?_⟩
  rw [sizeL] at cap; simpa [S,Sign,Nat.card_fun] using cap

private lemma levelTwo (x : L) : f^[2] x=0 ↔ ∃ j : Fin 4,x=roots2 j := by
  have e : f^[2] x=(x-roots2 0)*(x-roots2 1)*(x-roots2 2)*(x-roots2 3) := by
    change f (f x)=_; simp [roots2,f]; ring_nf; rw [show rad 0^2=7 by decide +kernel]; ring
  rw [e]; constructor
  · intro h; simp only [mul_eq_zero,sub_eq_zero] at h; rcases h with ((h|h)|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨j,rfl⟩; fin_cases j <;> simp [roots2]
private lemma lowFields (F : IntermediateField ℚ L) :
    (∀ x : L,f x=0 → x∈F) ∧ ((∀ x : L,f^[2] x=0 → x∈F) ↔ rad 0∈F) := by
  constructor
  · intro x h; have eq : (x-4/3)*(x+4/3)=0 := by unfold f at h; linear_combination h
    rcases mul_eq_zero.mp eq with e|e
    · rw [sub_eq_zero.mp e]; exact F.div_mem (F.natCast_mem 4) (F.natCast_mem 3)
    · rw [eq_neg_of_add_eq_zero_left e]
      exact F.neg_mem (F.div_mem (F.natCast_mem 4) (F.natCast_mem 3))
  · constructor
    · intro h; have v := h (roots2 0) ((levelTwo _).mpr ⟨0,rfl⟩)
      exact (show (3/2:L)*roots2 0=rad 0 by decide +kernel) ▸
        F.mul_mem (F.div_mem (F.natCast_mem 3) (F.natCast_mem 2)) v
    · intro h x hx; obtain ⟨j,rfl⟩ := (levelTwo _).mp hx
      have a : 2 * rad 0 / 3 ∈ F := F.div_mem (F.mul_mem (F.natCast_mem 2) h) (F.natCast_mem 3)
      have b : (2/3:L) ∈ F := F.div_mem (F.natCast_mem 2) (F.natCast_mem 3)
      have v : ∀ k : Fin 4,roots2 k=2*rad 0/3 ∨ roots2 k= -(2*rad 0/3) ∨
          roots2 k=2/3 ∨ roots2 k= -(2/3) := by decide +kernel
      rcases v j with e|e|e|e <;> rw [e]
      · exact a
      · exact F.neg_mem a
      · exact b
      · exact F.neg_mem b
/-- The four monic quadratic factors over the rationals. -/
public noncomputable def polynomial (j : Fin 4) : ℚ[X] :=
  (![X^2-2*X+C (2/9),X^2+2*X+C (2/9),X^2-C (22/9),X^2-C (10/9)] : Fin 4 → ℚ[X]) j
private lemma irreducibleFactor (j : Fin 4) : Irreducible (polynomial j) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (polynomial j).natDegree=2 := by
      fin_cases j <;> dsimp [polynomial] <;> compute_degree!
    rw [deg]; decide
  · intro x h; change (polynomial j).eval x=0 at h
    fin_cases j <;> first
    | change ((X^2-2*X+C (2/9):ℚ[X]).eval x)=0 at h
    | change ((X^2+2*X+C (2/9):ℚ[X]).eval x)=0 at h
    | change ((X^2-C (22/9):ℚ[X]).eval x)=0 at h
    | change ((X^2-C (10/9):ℚ[X]).eval x)=0 at h
    all_goals simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat] at h
    · exact (by decide +kernel : ¬IsSquare (7:ℚ)) ⟨3*x-3,by linear_combination -9*h⟩
    · exact (by decide +kernel : ¬IsSquare (7:ℚ)) ⟨3*x+3,by linear_combination -9*h⟩
    · exact (by decide +kernel : ¬IsSquare (22:ℚ)) ⟨3*x,by linear_combination -9*h⟩
    · exact (by decide +kernel : ¬IsSquare (10:ℚ)) ⟨3*x,by linear_combination -9*h⟩
/-- Fixed leaves for all eight sign changes, counted with multiplicity. -/
public def profile : Multiset ℕ := Multiset.ofList [0,2,2,4,4,6,6,8]
private lemma counts :
    (Finset.univ.val.map (fun i : S => (Finset.univ.filter fun j : Fin 8 =>
      signHom i (leaf j)=leaf j).card))=profile := by decide +kernel
private def shift {K : Type*} [Field K] (j : Fin 4) : K := (![3,-3,0,0]:Fin 4 → K) j
private def valRad {K : Type*} [Field K] (j : Fin 4) : K := (![7,7,22,10]:Fin 4 → K) j
private lemma changeSq {K : Type*} [Field K] (nz : (3 : K) ≠ 0) (j : Fin 4) (x : K) :
    factor j x=0 ↔ (3*x-shift j)^2=valRad j := by
  have n9 : (9:K)≠0 := by convert mul_ne_zero nz nz using 1; ring
  fin_cases j <;> first
  | change x^2-2*x+2/9=0 ↔ (3*x-3)^2=7
  | change x^2+2*x+2/9=0 ↔ (3*x- -3)^2=7
  | change x^2-22/9=0 ↔ (3*x-0)^2=22
  | change x^2-10/9=0 ↔ (3*x-0)^2=10
  all_goals constructor <;> intro h <;>
    field_simp [n9] at h ⊢ <;> linear_combination h
private lemma finiteCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (n2 : (2 : K) ≠ 0) (n3 : (3 : K) ≠ 0) (n5 : (5 : K) ≠ 0) (n7 : (7 : K) ≠ 0) (n11 :
      (11 : K) ≠ 0) :
    Nat.card {x : K // f^[3] x=0}=4*(if IsSquare (7:K) then 1 else 0)+
      2*(if IsSquare (10:K) then 1 else 0)+2*(if IsSquare (22:K) then 1 else 0) := by
  classical
  let S (j : Fin 4) := Finset.univ.filter fun x : K => factor j x=0
  have h3 (x : K) := triple n3 x
  have eqS : (Finset.univ.filter fun x : K => f^[3] x=0)=Finset.univ.biUnion S := by
    ext; simp [h3,Finset.prod_eq_zero_iff,S]
  have dis : (↑(Finset.univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint S := by
    intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro x hi hj
    have ni := (changeSq n3 i x).mp ((Finset.mem_filter.mp hi).2)
    have nj := (changeSq n3 j x).mp ((Finset.mem_filter.mp hj).2)
    have hp : (6:K)≠0 := by convert mul_ne_zero n2 n3 using 1; ring
    have n12 : (12:K)≠0 := by convert mul_ne_zero n2 hp using 1; ring
    have one (y : K) (a : (y-3)^2=7) (b : (y+3)^2=7) : False := by
      have z : (12:K)*y=0 := by linear_combination b-a
      rw [(mul_eq_zero.mp z).resolve_left n12] at a; exact n2 (by linear_combination a)
    have two (y : K) (a : (y-3)^2=7) (b : y^2=22) : False := by
      have z : (6:K)*(y-4)=0 := by linear_combination b-a
      rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hp)] at b
      exact hp (by linear_combination -b)
    have three (y : K) (a : (y-3)^2=7) (b : y^2=10) : False := by
      have z : (6:K)*(y-2)=0 := by linear_combination b-a
      rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hp)] at b
      exact hp (by linear_combination -b)
    have two' (y : K) (a : (y+3)^2=7) (b : y^2=22) :=
      two (-y) (by linear_combination a) (by linear_combination b)
    have three' (y : K) (a : (y+3)^2=7) (b : y^2=10) :=
      three (-y) (by linear_combination a) (by linear_combination b)
    fin_cases i <;> fin_cases j <;> try exact ne rfl
    all_goals dsimp [shift,valRad] at ni nj
    all_goals simp only [sub_neg_eq_add,sub_zero] at ni nj
    all_goals first
    | exact one _ ni nj
    | exact one _ nj ni
    | exact two _ ni nj
    | exact two _ nj ni
    | exact two' _ ni nj
    | exact two' _ nj ni
    | exact three _ ni nj
    | exact three _ nj ni
    | exact three' _ ni nj
    | exact three' _ nj ni
    | exact n12 (by linear_combination ni-nj)
    | exact n12 (by linear_combination nj-ni)
  have size (j : Fin 4) : (S j).card=if IsSquare (valRad (K:=K) j) then 2 else 0 := by
    let a := valRad (K:=K) j
    have n10 : (10:K)≠0 := by convert mul_ne_zero n2 n5 using 1; ring
    have n22 : (22:K)≠0 := by convert mul_ne_zero n2 n11 using 1; ring
    have nz : a≠0 := by fin_cases j <;> first | exact n7 | exact n10 | exact n22
    let e : {x : K // factor j x=0} ≃ {u : K // u^2=a} :=
      { toFun x := ⟨3*x.val-shift j,(changeSq n3 j x.val).mp x.prop⟩
        invFun u := ⟨(u.val+shift j)/3,(changeSq n3 j _).mpr (by
          rw [show 3*((u.val+shift j)/3)-shift j=u.val by field_simp; ring]
          exact u.prop)⟩
        left_inv x := Subtype.ext (by field_simp; ring)
        right_inv x := Subtype.ext (by field_simp; ring) }
    rw [show (S j).card=Fintype.card {x : K // factor j x=0} by
      simp [S,Fintype.card_subtype],Fintype.card_congr e]
    by_cases sq : IsSquare a
    · obtain ⟨r,hr⟩ := sq
      have ne : r≠ -r := by
        intro e; apply nz; rw [hr]
        have v := mul_ne_zero n2 (show r≠0 by intro z; simp only [z,zero_mul] at hr; exact nz hr)
        exact (v (by linear_combination e)).elim
      have iff (x : K) : x^2=a ↔ x∈({r,-r}:Finset K) := by
        rw [hr,←pow_two,sq_eq_sq_iff_eq_or_eq_neg]; simp
      rw [Fintype.card_congr (Equiv.subtypeEquivRight iff),Fintype.card_coe,ite_eq_left ⟨r,hr⟩]
      simp [ne]
    · rw [ite_eq_right sq,Fintype.card_eq_zero_iff]
      exact ⟨fun x => sq ⟨x.val,x.prop.symm.trans (pow_two _)⟩⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eqS,Finset.card_biUnion dis,
    Fin.sum_univ_four,size,size,size,size]
  dsimp [valRad]
  by_cases h : IsSquare (7:K) <;> by_cases i : IsSquare (10:K) <;>
    by_cases j : IsSquare (22:K) <;> simp [h,i,j]

end FourRadicalFactors
open FourRadicalFactors Polynomial Function
attribute [local instance] ns7 ns10 ns22

/-- **Four quadratic factors and the third preimage field of the map x²−16/9.**
For f(X)=X²−16/9, the three successive zero fibers have 2, 4 and 8 points.
The first consists of ±4/3; the second consists of ±2/3 and ±2√7/3. The third iterate is
(X²−2X+2/9)(X²+2X+2/9)(X²−22/9)(X²−10/9); all four factors are irreducible over ℚ.
The eight roots are 1±√7/3, −1±√7/3, ±√22/3 and ±√10/3. Applying f sends the first
four to 2√7/3, −2√7/3, −2√7/3, 2√7/3, and the last four to 2/3, 2/3, −2/3, −2/3.
The respective splitting fields are ℚ, ℚ(√7) and L=ℚ(√7,√10,√22). The extension L/ℚ has
degree eight, and its Galois group C₂³ acts by independent signs on the three radicals.
Among its eight automorphisms the numbers of fixed leaves are 0,2,2,4,4,6,6,8.
In every finite field of characteristic different from 2,3,5,7,11, put e(d)=1 if d is a
square and e(d)=0 otherwise. The third iterate has exactly 4e(7)+2e(10)+2e(22) roots;
the other irreducible factors are quadratic.

Source: Rafe Jones, *Galois representations from pre-image trees: an arboreal survey*,
[§5, pp. 26–27](https://arxiv.org/pdf/1402.6018#page=27), gives the third-iterate
factorization. The splitting fields, sign action and finite-field root count are deduced here. -/
public theorem
    four_quadratic_factors_and_the_third_preimage_field_of_the_map_x_squared_minus_sixteen_ninths
    :
    (∀ x : ℚ,(f^[3] x)=∏ i : Fin 4,factor i x) ∧ (∀ j,Irreducible (polynomial j)) ∧
    Injective leaf ∧ (∀ x : L,f^[3] x=0 ↔ ∃ j,x=leaf j) ∧
    (∀ j : Fin 8,f (leaf j)=roots2 ((![0,1,1,0,2,2,3,3] : Fin 8 → Fin 4) j)) ∧
    (∀ F : IntermediateField ℚ L,(∀ x : L,f x=0 → x∈F) ∧
      ((∀ x : L,f^[2] x=0 → x∈F) ↔ rad 0∈F) ∧ ((∀ j,leaf j∈F) ↔ F=⊤)) ∧
    Module.finrank ℚ L=8 ∧ (∃ E : (Fin 3 → Multiplicative (ZMod 2)) ≃* (L ≃ₐ[ℚ] L),
      (∀ i j,E i (rad j)=(eps (i j):L)*rad j) ∧
      Finset.univ.val.map (fun i => (Finset.univ.filter fun j : Fin 8 =>
        E i (leaf j)=leaf j).card)=profile) ∧
    (∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K],(2:K)≠0 → (3:K)≠0 → (5:K)≠0 →
      (7:K)≠0 → (11:K)≠0 → Nat.card {x : K // f^[3] x=0}=
        4*(if IsSquare (7:K) then 1 else 0)+2*(if IsSquare (10:K) then 1 else 0)+
        2*(if IsSquare (22:K) then 1 else 0)) := by
  refine ⟨triple (by decide),irreducibleFactor,?_,fun _ => roots,parents,?_,sizeL,?_,
    fun _ _ _ _ => finiteCount⟩
  · intro i j; exact (by decide +kernel : ∀ i j : Fin 8,leaf i=leaf j → i=j) i j
  · intro F; exact ⟨(lowFields F).1,(lowFields F).2,generate F⟩
  · exact ⟨MulEquiv.ofBijective FourRadicalFactors.signHom bij,sigOn,counts⟩
end MetaMathlibExt
