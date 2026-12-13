/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Essential57
open Matrix
noncomputable section
public abbrev V := Fin 18→ℤ
public abbrev B := Fin 17→ℤ
/-- Basis vectors in the two sum-constrained coordinate blocks. -/
public def U : Matrix (Fin 18) (Fin 17) ℤ := fun i j =>
  if j.val<5 then (if i.val=j.val then 1 else if i.val=j.val+1 then -1 else 0)
  else if j.val<16 then (if i.val=j.val+1 then 1 else if i.val=j.val+2 then -1 else 0)
  else if i.val<3 ∨ i.val=6 then -1 else 0
/-- The positive definite bordered Cartan matrix. -/
public def gram : Matrix (Fin 17) (Fin 17) ℤ := (U : Matrix _ _ ℤ).transpose*U
private def cartan : Matrix (Fin 17) (Fin 17) ℤ := fun i j =>
  if i=j then (if i=16 then 4 else 2) else if (i=16 ∧ (j=2 ∨ j=5)) ∨ (j=16 ∧ (i=2 ∨ i=5)) then -1
  else if i.val<16 ∧ j.val<16 ∧ ((i.val+1=j.val ∧ i.val≠4) ∨ (j.val+1=i.val ∧
    j.val≠4)) then -1 else 0
private lemma form : gram=cartan := by decide +kernel
private def basisDiag : Fin 17→ℚ := ![2, (3/2), (4/3), (5/4), (6/5), 2, (3/2), (4/3), (5/4),
    (6/5), (7/6), (8/7), (9/8), (10/9), (11/10), (12/11), (19/12)]
private def basisLower (i j : Fin 17) : ℚ :=
  if i=j then 1 else if i=1 ∧ j=0 then (-1/2) else
  if i=2 ∧ j=1 then (-2/3) else
  if i=3 ∧ j=2 then (-3/4) else
  if i=4 ∧ j=3 then (-4/5) else
  if i=6 ∧ j=5 then (-1/2) else
  if i=7 ∧ j=6 then (-2/3) else
  if i=8 ∧ j=7 then (-3/4) else
  if i=9 ∧ j=8 then (-4/5) else
  if i=10 ∧ j=9 then (-5/6) else
  if i=11 ∧ j=10 then (-6/7) else
  if i=12 ∧ j=11 then (-7/8) else
  if i=13 ∧ j=12 then (-8/9) else
  if i=14 ∧ j=13 then (-9/10) else
  if i=15 ∧ j=14 then (-10/11) else
  if i=16 ∧ j=2 then (-3/4) else
  if i=16 ∧ j=3 then (-3/5) else
  if i=16 ∧ j=4 then (-1/2) else
  if i=16 ∧ j=5 then (-1/2) else
  if i=16 ∧ j=6 then (-1/3) else
  if i=16 ∧ j=7 then (-1/4) else
  if i=16 ∧ j=8 then (-1/5) else
  if i=16 ∧ j=9 then (-1/6) else
  if i=16 ∧ j=10 then (-1/7) else
  if i=16 ∧ j=11 then (-1/8) else
  if i=16 ∧ j=12 then (-1/9) else
  if i=16 ∧ j=13 then (-1/10) else
  if i=16 ∧ j=14 then (-1/11) else
  if i=16 ∧ j=15 then (-1/12) else 0
-- The matrix is checked against its rational triangular factors.
set_option maxRecDepth 4096 in
private lemma basisDet : (gram).det=(114:ℤ) := by
  let A : Matrix (Fin 17) (Fin 17) ℤ := cartan
  let L : Matrix (Fin 17) (Fin 17) ℚ := basisLower
  let d := basisDiag
  have cert : (Int.castRingHom ℚ).mapMatrix A=(L*Matrix.diagonal d)*L.transpose := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    exact (by decide +kernel : ∀ i j : Fin 17,((A i j:ℤ):ℚ)=∑ k,L i k*d k*L j k) i j
  have tri : L.IsLowerTriangular := (by decide +kernel : ∀ i j : Fin 17,i<j → L i j=0)
  have ld : L.det=1 := (Matrix.det_of_isLowerTriangular _ tri).trans (by decide +kernel)
  have h := congrArg Matrix.det cert
  rw [←RingHom.map_det,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,
    ld,one_mul,mul_one] at h
  have dval : (∏ i,d i)=(114:ℚ) := by decide +kernel
  rw [form]; exact Int.cast_injective (α:=ℚ) (h.trans dval)
public def delta (i : Fin 18) : ℤ := if i.val<6 then 1 else -3
private def tail (i : Fin 18) : ℤ := if i.val<6 then 0 else 1
/-- The integer-coordinate lattice. The first block sum equals three times the second. -/
public abbrev valid (x : V) : Prop := delta ⬝ᵥ x=0
private def recover : Matrix (Fin 17) (Fin 18) ℤ :=
  ![![1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, 0, 0, 0, 0, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2],
    ![1, 1, 1, 0, 0, 0, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3],
    ![1, 1, 1, 1, 0, 0, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3],
    ![1, 1, 1, 1, 1, 0, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]
private lemma leftInverse : (recover : Matrix _ _ ℤ)*U=1 := by decide +kernel
private lemma rightInverse : (U : Matrix _ _ ℤ)*recover=1-(Matrix.vecMulVec (Pi.single
    (5:Fin 18) (1:ℤ)) delta) := by decide +kernel
private lemma allCoordinates (x : V) : valid x ↔ ∃ y : B,(U : Matrix _ _ ℤ).mulVec y=x := by
  constructor
  · intro h; refine ⟨(recover : Matrix _ _ ℤ).mulVec x,?_⟩
    rw [mulVec_mulVec,rightInverse,Matrix.sub_mulVec,one_mulVec,Matrix.vecMulVec_mulVec]
    change delta ⬝ᵥ x=0 at h; simp [h]
  · rintro ⟨y,rfl⟩; change delta ⬝ᵥ (U : Matrix _ _ ℤ).mulVec y=0
    rw [dotProduct_mulVec,show Matrix.vecMul delta U=0 by decide +kernel,zero_dotProduct]
/-- Squared length in integral coordinates. -/
public def len (x : V) := ∑ i,x i^2
/-- Coefficient of the added section. -/
public def degree (x : V) := -(tail ⬝ᵥ x)
private lemma degEq (y : B) : degree ((U : Matrix _ _ ℤ).mulVec y)=y 16 := by
  unfold degree
  rw [dotProduct_mulVec,show Matrix.vecMul tail U=Pi.single 16 (-1) by decide +kernel]; simp
private lemma sumRelation {x : V} (h : valid x) : (∑ i,x i)= -4*degree x := by
  have e : (fun i : Fin 18 => (1:ℤ))=delta+4 • tail := by decide +kernel
  calc
    ∑ i,x i = (fun _ : Fin 18 => (1:ℤ)) ⬝ᵥ x := by simp [dotProduct]
    _ = _ := by rw [e,add_dotProduct,smul_dotProduct,show delta ⬝ᵥ x=0 from h]; simp [degree]
private lemma bound {x : V} (h : valid x) : 4*degree x≤len x ∧ -4*degree x≤len x := by
  have basic (z : ℤ) : z≤z^2 := by
    rcases le_or_gt z 0 with h|h
    · nlinarith [sq_nonneg z]
    · have k : 0≤z-1 := by omega
      nlinarith [mul_nonneg h.le k]
  have lo : ∑ i,-x i ≤∑ i,x i^2 := Finset.sum_le_sum (fun i _ => by
      simpa only [neg_sq] using basic (-x i))
  have hi : ∑ i,x i ≤∑ i,x i^2 := Finset.sum_le_sum (fun i _ => basic _)
  rw [Finset.sum_neg_distrib,sumRelation h] at lo; rw [sumRelation h] at hi
  exact ⟨by simpa [len] using lo,hi⟩
/-- Projection perpendicular to the two root blocks. -/
public def weight (i : Fin 18) : ℚ := if i.val<6 then -1/2 else -1/12
/-- The second fundamental weight in the first block. -/
public def lam (i : Fin 18) : ℚ := if i.val<2 then 2/3 else if i.val<6 then -1/3 else 0
private lemma weights : weight ⬝ᵥ weight=19/12 ∧ lam ⬝ᵥ lam=4/3 ∧
    (∀ j : Fin 17,weight ⬝ᵥ (fun i => (U i j:ℚ))=(if j=16 then 19/12 else 0)) ∧
    (∀ j : Fin 17,lam ⬝ᵥ (fun i => (U i j:ℚ))=(if j=1 then 1 else if j=16 then -1 else 0)) := by
      decide +kernel
private lemma proj (x : V) (h : valid x) : (len x:ℚ)=19/12*(degree x:ℚ)^2+
    ∑ i,((x i:ℚ)-(degree x:ℚ)*weight i)^2 := by
  obtain ⟨y,rfl⟩ := (allCoordinates x).mp h; let M := U.map (Int.castRingHom ℚ)
  let w : Fin 17→ℚ := fun j => (y j:ℚ); have c : ∀ i,(((U : Matrix _ _ ℤ).mulVec y
    i:ℤ):ℚ)=M.mulVec w i := by intro i; simp [M,w,mulVec,dotProduct]
  have v : weight ⬝ᵥ M.mulVec w=(19/12)*w 16 := by
    rw [dotProduct_mulVec]; have q : Matrix.vecMul weight M=Pi.single 16 (19/12:ℚ) := by
      funext j; have e := weights.2.2.1 j; simpa [M,vecMul,Pi.single_apply,eq_comm] using e
    rw [q]; simp
  rw [degEq]; unfold len; push_cast; simp_rw [c]; change _=19/12*(w 16)^2+_
  have split : ∀ i : Fin 18,(M.mulVec w i-w 16*weight i)^2=(M.mulVec w i)^2-(2*w 16)*(weight
    i*M.mulVec w i)+(w 16)^2*(weight i)^2 := fun i => by ring
  change (∑ i,(M.mulVec w i)^2)=19/12*(w 16)^2+(∑ i,(M.mulVec w i-w 16*weight i)^2)
  simp_rw [split]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change _=19/12*(w 16)^2+(_-2*w 16*(weight ⬝ᵥ M.mulVec w)+w 16^2*_); rw [v]
  have sq : (∑ i,weight i^2)=19/12 := by simpa [dotProduct,sq] using weights.1
  rw [sq]; ring
/-- The roots of the integral essential lattice. -/
public def Roots := {x : V | valid x ∧ len x=2}
private abbrev ZV (n : ℕ) := Fin n→ℤ
private def norm {n : ℕ} (v : ZV n) := ∑ i,v i^2
private def mass {n : ℕ} (v : ZV n) := ∑ i,v i
private lemma supportTwo {n : ℕ} (v : ZV n) (h : norm v = 2) : ∃ i j : Fin n, i<j ∧
    (v i=1 ∨ v i= -1) ∧ (v j=1 ∨ v j= -1) ∧ ∀ k,k≠i → k≠j → v k=0 := by
  let S := Finset.univ.filter (fun i => v i≠0)
  have small (i : Fin n) : v i=0 ∨ v i=1 ∨ v i= -1 := by
    have b := Finset.single_le_sum (f:=fun k : Fin n => v k^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
    change v i^2≤norm v at b; rw [h] at b
    by_contra! k; rcases le_or_gt (v i) 0 with z|z
    · have : v i≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show v i+2≤0 by omega) (show v i-2≤0 by omega)]
    · have : 2≤v i := by omega
      nlinarith [mul_nonneg (show 0≤v i-2 by omega) (show 0≤v i+2 by omega)]
  have count : (S.card:ℤ)=norm v := by
    dsimp [S,norm]; rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro i _; rcases small i with hv|hv|hv <;> rw [hv] <;> norm_num
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp (show S.card=2 by rw [h] at count; omega)
  have hit (k : Fin n) : v k≠0 ↔ k=i ∨ k=j := by
    have hz : k∈S ↔ v k≠0 := by simp [S]
    simp only [←hz,e,Finset.mem_insert,Finset.mem_singleton]
  have hi := (small i).resolve_left ((hit i).mpr (Or.inl rfl))
  have hj := (small j).resolve_left ((hit j).mpr (Or.inr rfl))
  have off (k) (ki : k≠i) (kj : k≠j) : v k=0 := by by_contra q; exact ((hit k).mp q).elim ki kj
  rcases lt_or_gt_of_ne ij with k|k
  · exact ⟨i,j,k,hi,hj,off⟩
  · exact ⟨j,i,k,hj,hi,fun k a b => off k b a⟩
private abbrev Code (n : ℕ) := Fin n × Fin n × Bool × Bool
private def keys (n : ℕ) (sumZero : Bool) := Finset.univ.filter (fun c : Code n => c.1<c.2.1 ∧
    (sumZero=true → c.2.2.1≠c.2.2.2))
private def sign (b : Bool) : ℤ := if b then 1 else -1
private def vec {n : ℕ} (c : Code n) (k : Fin n) : ℤ := if k=c.1 then sign c.2.2.1 else if
    k=c.2.1 then sign c.2.2.2 else 0
private lemma injVec {n : ℕ} {b : Bool} : Set.InjOn (vec (n:=n)) (keys n b) := by
  rintro ⟨i,j,u,v⟩ hc ⟨i',j',u',v'⟩ hd eq; have ij : i<j := (Finset.mem_filter.mp hc).2.1
  have ij' : i'<j' := (Finset.mem_filter.mp hd).2.1
  have support (i j k : Fin n) (u v : Bool) : vec (i,j,u,v) k≠0 ↔ k=i ∨ k=j := by
    cases u <;> cases v <;> unfold vec sign <;> dsimp only <;> split_ifs <;> simp_all
  have pair (x : Fin n) : (x=i ∨ x=j) ↔ x=i' ∨ x=j' := by
    rw [←support i j x u v,←support i' j' x u' v',eq]
  have lo := (pair i).mp (Or.inl rfl); have hi := (pair j).mp (Or.inr rfl)
  have lo' := (pair i').mpr (Or.inl rfl); have hi' := (pair j').mpr (Or.inr rfl)
  obtain rfl : i=i' := by omega
  obtain rfl : j=j' := by omega
  have a := congrFun eq i; have b := congrFun eq j; dsimp [vec] at a b
  simp [ij.ne.symm] at a b
  cases u <;> cases u' <;> cases v <;> cases v' <;> simp_all [sign]
private lemma cardRoots {n : ℕ} (b : Bool) :
    ({v : ZV n | norm v=2 ∧ (if b then mass v=0 else Even (mass v))}:Set _).ncard=(keys n
      b).card := by
  have eq : {v : ZV n | norm v=2 ∧ (if b then mass v=0 else Even (mass v))}=vec ''
    (keys n b : Set (Code n)) := by
    ext v; constructor
    · rintro ⟨hn,hm⟩; obtain ⟨i,j,lt,hi,hj,off⟩ := supportTwo v hn
      have sum : mass v=v i+v j := Finset.sum_eq_add i j lt.ne (fun k _ e => off k e.1 e.2)
        (by simp) (by simp)
      let a := decide (v i=1); let c := decide (v j=1)
      have ha : sign a=v i := by rcases hi with h|h <;> simp [a,sign,h]
      have hc : sign c=v j := by rcases hj with h|h <;> simp [c,sign,h]
      refine ⟨(i,j,a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,?_⟩,?_⟩
      · intro z; subst b; simp only [ite_true] at hm; intro h
        have H : v i=v j := ha.symm.trans ((congrArg sign h).trans hc); omega
      · funext k; by_cases ei : k=i
        · simpa [vec,ei] using ha
        · by_cases ej : k=j
          · simpa [vec,ei,ej,lt.ne.symm] using hc
          · simp [vec,ei,ej,off _ ei ej]
    · rintro ⟨⟨i,j,a,c⟩,mem,rfl⟩; obtain ⟨lt,diff⟩ := (Finset.mem_filter.mp mem).2
      have sum (p : ℤ→ℤ) (h : p 0=0) : (∑ k,p (vec (i,j,a,c) k))=p (sign a)+p (sign c) := by
        rw [Finset.sum_eq_add i j (show i≠j from lt.ne) (by intro k _ e; simp [vec,e.1,e.2,
          h]) (by simp) (by simp)]; simp [vec,lt.ne.symm]
      change norm _=2 ∧ _; constructor
      · unfold norm; rw [sum (·^2) (by norm_num)]; cases a <;> cases c <;> decide
      · have h := sum id rfl; change mass (vec (i,j,a,c))=sign a+sign c at h
        cases b <;> cases a <;> cases c <;> simp_all [sign]
  rw [eq,←Finset.coe_image,Set.ncard_coe_finset,Finset.card_image_iff.mpr injVec]
set_option maxHeartbeats 1200000 in
-- The kernel checks all norm-two support codes in eighteen coordinates.
private lemma rootCount : Roots.ncard=162 := by
  let A := (keys 18 true).filter (fun c => decide (valid (vec c)))
  have eq : Roots=vec '' (A:Set (Code 18)) := by
    ext x; constructor
    · rintro ⟨h,hn⟩; have k := bound h; have z : degree x=0 := by omega
      have sm : mass x=0 := by change (∑ i,x i)=0; rw [sumRelation h,z]; ring
      obtain ⟨i,j,lt,hi,hj,off⟩ := supportTwo x hn
      have v : x i+x j=0 := (Finset.sum_eq_add i j lt.ne (fun k _ e => off k e.1 e.2)
        (by simp) (by simp)).symm.trans sm
      let a := decide (x i=1); let b := decide (x j=1)
      have ha : sign a=x i := by rcases hi with q|q <;> simp [a,sign,q]
      have hb : sign b=x j := by rcases hj with q|q <;> simp [b,sign,q]
      have neq : a≠b := fun e => by have zz := (ha.symm.trans (congrArg sign e)).trans hb; omega
      have q : vec (i,j,a,b)=x := by
        funext k; by_cases a1 : k=i
        · simpa [vec,a1] using ha
        · by_cases b1 : k=j
          · simpa [vec,b1,lt.ne.symm] using hb
          · simp [vec,a1,b1,off k a1 b1]
      refine ⟨(i,j,a,b),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,
        fun _ => neq⟩,?_⟩,q⟩
      simpa [q] using h
    · rintro ⟨c,h,rfl⟩; obtain ⟨kc,ok⟩ := Finset.mem_filter.mp h
      have twice : ∀ c : Code 18,c.1<c.2.1 → len (vec c)=2 := by decide +kernel
      exact ⟨of_decide_eq_true ok,twice c (Finset.mem_filter.mp kc).2.1⟩
  rw [eq,←Finset.coe_image,Set.ncard_coe_finset,Finset.card_image_iff.mpr (injVec.mono
    (Finset.filter_subset ..))]
  decide +kernel

/-- The discriminant group in the integral Gram basis. -/
public abbrev DiscGroup := B ⧸ (Matrix.toLin' gram).range
private lemma discSize : Nat.card DiscGroup=114 := by
  let f := Matrix.toLin' gram
  have nz : gram.det≠0 := by rw [basisDet]; decide
  have inj : Function.Injective f := by
    intro u v h; apply sub_eq_zero.mp; apply Matrix.eq_zero_of_mulVec_eq_zero nz
    change f (u-v)=0; rw [map_sub,h,sub_self]
  let e := LinearEquiv.ofInjective f inj
  have h := Submodule.natAbs_det_equiv f.range e.toAddEquiv
  have eq : f.range.subtype ∘ₗ (e.toAddEquiv:B→+f.range).toIntLinearMap=f := by ext x; rfl
  rw [eq,LinearMap.det_toLin',basisDet] at h; exact h.symm
private def w : B := ![-1,-2,-3,-40,37,33,30,27,24,21,18,15,12,9,6,3,36]
private def fmod : B→ₗ[ℤ]ZMod 114 := AddMonoidHom.toIntLinearMap {
  toFun := fun x => ((w ⬝ᵥ x:ℤ):ZMod 114)
  map_zero' := by simp
  map_add' := fun x y => by simp [dotProduct_add] }
private lemma vanishes : (Matrix.toLin' gram).range≤fmod.ker := by
  rintro _ ⟨x,rfl⟩; change ((w ⬝ᵥ gram.mulVec x:ℤ):ZMod 114)=0
  have cert : Matrix.vecMul w gram=114 • (![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]:B) := by
    decide +kernel
  rw [dotProduct_mulVec,cert,smul_dotProduct]; simp [show (114:ZMod 114)=0 from by decide +kernel]
private noncomputable def discEquiv : DiscGroup ≃+ ZMod 114 := by
  let f := (Matrix.toLin' gram).range.liftQ fmod vanishes
  have sur : Function.Surjective f := by
    intro b; obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
    refine ⟨Submodule.Quotient.mk (Pi.single (0:Fin 17) (-n)),?_⟩
    change ((w ⬝ᵥ Pi.single 0 (-n):ℤ):ZMod 114)=n; simp [w]
  have fn : Finite DiscGroup := Nat.finite_of_card_ne_zero (discSize ▸ (by decide : 114≠0))
  exact AddEquiv.ofBijective f.toAddMonoidHom ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨sur,discSize.trans (Nat.card_zmod 114).symm⟩)
private lemma nonneg (x : V) : 0≤len x := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma definite (x : V) (n : x ≠ 0) : 0<len x := by
  apply lt_of_le_of_ne (nonneg x); intro h; apply n; funext i; apply sq_eq_zero_iff.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k))).mp h.symm i
    (Finset.mem_univ _)
/-- The last coordinate in the integral basis of the sixteen simple roots together with the
additional section. -/
public def last : B→+ℤ := {toFun := fun y => y 16,map_zero' := rfl,map_add' := fun _ _ => rfl}
private noncomputable def quotient : B ⧸ last.ker ≃+ ℤ :=
    QuotientAddGroup.quotientKerEquivOfSurjective last (fun z => ⟨Pi.single 16 z,by simp [last]⟩)
private lemma integerSquare (z : ℤ) : z≤z^2 ∧ -z≤z^2 := by
  have h (w : ℤ) : w≤w^2 := by
    rcases le_or_gt w 0 with k|k
    · nlinarith [sq_nonneg w]
    · nlinarith [mul_nonneg k.le (show 0≤w-1 by omega)]
  exact ⟨h z,by simpa only [neg_sq] using h (-z)⟩
private lemma minWeight {n : ℕ} (p : Fin n → ℤ) (m : ℤ) (total : ∑ i, p i = m) (hn : 0 < n) :
    |(m:ℚ)|-(m:ℚ)^2/n≤∑ i,((p i:ℚ)-(m:ℚ)/n)^2 := by
  have lo := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (integerSquare (p i)).2)
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (integerSquare (p i)).1)
  rw [Finset.sum_neg_distrib,total] at lo; rw [total] at hi
  have ab : |m|≤∑ i,p i^2 := abs_le.mpr ⟨by linarith,hi⟩
  have aq : |(m:ℚ)|≤∑ i,(p i:ℚ)^2 := by exact_mod_cast ab
  have tt : ∑ i,(p i:ℚ)=(m:ℚ) := by exact_mod_cast total
  have nn : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  have spl (x : ℚ) : (x-(m:ℚ)/n)^2=x^2-x*(2*m/n)+((m:ℚ)/n)^2 := by ring
  simp_rw [spl]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,tt,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have eq : (m:ℚ)*(2*m/n)-(n:ℚ)*((m:ℚ)/n)^2=(m:ℚ)^2/n := by field_simp; ring
  linarith
private lemma cosets : (∀ p : Fin 6→ℤ,(∑ i,p i)=3 → (9/6:ℚ)≤∑ i,((p i:ℚ)-1/2)^2) ∧
    (∀ p : Fin 12→ℤ,(∑ i,p i)=1 → (11/12:ℚ)≤∑ i,((p i:ℚ)-1/12)^2) ∧
    (∃ p : Fin 6→ℤ,(∑ i,p i)=3 ∧ (∑ i,((p i:ℚ)-1/2)^2)=9/6) ∧
    (∃ p : Fin 12→ℤ,(∑ i,p i)=1 ∧ (∑ i,((p i:ℚ)-1/12)^2)=11/12) := by
  refine ⟨fun p h => ?_,fun p h => ?_,⟨![1,1,1,0,0,0],by decide +kernel⟩,⟨Pi.single 0 1,
    by decide +kernel⟩⟩
  · have z := minWeight p 3 h (by decide); norm_num at z ⊢; exact z
  · have z := minWeight p 1 h (by decide); norm_num at z ⊢; exact z
end
end Essential57
open Essential57 Matrix

/-- **The roots and discriminant of the rank-seventeen lattice at level fifty-seven.**
The Shimura base is v²=4(r−1)(r²−2)+1, or y²+y=r³−r²−2r+2. Model the essential lattice by
integer vectors in two blocks of 6 and 12 coordinates, with sums −3k and −k. The norm is the
sum of all eighteen squares. At k=0 the two sum-zero blocks are A₅ and A₁₁. Adjoin a vector
of norm four with −1 in the first three positions of the first block and the first position
of the second. It pairs to −1 with the third and first simple roots of the respective blocks,
and to zero with the others. These seventeen vectors form an integral basis.

The projection perpendicular to the two sum-zero blocks has squared length 19k²/12.
At k=±1 the two weight cosets have minima 9/6 and 11/12. In fact the integral norm is at least
4|k|, so every norm-two vector belongs to A₅ or A₁₁. There are 30+132=162 roots. The lattice
is positive definite, its discriminant group is cyclic of order 114, and the quotient by
the two root blocks is infinite cyclic. The second A₅ fundamental weight has norm 4/3
and still pairs integrally with the whole lattice, including the added generator.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§5, equation (14), pp. 12–13](https://arxiv.org/pdf/0802.1301#page=13). The
fiber and section incidences identify the lattice; its integral and metric data are derived here. -/
public theorem the_roots_and_discriminant_of_the_rank_seventeen_lattice_at_level_fifty_seven :
    gram.det=114 ∧ Nat.card DiscGroup=114 ∧ Nonempty (DiscGroup ≃+ ZMod 114) ∧ Nonempty
      (B ⧸ last.ker ≃+ ℤ) ∧
    (∀ x : V,valid x ↔ ∃ y : B,U.mulVec y=x) ∧ (∀ x : V,x≠0 → 0<len x) ∧
    (∀ x : V,valid x → 4*degree x≤len x ∧ -4*degree x≤len x) ∧ Roots.ncard=162 ∧
    (∀ x : V,valid x → (len x:ℚ)=19/12*(degree x:ℚ)^2+∑ i,((x i:ℚ)-(degree x:ℚ)*weight i)^2) ∧
    (∀ p : Fin 6→ℤ,(∑ i,p i)=3 → (9/6:ℚ)≤∑ i,((p i:ℚ)-1/2)^2) ∧
    (∀ p : Fin 12→ℤ,(∑ i,p i)=1 → (11/12:ℚ)≤∑ i,((p i:ℚ)-1/12)^2) ∧
    (lam ⬝ᵥ lam=4/3) ∧ (∀ j : Fin 17,lam ⬝ᵥ (fun i => (U i j:ℚ))=(if j=1 then 1 else if j=16
      then -1 else 0)) :=
  ⟨basisDet,discSize,⟨discEquiv⟩,⟨quotient⟩,allCoordinates,definite,fun _ => bound,rootCount,
    proj,cosets.1,cosets.2.1,weights.2.1,weights.2.2.2⟩
end MetaMathlibExt
