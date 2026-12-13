/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CBMSNodal
public abbrev eqn (a m x y : ℕ) := y^2 ≡ x^3+a*x^2+125 [MOD m]
public noncomputable def fibre (a m k x y : ℕ) := Nat.card {z : Fin (5^k)×Fin (5^k) //
  eqn a (m*5^k) (x+m*z.1.val) (y+m*z.2.val)}
private def kids {k : ℕ} : Fin 5 × Fin (5 ^ k) ≃ Fin (5 ^ (k + 1)) where
  toFun:=fun ⟨i,j⟩ => ⟨i.val+5*j.val,by rw [pow_succ]; omega⟩
  invFun:=fun x => (⟨x.val%5,Nat.mod_lt _ (by decide)⟩,⟨x.val/5,by
    have h : x.val < 5 ^ k * 5 := x.isLt.trans_le (Nat.le_of_eq (pow_succ 5 k))
    omega⟩)
  left_inv:=by rintro ⟨i,j⟩; ext <;> dsimp <;> omega
  right_inv:=by intro i; ext; dsimp; omega
private def count (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,m,x,y => if eqn a m x y then 1 else 0
  | k+1,m,x,y => if eqn a m x y then ∑ i : Fin 5, ∑ j : Fin 5,
      count a k (m*5) (x+m*i.val) (y+m*j.val) else 0
private lemma descend (a m n x y i j : ℕ) (h : eqn a (m * n) (x + m * i) (y + m * j)) :
    eqn a m x y := by
  have z:=h.of_dvd (dvd_mul_right m n)
  simpa [Nat.ModEq,Nat.add_mod,Nat.pow_mod,Nat.mul_mod] using z
private lemma fibreEq (a k m x y : ℕ) : fibre a m k x y=count a k m x y := by
  classical
  induction k generalizing m x y with
  | zero =>
    rw [fibre,count]
    by_cases e : eqn a m x y <;> simp [e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  | succ k ih =>
    rw [count]; split <;> rename_i e
    · let T (i j : Fin 5) := {z : Fin (5^k)×Fin (5^k) // eqn a (m*5*5^k)
        (x+m*i.val+m*5*z.1.val) (y+m*j.val+m*5*z.2.val)}
      have law (i j : Fin 5) (u v:Fin (5^k)) : eqn a (m*5^(k+1))
          (x+m*(kids (i,u)).val) (y+m*(kids (j,v)).val) ↔
          eqn a (m*5*5^k) (x+m*i.val+m*5*u.val) (y+m*j.val+m*5*v.val) := by
        dsimp [kids]; rw [pow_succ]; ring_nf
      have same {i j i' j':Fin 5} {r:T i j} {s:T i' j'} (h:i=i') (g:j=j') (eq:r.val=s.val) :
          (⟨i,j,r⟩:(i:Fin 5) × (j:Fin 5) × T i j)=⟨i',j',s⟩ := by
        subst i'; subst j'; have er : r=s := Subtype.ext eq; rw [er]
      let eqv : {z : Fin (5^(k+1))×Fin (5^(k+1)) // eqn a (m*5^(k+1))
          (x+m*z.1.val) (y+m*z.2.val)} ≃ (i:Fin 5) × (j:Fin 5) × T i j := {
        invFun:=fun ⟨i,j,z⟩ => ⟨(kids (i,z.1.1),kids (j,z.1.2)),(law ..).mpr z.2⟩
        toFun:=fun ⟨⟨u,v⟩,h⟩ => ⟨(kids.symm u).1,(kids.symm v).1,
          ⟨((kids.symm u).2,(kids.symm v).2),(law ..).mp (by simpa using h)⟩⟩
        left_inv:=by rintro ⟨⟨u,v⟩,h⟩; apply Subtype.ext; simp
        right_inv:=by
          rintro ⟨i,j,⟨⟨u,v⟩,h⟩⟩
          dsimp only
          apply same <;> simp }
      rw [fibre,Nat.card_congr eqv,Nat.card_sigma]; apply Finset.sum_congr rfl; intro i _
      rw [Nat.card_sigma]; apply Finset.sum_congr rfl; intro j _; exact ih _ _ _
    · unfold fibre; let empty : IsEmpty {z : Fin (5^(k+1))×Fin (5^(k+1)) //
          eqn a (m*5^(k+1)) (x+m*z.1.val) (y+m*z.2.val)} := ⟨fun z => e (descend _ _ _ _ _ _ _ z.2)⟩
      exact Nat.card_of_isEmpty
public abbrev R (i : Fin 6) := ZMod (5^(i.val+1))
public def root (i : Fin 6) (a x : R i) : R i := let q:=x*a⁻¹
  1+q*2⁻¹-q^2*8⁻¹+q^3*16⁻¹-5*q^4*128⁻¹+7*q^5*256⁻¹
public def coord (i : Fin 6) (a x : R i) := x*root i a x
public def back (i : Fin 6) (a t : R i) := let q:=t*a⁻¹
  a*(q-q^2*2⁻¹+5*q^3*8⁻¹-q^4+231*q^5*128⁻¹)
public abbrev atNode (i : Fin 6) (x : R i) := x.val%5=0
private abbrev checks (i : Fin 6) (a x : R i) :=
    (root i a x)^2=1+x*a⁻¹ ∧ (root i a x).val%5=1 ∧ a*(coord i a x)^2=x^3+a*x^2 ∧
    atNode i (coord i a x) ∧ atNode i (back i a x) ∧ back i a (coord i a x)=x ∧ coord i a
      (back i a x)=x
private lemma coord0 (a x : R 0) (ha : a = 1 ∨ a = 2) (hx : atNode 0 x) : checks 0 a x := by
  have bound : x.val<5 := x.val_lt
  let v : Fin 1 := ⟨x.val/5%1,Nat.mod_lt _ (by decide)⟩
  let w : Fin 1 := ⟨x.val/5,by omega⟩
  have h : 5*(v.val+1*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+1*w.val):ℕ):R 0)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 1) (w:Fin 1),
      checks 0 1 ((5*(v.val+1*w.val):ℕ):R 0)) v w
  · exact (by decide +kernel : ∀ (v:Fin 1) (w:Fin 1),
      checks 0 2 ((5*(v.val+1*w.val):ℕ):R 0)) v w
private lemma coord1 (a x : R 1) (ha : a = 1 ∨ a = 2) (hx : atNode 1 x) : checks 1 a x := by
  have bound : x.val<25 := x.val_lt
  let v : Fin 1 := ⟨x.val/5%1,Nat.mod_lt _ (by decide)⟩
  let w : Fin 5 := ⟨x.val/5,by omega⟩
  have h : 5*(v.val+1*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+1*w.val):ℕ):R 1)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 1) (w:Fin 5),
      checks 1 1 ((5*(v.val+1*w.val):ℕ):R 1)) v w
  · exact (by decide +kernel : ∀ (v:Fin 1) (w:Fin 5),
      checks 1 2 ((5*(v.val+1*w.val):ℕ):R 1)) v w
private lemma coord2 (a x : R 2) (ha : a = 1 ∨ a = 2) (hx : atNode 2 x) : checks 2 a x := by
  have bound : x.val<125 := x.val_lt
  let v : Fin 5 := ⟨x.val/5%5,Nat.mod_lt _ (by decide)⟩
  let w : Fin 5 := ⟨x.val/25,by omega⟩
  have h : 5*(v.val+5*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+5*w.val):ℕ):R 2)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 5) (w:Fin 5),
      checks 2 1 ((5*(v.val+5*w.val):ℕ):R 2)) v w
  · exact (by decide +kernel : ∀ (v:Fin 5) (w:Fin 5),
      checks 2 2 ((5*(v.val+5*w.val):ℕ):R 2)) v w
private lemma coord3 (a x : R 3) (ha : a = 1 ∨ a = 2) (hx : atNode 3 x) : checks 3 a x := by
  have bound : x.val<625 := x.val_lt
  let v : Fin 5 := ⟨x.val/5%5,Nat.mod_lt _ (by decide)⟩
  let w : Fin 25 := ⟨x.val/25,by omega⟩
  have h : 5*(v.val+5*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+5*w.val):ℕ):R 3)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 5) (w:Fin 25),
      checks 3 1 ((5*(v.val+5*w.val):ℕ):R 3)) v w
  · exact (by decide +kernel : ∀ (v:Fin 5) (w:Fin 25),
      checks 3 2 ((5*(v.val+5*w.val):ℕ):R 3)) v w
set_option maxHeartbeats 1500000 in
-- Both coordinate compositions are verified on all multiples of 5 modulo 3125.
private lemma coord4 (a x : R 4) (ha : a = 1 ∨ a = 2) (hx : atNode 4 x) : checks 4 a x := by
  have bound : x.val<3125 := x.val_lt
  let v : Fin 25 := ⟨x.val/5%25,Nat.mod_lt _ (by decide)⟩
  let w : Fin 25 := ⟨x.val/125,by omega⟩
  have h : 5*(v.val+25*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+25*w.val):ℕ):R 4)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 25) (w:Fin 25),
      checks 4 1 ((5*(v.val+25*w.val):ℕ):R 4)) v w
  · exact (by decide +kernel : ∀ (v:Fin 25) (w:Fin 25),
      checks 4 2 ((5*(v.val+25*w.val):ℕ):R 4)) v w
set_option maxHeartbeats 1500000 in
-- Both coordinate compositions are verified on all multiples of 5 modulo 15625.
private lemma coord5 (a x : R 5) (ha : a = 1 ∨ a = 2) (hx : atNode 5 x) : checks 5 a x := by
  have bound : x.val<15625 := x.val_lt
  let v : Fin 25 := ⟨x.val/5%25,Nat.mod_lt _ (by decide)⟩
  let w : Fin 125 := ⟨x.val/125,by omega⟩
  have h : 5*(v.val+25*w.val)=x.val := by dsimp [v,w]; unfold atNode at hx; omega
  have e : ((5*(v.val+25*w.val):ℕ):R 5)=x := by rw [h,ZMod.natCast_zmod_val]
  rw [←e]; rcases ha with rfl|rfl
  · exact (by decide +kernel : ∀ (v:Fin 25) (w:Fin 125),
      checks 5 1 ((5*(v.val+25*w.val):ℕ):R 5)) v w
  · exact (by decide +kernel : ∀ (v:Fin 25) (w:Fin 125),
      checks 5 2 ((5*(v.val+25*w.val):ℕ):R 5)) v w
private lemma coords (i : Fin 6) (a x : R i) (ha : a = 1 ∨ a = 2) (hx : atNode i x) :
    checks i a x := by
  fin_cases i
  · exact coord0 a x ha hx
  · exact coord1 a x ha hx
  · exact coord2 a x ha hx
  · exact coord3 a x ha hx
  · exact coord4 a x ha hx
  · exact coord5 a x ha hx
public def nodeCounts (a : ℕ) : Fin 6→ℕ := if a=1 then ![1,25,225,1000,5000,25000] else ![1,
    25,25,0,0,0]
public def affCounts (a : ℕ) : Fin 6→ℕ := if a=1 then ![4,40,300,1375,6875,34375] else ![6,50,
    150,625,3125,15625]
set_option maxHeartbeats 2400000 in
-- The congruence branches over twenty-five choices of the next pair of digits.
private lemma fiberData (a : ℕ) (ha : a = 1 ∨ a = 2) (k : Fin 6) (x y : Fin 5) :
    fibre a 5 k.val x.val y.val = if x=0 ∧ y=0 then nodeCounts a k else if eqn a 5 x.val
      y.val then 5^k.val else 0 := by
  rw [fibreEq]; rcases ha with rfl|rfl <;> revert x y <;> fin_cases k <;> decide +kernel
private lemma fullData (a : ℕ) (ha : a = 1 ∨ a = 2) (k : Fin 6) : fibre a 1
    (k.val + 1) 0 0=affCounts a k := by
  rw [fibreEq,count,ite_eq_left (by simp [eqn,Nat.ModEq] : eqn a 1 0 0)]
  simp only [one_mul,zero_add]; simp_rw [←fibreEq, fiberData a ha]
  rcases ha with rfl|rfl <;> revert k <;> decide +kernel
end CBMSNodal
open CBMSNodal

/-- **Split and nonsplit nodal fibers through the sixth power of five.**
For $a=1,2$ consider $y^2=x^3+ax^2+125$. Modulo 5 the tangent cone at $(0,0)$ is
$y^2=ax^2$, split for $a=1$ and nonsplit for $a=2$. For $k=1,\ldots,6$, respectively,
the numbers of solutions modulo $5^k$ above the node are $1,25,225,1000,5000,25000$
and $1,25,25,0,0,0$. The full affine counts are $4,40,300,1375,6875,34375$ and
$6,50,150,625,3125,15625$. Each smooth affine point modulo 5 has $5^{k-1}$ lifts.
On multiples of 5, the change of coordinate $t=x\sqrt{1+x/a}$ with square root congruent
to 1 modulo 5 is a bijection and gives $y^2-at^2=125$.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[posed as an exercise in Chapter 1, Exercise 9, p. 11](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=21). -/
public theorem split_and_nonsplit_nodal_fibers_through_the_sixth_power_of_five :
    (∀ x:ZMod 5,x^2=1 ↔ x=1 ∨ x= -1) ∧ (∀ x:ZMod 5,x^2≠2) ∧
    (∀ i a x,a=1 ∨ a=2 → atNode i x → (root i a x)^2=1+x*a⁻¹ ∧ (root i a x).val%5=1 ∧
      a*(coord i a x)^2=x^3+a*x^2 ∧ atNode i (coord i a x) ∧ atNode i (back i a x) ∧
      back i a (coord i a x)=x ∧ coord i a (back i a x)=x) ∧
    (∀ a,a=1 ∨ a=2 → ∀ (k:Fin 6) (x y:Fin 5),fibre a 5 k.val x.val y.val=if x=0 ∧
      y=0 then nodeCounts a k else if eqn a 5 x.val y.val then 5^k.val else 0) ∧
    (∀ a,a=1 ∨ a=2 → ∀ k:Fin 6,fibre a 1 (k.val + 1) 0 0=affCounts a k) :=
  ⟨by decide,by decide,coords,fiberData,fullData⟩
end MetaMathlibExt
