/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CBMSUnit
open QuadraticAlgebra (discr discr_def omega)
open Real (goldenRatio goldenConj)
private lemma places : goldenRatio^2=goldenRatio+1 ∧ goldenConj^2=goldenConj+1 ∧
    discr (-1) (2+goldenRatio)*discr (-1) (2+goldenConj)= -19 ∧
    0<discr (-1) (2+goldenRatio) ∧ discr (-1) (2+goldenConj)<0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have t := Real.sqrt_nonneg (5:ℝ); have lo : (2:ℝ)<Real.sqrt 5 := by nlinarith
  have a : discr (-1) (2+goldenRatio)=5*goldenRatio+1 := by
    rw [discr_def]; unfold goldenRatio; nlinarith
  have b : discr (-1) (2+goldenConj)=5*goldenConj+1 := by
    rw [discr_def]; unfold goldenConj; nlinarith
  rw [a,b]; unfold goldenRatio goldenConj; refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith
public abbrev A {n : ℕ} (w : ZMod n) := QuadraticAlgebra (ZMod n) (-1) (2+w)
public abbrev fixed {n : ℕ} (w x y : ZMod n) := x^2+(2+w)*x*y+y^2=0
public def roots {n : ℕ} [NeZero n] (w : ZMod n) := Finset.univ.filter fun y : ZMod n =>
    fixed w (-1) y
public def normCount {n : ℕ} [NeZero n] (w : ZMod n) := ∑ x : ZMod n,
  (Finset.univ.filter fun y : ZMod n => (⟨x,y⟩ : A w).norm=1).card
private lemma normCount_eq {n : ℕ} [NeZero n] (w : ZMod n) : normCount w = ∑ x : ZMod n,
    (Finset.univ.filter fun y : ZMod n => x^2+(2+w)*x*y+y^2=1).card := by
  unfold normCount; congr! 4 with x _ y; rw [QuadraticAlgebra.norm_def]; ring
private def fp {R : Type*} [Monoid R] (x : R) : ℕ → R
  | 0 => 1
  | n+1 => let z:=fp x ((n+1)/2); if (n+1)%2=0 then z*z else z*z*x
private lemma fp_eq {R : Type*} [Monoid R] (x : R) (n : ℕ) : fp x n=x^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [fp]
    | succ n =>
      rw [fp,ih _ (by omega)]; split <;> rename_i h
      · rw [←pow_add]; congr 1; omega
      · rw [←pow_add,←pow_succ]; congr 1; omega
private lemma ord {R : Type*} [Monoid R] {x : R} {j : ℕ} (hj : 0 < j)
    (e : fp x j = 1) (h : ∀ i : Fin j,0 < i.val → fp x i.val≠1) : orderOf x=j := by
  apply (orderOf_eq_iff hj).mpr; refine ⟨(fp_eq x j).symm.trans e,?_⟩
  intro i hi hp; simpa only [fp_eq] using h ⟨i,hi⟩ hp
public def primitive {n : ℕ} [NeZero n] (x y : ZMod n) := x.val%19≠0 ∨ y.val%19≠0
private lemma chart {n : ℕ} (w x y : ZMod n) (hx : IsUnit x) :
    fixed w x y ↔ ∃ t,fixed w (-1) t ∧ x*t= -y := by
  obtain ⟨v,rfl⟩:=hx
  constructor
  · intro h; refine ⟨-((↑v⁻¹:ZMod n)*y),?_,?_⟩
    · unfold fixed at h ⊢
      have id : (v:ZMod n)*(↑v⁻¹:ZMod n)=1 := v.val_inv
      calc
        _ = (↑v⁻¹:ZMod n)^2*((v:ZMod n)^2+(2+w)*(v:ZMod n)*y+y^2) := by
          linear_combination (1+(v:ZMod n)*(↑v⁻¹:ZMod n)+(2+w)*(↑v⁻¹:ZMod n)*y)*(-id)
        _ = 0 := by rw [h,mul_zero]
    · rw [mul_neg,←mul_assoc,show (v:ZMod n)*(↑v⁻¹:ZMod n)=1 from v.val_inv,one_mul]
  · rintro ⟨t,hr,he⟩; unfold fixed at hr ⊢; have yy : y= -(v:ZMod n)*t := by linear_combination he
    rw [yy]; linear_combination (v:ZMod n)^2*hr
private lemma f19w5 : orderOf (omega : A (5:ZMod 19))=9 ∧ normCount (5:ZMod 19)=18 ∧
    roots (5:ZMod 19)={9,17} := by
  refine ⟨ord (by decide) (by decide +kernel) (by decide +kernel),
    by rw [normCount_eq]; decide +kernel,by decide +kernel⟩
private lemma f19w15 : orderOf (omega : A (15:ZMod 19))=38 ∧ normCount (15:ZMod 19)=38 ∧
    roots (15:ZMod 19)={18} := by
  refine ⟨ord (by decide) (by decide +kernel) (by decide +kernel),
    by rw [normCount_eq]; decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 1500000 in
-- The norm equation tests both coordinates modulo 361.
private lemma f361w43 : orderOf (omega : A (43:ZMod 361))=171 ∧ normCount (43:ZMod 361)=342 ∧
    roots (43:ZMod 361)={104,302} := by
  refine ⟨ord (by decide) (by decide +kernel) (by decide +kernel),
    by rw [normCount_eq]; decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 1500000 in
-- The norm equation tests both coordinates modulo 361.
private lemma f361w319 : orderOf (omega : A (319:ZMod 361))=722 ∧ normCount (319:ZMod 361)=722 ∧
    roots (319:ZMod 361)=∅ := by
  refine ⟨ord (by decide) (by decide +kernel) (by decide +kernel),
    by rw [normCount_eq]; decide +kernel,by decide +kernel⟩
private def red := ZMod.castHom (by decide : 19∣361) (ZMod 19)
private lemma redval (t : ZMod 361) : (red t).val=t.val%19 :=
  (by decide +kernel : ∀ a:ZMod 361,(red a).val=a.val%19) t
private lemma inv361 (x : ZMod 361) : red x=0 ∨ x*x⁻¹=1 :=
  (by decide +kernel : ∀ a:ZMod 361,red a=0 ∨ a*a⁻¹=1) x
private lemma unitX {n : ℕ} [NeZero n] (hn : n = 19 ∨ n = 361) (w x y : ZMod n) (h : primitive x y)
    (e : fixed w x y) : IsUnit x := by
  rcases hn with rfl|rfl
  · let pr : Fact (Nat.Prime 19) := ⟨by decide⟩
    by_contra hx; rw [isUnit_iff_ne_zero,not_not] at hx; subst x
    simp [fixed] at e; subst y; simp [primitive] at h
  · let pr : Fact (Nat.Prime 19) := ⟨by decide⟩
    rcases inv361 x with zero|iv
    · have f := congrArg red e
      change red (x^2+(2+w)*x*y+y^2)=red 0 at f
      have yy : red y=0 := by simpa [map_add,map_pow,map_mul,zero] using f
      have i:=redval x; have j:=redval y; rw [zero] at i; rw [yy] at j
      unfold primitive at h; simp at i j; omega
    · exact ⟨⟨x,x⁻¹,iv,mul_comm x⁻¹ x ▸ iv⟩,rfl⟩
end CBMSUnit
open CBMSUnit
open QuadraticAlgebra (discr omega)
open Real (goldenRatio goldenConj)

/-- **Two residue orders of an almost totally real unit at nineteen.**
Set $w^2=w+1$ and $u^2-(2+w)u+1=0$. The discriminant $(2+w)^2-4$ has norm $-19$
and opposite signs at the two real embeddings, which send $w$ to the golden ratio and to its
conjugate, so the extension is almost totally real.
For the root $w=5\bmod19$, lifting to $43\bmod361$, the norm-one groups have orders 18
and 342; $u$ has orders 9 and 171. The two fixed directions $9,17$ lift to $104,302$.
For $w=15\bmod19$, lifting to $319\bmod361$, the norm-one groups have orders 38 and
722, and $u$ generates both. The single direction $18\bmod19$ has no lift.
Here $u$ is the generator `QuadraticAlgebra.omega`, and the norm of $x+yu$ is
$x^2+(2+w)xy+y^2$. The action is that of
$\begin{pmatrix}0&-1\\1&2+w\end{pmatrix}$, with a fixed direction written $(-1,t)$.
No identification of a global point is required.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[§7.6, Lemma 7.11 and Definition 7.13, p. 85; §8.4, p. 93](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=95). -/
public theorem two_residue_orders_of_an_almost_totally_real_unit_at_nineteen :
    (goldenRatio^2=goldenRatio+1 ∧ goldenConj^2=goldenConj+1 ∧
      discr (-1) (2+goldenRatio)*discr (-1) (2+goldenConj)= -19 ∧
      0<discr (-1) (2+goldenRatio) ∧ discr (-1) (2+goldenConj)<0) ∧
    (∀ w:ZMod 361,w^2=w+1 ↔ w=43 ∨ w=319) ∧ (∀ w:ZMod 19,w^2=w+1 ↔ w=5 ∨ w=15) ∧
    (∀ n:ℕ,∀ _h:n=19 ∨ n=361,∀ [NeZero n] (w x y:ZMod n),primitive x y → fixed w x y →
      ∃ t,fixed w (-1) t ∧ x*t= -y) ∧
    (orderOf (omega : A (5:ZMod 19))=9 ∧ normCount (5:ZMod 19)=18 ∧ roots (5:ZMod 19)={9,17}) ∧
    (orderOf (omega : A (15:ZMod 19))=38 ∧ normCount (15:ZMod 19)=38 ∧ roots (15:ZMod 19)={18}) ∧
    (orderOf (omega : A (43:ZMod 361))=171 ∧ normCount (43:ZMod 361)=342 ∧
      roots (43:ZMod 361)={104,302}) ∧
    (orderOf (omega : A (319:ZMod 361))=722 ∧ normCount (319:ZMod 361)=722 ∧
      roots (319:ZMod 361)=∅) :=
  ⟨places,by decide +kernel,by decide +kernel,fun _ hn _ w x y h e => (chart w x y
    (unitX hn w x y h e)).mp e,
    f19w5,f19w15,f361w43,f361w319⟩
end MetaMathlibExt
