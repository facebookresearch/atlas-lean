/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LevelThreeModulus
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourCuspCode
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
/-- The cubic B=(t+3)(t²+3) in the Deuring equation. -/
@[expose] public def B {K : Type*} [CommRing K] (t : K) := (t+3)*(t^2+3)
/-- The Weierstrass equation y²+6xy+By=x³. -/
@[expose] public def E {K : Type*} [CommRing K] (t : K) : Affine K :=
  (deuringCurve 6 (B t)).toAffine
/-- The four abscissas and completed ordinates η=y+3x+B/2. -/
@[expose] public def coords {K : Type*} [Field K] (t s : K) : Fin 4 → K × K :=
  ![(0,B t/2),(-(t^2+3),s*(t+1)*(t^2+3)/2),
    (-(s-1)/2*(t+3)*(t-s),s*(t+1)*(t+3)*(t-s)/2),
    (-(-s-1)/2*(t+3)*(t+s),-s*(t+1)*(t+3)*(t+s)/2)]
/-- In characteristic zero with s²=−3 and (t+1)B≠0, the abscissa of one of
the four three-torsion lines. -/
public def Xc {K : Type*} [Field K] (t s : K) (i : Fin 4) := (coords t s i).1
/-- Ordinate in the original Weierstrass coordinates. -/
public def Yc {K : Type*} [Field K] (t s : K) (i : Fin 4) := (coords t s i).2-3*Xc t s i-B t/2
private lemma powers {K : Type*} [Field K] (s : K) (h : s ^ 2 = -3) :
    s^3= -3*s ∧ s^4=9 ∧ s^5=9*s ∧ s^6= -27 ∧ s^7= -27*s ∧ s^8=81 := by
  exact ⟨by linear_combination s*h,by linear_combination (s^2-3)*h,
    by linear_combination s*(s^2-3)*h,by linear_combination (s^4-3*s^2+9)*h,
    by linear_combination s*(s^4-3*s^2+9)*h,by linear_combination (s^6-3*s^4+9*s^2-27)*h⟩
private lemma inv (K : Type*) [Field K] (t : K) : (E t).Δ= -27*(t+1)^3*(B t)^3 ∧
    (E t).c₄= -144*t*(t^2+3*t+3) := by dsimp [E,deuringCurve,B,Δ,b₂,b₄,b₆,b₈,c₄]; constructor <;> ring
private lemma factored {K : Type*} [Field K] [CharZero K] (t s x : K) (h : s ^ 2 = -3) :
    (E t).Ψ₃.eval x=3*(x-Xc t s 0)*(x-Xc t s 1)*(x-Xc t s 2)*(x-Xc t s 3) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := powers s h
  simp [E,deuringCurve,Ψ₃,b₂,b₄,b₆,b₈,Xc,coords,B,eval_ofNat]; ring_nf
  simp only [h,h4]; ring
private lemma eqn {K : Type*} [Field K] [CharZero K] (t s : K) (h : s ^ 2 = -3) (i : Fin 4) :
    (E t).Equation (Xc t s i) (Yc t s i) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := powers s h
  rw [equation_iff]; fin_cases i <;> simp [E,deuringCurve,Xc,Yc,coords,B] <;> ring_nf <;>
    simp only [h,h3,h4,h5,h6] <;> ring
private lemma smooth {K : Type*} [Field K] [CharZero K] (t : K) (good : (t + 1) * B t ≠ 0) :
    (E t).Δ≠0 := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp good; rw [(inv K t).1]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ a)) (pow_ne_zero _ b)
private lemma on {K : Type*} [Field K] [CharZero K] (t s : K)
    (h : s ^ 2 = -3) (good : (t + 1) * B t ≠ 0) (i : Fin 4) :
    (E t).Nonsingular (Xc t s i) (Yc t s i) :=
    (equation_iff_nonsingular_of_Δ_ne_zero (smooth t good)).mp (eqn t s h i)
/-- A generating point of a three-torsion line on a good fiber. -/
public def pt {K : Type*} [Field K] [CharZero K] (t s : K)
    (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) (i : Fin 4) :=
  Point.some _ _ (on t s h g i)
private lemma three {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) (i : Fin 4) :
    (3:ℕ) • pt t s h g i=0 := by
  have el : (E t).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (smooth t g))
  change (3:ℤ) • Point.some _ _ (on t s h g i)=0
  rw [Point.smul_some_eq_zero_iff,ψ_three,evalEval_C,factored t s _ h]
  fin_cases i <;> simp [Xc,coords]
private lemma plus {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) :
    pt t s h g 0+pt t s h g 1=pt t s h g 2 := by
  have b := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp g).2).2
  have dx : Xc t s 0≠Xc t s 1 := by
    intro he; apply b; change (0:K)= -(t^2+3) at he; linear_combination he
  let m := (1-s)*(t+1)/2-2
  have slope : (E t).slope (Xc t s 0) (Xc t s 1) (Yc t s 0) (Yc t s 1)=m := by
    rw [slope_of_X_ne dx,div_eq_iff (sub_ne_zero.mpr dx)]
    simp [Xc,Yc,coords,B,m]; ring
  change Point.some _ _ (on t s h g 0)+Point.some _ _ (on t s h g 1)=_
  rw [Point.add_of_X_ne dx]; apply (Point.some.injEq ..).mpr; rw [slope]
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := powers s h
  constructor <;> simp [E,deuringCurve,addX,addY,negAddY,negY,Xc,Yc,coords,B,m] <;> ring_nf <;>
    simp only [h,h3] <;> ring
private lemma minus {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) :
    pt t s h g 0-pt t s h g 1=pt t s h g 3 := by
  have neg : (-s)^2= -3 := by rw [neg_sq,h]
  have same : pt t (-s) neg g 0=pt t s h g 0 := by
    apply (Point.some.injEq ..).mpr; simp [Xc,Yc,coords]
  have opp : pt t (-s) neg g 1= -pt t s h g 1 := by
    change Point.some _ _ _= -Point.some _ _ _; rw [Point.neg_some,Point.some.injEq]; constructor
    · rfl
    · simp [E,deuringCurve,negY,Xc,Yc,coords]; ring
  have conj : pt t (-s) neg g 2=pt t s h g 3 := by
    apply (Point.some.injEq ..).mpr; constructor <;> simp [Xc,Yc,coords]
  rw [sub_eq_add_neg,←opp,←same,plus,conj]
private lemma allThree {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0)
    (z : (E t).Point) : (3:ℕ) • z=0 ↔ z=0 ∨ ∃ i : Fin 4,z=pt t s h g i ∨ z= -pt t s h g i := by
  constructor
  · intro k; cases z with
    | zero => exact Or.inl rfl
    | some x y n =>
      have el : (E t).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (smooth t g))
      change (3:ℤ) • Point.some x y n=0 at k
      rw [Point.smul_some_eq_zero_iff,ψ_three,evalEval_C,factored t s x h] at k
      have choice : ∃ i : Fin 4,x=Xc t s i := by
        simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero, false_or] at k
        rcases k with ((a|a)|a)|a
        · exact ⟨0,a⟩
        · exact ⟨1,a⟩
        · exact ⟨2,a⟩
        · exact ⟨3,a⟩
      obtain ⟨i,rfl⟩ := choice; refine Or.inr ⟨i,?_⟩
      have d := (equation_iff ..).mp n.1; have v := (equation_iff ..).mp (eqn t s h i)
      have p : (y-Yc t s i)*(y+(Yc t s i)+(E t).a₁*Xc t s i+(E t).a₃)=0 := by linear_combination d-v
      rcases mul_eq_zero.mp p with e|e
      · left; apply (Point.some.injEq ..).mpr; exact ⟨rfl,sub_eq_zero.mp e⟩
      · right; change Point.some _ _ _= -Point.some _ _ _; rw [Point.neg_some,Point.some.injEq]
        exact ⟨rfl,by unfold negY; linear_combination e⟩
  · rintro (rfl|⟨i,rfl|rfl⟩)
    · simp
    · exact three t s h g i
    · simp [three]

/-- The two-dimensional ternary space of torsion coefficients. -/
public abbrev V := ZMod 3 × ZMod 3
/-- The four ternary component coordinates. -/
public abbrev Word := Fin 4 → ZMod 3
private def line (u : V) : Fin 4 :=
  if u.2=0 then 0 else if u.1=0 then 1 else if u.1=u.2 then 2 else 3
private def sign (u : V) := if u.1=0 then u.2 else u.1
private def pick {H : Type*} [AddCommGroup H] (p q : H) (u : V) := u.1.val • p+u.2.val • q
private lemma gen {H : Type*} [AddCommGroup H] (p q : H) (p3 : (3 : ℕ) • p = 0)
    (q3 : (3 : ℕ) • q = 0) (u : V) :
    pick p q u=if u=0 then 0 else if sign u=1 then (![p,q,p+q,p-q]: Fin 4 → H) (line u)
      else -(![p,q,p+q,p-q]: Fin 4 → H) (line u) := by
  have two (x : H) (h : (3:ℕ) • x=0) : (2:ℕ) • x= -x :=
    eq_neg_of_add_eq_zero_left (by simpa [succ_nsmul] using h)
  obtain ⟨a,b⟩ := u; fin_cases a <;> fin_cases b
  · change (0:ℕ) • p+(0:ℕ) • q=0; simp
  · change (0:ℕ) • p+(1:ℕ) • q=q; simp
  · change (0:ℕ) • p+(2:ℕ) • q=-q; simp [two q q3]
  · change (1:ℕ) • p+(0:ℕ) • q=p; simp
  · change (1:ℕ) • p+(1:ℕ) • q=p+q; simp
  · change (1:ℕ) • p+(2:ℕ) • q=p-q; simp [two q q3]; abel
  · change (2:ℕ) • p+(0:ℕ) • q=-p; simp [two p p3]
  · change (2:ℕ) • p+(1:ℕ) • q=-(p-q); simp [two p p3]; abel
  · change (2:ℕ) • p+(2:ℕ) • q=-(p+q); simp [two p p3,two q q3]; abel
private def mult {H : Type*} [AddCommGroup H] (x : H) (h : (3 : ℕ) • x = 0) : ZMod 3 →+ H where
  toFun i := i.val • x
  map_zero' := by simp
  map_add' i j := by
    rw [ZMod.val_add,←add_nsmul]; let z := i.val+j.val
    nth_rw 2 [show i.val+j.val=z%3+3*(z/3) from (Nat.mod_add_div z 3).symm]
    rw [add_nsmul,mul_nsmul,h,nsmul_zero,add_zero]
/-- The homomorphism sending the coordinate vectors to the two generating points. -/
public def basis {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) : V →+ (E t).Point :=
  (mult _ (three t s h g 0)).coprod (mult _ (three t s h g 1))
private lemma column {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) (u : V) :
    basis t s h g u=if u=0 then 0 else
      if sign u=1 then pt t s h g (line u) else -pt t s h g (line u) := by
  change pick _ _ u=_; rw [gen _ _ (three t s h g 0) (three t s h g 1),plus,minus]
  have agree : (![pt t s h g 0,pt t s h g 1,pt t s h g 2,pt t s h g 3]:Fin 4 → _) = pt t s h g := by
    funext i; fin_cases i <;> rfl
  rw [agree]
private lemma faithful {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0) : Function.Injective (basis t s h g) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp; apply eq_bot_iff.mpr; intro u hu
  change basis t s h g u=0 at hu; change u=0; by_contra nz
  rw [column,ite_eq_right nz] at hu; split at hu
  · exact Point.some_ne_zero _ hu
  · exact Point.some_ne_zero _ (neg_eq_zero.mp hu)
private lemma full {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (t s : K) (h : s ^ 2 = -3) (g : (t + 1) * B t ≠ 0)
    (z : (E t).Point) : z∈(basis t s h g).range ↔ (3:ℕ) • z=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [←map_nsmul,show (3:ℕ) • u=0 by
      exact (by decide : ∀ j : V,(3:ℕ) • j=0) u,map_zero]
  · intro hz; obtain h0|⟨i,hz⟩ := (allThree t s h g z).mp hz
    · rw [h0]; exact AddSubgroup.zero_mem _
    have e : ∃ u : V,u≠0 ∧ sign u=1 ∧ line u=i :=
      (by decide +kernel : ∀ i : Fin 4,∃ u : V,u≠0 ∧ sign u=1 ∧ line u=i) i
    obtain ⟨u,nu,sig,rfl⟩ := e
    have b : pt t s h g (line u)∈(basis t s h g).range :=
      ⟨u,by rw [column,ite_eq_right nu,ite_eq_left sig]⟩
    rcases hz with rfl|rfl
    · exact b
    · exact (basis t s h g).range.neg_mem b
/-- The field generated by a square root of −3. -/
public abbrev K := QuadraticAlgebra ℚ (-3) 0
public local instance ns : Fact (¬IsSquare (-3:ℚ)) := ⟨by decide +kernel⟩
/-- The chosen square root of −3. -/
public abbrev w : K := QuadraticAlgebra.omega
private def cusp (j : Fin 4) : K := (![-1,-3,w,-w]: Fin 4 → K) j
/-- The index of the three-torsion line with smooth reduction. -/
public def kernelLine (j : Fin 4) : Fin 4 := (![0,1,3,2]:Fin 4 → Fin 4) j
/-- The singular point of the special fiber. -/
public def center (j : Fin 4) : K × K := if j=0 then (-4,8) else (0,0)
/-- Smoothness of the specialized section, with the origin always smooth. -/
public def reduced (j : Fin 4) (u : V) : Prop := u=0 ∨
  let t := cusp j; let x := Xc t w (line u); let y := Yc t w (line u)
  (E t).Nonsingular x (if sign u=1 then y else (E t).negY x y)
/-- Simultaneous signed component coordinates in the four singular fibers. -/
@[expose] public def code (u : ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 := ![u.2,u.1,u.1+u.2,u.1-u.2]
private lemma reduce (j : Fin 4) (u : V) : reduced j u ↔ code u j=0 := by
  revert j u; unfold reduced; simp only [nonsingular_iff,equation_iff]; decide +kernel
private lemma codeTheory : Function.Injective code ∧ Nat.card (Set.range code)=9 ∧
    (∀ z : Word,z∈Set.range code ↔ ∀ u : V,∑ j,z j*code u j=0) ∧
    (∀ u : V,u≠0 → (Finset.univ.filter fun j => code u j≠0).card=3) := by
  have i : Function.Injective code := fun x y h => Prod.ext (congrFun h 1) (congrFun h 0)
  refine ⟨i,?_,?_,?_⟩
  · rw [←Nat.card_congr (Equiv.ofInjective code i)]; simp
  · change ∀ z : Word,(∃ v : V,code v=z) ↔ _; decide +kernel
  · decide +kernel
private lemma componentSigns (m : V →+ ZMod 3) (j : Fin 4) (h : ∀ u : V,m u=0 ↔ reduced j u) :
    ∃ e : ZMod 3,e≠0 ∧ ∀ u : V,m u=e*code u j := by
  let a := m (1,0); let b := m (0,1)
  have lin (u : V) : m u=u.1*a+u.2*b := by
    have gen : u=u.1.val • (1,0)+u.2.val • (0,1) :=
      (by decide +kernel : ∀ v : V,v=v.1.val • (1,0)+v.2.val • (0,1)) u
    conv_lhs => rw [gen,map_add,map_nsmul,map_nsmul]; simp [a,b,nsmul_eq_mul]
  have z : ∀ u : V,u.1*a+u.2*b=0 ↔ code u j=0 := fun u => (lin u).symm ▸ (h u).trans (reduce j u)
  obtain ⟨e,ne,eq⟩ := (by decide +kernel : ∀ a b : ZMod 3,∀ j : Fin 4,
    (∀ u : V,u.1*a+u.2*b=0 ↔ code u j=0) →
      ∃ e : ZMod 3,e≠0 ∧ ∀ u : V,u.1*a+u.2*b=e*code u j) a b j z
  exact ⟨e,ne,fun u => (lin u).trans (eq u)⟩

private lemma coordMap {M N : Type*} [Field M] [Field N] (f : M →+* N) (t s : M) (i : Fin 4) :
    f (Xc t s i)=Xc (f t) (f s) i ∧ f (Yc t s i)=Yc (f t) (f s) i := by
  fin_cases i <;> simp [Xc,Yc,coords,B,map_ofNat]
private lemma fieldOfThree {A : Type*} [Field A] [DecidableEq A] [CharZero A]
    (t s : A) (h : s ^ 2 = -3)
    (g : (t + 1) * B t ≠ 0) (F : Subfield A) (ht : t ∈ F) :
    (∀ x y : A,∀ n : (E t).Nonsingular x y,(3:ℕ) • Point.some x y n=0 → x∈F ∧ y∈F) ↔ s∈F := by
  have natm (n : ℕ) : (n:A)∈F := by
    induction n with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ] using F.add_mem ih F.one_mem
  have bt : B t∈F := by
    unfold B; exact F.mul_mem (F.add_mem ht (natm 3)) (F.add_mem (F.pow_mem ht 2) (natm 3))
  constructor
  · intro f; have q := f _ _ (on t s h g 1) (three t s h g 1)
    let d := (t+1)*(t^2+3)
    have nd : d≠0 :=
      mul_ne_zero (mul_ne_zero_iff.mp g).1 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp g).2).2
    have eq : s=2*(Yc t s 1+3*Xc t s 1+B t/2)/d := by
      apply (eq_div_iff nd).mpr; simp [Yc,Xc,coords,d]; ring
    rw [eq]
    apply F.div_mem (F.mul_mem (natm 2) (F.add_mem (F.add_mem q.2 (F.mul_mem (natm 3) q.1))
      (F.div_mem bt (natm 2))))
    exact F.mul_mem (F.add_mem ht F.one_mem) (F.add_mem (F.pow_mem ht 2) (natm 3))
  · intro hs x y n hn
    have small (i : Fin 4) : Xc t s i∈F ∧ Yc t s i∈F := by
      let T : F := ⟨t,ht⟩; let S : F := ⟨s,hs⟩
      obtain ⟨a,b⟩ := coordMap F.subtype T S i; exact ⟨a ▸ (Xc T S i).prop,b ▸ (Yc T S i).prop⟩
    obtain e|⟨i,e|e⟩ := (allThree t s h g _).mp hn
    · exact False.elim (Point.some_ne_zero _ e)
    · obtain ⟨rfl,rfl⟩ := (Point.some.injEq ..).mp e; exact small i
    · change Point.some _ _ _= -Point.some _ _ _ at e; rw [Point.neg_some,Point.some.injEq] at e
      obtain ⟨rfl,rfl⟩ := e; refine ⟨(small i).1,?_⟩; unfold negY
      exact F.sub_mem (F.sub_mem (F.neg_mem (small i).2) (F.mul_mem (natm 6) (small i).1)) bt
/-- The finite bad parameters −1, −3, √−3 and −√−3. -/
public def poles : Fin 4 → K := cusp
/-- Local parameter vanishing at one of the four cusps. -/
public noncomputable def xi (j : Fin 4) := Polynomial.X-Polynomial.C (poles j)
/-- The discriminant after division by the cube of the local parameter. -/
public noncomputable def unitAt (j : Fin 4) : K[X] := -27*∏ k ∈ Finset.univ.erase j,(xi k)^3
private lemma deltaFact (j : Fin 4) : (E (Polynomial.X:K[X])).Δ=(xi j)^3*unitAt j := by
  have total : (E (Polynomial.X:K[X])).Δ= -27*∏ k : Fin 4,(xi k)^3 := by
    simp [Fin.prod_univ_four,xi,poles,cusp,E,deuringCurve,B,Δ,b₂,b₄,b₆,b₈,C_neg,C_ofNat];
    have h : (C w:K[X])^2= -3 := by rw [←map_pow,show w^2= -3 by decide +kernel,map_neg,map_ofNat]
    ring_nf; simp only [h,show (C w:K[X])^4=9 by linear_combination ((C w)^2-3)*h,
      show (C w:K[X])^6= -27 by linear_combination ((C w)^4-3*(C w)^2+9)*h]; ring
  rw [total,unitAt,←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring
private lemma unitNonzero (j : Fin 4) : (unitAt j).eval (poles j)≠0 := by
  rw [unitAt,eval_mul,eval_prod]; apply mul_ne_zero (by norm_num)
  apply Finset.prod_ne_zero_iff.mpr; intro k hk; rw [eval_pow,xi,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hk).1
    ((by decide +kernel : Function.Injective poles) e.symm)))
private lemma specialChecks : ∀ j : Fin 4,
    (E (poles j)).c₄≠0 ∧ (E (poles j)).Equation (center j).1 (center j).2 ∧
    ¬(E (poles j)).Nonsingular (center j).1 (center j).2 ∧
    (∀ i : Fin 4,(E (poles j)).Nonsingular (Xc (poles j) w i) (Yc (poles j) w i) ↔
      i=kernelLine j) := by
  simp only [nonsingular_iff,equation_iff]; decide +kernel
private lemma tangent (j : Fin 4) (m : K) : m^2+6*m-3*(center j).1=
    if j=0 then (m+3-w)*(m+3+w) else m*(m+6) := by
  have h : w^2= -3 := by decide +kernel
  by_cases e : j=0
  · rw [ite_eq_left e]; subst j; change m^2+6*m-3*(-4)=(m+3-w)*(m+3+w); linear_combination h
  · simp [e,center]; ring
/-- The equation in the parameter u=1/t near infinity. -/
public def infinity (u : K) : Affine K :=
  (deuringCurve (6*u) ((1+3*u)*(1+3*u^2))).toAffine
private lemma infinityGood : (infinity 0).Δ= -27 := by decide +kernel

/-- The split multiplicative criterion at a finite parameter, with multiplicity n of the
minimal discriminant and two different tangent directions. -/
public def SplitTest (symbol : Fin 4 → ℕ → Prop) := ∀ j n, (E (poles j)).c₄ ≠ 0 →
  (∃ U : K[X], (E (X : K[X])).Δ = (xi j) ^ n * U ∧ U.eval (poles j) ≠ 0) →
  (∃ a b : K, a ≠ b ∧ ∀ m : K, m ^ 2 + 6 * m - 3 * (center j).1 = (m - a) * (m - b)) → symbol j n
private lemma kodaira (symbol : Fin 4 → ℕ → Prop) (test : SplitTest symbol)
    (j : Fin 4) : symbol j 3 := by
  refine test j 3 (specialChecks j).1 ⟨unitAt j,deltaFact j,unitNonzero j⟩ ?_
  by_cases h : j=0
  · refine ⟨-3+w,-3-w,by decide +kernel,?_⟩; intro m; rw [tangent,ite_eq_left h]; ring
  · refine ⟨0,-6,by decide +kernel,?_⟩; intro m; rw [tangent,ite_eq_right h]; ring
private lemma infinityChange (u : K) (nu : u ≠ 0) : (infinity u).a₁=u*(E u⁻¹).a₁ ∧
    (infinity u).a₃=u^3*(E u⁻¹).a₃ := by dsimp [infinity,E,deuringCurve,B]; constructor <;> field_simp

end FourCuspCode
open FourCuspCode
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
attribute [local instance] ns

/-- **Four component maps and a self-dual ternary code on an elliptic surface.**
Let s²=−3, ζ=(−1+s)/2, B=(t+3)(t²+3). The equation y²+6xy+By=x³ has
Δ=−27(t+1)³B³ and c₄=−144t(t²+3t+3). With u=1/t, x′=u²x and y′=u³y the equation is
y′²+6ux′y′+(1+3u)(1+3u²)y′=x′³; at infinity it becomes y′²+y′=x′³ with Δ=−27.
Put η=y+3x+B/2. In characteristic zero with s²=−3, on the generic fibre or a good fibre
with (t+1)B≠0, a basis of the three-torsion in (x,η) coordinates is
P=(0,B/2), Q=(−(t²+3),s(t+1)(t²+3)/2). The sum P+Q is
(−ζ(t+3)(t−s),s(t+1)(t+3)(t−s)/2); replacing s by −s gives P−Q.
If the four abscissas are x₁,x₂,x₃,x₄, then ψ₃(X)=3(X−x₁)(X−x₂)(X−x₃)(X−x₄).
All nine points are defined over ℚ(s)(t); the ordinate of Q recovers s=2η/((t+1)(t²+3)).
At t=−1,−3,s,−s the discriminant has order three and c₄ is nonzero. The nodes in (x,y)
are (−4,8),(0,0),(0,0),(0,0). The tangent slopes are −3±s at −1 and 0,−6 elsewhere.
Use the split multiplicative reduction criterion and the fact that the kernel of the
component map consists of points with smooth reduction. The four fibers have type I₃
with respective smooth torsion lines ⟨P⟩,⟨Q⟩,⟨P−Q⟩,⟨P+Q⟩. Up to choices of signs
the component map is aP+bQ ↦ (b,a,a+b,a−b); its order-nine image in 𝔽₃⁴ equals its
orthogonal complement, and every nonzero word has exactly three nonzero entries.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[§2.10, Examples 1–2, pp. 272–273](https://www.math.rug.nl/~top/ian.pdf#page=144).
The family is from Example 2; the component maps and the self-duality are deductions. -/
public theorem four_component_maps_and_a_self_dual_ternary_code_on_an_elliptic_surface :
    (∀ (A : Type) [Field A] [DecidableEq A] [CharZero A] (t s : A) (h : s^2= -3) (g : (t+1)*B t≠0),
      (E t).Δ= -27*(t+1)^3*(B t)^3 ∧ (E t).c₄= -144*t*(t^2+3*t+3) ∧
      (∀ x : A,(E t).Ψ₃.eval x=3*(x-Xc t s 0)*(x-Xc t s 1)*(x-Xc t s 2)*(x-Xc t s 3)) ∧
      pt t s h g 0+pt t s h g 1=pt t s h g 2 ∧ pt t s h g 0-pt t s h g 1=pt t s h g 3 ∧
      Function.Injective (basis t s h g) ∧
      (∀ z : (E t).Point,z∈(basis t s h g).range ↔ (3:ℕ) • z=0) ∧
      ∀ F : Subfield A,t∈F → ((∀ x y : A,∀ n : (E t).Nonsingular x y,(3:ℕ) • Point.some x y n=0 →
        x∈F ∧ y∈F) ↔ s∈F)) ∧
    (∀ u : K,u≠0 → (infinity u).a₁=u*(E u⁻¹).a₁ ∧ (infinity u).a₃=u^3*(E u⁻¹).a₃) ∧
    (infinity 0).Δ= -27 ∧
    (∀ j : Fin 4,(E (X:K[X])).Δ=(xi j)^3*unitAt j ∧ (unitAt j).eval (poles j)≠0 ∧
      (E (poles j)).c₄≠0 ∧ (E (poles j)).Equation (center j).1 (center j).2 ∧
      ¬(E (poles j)).Nonsingular (center j).1 (center j).2 ∧
      ∀ i : Fin 4,(E (poles j)).Nonsingular (Xc (poles j) w i) (Yc (poles j) w i) ↔
        i=kernelLine j) ∧
    (∀ sym : Fin 4 → ℕ → Prop,SplitTest sym → ∀ j,sym j 3) ∧
    (∀ maps : Fin 4 → (V →+ ZMod 3),(∀ j u,maps j u=0 ↔ reduced j u) →
      ∀ j,∃ e : ZMod 3,e≠0 ∧ ∀ u,maps j u=e*FourCuspCode.code u j) ∧
    Function.Injective FourCuspCode.code ∧ Nat.card (Set.range FourCuspCode.code)=9 ∧
    (∀ z : Word,z∈Set.range FourCuspCode.code ↔ ∀ u : V,∑ j,z j*FourCuspCode.code u j=0) ∧
    (∀ u : V,u≠0 → (Finset.univ.filter fun j => FourCuspCode.code u j≠0).card=3) := by
  refine ⟨?_,infinityChange,infinityGood,fun j => ⟨deltaFact j,unitNonzero j,specialChecks j⟩,
    kodaira,fun f h j => componentSigns _ _ (h j),codeTheory⟩
  intro A _ _ _ t s h g
  exact ⟨(inv A t).1,(inv A t).2,fun x => factored _ _ x h,plus t s h g,minus t s h g,
    faithful t s h g,full t s h g,fieldOfThree t s h g⟩
end MetaMathlibExt
