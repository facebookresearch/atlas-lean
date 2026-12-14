/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine Polynomial
/-- A prime $p$, a trace $t$ with $4p=t^2+131$, and five $j$-invariants modulo $p$. -/
public structure CM131Row where
  p : ℕ
  t : ℕ
  j : Fin 5 → ℕ
/-- The eleven primes with their traces and $j$-invariants. -/
public def cm131Rows : Fin 11 → CM131Row := ![
  ⟨53,9,![4,38,26,15,48]⟩,
  ⟨89,15,![12,16,19,33,32]⟩,
  ⟨683,51,![229,449,233,610,661]⟩,
  ⟨1223,69,![206,868,295,1190,998]⟩,
  ⟨1439,75,![384,738,481,402,1429]⟩,
  ⟨2789,105,![524,737,2353,2257,1698]⟩,
  ⟨5003,141,![445,506,1609,4890,1948]⟩,
  ⟨6353,159,![1010,2607,1439,1857,3026]⟩,
  ⟨8963,189,![2929,3261,6212,5706,3979]⟩,
  ⟨9539,195,![1397,3411,8273,7673,8190]⟩,
  ⟨10133,201,![17,6189,2658,2622,6316]⟩]
/-- The quintic $H$. -/
public noncomputable def cm131Quintic : ℤ[X] :=
  X ^ 5 + C 4130485792112640 * X ^ 4 - C 671177121829224448000 * X ^ 3 +
    C 107205484283838454093053952 * X ^ 2 - C 60354680538951673475558801408 * X +
    C 144530638394690224075155326369792
private noncomputable abbrev modQ (p : ℕ) := cm131Quintic.map (Int.castRingHom (ZMod p))
/-- The curve $y^2=x^3+3j(1728-j)x+2j(1728-j)^2$, of $j$-invariant $j$ when
$p$ is prime, $p>3$, and $j\not\equiv0,1728\pmod p$ (then the curve is elliptic). -/
public def cm131Model (p j : ℕ) : WeierstrassCurve (ZMod p) :=
  let z := (j : ZMod p); ⟨0,0,0,3*z*(1728-z),2*z*(1728-z)^2⟩
private lemma cardByOrder {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] (P : W.toAffine.Point) (m N R : ℕ) (ord : addOrderOf P = m)
    (step : m ∣ N) (near : p + 1 ≤ N + R ∧ N ≤ p + 1 + R)
    (radius : 4 * p < (R + 1) ^ 2) (gap : 2 * R < m) :
    Nat.card W.toAffine.Point=N := by
  let h := Nat.card W.toAffine.Point
  have H := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound W
  rw [Nat.card_zmod] at H; change ((p:ℤ)+1-h)^2≤4*p at H
  have rad : 4*(p:ℤ)<((R:ℤ)+1)^2 := by exact_mod_cast radius
  have ne : -(R:ℤ)≤(p:ℤ)+1-h ∧ (p:ℤ)+1-h≤R := by constructor <;> by_contra! z <;>
    first | nlinarith [show (p:ℤ)+1-h≤ -R-1 by omega] | nlinarith [show (R:ℤ)+1≤(p:ℤ)+1-h by omega]
  have div : m∣h := ord ▸ addOrderOf_dvd_natCard P
  obtain ⟨a,ha⟩ := div; obtain ⟨b,hb⟩ := step; change h=N
  rcases lt_trichotomy a b with lt|eq|gt
  · have := Nat.mul_le_mul_left m (show a+1≤b by omega); rw [Nat.mul_add,Nat.mul_one] at this; omega
  · rw [ha,hb,eq]
  · have := Nat.mul_le_mul_left m (show b+1≤a by omega); rw [Nat.mul_add,Nat.mul_one] at this; omega
/-- The curve has the prescribed invariant and one of the two prescribed traces. -/
public def cm131TraceCheck (p t j : ℕ) : Prop := ∃ (_ : Fact p.Prime),
  let E := cm131Model p j
  ∃ (_ : E.IsElliptic), E.j=j ∧ (E.toAffine.frobeniusTrace=t ∨ E.toAffine.frobeniusTrace= -(t:ℤ))

private abbrev pair (k : Type*) := Option (k × k)
private def encoded {k : Type*} [Field k] [DecidableEq k] {E : WeierstrassCurve k} :
    E.toAffine.Point → pair k
  | .zero => none
  | .some x y _ => some (x,y)
private def codeAdd {k : Type*} [Field k] [DecidableEq k] (A : k) (s : k)
    (P Q R : pair k) : Bool := match P,Q,R with
  | none,Q,R => decide (Q=R)
  | P,none,R => decide (P=R)
  | some (x,y),some (z,w),none => decide (x=z ∧ y= -w)
  | some (x,y),some (z,w),some (u,v) => decide (u=s^2-x-z ∧ v=s*(x-u)-y ∧
      ((x≠z ∧ (x-z)*s=y-w) ∨ (x=z ∧ y=w ∧ 2*y≠0 ∧ (2*y)*s=3*x^2+A)))
private lemma addSound {k : Type*} [Field k] [DecidableEq k] (A B s : k)
    (P Q : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve k).toAffine.Point) (R : pair k)
    (ok : codeAdd A s (encoded P) (encoded Q) R) : encoded (P+Q)=R := by
  let E := (⟨0,0,0,A,B⟩ : WeierstrassCurve k).toAffine
  cases P with
  | zero => simpa [encoded,codeAdd,← Point.zero_def] using ok
  | some x y X => cases Q with
    | zero => simpa [encoded,codeAdd,← Point.zero_def] using ok
    | some z w Z => cases R with
      | none =>
        obtain ⟨hx,hy⟩ : x=z ∧ y= -w := by simpa [codeAdd,encoded] using ok
        rw [Point.add_of_Y_eq hx (by simpa [negY] using hy)]; rfl
      | some r =>
        obtain ⟨u,v⟩ := r
        have cert : u=s^2-x-z ∧ v=s*(x-u)-y ∧
            ((x≠z ∧ (x-z)*s=y-w) ∨ (x=z ∧ y=w ∧ 2*y≠0 ∧ (2*y)*s=3*x^2+A)) := by
          simpa [encoded,codeAdd] using ok
        obtain ⟨ex,ey,op⟩ := cert
        have ne : ¬(x=z ∧ y=E.negY z w) := by
          rintro ⟨rfl,h⟩; dsimp [E,negY] at h; rcases op with ⟨no,_⟩|⟨_,rfl,no,_⟩
          · exact no rfl
          · exact no (by linear_combination h)
        have slope : E.slope x z y w=s := by
          rcases op with ⟨h,e⟩|⟨rfl,rfl,h,e⟩
          · rw [slope_of_X_ne h]; apply (div_eq_iff (sub_ne_zero.mpr h)).mpr; linear_combination -e
          · have h' : y≠E.negY x y := fun e ↦ ne ⟨rfl,e⟩
            rw [slope_of_Y_ne rfl h']; apply (div_eq_iff (sub_ne_zero.mpr h')).mpr
            dsimp [E,negY]; linear_combination -e
        rw [Point.add_some ne]; change some (E.addX _ _ _,E.addY _ _ _ _)=some (u,v)
        rw [slope]; dsimp [E,addX,addY,negAddY,negY]; congr 2 <;> first | linear_combination -ex |
          linear_combination -ey+s*ex
/-- One step of a doubling-and-adding scalar multiplication, with its slope and output point. -/
private structure LadderDigit where
  dbl : Bool
  slope : ℕ
  xy : Option (ℕ × ℕ)
private def castPair (p : ℕ) (o : Option (ℕ × ℕ)) : pair (ZMod p) :=
  o.map fun t ↦ ((t.1:ZMod p),(t.2:ZMod p))
private def ladder {p : ℕ} [Fact p.Prime] (a : ZMod p) (P : pair (ZMod p)) (n : ℕ)
    (V : pair (ZMod p)) : ℕ → pair (ZMod p) → List LadderDigit → Bool
  | k,U,[] => decide (k=n ∧ U=V)
  | k,U,d::L => codeAdd a d.slope U (if d.dbl then U else P) (castPair p d.xy) &&
      ladder a P n V (if d.dbl then k+k else k+1) (castPair p d.xy) L
private lemma ladderSound {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point)
    (n : ℕ) (V : pair (ZMod p)) (L : List LadderDigit) (k : ℕ) (U : pair (ZMod p))
    (init : encoded (k • P) = U)
    (ok : ladder a (encoded P) n V k U L) : encoded (n • P)=V := by
  induction L generalizing k U with
  | nil =>
    obtain ⟨rfl,rfl⟩ : k=n ∧ U=V := by simpa [ladder] using ok
    exact init
  | cons d L ih =>
    simp only [ladder,Bool.and_eq_true] at ok
    by_cases h : d.dbl=true
    · have z := addSound a b (d.slope:ZMod p) (k • P) (k • P) _
          (by simpa only [init,h,ite_true] using ok.1)
      exact ih (k+k) (castPair p d.xy) (by simpa only [add_nsmul] using z)
          (by simpa [h] using ok.2)
    · have z := addSound a b (d.slope:ZMod p) (k • P) P _
          (by simpa [init,h] using ok.1)
      exact ih (k+1) (castPair p d.xy) (by simpa only [succ_nsmul] using z)
          (by simpa [h] using ok.2)
private lemma verifyLadder {p j : ℕ} [Fact p.Prime] (P : (cm131Model p j).toAffine.Point)
    (k n : ℕ) (x y : ZMod p) (V : pair (ZMod p)) (L : List LadderDigit)
    (h : encoded P = some (x, y)) (w : k = j)
    (ok : ladder (3 * (k : ZMod p) * (1728 - (k : ZMod p)))
      (some (x, y)) n V 1 (some (x, y)) L) : encoded
        (n • P)=V := by
  subst k; unfold cm131Model at P h ⊢
  apply ladderSound _ _ P n V L 1 (some (x,y))
  · rw [one_nsmul]; exact h
  · rw [h]; exact ok
private lemma zeroCode {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) :
    encoded P=none ↔ P=0 := by cases P <;> simp [encoded,← Point.zero_def]
private instance classQuinticPrime53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace53_4 : cm131TraceCheck 53 9 4 := by
  let E := cm131Model 53 4
  let classCurve53_4 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 50 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h63 : encoded (63 • U) = none :=
    verifyLadder U 4 63 2 50 _ [
      ⟨true,48,(some (21,45))⟩, ⟨false,36,(some (1,39))⟩,
      ⟨true,39,(some (35,13))⟩, ⟨false,31,(some (23,41))⟩,
      ⟨true,6,(some (43,51))⟩, ⟨false,22,(some (15,35))⟩,
      ⟨true,47,(some (6,17))⟩, ⟨false,5,(some (17,34))⟩,
      ⟨true,6,(some (2,3))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h9 : encoded (9 • U) = (some (13,45)) :=
    verifyLadder U 4 9 2 50 _ [
      ⟨true,48,(some (21,45))⟩, ⟨true,52,(some (12,52))⟩,
      ⟨true,40,(some (39,34))⟩, ⟨false,1,(some (13,45))⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (27,10)) :=
    verifyLadder U 4 21 2 50 _ [
      ⟨true,48,(some (21,45))⟩, ⟨true,52,(some (12,52))⟩,
      ⟨false,32,(some (3,24))⟩, ⟨true,44,(some (22,41))⟩,
      ⟨true,5,(some (34,5))⟩, ⟨false,40,(some (27,10))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=63 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h63)
    intro q prime div
    have f : q ∣ 3*3*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 := by
      clear h63 h9 h21
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h9.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 63 63 14 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime53,classCurve53_4,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 53) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace53_38 : cm131TraceCheck 53 9 38 := by
  let E := cm131Model 53 38
  let classCurve53_38 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 5 36 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h63 : encoded (63 • U) = none :=
    verifyLadder U 38 63 5 36 _ [
      ⟨true,7,(some (39,44))⟩, ⟨false,47,(some (45,45))⟩,
      ⟨true,44,(some (44,52))⟩, ⟨false,14,(some (41,43))⟩,
      ⟨true,2,(some (28,36))⟩, ⟨false,0,(some (20,17))⟩,
      ⟨true,37,(some (4,45))⟩, ⟨false,44,(some (19,37))⟩,
      ⟨true,19,(some (5,17))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h9 : encoded (9 • U) = (some (13,49)) :=
    verifyLadder U 38 9 5 36 _ [
      ⟨true,7,(some (39,44))⟩, ⟨true,23,(some (27,20))⟩,
      ⟨true,23,(some (51,11))⟩, ⟨false,49,(some (13,49))⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (26,14)) :=
    verifyLadder U 38 21 5 36 _ [
      ⟨true,7,(some (39,44))⟩, ⟨true,23,(some (27,20))⟩,
      ⟨false,33,(some (50,16))⟩, ⟨true,1,(some (7,27))⟩,
      ⟨true,46,(some (35,10))⟩, ⟨false,38,(some (26,14))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=63 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h63)
    intro q prime div
    have f : q ∣ 3*3*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 := by
      clear h63 h9 h21
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h9.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 63 63 14 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime53,classCurve53_38,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 53) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace53_26 : cm131TraceCheck 53 9 26 := by
  let E := cm131Model 53 26
  let classCurve53_26 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 50 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h63 : encoded (63 • U) = none :=
    verifyLadder U 26 63 1 50 _ [
      ⟨true,1,(some (52,5))⟩, ⟨false,49,(some (16,10))⟩,
      ⟨true,30,(some (20,29))⟩, ⟨false,24,(some (25,10))⟩,
      ⟨true,35,(some (9,20))⟩, ⟨false,36,(some (14,12))⟩,
      ⟨true,44,(some (0,21))⟩, ⟨false,29,(some (45,52))⟩,
      ⟨true,41,(some (1,3))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h9 : encoded (9 • U) = (some (23,23)) :=
    verifyLadder U 26 9 1 50 _ [
      ⟨true,1,(some (52,5))⟩, ⟨true,10,(some (49,25))⟩,
      ⟨true,40,(some (18,49))⟩, ⟨false,28,(some (23,23))⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (2,22)) :=
    verifyLadder U 26 21 1 50 _ [
      ⟨true,1,(some (52,5))⟩, ⟨true,10,(some (49,25))⟩,
      ⟨false,5,(some (28,27))⟩, ⟨true,11,(some (12,43))⟩,
      ⟨true,8,(some (40,51))⟩, ⟨false,34,(some (2,22))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=63 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h63)
    intro q prime div
    have f : q ∣ 3*3*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 := by
      clear h63 h9 h21
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h9.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 63 63 14 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime53,classCurve53_26,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 53) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace53_15 : cm131TraceCheck 53 9 15 := by
  let E := cm131Model 53 15
  let classCurve53_15 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 8 41 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h45 : encoded (45 • U) = none :=
    verifyLadder U 15 45 8 41 _ [
      ⟨true,33,(some (13,6))⟩, ⟨true,0,(some (27,47))⟩,
      ⟨false,31,(some (25,15))⟩, ⟨true,35,(some (9,15))⟩,
      ⟨false,27,(some (23,31))⟩, ⟨true,14,(some (44,46))⟩,
      ⟨true,34,(some (8,12))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h9 : encoded (9 • U) = (some (45,36)) :=
    verifyLadder U 15 9 8 41 _ [
      ⟨true,33,(some (13,6))⟩, ⟨true,0,(some (27,47))⟩,
      ⟨true,19,(some (42,39))⟩, ⟨false,28,(some (45,36))⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (19,38)) :=
    verifyLadder U 15 15 8 41 _ [
      ⟨true,33,(some (13,6))⟩, ⟨false,46,(some (28,46))⟩,
      ⟨true,31,(some (4,9))⟩, ⟨false,8,(some (52,31))⟩,
      ⟨true,50,(some (11,5))⟩, ⟨false,41,(some (19,38))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=45 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h45)
    intro q prime div
    have f : q ∣ 3*3*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h45 h9 h15
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h9.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 45 45 14 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime53,classCurve53_15,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 53) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace53_48 : cm131TraceCheck 53 9 48 := by
  let E := cm131Model 53 48
  let classCurve53_48 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 4 52 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h63 : encoded (63 • U) = none :=
    verifyLadder U 48 63 4 52 _ [
      ⟨true,15,(some (5,39))⟩, ⟨false,40,(some (1,15))⟩,
      ⟨true,24,(some (44,13))⟩, ⟨false,3,(some (14,24))⟩,
      ⟨true,4,(some (41,27))⟩, ⟨false,38,(some (21,44))⟩,
      ⟨true,28,(some (0,14))⟩, ⟨false,36,(some (20,8))⟩,
      ⟨true,37,(some (4,1))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h9 : encoded (9 • U) = (some (25,12)) :=
    verifyLadder U 48 9 4 52 _ [
      ⟨true,15,(some (5,39))⟩, ⟨true,2,(some (47,36))⟩,
      ⟨true,49,(some (28,47))⟩, ⟨false,2,(some (25,12))⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (34,15)) :=
    verifyLadder U 48 21 4 52 _ [
      ⟨true,15,(some (5,39))⟩, ⟨true,2,(some (47,36))⟩,
      ⟨false,44,(some (30,23))⟩, ⟨true,4,(some (9,8))⟩,
      ⟨true,7,(some (31,50))⟩, ⟨false,49,(some (34,15))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=63 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h63)
    intro q prime div
    have f : q ∣ 3*3*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 := by
      clear h63 h9 h21
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h9.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 63 63 14 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime53,classCurve53_48,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 53) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace89_12 : cm131TraceCheck 89 15 12 := by
  let E := cm131Model 89 12
  let classCurve89_12 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 5 57 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h75 : encoded (75 • U) = none :=
    verifyLadder U 12 75 5 57 _ [
      ⟨true,39,(some (87,38))⟩, ⟨true,12,(some (59,31))⟩,
      ⟨true,15,(some (18,50))⟩, ⟨false,20,(some (21,68))⟩,
      ⟨true,17,(some (69,6))⟩, ⟨true,86,(some (49,23))⟩,
      ⟨false,68,(some (31,44))⟩, ⟨true,44,(some (5,32))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (7,85)) :=
    verifyLadder U 12 15 5 57 _ [
      ⟨true,39,(some (87,38))⟩, ⟨false,79,(some (8,62))⟩,
      ⟨true,49,(some (71,55))⟩, ⟨false,62,(some (30,84))⟩,
      ⟨true,85,(some (45,65))⟩, ⟨false,18,(some (7,85))⟩] rfl rfl (by decide +kernel)
  have h25 : encoded (25 • U) = (some (83,22)) :=
    verifyLadder U 12 25 5 57 _ [
      ⟨true,39,(some (87,38))⟩, ⟨false,79,(some (8,62))⟩,
      ⟨true,49,(some (71,55))⟩, ⟨true,51,(some (56,87))⟩,
      ⟨true,4,(some (82,76))⟩, ⟨false,80,(some (83,22))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=75 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h75)
    intro q prime div
    have f : q ∣ 3*5*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h75 h15 h25
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h25.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 75 75 18 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime89,classCurve89_12,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 89) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace89_16 : cm131TraceCheck 89 15 16 := by
  let E := cm131Model 89 16
  let classCurve89_16 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 76 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h75 : encoded (75 • U) = none :=
    verifyLadder U 16 75 1 76 _ [
      ⟨true,33,(some (19,42))⟩, ⟨true,9,(some (43,9))⟩,
      ⟨true,23,(some (87,47))⟩, ⟨false,69,(some (45,3))⟩,
      ⟨true,68,(some (84,15))⟩, ⟨true,45,(some (77,33))⟩,
      ⟨false,17,(some (33,3))⟩, ⟨true,45,(some (1,13))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (51,18)) :=
    verifyLadder U 16 15 1 76 _ [
      ⟨true,33,(some (19,42))⟩, ⟨false,8,(some (44,25))⟩,
      ⟨true,58,(some (72,42))⟩, ⟨false,81,(some (80,22))⟩,
      ⟨true,79,(some (29,2))⟩, ⟨false,80,(some (51,18))⟩] rfl rfl (by decide +kernel)
  have h25 : encoded (25 • U) = (some (56,25)) :=
    verifyLadder U 16 25 1 76 _ [
      ⟨true,33,(some (19,42))⟩, ⟨false,8,(some (44,25))⟩,
      ⟨true,58,(some (72,42))⟩, ⟨true,70,(some (39,43))⟩,
      ⟨true,12,(some (66,78))⟩, ⟨false,37,(some (56,25))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=75 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h75)
    intro q prime div
    have f : q ∣ 3*5*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h75 h15 h25
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h25.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 75 75 18 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime89,classCurve89_16,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 89) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace89_19 : cm131TraceCheck 89 15 19 := by
  let E := cm131Model 89 19
  let classCurve89_19 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 73 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h105 : encoded (105 • U) = none :=
    verifyLadder U 19 105 1 73 _ [
      ⟨true,4,(some (14,53))⟩, ⟨false,19,(some (79,47))⟩,
      ⟨true,16,(some (9,5))⟩, ⟨true,29,(some (22,63))⟩,
      ⟨false,8,(some (41,52))⟩, ⟨true,13,(some (87,62))⟩,
      ⟨true,50,(some (12,39))⟩, ⟨true,5,(some (1,16))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (55,54)) :=
    verifyLadder U 19 15 1 73 _ [
      ⟨true,4,(some (14,53))⟩, ⟨false,19,(some (79,47))⟩,
      ⟨true,16,(some (9,5))⟩, ⟨false,36,(some (40,36))⟩,
      ⟨true,29,(some (49,59))⟩, ⟨false,85,(some (55,54))⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (34,9)) :=
    verifyLadder U 19 21 1 73 _ [
      ⟨true,4,(some (14,53))⟩, ⟨true,74,(some (19,22))⟩,
      ⟨false,12,(some (35,53))⟩, ⟨true,20,(some (63,10))⟩,
      ⟨true,37,(some (86,29))⟩, ⟨false,11,(some (34,9))⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (27,44)) :=
    verifyLadder U 19 35 1 73 _ [
      ⟨true,4,(some (14,53))⟩, ⟨true,74,(some (19,22))⟩,
      ⟨true,54,(some (30,7))⟩, ⟨true,50,(some (37,88))⟩,
      ⟨false,82,(some (11,86))⟩, ⟨true,80,(some (59,79))⟩,
      ⟨false,40,(some (27,44))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=105 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h105)
    intro q prime div
    have f : q ∣ 3*5*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 := by
      clear h105 h15 h21 h35
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 105 105 18 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime89,classCurve89_19,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 89) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace89_33 : cm131TraceCheck 89 15 33 := by
  let E := cm131Model 89 33
  let classCurve89_33 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 6 55 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h75 : encoded (75 • U) = none :=
    verifyLadder U 33 75 6 55 _ [
      ⟨true,24,(some (30,81))⟩, ⟨true,29,(some (69,34))⟩,
      ⟨true,13,(some (31,15))⟩, ⟨false,34,(some (51,17))⟩,
      ⟨true,71,(some (44,35))⟩, ⟨true,81,(some (65,44))⟩,
      ⟨false,33,(some (39,13))⟩, ⟨true,23,(some (6,34))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (40,66)) :=
    verifyLadder U 33 15 6 55 _ [
      ⟨true,24,(some (30,81))⟩, ⟨false,53,(some (14,55))⟩,
      ⟨true,85,(some (77,19))⟩, ⟨false,2,(some (10,26))⟩,
      ⟨true,75,(some (87,73))⟩, ⟨false,20,(some (40,66))⟩] rfl rfl (by decide +kernel)
  have h25 : encoded (25 • U) = (some (43,15)) :=
    verifyLadder U 33 25 6 55 _ [
      ⟨true,24,(some (30,81))⟩, ⟨false,53,(some (14,55))⟩,
      ⟨true,85,(some (77,19))⟩, ⟨true,78,(some (56,17))⟩,
      ⟨true,58,(some (48,2))⟩, ⟨false,39,(some (43,15))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=75 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h75)
    intro q prime div
    have f : q ∣ 3*5*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h75 h15 h25
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h25.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 75 75 18 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime89,classCurve89_33,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 89) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace89_32 : cm131TraceCheck 89 15 32 := by
  let E := cm131Model 89 32
  let classCurve89_32 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 52 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h75 : encoded (75 • U) = none :=
    verifyLadder U 32 75 1 52 _ [
      ⟨true,50,(some (6,54))⟩, ⟨true,45,(some (55,55))⟩,
      ⟨true,10,(some (79,61))⟩, ⟨false,72,(some (31,13))⟩,
      ⟨true,78,(some (59,28))⟩, ⟨true,25,(some (62,75))⟩,
      ⟨false,85,(some (42,23))⟩, ⟨true,21,(some (1,37))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (36,78)) :=
    verifyLadder U 32 15 1 52 _ [
      ⟨true,50,(some (6,54))⟩, ⟨false,36,(some (43,38))⟩,
      ⟨true,43,(some (72,50))⟩, ⟨false,10,(some (27,44))⟩,
      ⟨true,3,(some (44,83))⟩, ⟨false,9,(some (36,78))⟩] rfl rfl (by decide +kernel)
  have h25 : encoded (25 • U) = (some (70,22)) :=
    verifyLadder U 32 25 1 52 _ [
      ⟨true,50,(some (6,54))⟩, ⟨false,36,(some (43,38))⟩,
      ⟨true,43,(some (72,50))⟩, ⟨true,82,(some (83,27))⟩,
      ⟨true,1,(some (13,43))⟩, ⟨false,66,(some (70,22))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=75 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h75)
    intro q prime div
    have f : q ∣ 3*5*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h75 h15 h25
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h25.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 75 75 18 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime89,classCurve89_32,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 89) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime683 : Fact (Nat.Prime 683) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace683_229 : cm131TraceCheck 683 51 229 := by
  let E := cm131Model 683 229
  let classCurve683_229 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 551 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h245 : encoded (245 • U) = none :=
    verifyLadder U 229 245 1 551 _ [
      ⟨true,73,(some (546,644))⟩, ⟨false,519,(some (395,546))⟩,
      ⟨true,426,(some (374,204))⟩, ⟨false,466,(some (270,450))⟩,
      ⟨true,620,(some (14,497))⟩, ⟨false,206,(some (75,597))⟩,
      ⟨true,554,(some (99,450))⟩, ⟨true,75,(some (646,188))⟩,
      ⟨false,387,(some (228,390))⟩, ⟨true,36,(some (157,117))⟩,
      ⟨true,41,(some (1,132))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (336,174)) :=
    verifyLadder U 229 35 1 551 _ [
      ⟨true,73,(some (546,644))⟩, ⟨true,576,(some (112,45))⟩,
      ⟨true,591,(some (44,529))⟩, ⟨true,281,(some (328,261))⟩,
      ⟨false,20,(some (71,98))⟩, ⟨true,620,(some (412,212))⟩,
      ⟨false,59,(some (336,174))⟩] rfl rfl (by decide +kernel)
  have h49 : encoded (49 • U) = (some (593,315)) :=
    verifyLadder U 229 49 1 551 _ [
      ⟨true,73,(some (546,644))⟩, ⟨false,519,(some (395,546))⟩,
      ⟨true,426,(some (374,204))⟩, ⟨true,12,(some (79,604))⟩,
      ⟨true,479,(some (478,198))⟩, ⟨true,249,(some (258,625))⟩,
      ⟨false,670,(some (593,315))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=245 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h245)
    intro q prime div
    have f : q ∣ 5*7*7 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 := by
      clear h245 h35 h49
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h49.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 245 735 52 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime683,classCurve683_229,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 683) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace683_449 : cm131TraceCheck 683 51 449 := by
  let E := cm131Model 683 449
  let classCurve683_449 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 621 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h147 : encoded (147 • U) = none :=
    verifyLadder U 449 147 0 621 _ [
      ⟨true,554,(some (249,82))⟩, ⟨true,278,(some (290,131))⟩,
      ⟨true,633,(some (554,92))⟩, ⟨false,200,(some (515,195))⟩,
      ⟨true,90,(some (240,650))⟩, ⟨true,244,(some (318,125))⟩,
      ⟨true,59,(some (113,359))⟩, ⟨false,451,(some (437,362))⟩,
      ⟨true,337,(some (0,62))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (436,294)) :=
    verifyLadder U 449 21 0 621 _ [
      ⟨true,554,(some (249,82))⟩, ⟨true,278,(some (290,131))⟩,
      ⟨false,540,(some (352,539))⟩, ⟨true,219,(some (130,269))⟩,
      ⟨true,256,(some (391,532))⟩, ⟨false,12,(some (436,294))⟩] rfl rfl (by decide +kernel)
  have h49 : encoded (49 • U) = (some (629,178)) :=
    verifyLadder U 449 49 0 621 _ [
      ⟨true,554,(some (249,82))⟩, ⟨false,519,(some (10,336))⟩,
      ⟨true,195,(some (440,506))⟩, ⟨true,39,(some (641,534))⟩,
      ⟨true,89,(some (492,433))⟩, ⟨true,204,(some (335,177))⟩,
      ⟨false,331,(some (629,178))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=147 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h147)
    intro q prime div
    have f : q ∣ 3*7*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 := by
      clear h147 h21 h49
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h49.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 147 735 52 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime683,classCurve683_449,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 683) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace683_233 : cm131TraceCheck 683 51 233 := by
  let E := cm131Model 683 233
  let classCurve683_233 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 504 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h211 : encoded (211 • U) = none :=
    verifyLadder U 233 211 1 504 _ [
      ⟨true,61,(some (304,137))⟩, ⟨false,524,(some (388,242))⟩,
      ⟨true,610,(some (455,551))⟩, ⟨true,457,(some (307,151))⟩,
      ⟨false,135,(some (159,22))⟩, ⟨true,327,(some (63,635))⟩,
      ⟨true,260,(some (540,334))⟩, ⟨true,417,(some (10,67))⟩,
      ⟨false,255,(some (129,323))⟩, ⟨true,164,(some (1,179))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h1 : encoded (1 • U) = (some (1,504)) :=
    verifyLadder U 233 1 1 504 _ [] rfl rfl (by decide +kernel)
  have o : addOrderOf U=211 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h211)
    intro q prime div
    have f : q ∣ 211 := div
    have e211 (h : q∣211) : q=211 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=211 := by
      clear h211 h1
      tauto
    rcases hs with rfl
    · change 1 • U ≠ 0; intro z; have h := (zeroCode _).mpr z; rw [one_nsmul U] at h; contradiction
  have card := cardByOrder E U 211 633 52 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime683,classCurve683_233,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 683) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace683_610 : cm131TraceCheck 683 51 610 := by
  let E := cm131Model 683 610
  let classCurve683_610 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 343 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h633 : encoded (633 • U) = none :=
    verifyLadder U 610 633 1 343 _ [
      ⟨true,347,(some (199,617))⟩, ⟨true,39,(some (440,229))⟩,
      ⟨true,483,(some (189,113))⟩, ⟨false,442,(some (519,189))⟩,
      ⟨true,162,(some (618,165))⟩, ⟨false,665,(some (388,476))⟩,
      ⟨true,233,(some (239,91))⟩, ⟨false,240,(some (671,45))⟩,
      ⟨true,244,(some (139,676))⟩, ⟨false,433,(some (207,615))⟩,
      ⟨true,147,(some (22,626))⟩, ⟨true,86,(some (522,86))⟩,
      ⟨true,478,(some (1,340))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h3 : encoded (3 • U) = (some (70,348)) :=
    verifyLadder U 610 3 1 343 _ [
      ⟨true,347,(some (199,617))⟩, ⟨false,574,(some (70,348))⟩] rfl rfl (by decide +kernel)
  have h211 : encoded (211 • U) = (some (25,437)) :=
    verifyLadder U 610 211 1 343 _ [
      ⟨true,347,(some (199,617))⟩, ⟨false,574,(some (70,348))⟩,
      ⟨true,370,(some (160,502))⟩, ⟨true,351,(some (624,554))⟩,
      ⟨false,190,(some (642,124))⟩, ⟨true,523,(some (411,481))⟩,
      ⟨true,175,(some (434,275))⟩, ⟨true,617,(some (73,487))⟩,
      ⟨false,2,(some (613,482))⟩, ⟨true,389,(some (518,274))⟩,
      ⟨false,309,(some (25,437))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=633 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h633)
    intro q prime div
    have f : q ∣ 3*211 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e211 (h : q∣211) : q=211 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=211 := by
      clear h633 h3 h211
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h211.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h3.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 633 633 52 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime683,classCurve683_610,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 683) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace683_661 : cm131TraceCheck 683 51 661 := by
  let E := cm131Model 683 661
  let classCurve683_661 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 536 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h633 : encoded (633 • U) = none :=
    verifyLadder U 661 633 0 536 _ [
      ⟨true,588,(some (146,357))⟩, ⟨true,364,(some (385,71))⟩,
      ⟨true,399,(some (658,282))⟩, ⟨false,338,(some (208,192))⟩,
      ⟨true,272,(some (487,416))⟩, ⟨false,140,(some (672,321))⟩,
      ⟨true,526,(some (83,94))⟩, ⟨false,258,(some (230,228))⟩,
      ⟨true,598,(some (618,651))⟩, ⟨false,366,(some (153,155))⟩,
      ⟨true,429,(some (8,580))⟩, ⟨true,16,(some (240,489))⟩,
      ⟨true,310,(some (0,147))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h3 : encoded (3 • U) = (some (613,398)) :=
    verifyLadder U 661 3 0 536 _ [
      ⟨true,588,(some (146,357))⟩, ⟨false,228,(some (613,398))⟩] rfl rfl (by decide +kernel)
  have h211 : encoded (211 • U) = (some (289,400)) :=
    verifyLadder U 661 211 0 536 _ [
      ⟨true,588,(some (146,357))⟩, ⟨false,228,(some (613,398))⟩,
      ⟨true,69,(some (120,152))⟩, ⟨true,562,(some (58,542))⟩,
      ⟨false,636,(some (102,160))⟩, ⟨true,283,(some (657,548))⟩,
      ⟨true,56,(some (456,463))⟩, ⟨true,515,(some (675,130))⟩,
      ⟨false,563,(some (65,434))⟩, ⟨true,441,(some (379,424))⟩,
      ⟨false,252,(some (289,400))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=633 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h633)
    intro q prime div
    have f : q ∣ 3*211 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e211 (h : q∣211) : q=211 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=211 := by
      clear h633 h3 h211
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h211.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h3.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 633 633 52 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime683,classCurve683_661,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 683) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime1223 : Fact (Nat.Prime 1223) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1223_206 : cm131TraceCheck 1223 69 206 := by
  let E := cm131Model 1223 206
  let classCurve1223_206 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 1212 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h431 : encoded (431 • U) = none :=
    verifyLadder U 206 431 0 1212 _ [
      ⟨true,273,(some (1149,645))⟩, ⟨false,520,(some (191,977))⟩,
      ⟨true,185,(some (822,919))⟩, ⟨true,11,(some (923,416))⟩,
      ⟨false,606,(some (636,1063))⟩, ⟨true,102,(some (571,675))⟩,
      ⟨true,875,(some (108,860))⟩, ⟨false,495,(some (317,863))⟩,
      ⟨true,247,(some (448,1024))⟩, ⟨false,622,(some (1191,347))⟩,
      ⟨true,676,(some (861,147))⟩, ⟨false,182,(some (465,991))⟩,
      ⟨true,373,(some (0,11))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h1 : encoded (1 • U) = (some (0,1212)) :=
    verifyLadder U 206 1 0 1212 _ [] rfl rfl (by decide +kernel)
  have o : addOrderOf U=431 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h431)
    intro q prime div
    have f : q ∣ 431 := div
    have e431 (h : q∣431) : q=431 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=431 := by
      clear h431 h1
      tauto
    rcases hs with rfl
    · change 1 • U ≠ 0; intro z; have h := (zeroCode _).mpr z; rw [one_nsmul U] at h; contradiction
  have card := cardByOrder E U 431 1293 69 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1223,classCurve1223_206,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1223) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1223_868 : cm131TraceCheck 1223 69 868 := by
  let E := cm131Model 1223 868
  let classCurve1223_868 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 1145 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1155 : encoded (1155 • U) = none :=
    verifyLadder U 868 1155 1 1145 _ [
      ⟨true,203,(some (848,580))⟩, ⟨true,96,(some (182,983))⟩,
      ⟨true,845,(some (652,565))⟩, ⟨false,651,(some (1213,1124))⟩,
      ⟨true,807,(some (633,973))⟩, ⟨true,477,(some (8,1186))⟩,
      ⟨true,1103,(some (931,727))⟩, ⟨true,49,(some (539,136))⟩,
      ⟨true,444,(some (378,414))⟩, ⟨true,1184,(some (765,3))⟩,
      ⟨false,1007,(some (639,910))⟩, ⟨true,868,(some (1,78))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (802,524)) :=
    verifyLadder U 868 105 1 1145 _ [
      ⟨true,203,(some (848,580))⟩, ⟨false,304,(some (1065,717))⟩,
      ⟨true,570,(some (1121,384))⟩, ⟨true,759,(some (252,1213))⟩,
      ⟨false,775,(some (1102,457))⟩, ⟨true,934,(some (599,936))⟩,
      ⟨true,660,(some (237,722))⟩, ⟨true,918,(some (826,365))⟩,
      ⟨false,88,(some (802,524))⟩] rfl rfl (by decide +kernel)
  have h165 : encoded (165 • U) = (some (1062,288)) :=
    verifyLadder U 868 165 1 1145 _ [
      ⟨true,203,(some (848,580))⟩, ⟨true,96,(some (182,983))⟩,
      ⟨false,141,(some (130,234))⟩, ⟨true,660,(some (1175,1061))⟩,
      ⟨true,586,(some (1052,83))⟩, ⟨true,986,(some (253,119))⟩,
      ⟨false,258,(some (268,903))⟩, ⟨true,567,(some (527,227))⟩,
      ⟨true,828,(some (873,690))⟩, ⟨false,1179,(some (1062,288))⟩] rfl rfl (by decide +kernel)
  have h231 : encoded (231 • U) = (some (444,304)) :=
    verifyLadder U 868 231 1 1145 _ [
      ⟨true,203,(some (848,580))⟩, ⟨false,304,(some (1065,717))⟩,
      ⟨true,570,(some (1121,384))⟩, ⟨false,138,(some (800,1109))⟩,
      ⟨true,1003,(some (326,1012))⟩, ⟨true,899,(some (369,690))⟩,
      ⟨true,624,(some (947,646))⟩, ⟨false,642,(some (288,497))⟩,
      ⟨true,985,(some (1033,701))⟩, ⟨false,156,(some (65,1101))⟩,
      ⟨true,138,(some (569,281))⟩, ⟨false,1032,(some (444,304))⟩] rfl rfl (by decide +kernel)
  have h385 : encoded (385 • U) = (some (357,582)) :=
    verifyLadder U 868 385 1 1145 _ [
      ⟨true,203,(some (848,580))⟩, ⟨false,304,(some (1065,717))⟩,
      ⟨true,570,(some (1121,384))⟩, ⟨true,759,(some (252,1213))⟩,
      ⟨true,1047,(some (1120,1126))⟩, ⟨true,617,(some (542,830))⟩,
      ⟨true,1155,(some (1094,16))⟩, ⟨true,1029,(some (1204,533))⟩,
      ⟨true,522,(some (1016,986))⟩, ⟨false,136,(some (357,582))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1155 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1155)
    intro q prime div
    have f : q ∣ 3*5*7*11 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 ∨ q=11 := by
      clear h1155 h105 h165 h231 h385
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h385.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h231.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h165.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1155 1155 69 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1223,classCurve1223_868,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1223) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1223_295 : cm131TraceCheck 1223 69 295 := by
  let E := cm131Model 1223 295
  let classCurve1223_295 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 3 1072 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1293 : encoded (1293 • U) = none :=
    verifyLadder U 295 1293 3 1072 _ [
      ⟨true,158,(some (498,213))⟩, ⟨true,977,(some (816,966))⟩,
      ⟨false,919,(some (1095,686))⟩, ⟨true,1175,(some (114,1146))⟩,
      ⟨true,716,(some (1214,89))⟩, ⟨true,379,(some (568,145))⟩,
      ⟨true,419,(some (759,544))⟩, ⟨true,416,(some (318,685))⟩,
      ⟨false,1082,(some (1215,1046))⟩, ⟨true,656,(some (1079,114))⟩,
      ⟨false,1138,(some (28,1053))⟩, ⟨true,504,(some (799,500))⟩,
      ⟨true,620,(some (3,151))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h3 : encoded (3 • U) = (some (1028,52)) :=
    verifyLadder U 295 3 3 1072 _ [
      ⟨true,158,(some (498,213))⟩, ⟨false,611,(some (1028,52))⟩] rfl rfl (by decide +kernel)
  have h431 : encoded (431 • U) = (some (722,663)) :=
    verifyLadder U 295 431 3 1072 _ [
      ⟨true,158,(some (498,213))⟩, ⟨false,611,(some (1028,52))⟩,
      ⟨true,873,(some (590,746))⟩, ⟨true,1095,(some (528,1102))⟩,
      ⟨false,35,(some (694,426))⟩, ⟨true,803,(some (123,685))⟩,
      ⟨true,375,(some (957,876))⟩, ⟨false,810,(some (835,104))⟩,
      ⟨true,1148,(some (286,303))⟩, ⟨false,101,(some (128,979))⟩,
      ⟨true,155,(some (532,1220))⟩, ⟨false,606,(some (1024,263))⟩,
      ⟨true,256,(some (1115,901))⟩, ⟨false,894,(some (722,663))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1293 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1293)
    intro q prime div
    have f : q ∣ 3*431 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e431 (h : q∣431) : q=431 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=431 := by
      clear h1293 h3 h431
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h431.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h3.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1293 1293 69 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1223,classCurve1223_295,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1223) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1223_1190 : cm131TraceCheck 1223 69 1190 := by
  let E := cm131Model 1223 1190
  let classCurve1223_1190 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 938 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h431 : encoded (431 • U) = none :=
    verifyLadder U 1190 431 1 938 _ [
      ⟨true,87,(some (229,17))⟩, ⟨false,527,(some (1101,287))⟩,
      ⟨true,1208,(some (469,17))⟩, ⟨true,468,(some (392,552))⟩,
      ⟨false,121,(some (795,828))⟩, ⟨true,827,(some (1128,179))⟩,
      ⟨true,675,(some (859,392))⟩, ⟨false,1000,(some (1172,919))⟩,
      ⟨true,290,(some (1038,28))⟩, ⟨false,189,(some (438,856))⟩,
      ⟨true,978,(some (445,859))⟩, ⟨false,873,(some (977,668))⟩,
      ⟨true,724,(some (1,285))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h1 : encoded (1 • U) = (some (1,938)) :=
    verifyLadder U 1190 1 1 938 _ [] rfl rfl (by decide +kernel)
  have o : addOrderOf U=431 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h431)
    intro q prime div
    have f : q ∣ 431 := div
    have e431 (h : q∣431) : q=431 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=431 := by
      clear h431 h1
      tauto
    rcases hs with rfl
    · change 1 • U ≠ 0; intro z; have h := (zeroCode _).mpr z; rw [one_nsmul U] at h; contradiction
  have card := cardByOrder E U 431 1293 69 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1223,classCurve1223_1190,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1223) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1223_998 : cm131TraceCheck 1223 69 998 := by
  let E := cm131Model 1223 998
  let classCurve1223_998 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 870 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1293 : encoded (1293 • U) = none :=
    verifyLadder U 998 1293 2 870 _ [
      ⟨true,691,(some (507,1176))⟩, ⟨true,304,(some (900,429))⟩,
      ⟨false,690,(some (674,190))⟩, ⟨true,983,(some (1217,492))⟩,
      ⟨true,521,(some (1170,758))⟩, ⟨true,217,(some (721,58))⟩,
      ⟨true,435,(some (664,277))⟩, ⟨true,1008,(some (869,993))⟩,
      ⟨false,965,(some (874,297))⟩, ⟨true,533,(some (1051,756))⟩,
      ⟨false,85,(some (57,570))⟩, ⟨true,500,(some (394,927))⟩,
      ⟨true,777,(some (2,353))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h3 : encoded (3 • U) = (some (74,646)) :=
    verifyLadder U 998 3 2 870 _ [
      ⟨true,691,(some (507,1176))⟩, ⟨false,1134,(some (74,646))⟩] rfl rfl (by decide +kernel)
  have h431 : encoded (431 • U) = (some (324,1017)) :=
    verifyLadder U 998 431 2 870 _ [
      ⟨true,691,(some (507,1176))⟩, ⟨false,1134,(some (74,646))⟩,
      ⟨true,807,(some (465,574))⟩, ⟨true,367,(some (452,528))⟩,
      ⟨false,146,(some (71,63))⟩, ⟨true,781,(some (765,935))⟩,
      ⟨true,5,(some (941,631))⟩, ⟨false,720,(some (128,135))⟩,
      ⟨true,1102,(some (932,532))⟩, ⟨false,573,(some (854,134))⟩,
      ⟨true,256,(some (232,108))⟩, ⟨false,337,(some (819,199))⟩,
      ⟨true,1080,(some (466,688))⟩, ⟨false,279,(some (324,1017))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1293 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1293)
    intro q prime div
    have f : q ∣ 3*431 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e431 (h : q∣431) : q=431 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=431 := by
      clear h1293 h3 h431
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h431.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h3.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1293 1293 69 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1223,classCurve1223_998,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1223) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime1439 : Fact (Nat.Prime 1439) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1439_384 : cm131TraceCheck 1439 75 384 := by
  let E := cm131Model 1439 384
  let classCurve1439_384 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 842 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h505 : encoded (505 • U) = none :=
    verifyLadder U 384 505 0 842 _ [
      ⟨true,728,(some (432,1242))⟩, ⟨false,374,(some (1300,779))⟩,
      ⟨true,559,(some (496,1128))⟩, ⟨false,1016,(some (1436,767))⟩,
      ⟨true,772,(some (244,1375))⟩, ⟨false,1164,(some (553,138))⟩,
      ⟨true,1379,(some (1055,1202))⟩, ⟨false,89,(some (1110,1098))⟩,
      ⟨true,100,(some (585,1037))⟩, ⟨false,480,(some (1014,259))⟩,
      ⟨true,332,(some (271,348))⟩, ⟨true,364,(some (1005,130))⟩,
      ⟨true,247,(some (0,597))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h5 : encoded (5 • U) = (some (483,763)) :=
    verifyLadder U 384 5 0 842 _ [
      ⟨true,728,(some (432,1242))⟩, ⟨true,661,(some (40,289))⟩,
      ⟨false,238,(some (483,763))⟩] rfl rfl (by decide +kernel)
  have h101 : encoded (101 • U) = (some (1059,32)) :=
    verifyLadder U 384 101 0 842 _ [
      ⟨true,728,(some (432,1242))⟩, ⟨false,374,(some (1300,779))⟩,
      ⟨true,559,(some (496,1128))⟩, ⟨true,1289,(some (1362,701))⟩,
      ⟨true,1077,(some (249,752))⟩, ⟨false,121,(some (2,355))⟩,
      ⟨true,1370,(some (440,1087))⟩, ⟨true,377,(some (227,69))⟩,
      ⟨false,434,(some (1059,32))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=505 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h505)
    intro q prime div
    have f : q ∣ 5*101 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e101 (h : q∣101) : q=101 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=101 := by
      clear h505 h5 h101
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h101.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h5.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 505 1515 75 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1439,classCurve1439_384,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1439) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1439_738 : cm131TraceCheck 1439 75 738 := by
  let E := cm131Model 1439 738
  let classCurve1439_738 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 5 764 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1365 : encoded (1365 • U) = none :=
    verifyLadder U 738 1365 5 764 _ [
      ⟨true,311,(some (298,209))⟩, ⟨true,187,(some (1276,1097))⟩,
      ⟨false,846,(some (691,236))⟩, ⟨true,383,(some (1407,385))⟩,
      ⟨true,294,(some (160,727))⟩, ⟨false,956,(some (6,1158))⟩,
      ⟨true,514,(some (847,1146))⟩, ⟨true,1076,(some (565,96))⟩,
      ⟨false,338,(some (1432,414))⟩, ⟨true,1151,(some (935,350))⟩,
      ⟨true,166,(some (1223,768))⟩, ⟨false,586,(some (1125,539))⟩,
      ⟨true,882,(some (53,981))⟩, ⟨true,754,(some (5,675))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (312,677)) :=
    verifyLadder U 738 105 5 764 _ [
      ⟨true,311,(some (298,209))⟩, ⟨false,170,(some (1256,977))⟩,
      ⟨true,0,(some (366,462))⟩, ⟨true,1312,(some (1007,361))⟩,
      ⟨false,429,(some (276,975))⟩, ⟨true,214,(some (635,1344))⟩,
      ⟨true,1145,(some (265,679))⟩, ⟨true,185,(some (598,1032))⟩,
      ⟨false,1289,(some (312,677))⟩] rfl rfl (by decide +kernel)
  have h195 : encoded (195 • U) = (some (1183,750)) :=
    verifyLadder U 738 195 5 764 _ [
      ⟨true,311,(some (298,209))⟩, ⟨false,170,(some (1256,977))⟩,
      ⟨true,0,(some (366,462))⟩, ⟨true,1312,(some (1007,361))⟩,
      ⟨true,1009,(some (133,837))⟩, ⟨true,1421,(some (58,691))⟩,
      ⟨true,298,(some (909,414))⟩, ⟨false,41,(some (767,1091))⟩,
      ⟨true,437,(some (926,1376))⟩, ⟨false,910,(some (1183,750))⟩] rfl rfl (by decide +kernel)
  have h273 : encoded (273 • U) = (some (878,317)) :=
    verifyLadder U 738 273 5 764 _ [
      ⟨true,311,(some (298,209))⟩, ⟨true,187,(some (1276,1097))⟩,
      ⟨true,611,(some (946,512))⟩, ⟨true,895,(some (488,722))⟩,
      ⟨false,563,(some (1335,165))⟩, ⟨true,932,(some (1115,537))⟩,
      ⟨true,59,(some (1251,73))⟩, ⟨true,1211,(some (556,1196))⟩,
      ⟨true,1061,(some (750,186))⟩, ⟨false,457,(some (878,317))⟩] rfl rfl (by decide +kernel)
  have h455 : encoded (455 • U) = (some (123,1256)) :=
    verifyLadder U 738 455 5 764 _ [
      ⟨true,311,(some (298,209))⟩, ⟨false,170,(some (1256,977))⟩,
      ⟨true,0,(some (366,462))⟩, ⟨false,334,(some (382,1389))⟩,
      ⟨true,872,(some (1267,1073))⟩, ⟨true,1225,(some (92,741))⟩,
      ⟨true,1199,(some (1295,179))⟩, ⟨true,894,(some (879,463))⟩,
      ⟨false,1302,(some (617,1057))⟩, ⟨true,264,(some (829,535))⟩,
      ⟨false,466,(some (472,342))⟩, ⟨true,420,(some (1337,425))⟩,
      ⟨false,178,(some (123,1256))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1365 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1365)
    intro q prime div
    have f : q ∣ 3*5*7*13 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 ∨ q=13 := by
      clear h1365 h105 h195 h273 h455
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h455.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h273.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h195.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1365 1365 75 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1439,classCurve1439_738,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1439) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1439_481 : cm131TraceCheck 1439 75 481 := by
  let E := cm131Model 1439 481
  let classCurve1439_481 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 774 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1365 : encoded (1365 • U) = none :=
    verifyLadder U 481 1365 0 774 _ [
      ⟨true,323,(some (721,900))⟩, ⟨true,830,(some (1055,1046))⟩,
      ⟨false,419,(some (387,1119))⟩, ⟨true,1325,(some (710,1167))⟩,
      ⟨true,237,(some (67,129))⟩, ⟨false,828,(some (553,383))⟩,
      ⟨true,774,(some (785,1363))⟩, ⟨true,1144,(some (554,1003))⟩,
      ⟨false,1042,(some (204,1069))⟩, ⟨true,1388,(some (754,1079))⟩,
      ⟨true,870,(some (1356,416))⟩, ⟨false,91,(some (1169,772))⟩,
      ⟨true,801,(some (347,27))⟩, ⟨true,1159,(some (0,665))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (519,551)) :=
    verifyLadder U 481 105 0 774 _ [
      ⟨true,323,(some (721,900))⟩, ⟨false,84,(some (579,955))⟩,
      ⟨true,658,(some (106,894))⟩, ⟨true,115,(some (62,1288))⟩,
      ⟨false,751,(some (1290,322))⟩, ⟨true,243,(some (348,1222))⟩,
      ⟨true,975,(some (189,1269))⟩, ⟨true,724,(some (2,292))⟩,
      ⟨false,1198,(some (519,551))⟩] rfl rfl (by decide +kernel)
  have h195 : encoded (195 • U) = (some (38,667)) :=
    verifyLadder U 481 195 0 774 _ [
      ⟨true,323,(some (721,900))⟩, ⟨false,84,(some (579,955))⟩,
      ⟨true,658,(some (106,894))⟩, ⟨true,115,(some (62,1288))⟩,
      ⟨true,1289,(some (791,137))⟩, ⟨true,1181,(some (227,1129))⟩,
      ⟨true,172,(some (350,739))⟩, ⟨false,1295,(some (240,689))⟩,
      ⟨true,1025,(some (1114,1397))⟩, ⟨false,1136,(some (38,667))⟩] rfl rfl (by decide +kernel)
  have h273 : encoded (273 • U) = (some (455,249)) :=
    verifyLadder U 481 273 0 774 _ [
      ⟨true,323,(some (721,900))⟩, ⟨true,830,(some (1055,1046))⟩,
      ⟨true,998,(some (984,740))⟩, ⟨true,1301,(some (1247,1018))⟩,
      ⟨false,1048,(some (539,1320))⟩, ⟨true,894,(some (952,720))⟩,
      ⟨true,1312,(some (1274,1321))⟩, ⟨true,1273,(some (545,1419))⟩,
      ⟨true,1234,(some (643,1403))⟩, ⟨false,1111,(some (455,249))⟩] rfl rfl (by decide +kernel)
  have h455 : encoded (455 • U) = (some (961,375)) :=
    verifyLadder U 481 455 0 774 _ [
      ⟨true,323,(some (721,900))⟩, ⟨false,84,(some (579,955))⟩,
      ⟨true,658,(some (106,894))⟩, ⟨false,517,(some (968,981))⟩,
      ⟨true,231,(some (1060,791))⟩, ⟨true,1237,(some (1270,1337))⟩,
      ⟨true,663,(some (1012,1354))⟩, ⟨true,12,(some (998,253))⟩,
      ⟨false,644,(some (745,72))⟩, ⟨true,1035,(some (558,647))⟩,
      ⟨false,972,(some (242,1437))⟩, ⟨true,878,(some (535,329))⟩,
      ⟨false,174,(some (961,375))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1365 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1365)
    intro q prime div
    have f : q ∣ 3*5*7*13 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 ∨ q=13 := by
      clear h1365 h105 h195 h273 h455
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h455.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h273.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h195.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1365 1365 75 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1439,classCurve1439_481,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1439) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1439_402 : cm131TraceCheck 1439 75 402 := by
  let E := cm131Model 1439 402
  let classCurve1439_402 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 1283 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h455 : encoded (455 • U) = none :=
    verifyLadder U 402 455 2 1283 _ [
      ⟨true,77,(some (169,248))⟩, ⟨false,1226,(some (589,1433))⟩,
      ⟨true,1253,(some (321,523))⟩, ⟨false,566,(some (575,1052))⟩,
      ⟨true,328,(some (1387,266))⟩, ⟨true,154,(some (796,91))⟩,
      ⟨true,1014,(some (597,235))⟩, ⟨true,298,(some (1270,671))⟩,
      ⟨false,458,(some (1276,898))⟩, ⟨true,1341,(some (1296,1062))⟩,
      ⟨false,855,(some (154,1145))⟩, ⟨true,889,(some (2,156))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (1206,51)) :=
    verifyLadder U 402 35 2 1283 _ [
      ⟨true,77,(some (169,248))⟩, ⟨true,632,(some (483,1325))⟩,
      ⟨true,728,(some (905,844))⟩, ⟨true,97,(some (404,266))⟩,
      ⟨false,1168,(some (1085,93))⟩, ⟨true,453,(some (140,609))⟩,
      ⟨false,1163,(some (1206,51))⟩] rfl rfl (by decide +kernel)
  have h65 : encoded (65 • U) = (some (762,902)) :=
    verifyLadder U 402 65 2 1283 _ [
      ⟨true,77,(some (169,248))⟩, ⟨true,632,(some (483,1325))⟩,
      ⟨true,728,(some (905,844))⟩, ⟨true,97,(some (404,266))⟩,
      ⟨true,648,(some (347,695))⟩, ⟨true,989,(some (346,294))⟩,
      ⟨false,177,(some (762,902))⟩] rfl rfl (by decide +kernel)
  have h91 : encoded (91 • U) = (some (1107,1351)) :=
    verifyLadder U 402 91 2 1283 _ [
      ⟨true,77,(some (169,248))⟩, ⟨true,632,(some (483,1325))⟩,
      ⟨false,751,(some (867,969))⟩, ⟨true,1345,(some (1346,887))⟩,
      ⟨false,398,(some (205,1385))⟩, ⟨true,774,(some (42,1023))⟩,
      ⟨true,1337,(some (247,1180))⟩, ⟨false,305,(some (680,582))⟩,
      ⟨true,281,(some (1334,1275))⟩, ⟨false,1197,(some (1107,1351))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=455 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h455)
    intro q prime div
    have f : q ∣ 5*7*13 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 ∨ q=13 := by
      clear h455 h35 h65 h91
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h91.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h65.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 455 1365 75 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1439,classCurve1439_402,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1439) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace1439_1429 : cm131TraceCheck 1439 75 1429 := by
  let E := cm131Model 1439 1429
  let classCurve1439_1429 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 934 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h455 : encoded (455 • U) = none :=
    verifyLadder U 1429 455 1 934 _ [
      ⟨true,603,(some (979,761))⟩, ⟨false,222,(some (817,667))⟩,
      ⟨true,1407,(some (829,1156))⟩, ⟨false,1262,(some (280,962))⟩,
      ⟨true,867,(some (1410,726))⟩, ⟨true,611,(some (678,436))⟩,
      ⟨true,888,(some (55,212))⟩, ⟨true,248,(some (956,824))⟩,
      ⟨false,1243,(some (45,495))⟩, ⟨true,891,(some (902,27))⟩,
      ⟨false,106,(some (260,392))⟩, ⟨true,1198,(some (1,505))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (1368,729)) :=
    verifyLadder U 1429 35 1 934 _ [
      ⟨true,603,(some (979,761))⟩, ⟨true,1264,(some (1326,965))⟩,
      ⟨true,684,(some (407,227))⟩, ⟨true,349,(some (111,908))⟩,
      ⟨false,837,(some (1103,530))⟩, ⟨true,607,(some (737,26))⟩,
      ⟨false,163,(some (1368,729))⟩] rfl rfl (by decide +kernel)
  have h65 : encoded (65 • U) = (some (94,73)) :=
    verifyLadder U 1429 65 1 934 _ [
      ⟨true,603,(some (979,761))⟩, ⟨true,1264,(some (1326,965))⟩,
      ⟨true,684,(some (407,227))⟩, ⟨true,349,(some (111,908))⟩,
      ⟨true,872,(some (370,606))⟩, ⟨true,823,(some (259,90))⟩,
      ⟨false,376,(some (94,73))⟩] rfl rfl (by decide +kernel)
  have h91 : encoded (91 • U) = (some (1386,1195)) :=
    verifyLadder U 1429 91 1 934 _ [
      ⟨true,603,(some (979,761))⟩, ⟨true,1264,(some (1326,965))⟩,
      ⟨false,593,(some (645,1387))⟩, ⟨true,912,(some (151,173))⟩,
      ⟨false,465,(some (223,883))⟩, ⟨true,442,(some (653,444))⟩,
      ⟨true,745,(some (1143,12))⟩, ⟨false,851,(some (679,566))⟩,
      ⟨true,1144,(some (766,636))⟩, ⟨false,1132,(some (1386,1195))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=455 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h455)
    intro q prime div
    have f : q ∣ 5*7*13 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 ∨ q=13 := by
      clear h455 h35 h65 h91
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h91.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h65.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 455 1365 75 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime1439,classCurve1439_1429,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 1439) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime2789 : Fact (Nat.Prime 2789) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace2789_524 : cm131TraceCheck 2789 105 524 := by
  let E := cm131Model 2789 524
  let classCurve2789_524 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 2057 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h2685 : encoded (2685 • U) = none :=
    verifyLadder U 524 2685 1 2057 _ [
      ⟨true,336,(some (1334,1873))⟩, ⟨true,151,(some (610,1469))⟩,
      ⟨false,2211,(some (1582,2547))⟩, ⟨true,2082,(some (243,1829))⟩,
      ⟨true,2430,(some (101,184))⟩, ⟨true,626,(some (1214,328))⟩,
      ⟨false,2399,(some (279,381))⟩, ⟨true,1286,(some (2150,420))⟩,
      ⟨false,556,(some (195,1639))⟩, ⟨true,2119,(some (2270,2478))⟩,
      ⟨false,262,(some (2226,683))⟩, ⟨true,2537,(some (483,743))⟩,
      ⟨false,113,(some (1129,1562))⟩, ⟨true,1213,(some (2097,1212))⟩,
      ⟨false,2098,(some (1253,1274))⟩, ⟨true,2032,(some (1587,554))⟩,
      ⟨true,2519,(some (1,732))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (917,1413)) :=
    verifyLadder U 524 15 1 2057 _ [
      ⟨true,336,(some (1334,1873))⟩, ⟨false,1885,(some (1493,2413))⟩,
      ⟨true,277,(some (1229,990))⟩, ⟨false,2050,(some (1036,1411))⟩,
      ⟨true,1278,(some (2436,2716))⟩, ⟨false,526,(some (917,1413))⟩] rfl rfl (by decide +kernel)
  have h537 : encoded (537 • U) = (some (1824,332)) :=
    verifyLadder U 524 537 1 2057 _ [
      ⟨true,336,(some (1334,1873))⟩, ⟨true,151,(some (610,1469))⟩,
      ⟨true,2169,(some (1087,1426))⟩, ⟨true,1841,(some (1261,1764))⟩,
      ⟨true,2408,(some (400,2086))⟩, ⟨false,748,(some (1303,197))⟩,
      ⟨true,1514,(some (2610,1195))⟩, ⟨false,2205,(some (976,1176))⟩,
      ⟨true,2532,(some (2739,97))⟩, ⟨true,1054,(some (994,1182))⟩,
      ⟨true,2281,(some (2277,745))⟩, ⟨false,1166,(some (1824,332))⟩] rfl rfl (by decide +kernel)
  have h895 : encoded (895 • U) = (some (2076,366)) :=
    verifyLadder U 524 895 1 2057 _ [
      ⟨true,336,(some (1334,1873))⟩, ⟨false,1885,(some (1493,2413))⟩,
      ⟨true,277,(some (1229,990))⟩, ⟨true,316,(some (2572,1339))⟩,
      ⟨false,1385,(some (2398,2586))⟩, ⟨true,1236,(some (106,2280))⟩,
      ⟨false,2738,(some (2494,2370))⟩, ⟨true,1427,(some (949,1824))⟩,
      ⟨false,38,(some (494,1521))⟩, ⟨true,1688,(some (787,337))⟩,
      ⟨false,452,(some (2708,1539))⟩, ⟨true,1956,(some (2379,515))⟩,
      ⟨false,1327,(some (1479,93))⟩, ⟨true,968,(some (2540,2000))⟩,
      ⟨false,413,(some (688,1479))⟩, ⟨true,673,(some (2524,1209))⟩,
      ⟨false,2226,(some (2076,366))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=2685 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h2685)
    intro q prime div
    have f : q ∣ 3*5*179 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e179 (h : q∣179) : q=179 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=179 := by
      clear h2685 h15 h537 h895
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h895.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h537.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 2685 2685 105 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime2789,classCurve2789_524,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 2789) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace2789_737 : cm131TraceCheck 2789 105 737 := by
  let E := cm131Model 2789 737
  let classCurve2789_737 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 2129 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h2895 : encoded (2895 • U) = none :=
    verifyLadder U 737 2895 1 2129 _ [
      ⟨true,1839,(some (1651,742))⟩, ⟨true,2326,(some (1892,2070))⟩,
      ⟨false,233,(some (2194,78))⟩, ⟨true,258,(some (818,727))⟩,
      ⟨false,326,(some (2264,2007))⟩, ⟨true,2557,(some (1883,1638))⟩,
      ⟨true,238,(some (2676,2069))⟩, ⟨false,1762,(some (599,1226))⟩,
      ⟨true,1096,(some (748,21))⟩, ⟨true,2288,(some (1284,771))⟩,
      ⟨true,955,(some (243,500))⟩, ⟨false,2425,(some (1169,1884))⟩,
      ⟨true,1634,(some (1334,1828))⟩, ⟨false,2159,(some (2316,463))⟩,
      ⟨true,296,(some (2103,1227))⟩, ⟨false,2701,(some (62,450))⟩,
      ⟨true,1527,(some (1,660))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (861,252)) :=
    verifyLadder U 737 15 1 2129 _ [
      ⟨true,1839,(some (1651,742))⟩, ⟨false,393,(some (2191,1791))⟩,
      ⟨true,2586,(some (570,1037))⟩, ⟨false,1297,(some (2660,1930))⟩,
      ⟨true,280,(some (566,1489))⟩, ⟨false,221,(some (861,252))⟩] rfl rfl (by decide +kernel)
  have h579 : encoded (579 • U) = (some (2684,1891)) :=
    verifyLadder U 737 579 1 2129 _ [
      ⟨true,1839,(some (1651,742))⟩, ⟨true,2326,(some (1892,2070))⟩,
      ⟨true,1468,(some (921,968))⟩, ⟨false,1178,(some (629,2750))⟩,
      ⟨true,1316,(some (1418,2012))⟩, ⟨true,1347,(some (1512,2453))⟩,
      ⟨true,715,(some (603,434))⟩, ⟨true,2650,(some (1381,1726))⟩,
      ⟨true,198,(some (185,806))⟩, ⟨false,1069,(some (1874,925))⟩,
      ⟨true,1737,(some (1301,1492))⟩, ⟨false,1143,(some (2684,1891))⟩] rfl rfl (by decide +kernel)
  have h965 : encoded (965 • U) = (some (124,2389)) :=
    verifyLadder U 737 965 1 2129 _ [
      ⟨true,1839,(some (1651,742))⟩, ⟨false,393,(some (2191,1791))⟩,
      ⟨true,2586,(some (570,1037))⟩, ⟨false,1297,(some (2660,1930))⟩,
      ⟨true,280,(some (566,1489))⟩, ⟨false,221,(some (861,252))⟩,
      ⟨true,2518,(some (1994,1))⟩, ⟨true,2040,(some (2002,413))⟩,
      ⟨true,1134,(some (1801,1612))⟩, ⟨true,1594,(some (2033,2306))⟩,
      ⟨false,1234,(some (717,1229))⟩, ⟨true,155,(some (279,2514))⟩,
      ⟨true,2772,(some (2520,2115))⟩, ⟨false,2004,(some (124,2389))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=2895 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h2895)
    intro q prime div
    have f : q ∣ 3*5*193 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e193 (h : q∣193) : q=193 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=193 := by
      clear h2895 h15 h579 h965
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h965.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h579.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 2895 2895 105 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime2789,classCurve2789_737,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 2789) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace2789_2353 : cm131TraceCheck 2789 105 2353 := by
  let E := cm131Model 2789 2353
  let classCurve2789_2353 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 2324 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h895 : encoded (895 • U) = none :=
    verifyLadder U 2353 895 1 2324 _ [
      ⟨true,1811,(some (2644,2705))⟩, ⟨false,2156,(some (2006,635))⟩,
      ⟨true,2283,(some (1014,2222))⟩, ⟨true,2683,(some (841,1752))⟩,
      ⟨false,1686,(some (2552,117))⟩, ⟨true,1675,(some (365,1151))⟩,
      ⟨false,740,(some (590,2478))⟩, ⟨true,1679,(some (971,2082))⟩,
      ⟨false,2783,(some (1853,421))⟩, ⟨true,1522,(some (697,1941))⟩,
      ⟨false,1422,(some (2150,1331))⟩, ⟨true,1552,(some (286,2193))⟩,
      ⟨false,1213,(some (1279,935))⟩, ⟨true,1843,(some (2667,1283))⟩,
      ⟨false,1505,(some (478,2142))⟩, ⟨true,1093,(some (1,465))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h5 : encoded (5 • U) = (some (252,256)) :=
    verifyLadder U 2353 5 1 2324 _ [
      ⟨true,1811,(some (2644,2705))⟩, ⟨true,1980,(some (2145,798))⟩,
      ⟨false,1412,(some (252,256))⟩] rfl rfl (by decide +kernel)
  have h179 : encoded (179 • U) = (some (2754,1124)) :=
    verifyLadder U 2353 179 1 2324 _ [
      ⟨true,1811,(some (2644,2705))⟩, ⟨true,1980,(some (2145,798))⟩,
      ⟨false,1412,(some (252,256))⟩, ⟨true,1119,(some (2185,981))⟩,
      ⟨false,2782,(some (652,2233))⟩, ⟨true,295,(some (2051,623))⟩,
      ⟨true,1860,(some (2716,793))⟩, ⟨true,1811,(some (3,1021))⟩,
      ⟨false,743,(some (2612,1636))⟩, ⟨true,1558,(some (1288,85))⟩,
      ⟨false,2265,(some (2754,1124))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=895 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h895)
    intro q prime div
    have f : q ∣ 5*179 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e179 (h : q∣179) : q=179 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=179 := by
      clear h895 h5 h179
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h179.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h5.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 895 2685 105 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime2789,classCurve2789_2353,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 2789) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace2789_2257 : cm131TraceCheck 2789 105 2257 := by
  let E := cm131Model 2789 2257
  let classCurve2789_2257 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 1816 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h2685 : encoded (2685 • U) = none :=
    verifyLadder U 2257 2685 2 1816 _ [
      ⟨true,2401,(some (2723,2479))⟩, ⟨true,1892,(some (1509,1851))⟩,
      ⟨false,868,(some (1672,1693))⟩, ⟨true,242,(some (2229,174))⟩,
      ⟨true,1475,(some (1325,84))⟩, ⟨true,866,(some (2643,2018))⟩,
      ⟨false,1167,(some (1001,942))⟩, ⟨true,2057,(some (1123,1903))⟩,
      ⟨false,326,(some (1958,1998))⟩, ⟨true,669,(some (194,1160))⟩,
      ⟨false,229,(some (2043,2136))⟩, ⟨true,2453,(some (39,2247))⟩,
      ⟨false,2273,(some (1260,264))⟩, ⟨true,1682,(some (1347,1219))⟩,
      ⟨false,2463,(some (1734,2227))⟩, ⟨true,216,(some (1353,1977))⟩,
      ⟨true,1503,(some (2,973))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h15 : encoded (15 • U) = (some (2669,1076)) :=
    verifyLadder U 2257 15 2 1816 _ [
      ⟨true,2401,(some (2723,2479))⟩, ⟨false,2082,(some (682,2025))⟩,
      ⟨true,929,(some (2665,2086))⟩, ⟨false,1990,(some (2631,1427))⟩,
      ⟨true,2599,(some (159,234))⟩, ⟨false,1944,(some (2669,1076))⟩] rfl rfl (by decide +kernel)
  have h537 : encoded (537 • U) = (some (906,185)) :=
    verifyLadder U 2257 537 2 1816 _ [
      ⟨true,2401,(some (2723,2479))⟩, ⟨true,1892,(some (1509,1851))⟩,
      ⟨true,1271,(some (381,1080))⟩, ⟨true,2293,(some (2611,556))⟩,
      ⟨true,2169,(some (2663,1005))⟩, ⟨false,1074,(some (1743,2558))⟩,
      ⟨true,2405,(some (1731,1201))⟩, ⟨false,2487,(some (223,779))⟩,
      ⟨true,1445,(some (1407,787))⟩, ⟨true,2426,(some (661,1737))⟩,
      ⟨true,1037,(some (282,826))⟩, ⟨false,1889,(some (906,185))⟩] rfl rfl (by decide +kernel)
  have h895 : encoded (895 • U) = (some (1178,1955)) :=
    verifyLadder U 2257 895 2 1816 _ [
      ⟨true,2401,(some (2723,2479))⟩, ⟨false,2082,(some (682,2025))⟩,
      ⟨true,929,(some (2665,2086))⟩, ⟨true,2120,(some (1569,986))⟩,
      ⟨false,1612,(some (414,611))⟩, ⟨true,2723,(some (739,1316))⟩,
      ⟨false,1952,(some (2578,1188))⟩, ⟨true,239,(some (1763,1156))⟩,
      ⟨false,2323,(some (638,1715))⟩, ⟨true,2030,(some (271,1421))⟩,
      ⟨false,1533,(some (1478,144))⟩, ⟨true,818,(some (2386,1775))⟩,
      ⟨false,1522,(some (2015,2298))⟩, ⟨true,349,(some (633,312))⟩,
      ⟨false,2296,(some (2560,1439))⟩, ⟨true,4,(some (474,1327))⟩,
      ⟨false,1683,(some (1178,1955))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=2685 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h2685)
    intro q prime div
    have f : q ∣ 3*5*179 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e179 (h : q∣179) : q=179 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=179 := by
      clear h2685 h15 h537 h895
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h895.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h537.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h15.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 2685 2685 105 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime2789,classCurve2789_2257,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 2789) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace2789_1698 : cm131TraceCheck 2789 105 1698 := by
  let E := cm131Model 2789 1698
  let classCurve2789_1698 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 2607 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h965 : encoded (965 • U) = none :=
    verifyLadder U 1698 965 0 2607 _ [
      ⟨true,2645,(some (1213,1936))⟩, ⟨false,1694,(some (1331,1769))⟩,
      ⟨true,802,(some (1861,2677))⟩, ⟨false,42,(some (2692,1467))⟩,
      ⟨true,133,(some (1149,155))⟩, ⟨false,294,(some (1617,1703))⟩,
      ⟨true,1823,(some (1185,2124))⟩, ⟨true,1719,(some (1829,862))⟩,
      ⟨true,1660,(some (1988,153))⟩, ⟨true,2278,(some (557,2113))⟩,
      ⟨false,2012,(some (748,1266))⟩, ⟨true,2283,(some (741,770))⟩,
      ⟨true,468,(some (0,182))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h5 : encoded (5 • U) = (some (2370,2325)) :=
    verifyLadder U 1698 5 0 2607 _ [
      ⟨true,2645,(some (1213,1936))⟩, ⟨true,1961,(some (2642,1529))⟩,
      ⟨false,937,(some (2370,2325))⟩] rfl rfl (by decide +kernel)
  have h193 : encoded (193 • U) = (some (2165,299)) :=
    verifyLadder U 1698 193 0 2607 _ [
      ⟨true,2645,(some (1213,1936))⟩, ⟨false,1694,(some (1331,1769))⟩,
      ⟨true,802,(some (1861,2677))⟩, ⟨true,982,(some (1186,1969))⟩,
      ⟨true,2422,(some (1234,1702))⟩, ⟨true,1636,(some (2166,1918))⟩,
      ⟨true,1330,(some (1920,1738))⟩, ⟨true,1133,(some (2487,110))⟩,
      ⟨false,1569,(some (2165,299))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=965 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h965)
    intro q prime div
    have f : q ∣ 5*193 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e193 (h : q∣193) : q=193 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=193 := by
      clear h965 h5 h193
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h193.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h5.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 965 2895 105 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime2789,classCurve2789_1698,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 2789) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime5003 : Fact (Nat.Prime 5003) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace5003_445 : cm131TraceCheck 5003 141 445 := by
  let E := cm131Model 5003 445
  let classCurve5003_445 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 2669 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h735 : encoded (735 • U) = none :=
    verifyLadder U 445 735 2 2669 _ [
      ⟨true,2813,(some (3222,4907))⟩, ⟨true,2804,(some (1262,2642))⟩,
      ⟨false,4324,(some (4504,2359))⟩, ⟨true,2797,(some (4518,3510))⟩,
      ⟨false,4991,(some (627,4831))⟩, ⟨true,3111,(some (1265,1545))⟩,
      ⟨true,4828,(some (3080,891))⟩, ⟨false,3312,(some (4689,3299))⟩,
      ⟨true,472,(some (3280,1353))⟩, ⟨false,372,(some (21,269))⟩,
      ⟨true,4581,(some (2937,4548))⟩, ⟨false,2024,(some (1183,3424))⟩,
      ⟨true,495,(some (2515,2635))⟩, ⟨false,4565,(some (4216,1959))⟩,
      ⟨true,2030,(some (2,2334))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (3849,4411)) :=
    verifyLadder U 445 105 2 2669 _ [
      ⟨true,2813,(some (3222,4907))⟩, ⟨false,4839,(some (3660,1886))⟩,
      ⟨true,37,(some (4055,3511))⟩, ⟨true,184,(some (731,2742))⟩,
      ⟨false,3157,(some (4943,2951))⟩, ⟨true,1383,(some (1663,571))⟩,
      ⟨true,2912,(some (1336,1083))⟩, ⟨true,803,(some (1753,4270))⟩,
      ⟨false,3001,(some (3849,4411))⟩] rfl rfl (by decide +kernel)
  have h147 : encoded (147 • U) = (some (1657,3322)) :=
    verifyLadder U 445 147 2 2669 _ [
      ⟨true,2813,(some (3222,4907))⟩, ⟨true,2804,(some (1262,2642))⟩,
      ⟨true,968,(some (3942,4678))⟩, ⟨false,1876,(some (3326,248))⟩,
      ⟨true,1581,(some (1415,4234))⟩, ⟨true,1838,(some (3392,4224))⟩,
      ⟨true,2233,(some (1520,3450))⟩, ⟨false,2357,(some (597,759))⟩,
      ⟨true,4878,(some (4425,2456))⟩, ⟨false,78,(some (1657,3322))⟩] rfl rfl (by decide +kernel)
  have h245 : encoded (245 • U) = (some (2520,940)) :=
    verifyLadder U 445 245 2 2669 _ [
      ⟨true,2813,(some (3222,4907))⟩, ⟨false,4839,(some (3660,1886))⟩,
      ⟨true,37,(some (4055,3511))⟩, ⟨false,2706,(some (3993,4165))⟩,
      ⟨true,3573,(some (693,4670))⟩, ⟨false,3261,(some (2051,4553))⟩,
      ⟨true,4287,(some (3251,4137))⟩, ⟨true,2207,(some (1431,197))⟩,
      ⟨false,765,(some (3444,782))⟩, ⟨true,2955,(some (4908,693))⟩,
      ⟨true,4569,(some (3435,409))⟩, ⟨false,2965,(some (2520,940))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=735 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h735)
    intro q prime div
    have f : q ∣ 3*5*7*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 := by
      clear h735 h105 h147 h245
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h245.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h147.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 735 5145 141 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime5003,classCurve5003_445,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 5003) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace5003_506 : cm131TraceCheck 5003 141 506 := by
  let E := cm131Model 5003 506
  let classCurve5003_506 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 3 3331 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1715 : encoded (1715 • U) = none :=
    verifyLadder U 506 1715 3 3331 _ [
      ⟨true,2050,(some (4977,1086))⟩, ⟨false,940,(some (3095,1935))⟩,
      ⟨true,191,(some (273,1746))⟩, ⟨true,462,(some (2772,4412))⟩,
      ⟨false,2398,(some (4185,4251))⟩, ⟨true,306,(some (215,4846))⟩,
      ⟨true,3354,(some (2142,875))⟩, ⟨false,3257,(some (4547,738))⟩,
      ⟨true,2981,(some (1945,1174))⟩, ⟨false,3907,(some (3551,2949))⟩,
      ⟨true,1336,(some (1729,4788))⟩, ⟨true,4417,(some (4737,1847))⟩,
      ⟨true,2602,(some (1877,412))⟩, ⟨false,3728,(some (2773,1304))⟩,
      ⟨true,3393,(some (3,1672))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h245 : encoded (245 • U) = (some (2583,624)) :=
    verifyLadder U 506 245 3 3331 _ [
      ⟨true,2050,(some (4977,1086))⟩, ⟨false,940,(some (3095,1935))⟩,
      ⟨true,191,(some (273,1746))⟩, ⟨false,3978,(some (4722,746))⟩,
      ⟨true,4202,(some (1779,3327))⟩, ⟨false,3910,(some (2153,212))⟩,
      ⟨true,4547,(some (3510,3211))⟩, ⟨true,1588,(some (3218,209))⟩,
      ⟨false,511,(some (2747,328))⟩, ⟨true,3315,(some (2146,793))⟩,
      ⟨true,4739,(some (365,4308))⟩, ⟨false,1288,(some (2583,624))⟩] rfl rfl (by decide +kernel)
  have h343 : encoded (343 • U) = (some (2504,3989)) :=
    verifyLadder U 506 343 3 3331 _ [
      ⟨true,2050,(some (4977,1086))⟩, ⟨true,2624,(some (1300,1578))⟩,
      ⟨false,1152,(some (6,3219))⟩, ⟨true,1230,(some (1982,2762))⟩,
      ⟨true,2020,(some (3994,437))⟩, ⟨false,4818,(some (210,4946))⟩,
      ⟨true,1263,(some (3795,4920))⟩, ⟨true,66,(some (1769,3721))⟩,
      ⟨false,4159,(some (138,543))⟩, ⟨true,4663,(some (255,4216))⟩,
      ⟨false,3994,(some (2214,1233))⟩, ⟨true,410,(some (3576,683))⟩,
      ⟨false,4634,(some (2504,3989))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1715 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1715)
    intro q prime div
    have f : q ∣ 5*7*7*7 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 := by
      clear h1715 h245 h343
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h343.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h245.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1715 5145 141 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime5003,classCurve5003_506,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 5003) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace5003_1609 : cm131TraceCheck 5003 141 1609 := by
  let E := cm131Model 5003 1609
  let classCurve5003_1609 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 4811 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h5145 : encoded (5145 • U) = none :=
    verifyLadder U 1609 5145 1 4811 _ [
      ⟨true,1631,(some (3566,4166))⟩, ⟨true,1802,(some (3131,4239))⟩,
      ⟨false,3219,(some (2619,2905))⟩, ⟨true,2795,(some (2107,2280))⟩,
      ⟨true,2915,(some (2920,4250))⟩, ⟨true,4330,(some (1822,2243))⟩,
      ⟨true,770,(some (3905,4813))⟩, ⟨true,3387,(some (2086,2450))⟩,
      ⟨true,773,(some (3003,4138))⟩, ⟨false,1638,(some (3435,3675))⟩,
      ⟨true,4012,(some (4629,3874))⟩, ⟨false,3618,(some (2449,3641))⟩,
      ⟨true,3278,(some (3948,586))⟩, ⟨true,2622,(some (2872,3997))⟩,
      ⟨true,1169,(some (1,192))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h735 : encoded (735 • U) = (some (3589,860)) :=
    verifyLadder U 1609 735 1 4811 _ [
      ⟨true,1631,(some (3566,4166))⟩, ⟨true,1802,(some (3131,4239))⟩,
      ⟨false,3219,(some (2619,2905))⟩, ⟨true,2795,(some (2107,2280))⟩,
      ⟨false,3308,(some (4198,4844))⟩, ⟨true,2747,(some (3095,3285))⟩,
      ⟨true,4434,(some (2382,1264))⟩, ⟨false,2396,(some (4995,1744))⟩,
      ⟨true,17,(some (305,2941))⟩, ⟨false,1475,(some (4017,144))⟩,
      ⟨true,4148,(some (2559,4016))⟩, ⟨false,1934,(some (555,4401))⟩,
      ⟨true,3908,(some (2198,3610))⟩, ⟨false,1992,(some (3489,1263))⟩,
      ⟨true,4453,(some (345,575))⟩, ⟨false,1093,(some (3589,860))⟩] rfl rfl (by decide +kernel)
  have h1029 : encoded (1029 • U) = (some (3086,3995)) :=
    verifyLadder U 1609 1029 1 4811 _ [
      ⟨true,1631,(some (3566,4166))⟩, ⟨true,1802,(some (3131,4239))⟩,
      ⟨true,520,(some (3982,3511))⟩, ⟨true,1603,(some (109,1188))⟩,
      ⟨true,1318,(some (865,3004))⟩, ⟨true,4866,(some (2030,1508))⟩,
      ⟨true,4112,(some (4350,4376))⟩, ⟨true,3070,(some (554,2360))⟩,
      ⟨false,656,(some (4526,3574))⟩, ⟨true,621,(some (1364,3855))⟩,
      ⟨true,2494,(some (3582,2774))⟩, ⟨false,4825,(some (3086,3995))⟩] rfl rfl (by decide +kernel)
  have h1715 : encoded (1715 • U) = (some (1866,4161)) :=
    verifyLadder U 1609 1715 1 4811 _ [
      ⟨true,1631,(some (3566,4166))⟩, ⟨false,1326,(some (3659,2594))⟩,
      ⟨true,2460,(some (658,441))⟩, ⟨true,3196,(some (1977,1564))⟩,
      ⟨false,2948,(some (3518,3295))⟩, ⟨true,4890,(some (730,1853))⟩,
      ⟨true,1935,(some (521,2322))⟩, ⟨false,2718,(some (2574,972))⟩,
      ⟨true,3471,(some (472,696))⟩, ⟨false,1404,(some (4564,2583))⟩,
      ⟨true,3971,(some (263,1449))⟩, ⟨true,2849,(some (1409,556))⟩,
      ⟨true,3533,(some (1789,2711))⟩, ⟨false,2685,(some (3115,4118))⟩,
      ⟨true,460,(some (247,4376))⟩, ⟨false,3842,(some (1866,4161))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=5145 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h5145)
    intro q prime div
    have f : q ∣ 3*5*7*7*7 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 := by
      clear h5145 h735 h1029 h1715
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h1715.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1029.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h735.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 5145 5145 141 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime5003,classCurve5003_1609,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 5003) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace5003_4890 : cm131TraceCheck 5003 141 4890 := by
  let E := cm131Model 5003 4890
  let classCurve5003_4890 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 2715 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h4863 : encoded (4863 • U) = none :=
    verifyLadder U 4890 4863 0 2715 _ [
      ⟨true,1491,(some (1749,1092))⟩, ⟨true,1827,(some (2433,4993))⟩,
      ⟨true,2797,(some (3657,3537))⟩, ⟨false,1055,(some (3705,856))⟩,
      ⟨true,1527,(some (2927,1439))⟩, ⟨true,373,(some (3197,2914))⟩,
      ⟨false,529,(some (1479,365))⟩, ⟨true,3625,(some (4792,2213))⟩,
      ⟨false,2658,(some (939,2923))⟩, ⟨true,4623,(some (2438,1358))⟩,
      ⟨false,1085,(some (4085,2721))⟩, ⟨true,1511,(some (3589,1288))⟩,
      ⟨false,4123,(some (349,4225))⟩, ⟨true,3896,(some (4019,1032))⟩,
      ⟨false,200,(some (960,402))⟩, ⟨true,4212,(some (3389,4788))⟩,
      ⟨false,194,(some (4229,2354))⟩, ⟨true,314,(some (84,3399))⟩,
      ⟨false,2867,(some (4679,638))⟩, ⟨true,2616,(some (0,2288))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h3 : encoded (3 • U) = (some (4739,2515)) :=
    verifyLadder U 4890 3 0 2715 _ [
      ⟨true,1491,(some (1749,1092))⟩, ⟨false,2256,(some (4739,2515))⟩] rfl rfl (by decide +kernel)
  have h1621 : encoded (1621 • U) = (some (1177,1426)) :=
    verifyLadder U 4890 1621 0 2715 _ [
      ⟨true,1491,(some (1749,1092))⟩, ⟨false,2256,(some (4739,2515))⟩,
      ⟨true,750,(some (2692,1817))⟩, ⟨true,1258,(some (1235,4994))⟩,
      ⟨true,600,(some (2317,1199))⟩, ⟨false,1703,(some (1155,1502))⟩,
      ⟨true,3616,(some (307,3030))⟩, ⟨true,4273,(some (1968,3777))⟩,
      ⟨false,1053,(some (1178,2598))⟩, ⟨true,3509,(some (3345,2962))⟩,
      ⟨true,764,(some (1661,2846))⟩, ⟨false,2732,(some (2690,2615))⟩,
      ⟨true,1748,(some (3297,1988))⟩, ⟨true,1844,(some (1708,1373))⟩,
      ⟨false,1786,(some (1177,1426))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=4863 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h4863)
    intro q prime div
    have f : q ∣ 3*1621 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e1621 (h : q∣1621) : q=1621 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=1621 := by
      clear h4863 h3 h1621
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h1621.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h3.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 4863 4863 141 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime5003,classCurve5003_4890,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 5003) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace5003_1948 : cm131TraceCheck 5003 141 1948 := by
  let E := cm131Model 5003 1948
  let classCurve5003_1948 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 3268 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1715 : encoded (1715 • U) = none :=
    verifyLadder U 1948 1715 1 3268 _ [
      ⟨true,4928,(some (620,3133))⟩, ⟨false,3847,(some (4917,1223))⟩,
      ⟨true,4241,(some (468,673))⟩, ⟨true,1161,(some (1178,512))⟩,
      ⟨false,2276,(some (892,34))⟩, ⟨true,4424,(some (3259,4640))⟩,
      ⟨true,2475,(some (438,3153))⟩, ⟨false,1053,(some (2707,4027))⟩,
      ⟨true,3670,(some (413,4910))⟩, ⟨false,514,(some (3626,4604))⟩,
      ⟨true,3981,(some (1611,2305))⟩, ⟨true,302,(some (2931,4298))⟩,
      ⟨true,1975,(some (2429,1561))⟩, ⟨false,3801,(some (1510,4467))⟩,
      ⟨true,3051,(some (1,1735))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h245 : encoded (245 • U) = (some (4157,1468)) :=
    verifyLadder U 1948 245 1 3268 _ [
      ⟨true,4928,(some (620,3133))⟩, ⟨false,3847,(some (4917,1223))⟩,
      ⟨true,4241,(some (468,673))⟩, ⟨false,123,(some (4654,4761))⟩,
      ⟨true,1705,(some (980,656))⟩, ⟨false,1418,(some (3540,1442))⟩,
      ⟨true,65,(some (2148,3987))⟩, ⟨true,4142,(some (1584,703))⟩,
      ⟨false,3753,(some (4982,4253))⟩, ⟨true,2127,(some (1459,4680))⟩,
      ⟨true,2041,(some (267,1737))⟩, ⟨false,803,(some (4157,1468))⟩] rfl rfl (by decide +kernel)
  have h343 : encoded (343 • U) = (some (414,4875)) :=
    verifyLadder U 1948 343 1 3268 _ [
      ⟨true,4928,(some (620,3133))⟩, ⟨true,3888,(some (1241,3871))⟩,
      ⟨false,642,(some (676,3646))⟩, ⟨true,1447,(some (1203,4247))⟩,
      ⟨true,2694,(some (880,396))⟩, ⟨false,1801,(some (776,1797))⟩,
      ⟨true,621,(some (3861,3570))⟩, ⟨true,267,(some (3531,4492))⟩,
      ⟨false,3433,(some (4895,707))⟩, ⟨true,1571,(some (1778,3166))⟩,
      ⟨false,2165,(some (2638,1053))⟩, ⟨true,1563,(some (1232,208))⟩,
      ⟨false,4208,(some (414,4875))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1715 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1715)
    intro q prime div
    have f : q ∣ 5*7*7*7 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 := by
      clear h1715 h245 h343
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h343.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h245.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1715 5145 141 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime5003,classCurve5003_1948,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 5003) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime6353 : Fact (Nat.Prime 6353) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace6353_1010 : cm131TraceCheck 6353 159 1010 := by
  let E := cm131Model 6353 1010
  let classCurve6353_1010 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 4684 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h2065 : encoded (2065 • U) = none :=
    verifyLadder U 1010 2065 1 4684 _ [
      ⟨true,1025,(some (2378,4796))⟩, ⟨true,6229,(some (4267,732))⟩,
      ⟨true,4883,(some (5052,3325))⟩, ⟨true,4978,(some (33,1261))⟩,
      ⟨true,1073,(some (1370,6269))⟩, ⟨true,728,(some (6298,1945))⟩,
      ⟨true,4669,(some (2528,2375))⟩, ⟨false,610,(some (1097,174))⟩,
      ⟨true,3865,(some (128,3094))⟩, ⟨true,5345,(some (5681,3690))⟩,
      ⟨true,561,(some (4768,263))⟩, ⟨true,5094,(some (1,1669))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (2516,5195)) :=
    verifyLadder U 1010 35 1 4684 _ [
      ⟨true,1025,(some (2378,4796))⟩, ⟨true,6229,(some (4267,732))⟩,
      ⟨true,4883,(some (5052,3325))⟩, ⟨true,4978,(some (33,1261))⟩,
      ⟨false,2871,(some (2766,4604))⟩, ⟨true,2613,(some (5468,5959))⟩,
      ⟨false,1153,(some (2516,5195))⟩] rfl rfl (by decide +kernel)
  have h295 : encoded (295 • U) = (some (2968,5720)) :=
    verifyLadder U 1010 295 1 4684 _ [
      ⟨true,1025,(some (2378,4796))⟩, ⟨true,6229,(some (4267,732))⟩,
      ⟨true,4883,(some (5052,3325))⟩, ⟨false,367,(some (2576,3241))⟩,
      ⟨true,245,(some (4049,4348))⟩, ⟨true,4732,(some (2107,5111))⟩,
      ⟨true,5801,(some (1899,780))⟩, ⟨false,6043,(some (5258,4971))⟩,
      ⟨true,4869,(some (6308,3097))⟩, ⟨false,3211,(some (5999,4387))⟩,
      ⟨true,5982,(some (4936,1479))⟩, ⟨false,1763,(some (2968,5720))⟩] rfl rfl (by decide +kernel)
  have h413 : encoded (413 • U) = (some (2169,6040)) :=
    verifyLadder U 1010 413 1 4684 _ [
      ⟨true,1025,(some (2378,4796))⟩, ⟨false,4116,(some (1979,4767))⟩,
      ⟨true,503,(some (1284,1756))⟩, ⟨true,2035,(some (2854,5206))⟩,
      ⟨true,1316,(some (4485,2065))⟩, ⟨false,3183,(some (321,5942))⟩,
      ⟨true,5162,(some (1120,5423))⟩, ⟨false,3004,(some (1635,4002))⟩,
      ⟨true,6129,(some (2435,3667))⟩, ⟨false,1657,(some (5070,1002))⟩,
      ⟨true,3274,(some (4131,4785))⟩, ⟨true,5085,(some (4959,3227))⟩,
      ⟨false,1554,(some (2169,6040))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=2065 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h2065)
    intro q prime div
    have f : q ∣ 5*7*59 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 ∨ q=59 := by
      clear h2065 h35 h295 h413
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h413.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h295.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 2065 6195 159 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime6353,classCurve6353_1010,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 6353) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace6353_2607 : cm131TraceCheck 6353 159 2607 := by
  let E := cm131Model 6353 2607
  let classCurve6353_2607 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 3 4190 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1239 : encoded (1239 • U) = none :=
    verifyLadder U 2607 1239 3 4190 _ [
      ⟨true,6127,(some (246,6257))⟩, ⟨true,4981,(some (1404,622))⟩,
      ⟨true,4411,(some (1227,5059))⟩, ⟨false,4044,(some (84,4955))⟩,
      ⟨true,563,(some (5504,5731))⟩, ⟨false,632,(some (31,3526))⟩,
      ⟨true,6038,(some (3868,4412))⟩, ⟨true,6268,(some (5842,4553))⟩,
      ⟨false,2187,(some (6021,4213))⟩, ⟨true,2332,(some (720,1134))⟩,
      ⟨true,1663,(some (574,250))⟩, ⟨false,249,(some (4247,5))⟩,
      ⟨true,5899,(some (679,138))⟩, ⟨false,1836,(some (3124,2413))⟩,
      ⟨true,1005,(some (3,2163))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h21 : encoded (21 • U) = (some (4370,5125)) :=
    verifyLadder U 2607 21 3 4190 _ [
      ⟨true,6127,(some (246,6257))⟩, ⟨true,4981,(some (1404,622))⟩,
      ⟨false,986,(some (5133,971))⟩, ⟨true,2963,(some (1963,2005))⟩,
      ⟨true,4581,(some (4029,5972))⟩, ⟨false,6041,(some (4370,5125))⟩] rfl rfl (by decide +kernel)
  have h177 : encoded (177 • U) = (some (3357,3660)) :=
    verifyLadder U 2607 177 3 4190 _ [
      ⟨true,6127,(some (246,6257))⟩, ⟨true,4981,(some (1404,622))⟩,
      ⟨false,986,(some (5133,971))⟩, ⟨true,2963,(some (1963,2005))⟩,
      ⟨false,5655,(some (2410,5057))⟩, ⟨true,4305,(some (2857,1920))⟩,
      ⟨true,5619,(some (5743,855))⟩, ⟨true,6006,(some (922,3450))⟩,
      ⟨true,956,(some (3613,3272))⟩, ⟨false,1119,(some (3357,3660))⟩] rfl rfl (by decide +kernel)
  have h413 : encoded (413 • U) = (some (3842,4701)) :=
    verifyLadder U 2607 413 3 4190 _ [
      ⟨true,6127,(some (246,6257))⟩, ⟨false,4636,(some (48,3192))⟩,
      ⟨true,3274,(some (1469,1203))⟩, ⟨true,784,(some (1830,1658))⟩,
      ⟨true,5729,(some (4536,3341))⟩, ⟨false,3725,(some (2487,5584))⟩,
      ⟨true,5169,(some (5575,3986))⟩, ⟨false,529,(some (1084,2084))⟩,
      ⟨true,1091,(some (102,1974))⟩, ⟨false,2737,(some (877,5106))⟩,
      ⟨true,792,(some (2916,21))⟩, ⟨true,4868,(some (1255,4711))⟩,
      ⟨false,5232,(some (3842,4701))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1239 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1239)
    intro q prime div
    have f : q ∣ 3*7*59 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 ∨ q=59 := by
      clear h1239 h21 h177 h413
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h413.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h177.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h21.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1239 6195 159 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime6353,classCurve6353_2607,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 6353) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace6353_1439 : cm131TraceCheck 6353 159 1439 := by
  let E := cm131Model 6353 1439
  let classCurve6353_1439 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 4796 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h6513 : encoded (6513 • U) = none :=
    verifyLadder U 1439 6513 1 4796 _ [
      ⟨true,3749,(some (2163,2647))⟩, ⟨false,1289,(some (1224,654))⟩,
      ⟨true,5104,(some (1068,1445))⟩, ⟨true,3825,(some (3883,5868))⟩,
      ⟨true,24,(some (5516,5764))⟩, ⟨false,2349,(some (4233,3034))⟩,
      ⟨true,2280,(some (5886,1808))⟩, ⟨true,1552,(some (1851,2807))⟩,
      ⟨false,2104,(some (3276,3962))⟩, ⟨true,4951,(some (2328,1072))⟩,
      ⟨false,225,(some (3825,5165))⟩, ⟨true,3462,(some (2389,4574))⟩,
      ⟨false,5890,(some (2330,6227))⟩, ⟨true,3252,(some (5805,1413))⟩,
      ⟨true,4827,(some (4574,569))⟩, ⟨true,2986,(some (142,84))⟩,
      ⟨true,1093,(some (1,1557))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h39 : encoded (39 • U) = (some (5534,4381)) :=
    verifyLadder U 1439 39 1 4796 _ [
      ⟨true,3749,(some (2163,2647))⟩, ⟨true,5635,(some (2958,2746))⟩,
      ⟨true,5695,(some (1397,5655))⟩, ⟨false,1243,(some (6225,3079))⟩,
      ⟨true,1169,(some (922,1953))⟩, ⟨false,4722,(some (3684,4945))⟩,
      ⟨true,1335,(some (2370,2170))⟩, ⟨false,4590,(some (5534,4381))⟩] rfl rfl (by decide +kernel)
  have h501 : encoded (501 • U) = (some (4375,467)) :=
    verifyLadder U 1439 501 1 4796 _ [
      ⟨true,3749,(some (2163,2647))⟩, ⟨false,1289,(some (1224,654))⟩,
      ⟨true,5104,(some (1068,1445))⟩, ⟨false,2831,(some (2359,3062))⟩,
      ⟨true,743,(some (973,3903))⟩, ⟨false,5339,(some (4389,3889))⟩,
      ⟨true,3459,(some (5910,1609))⟩, ⟨false,880,(some (6129,2614))⟩,
      ⟨true,1705,(some (4152,1081))⟩, ⟨true,2292,(some (3735,1733))⟩,
      ⟨false,3567,(some (1047,6039))⟩, ⟨true,2812,(some (2118,6337))⟩,
      ⟨true,2836,(some (2115,2171))⟩, ⟨false,1871,(some (4375,467))⟩] rfl rfl (by decide +kernel)
  have h2171 : encoded (2171 • U) = (some (3958,689)) :=
    verifyLadder U 1439 2171 1 4796 _ [
      ⟨true,3749,(some (2163,2647))⟩, ⟨true,5635,(some (2958,2746))⟩,
      ⟨true,5695,(some (1397,5655))⟩, ⟨true,6071,(some (494,172))⟩,
      ⟨true,270,(some (2029,4676))⟩, ⟨false,639,(some (6052,3945))⟩,
      ⟨true,4845,(some (292,879))⟩, ⟨false,4724,(some (4147,2152))⟩,
      ⟨true,2535,(some (1401,2423))⟩, ⟨false,5176,(some (5326,5024))⟩,
      ⟨true,4349,(some (2974,1847))⟩, ⟨false,2871,(some (6178,4966))⟩,
      ⟨true,2957,(some (2471,4061))⟩, ⟨true,3881,(some (609,5353))⟩,
      ⟨false,701,(some (1610,4482))⟩, ⟨true,3169,(some (1601,4980))⟩,
      ⟨false,286,(some (3958,689))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=6513 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h6513)
    intro q prime div
    have f : q ∣ 3*13*167 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e167 (h : q∣167) : q=167 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=13 ∨ q=167 := by
      clear h6513 h39 h501 h2171
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h2171.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h501.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h39.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 6513 6513 159 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime6353,classCurve6353_1439,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 6353) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace6353_1857 : cm131TraceCheck 6353 159 1857 := by
  let E := cm131Model 6353 1857
  let classCurve6353_1857 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 5 5998 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h6195 : encoded (6195 • U) = none :=
    verifyLadder U 1857 6195 5 5998 _ [
      ⟨true,3088,(some (6234,2087))⟩, ⟨false,2542,(some (877,928))⟩,
      ⟨true,2855,(some (4725,3722))⟩, ⟨true,1831,(some (1433,1286))⟩,
      ⟨true,4161,(some (5483,1173))⟩, ⟨true,4423,(some (3782,398))⟩,
      ⟨true,5110,(some (59,3250))⟩, ⟨true,3480,(some (1464,5513))⟩,
      ⟨false,1933,(some (5809,621))⟩, ⟨true,3282,(some (4277,2180))⟩,
      ⟨false,1513,(some (4160,3310))⟩, ⟨true,4090,(some (5037,5558))⟩,
      ⟨true,4748,(some (5692,3825))⟩, ⟨true,1059,(some (4675,5874))⟩,
      ⟨false,1929,(some (6209,1891))⟩, ⟨true,5741,(some (5,355))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (1930,5034)) :=
    verifyLadder U 1857 105 5 5998 _ [
      ⟨true,3088,(some (6234,2087))⟩, ⟨false,2542,(some (877,928))⟩,
      ⟨true,2855,(some (4725,3722))⟩, ⟨true,1831,(some (1433,1286))⟩,
      ⟨false,1189,(some (1917,1361))⟩, ⟨true,1793,(some (2750,4378))⟩,
      ⟨true,5129,(some (6074,4631))⟩, ⟨true,163,(some (1715,703))⟩,
      ⟨false,387,(some (1930,5034))⟩] rfl rfl (by decide +kernel)
  have h885 : encoded (885 • U) = (some (1193,817)) :=
    verifyLadder U 1857 885 5 5998 _ [
      ⟨true,3088,(some (6234,2087))⟩, ⟨false,2542,(some (877,928))⟩,
      ⟨true,2855,(some (4725,3722))⟩, ⟨true,1831,(some (1433,1286))⟩,
      ⟨false,1189,(some (1917,1361))⟩, ⟨true,1793,(some (2750,4378))⟩,
      ⟨false,416,(some (5123,5875))⟩, ⟨true,2922,(some (2112,6068))⟩,
      ⟨false,3567,(some (2666,6303))⟩, ⟨true,623,(some (1617,5571))⟩,
      ⟨true,4868,(some (3853,4976))⟩, ⟨false,4289,(some (6081,397))⟩,
      ⟨true,3031,(some (1067,661))⟩, ⟨true,1915,(some (5763,2347))⟩,
      ⟨false,3882,(some (1193,817))⟩] rfl rfl (by decide +kernel)
  have h1239 : encoded (1239 • U) = (some (3725,3875)) :=
    verifyLadder U 1857 1239 5 5998 _ [
      ⟨true,3088,(some (6234,2087))⟩, ⟨true,1357,(some (5670,901))⟩,
      ⟨true,2338,(some (4030,2560))⟩, ⟨false,1295,(some (2151,3899))⟩,
      ⟨true,5644,(some (2845,5319))⟩, ⟨false,946,(some (2646,5051))⟩,
      ⟨true,2830,(some (5181,6142))⟩, ⟨true,6255,(some (5595,2665))⟩,
      ⟨false,46,(some (2869,2024))⟩, ⟨true,4077,(some (3096,35))⟩,
      ⟨true,4555,(some (5641,1715))⟩, ⟨false,449,(some (5365,1502))⟩,
      ⟨true,1774,(some (4317,2574))⟩, ⟨false,2828,(some (1188,2862))⟩,
      ⟨true,2562,(some (5172,5754))⟩, ⟨false,5464,(some (3725,3875))⟩] rfl rfl (by decide +kernel)
  have h2065 : encoded (2065 • U) = (some (5292,2684)) :=
    verifyLadder U 1857 2065 5 5998 _ [
      ⟨true,3088,(some (6234,2087))⟩, ⟨true,1357,(some (5670,901))⟩,
      ⟨true,2338,(some (4030,2560))⟩, ⟨true,2555,(some (1787,4252))⟩,
      ⟨true,2321,(some (2476,3888))⟩, ⟨true,3687,(some (6303,2329))⟩,
      ⟨true,5918,(some (5088,2798))⟩, ⟨false,5255,(some (6147,3738))⟩,
      ⟨true,1708,(some (1649,4422))⟩, ⟨true,4134,(some (3441,1401))⟩,
      ⟨true,3619,(some (3099,3815))⟩, ⟨true,4333,(some (1929,2454))⟩,
      ⟨false,6087,(some (5292,2684))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=6195 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h6195)
    intro q prime div
    have f : q ∣ 3*5*7*59 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 ∨ q=59 := by
      clear h6195 h105 h885 h1239 h2065
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h2065.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1239.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h885.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 6195 6195 159 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime6353,classCurve6353_1857,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 6353) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace6353_3026 : cm131TraceCheck 6353 159 3026 := by
  let E := cm131Model 6353 3026
  let classCurve6353_3026 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 4457 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h6513 : encoded (6513 • U) = none :=
    verifyLadder U 3026 6513 2 4457 _ [
      ⟨true,4957,(some (4794,1819))⟩, ⟨false,2118,(some (2263,3260))⟩,
      ⟨true,3559,(some (426,3739))⟩, ⟨true,2699,(some (3211,1498))⟩,
      ⟨true,1177,(some (306,6126))⟩, ⟨false,6254,(some (3140,1261))⟩,
      ⟨true,6245,(some (5384,6030))⟩, ⟨true,1341,(some (2320,5109))⟩,
      ⟨false,3777,(some (922,2147))⟩, ⟨true,2022,(some (1661,2903))⟩,
      ⟨false,1527,(some (4868,4524))⟩, ⟨true,1272,(some (939,6059))⟩,
      ⟨false,5914,(some (1190,2482))⟩, ⟨true,4574,(some (5020,672))⟩,
      ⟨true,3750,(some (5977,23))⟩, ⟨true,2487,(some (4452,6264))⟩,
      ⟨true,3471,(some (2,1896))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h39 : encoded (39 • U) = (some (4081,3408)) :=
    verifyLadder U 3026 39 2 4457 _ [
      ⟨true,4957,(some (4794,1819))⟩, ⟨true,5382,(some (5715,3052))⟩,
      ⟨true,4989,(some (343,902))⟩, ⟨false,3548,(some (2666,3288))⟩,
      ⟨true,3862,(some (5574,4473))⟩, ⟨false,3571,(some (2347,1155))⟩,
      ⟨true,1335,(some (5044,501))⟩, ⟨false,5130,(some (4081,3408))⟩] rfl rfl (by decide +kernel)
  have h501 : encoded (501 • U) = (some (267,1575)) :=
    verifyLadder U 3026 501 2 4457 _ [
      ⟨true,4957,(some (4794,1819))⟩, ⟨false,2118,(some (2263,3260))⟩,
      ⟨true,3559,(some (426,3739))⟩, ⟨false,5722,(some (3847,1245))⟩,
      ⟨true,4319,(some (12,6202))⟩, ⟨false,3351,(some (3436,6198))⟩,
      ⟨true,6101,(some (5808,717))⟩, ⟨false,3886,(some (458,2367))⟩,
      ⟨true,1074,(some (2667,1189))⟩, ⟨true,3695,(some (1447,2434))⟩,
      ⟨false,5081,(some (2873,833))⟩, ⟨true,2410,(some (2065,2429))⟩,
      ⟨true,3944,(some (5215,439))⟩, ⟨false,193,(some (267,1575))⟩] rfl rfl (by decide +kernel)
  have h2171 : encoded (2171 • U) = (some (1925,3989)) :=
    verifyLadder U 3026 2171 2 4457 _ [
      ⟨true,4957,(some (4794,1819))⟩, ⟨true,5382,(some (5715,3052))⟩,
      ⟨true,4989,(some (343,902))⟩, ⟨true,5162,(some (1076,1740))⟩,
      ⟨true,3987,(some (5164,1202))⟩, ⟨false,1699,(some (3526,5499))⟩,
      ⟨true,4805,(some (524,4154))⟩, ⟨false,255,(some (969,3078))⟩,
      ⟨true,1624,(some (5296,2645))⟩, ⟨false,4519,(some (3874,490))⟩,
      ⟨true,4306,(some (2187,2253))⟩, ⟨false,2043,(some (4092,221))⟩,
      ⟨true,464,(some (3816,783))⟩, ⟨true,3893,(some (2265,1910))⟩,
      ⟨false,2037,(some (4946,473))⟩, ⟨true,4641,(some (5025,1362))⟩,
      ⟨false,4373,(some (1925,3989))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=6513 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h6513)
    intro q prime div
    have f : q ∣ 3*13*167 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e167 (h : q∣167) : q=167 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=13 ∨ q=167 := by
      clear h6513 h39 h501 h2171
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h2171.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h501.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h39.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 6513 6513 159 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime6353,classCurve6353_3026,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 6353) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime8963 : Fact (Nat.Prime 8963) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace8963_2929 : cm131TraceCheck 8963 189 2929 := by
  let E := cm131Model 8963 2929
  let classCurve8963_2929 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 5192 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h8775 : encoded (8775 • U) = none :=
    verifyLadder U 2929 8775 2 5192 _ [
      ⟨true,2779,(some (5694,5398))⟩, ⟨true,8388,(some (5532,45))⟩,
      ⟨true,8037,(some (3890,3173))⟩, ⟨true,4879,(some (96,8121))⟩,
      ⟨false,8136,(some (2643,906))⟩, ⟨true,221,(some (7703,1209))⟩,
      ⟨true,3399,(some (2414,5287))⟩, ⟨true,4952,(some (3671,8297))⟩,
      ⟨false,7139,(some (6993,1006))⟩, ⟨true,4876,(some (477,6138))⟩,
      ⟨true,2,(some (8013,5679))⟩, ⟨true,2072,(some (1807,211))⟩,
      ⟨true,8400,(some (8613,4366))⟩, ⟨false,5757,(some (7186,765))⟩,
      ⟨true,3512,(some (4610,2480))⟩, ⟨false,8729,(some (5329,4432))⟩,
      ⟨true,3826,(some (2,3771))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h675 : encoded (675 • U) = (some (6265,6408)) :=
    verifyLadder U 2929 675 2 5192 _ [
      ⟨true,2779,(some (5694,5398))⟩, ⟨true,8388,(some (5532,45))⟩,
      ⟨false,3158,(some (574,7921))⟩, ⟨true,2022,(some (208,6128))⟩,
      ⟨true,7458,(some (5933,5517))⟩, ⟨false,3497,(some (6505,1911))⟩,
      ⟨true,4732,(some (7166,7287))⟩, ⟨true,8280,(some (4007,4162))⟩,
      ⟨true,5643,(some (7822,5882))⟩, ⟨true,3217,(some (8069,6189))⟩,
      ⟨false,6311,(some (7004,1739))⟩, ⟨true,678,(some (6489,6837))⟩,
      ⟨false,2660,(some (6265,6408))⟩] rfl rfl (by decide +kernel)
  have h1755 : encoded (1755 • U) = (some (3680,7835)) :=
    verifyLadder U 2929 1755 2 5192 _ [
      ⟨true,2779,(some (5694,5398))⟩, ⟨false,5124,(some (6016,2829))⟩,
      ⟨true,4327,(some (5116,1529))⟩, ⟨true,393,(some (809,6078))⟩,
      ⟨false,512,(some (1406,1963))⟩, ⟨true,117,(some (1914,1342))⟩,
      ⟨false,6964,(some (5550,6992))⟩, ⟨true,2857,(some (3982,247))⟩,
      ⟨true,8688,(some (4920,6739))⟩, ⟨false,8484,(some (444,377))⟩,
      ⟨true,6200,(some (5768,1552))⟩, ⟨false,6811,(some (426,1993))⟩,
      ⟨true,6895,(some (421,5593))⟩, ⟨true,173,(some (2198,691))⟩,
      ⟨false,8663,(some (7133,914))⟩, ⟨true,8024,(some (7007,6254))⟩,
      ⟨false,7992,(some (3680,7835))⟩] rfl rfl (by decide +kernel)
  have h2925 : encoded (2925 • U) = (some (5563,6448)) :=
    verifyLadder U 2929 2925 2 5192 _ [
      ⟨true,2779,(some (5694,5398))⟩, ⟨true,8388,(some (5532,45))⟩,
      ⟨false,3158,(some (574,7921))⟩, ⟨true,2022,(some (208,6128))⟩,
      ⟨false,6531,(some (7797,4466))⟩, ⟨true,6176,(some (7743,6370))⟩,
      ⟨true,232,(some (2486,3249))⟩, ⟨false,2341,(some (1400,2548))⟩,
      ⟨true,8301,(some (5220,7689))⟩, ⟨false,1768,(some (1478,2436))⟩,
      ⟨true,1337,(some (976,5476))⟩, ⟨true,5459,(some (5717,7512))⟩,
      ⟨false,5121,(some (2147,7864))⟩, ⟨true,1617,(some (2162,3733))⟩,
      ⟨false,2460,(some (8374,5625))⟩, ⟨true,4690,(some (2076,7873))⟩,
      ⟨true,1159,(some (3642,5585))⟩, ⟨false,367,(some (5563,6448))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=8775 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h8775)
    intro q prime div
    have f : q ∣ 3*3*3*5*5*13 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=13 := by
      clear h8775 h675 h1755 h2925
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h2925.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1755.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h675.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 8775 8775 189 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime8963,classCurve8963_2929,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 8963) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace8963_3261 : cm131TraceCheck 8963 189 3261 := by
  let E := cm131Model 8963 3261
  let classCurve8963_3261 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 7372 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h675 : encoded (675 • U) = none :=
    verifyLadder U 3261 675 0 7372 _ [
      ⟨true,3978,(some (4789,6287))⟩, ⟨true,6305,(some (1505,3766))⟩,
      ⟨false,5697,(some (8244,1643))⟩, ⟨true,1756,(some (1702,4506))⟩,
      ⟨true,1708,(some (885,1665))⟩, ⟨false,743,(some (4421,6209))⟩,
      ⟨true,845,(some (6069,8422))⟩, ⟨true,1698,(some (2906,2478))⟩,
      ⟨true,1451,(some (2247,3653))⟩, ⟨true,4118,(some (4397,7054))⟩,
      ⟨false,3345,(some (7767,4713))⟩, ⟨true,6050,(some (0,1591))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h135 : encoded (135 • U) = (some (3209,2262)) :=
    verifyLadder U 3261 135 0 7372 _ [
      ⟨true,3978,(some (4789,6287))⟩, ⟨true,6305,(some (1505,3766))⟩,
      ⟨true,4642,(some (7065,154))⟩, ⟨true,4700,(some (1,1694))⟩,
      ⟨true,2293,(some (5529,5247))⟩, ⟨false,5902,(some (6820,2784))⟩,
      ⟨true,824,(some (2074,52))⟩, ⟨false,7905,(some (5878,193))⟩,
      ⟨true,1492,(some (447,307))⟩, ⟨false,4195,(some (3209,2262))⟩] rfl rfl (by decide +kernel)
  have h225 : encoded (225 • U) = (some (6670,4265)) :=
    verifyLadder U 3261 225 0 7372 _ [
      ⟨true,3978,(some (4789,6287))⟩, ⟨false,1381,(some (2216,6641))⟩,
      ⟨true,7590,(some (7430,8670))⟩, ⟨false,5,(some (1558,2764))⟩,
      ⟨true,5980,(some (3877,4340))⟩, ⟨true,8779,(some (8176,6895))⟩,
      ⟨true,4269,(some (4156,8266))⟩, ⟨true,1074,(some (6863,6354))⟩,
      ⟨true,6799,(some (8410,7118))⟩, ⟨false,7213,(some (6670,4265))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=675 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h675)
    intro q prime div
    have f : q ∣ 3*3*3*5*5 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 := by
      clear h675 h135 h225
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h225.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h135.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 675 8775 189 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime8963,classCurve8963_3261,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 8963) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace8963_6212 : cm131TraceCheck 8963 189 6212 := by
  let E := cm131Model 8963 6212
  let classCurve8963_6212 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 8015 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h2925 : encoded (2925 • U) = none :=
    verifyLadder U 6212 2925 2 8015 _ [
      ⟨true,6917,(some (391,8098))⟩, ⟨true,8730,(some (8692,7953))⟩,
      ⟨false,7059,(some (4433,3389))⟩, ⟨true,5360,(some (3282,8390))⟩,
      ⟨false,5561,(some (8050,7242))⟩, ⟨true,2529,(some (7048,8213))⟩,
      ⟨true,6410,(some (5538,8773))⟩, ⟨false,7846,(some (5255,6747))⟩,
      ⟨true,2591,(some (7410,2560))⟩, ⟨false,3606,(some (8437,4760))⟩,
      ⟨true,6234,(some (240,6238))⟩, ⟨true,6917,(some (8878,1037))⟩,
      ⟨false,8116,(some (452,5652))⟩, ⟨true,4308,(some (4550,6237))⟩,
      ⟨false,445,(some (5250,4931))⟩, ⟨true,3083,(some (2572,5383))⟩,
      ⟨true,5314,(some (2,948))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h225 : encoded (225 • U) = (some (6938,5385)) :=
    verifyLadder U 6212 225 2 8015 _ [
      ⟨true,6917,(some (391,8098))⟩, ⟨false,3802,(some (6455,7336))⟩,
      ⟨true,556,(some (447,7839))⟩, ⟨false,2759,(some (2045,2038))⟩,
      ⟨true,518,(some (4307,399))⟩, ⟨true,7646,(some (4979,6251))⟩,
      ⟨true,7024,(some (3229,6439))⟩, ⟨true,615,(some (4284,7998))⟩,
      ⟨true,7423,(some (5763,2023))⟩, ⟨false,5074,(some (6938,5385))⟩] rfl rfl (by decide +kernel)
  have h585 : encoded (585 • U) = (some (8327,393)) :=
    verifyLadder U 6212 585 2 8015 _ [
      ⟨true,6917,(some (391,8098))⟩, ⟨true,8730,(some (8692,7953))⟩,
      ⟨true,584,(some (1004,339))⟩, ⟨false,7381,(some (1041,4417))⟩,
      ⟨true,6634,(some (8507,4640))⟩, ⟨true,8324,(some (5898,4290))⟩,
      ⟨true,67,(some (1656,2071))⟩, ⟨false,2164,(some (2552,3956))⟩,
      ⟨true,5819,(some (2406,3096))⟩, ⟨true,3987,(some (8921,5336))⟩,
      ⟨true,6841,(some (3542,8251))⟩, ⟨false,7768,(some (8327,393))⟩] rfl rfl (by decide +kernel)
  have h975 : encoded (975 • U) = (some (3912,4341)) :=
    verifyLadder U 6212 975 2 8015 _ [
      ⟨true,6917,(some (391,8098))⟩, ⟨false,3802,(some (6455,7336))⟩,
      ⟨true,556,(some (447,7839))⟩, ⟨false,2759,(some (2045,2038))⟩,
      ⟨true,518,(some (4307,399))⟩, ⟨false,4385,(some (7244,687))⟩,
      ⟨true,684,(some (5218,4795))⟩, ⟨true,1331,(some (4377,3164))⟩,
      ⟨true,8748,(some (1619,4387))⟩, ⟨false,674,(some (4505,4383))⟩,
      ⟨true,8520,(some (7979,1926))⟩, ⟨false,1197,(some (8674,8681))⟩,
      ⟨true,6742,(some (3769,5285))⟩, ⟨false,6759,(some (4862,1603))⟩,
      ⟨true,8334,(some (508,2409))⟩, ⟨false,4311,(some (3912,4341))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=2925 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h2925)
    intro q prime div
    have f : q ∣ 3*3*5*5*13 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=13 := by
      clear h2925 h225 h585 h975
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h975.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h585.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h225.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 2925 8775 189 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime8963,classCurve8963_6212,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 8963) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace8963_5706 : cm131TraceCheck 8963 189 5706 := by
  let E := cm131Model 8963 5706
  let classCurve8963_5706 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 7734 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h9153 : encoded (9153 • U) = none :=
    verifyLadder U 5706 9153 0 7734 _ [
      ⟨true,6153,(some (8660,1284))⟩, ⟨true,6521,(some (3575,3864))⟩,
      ⟨true,8902,(some (5534,8079))⟩, ⟨true,6098,(some (4975,3726))⟩,
      ⟨false,4487,(some (6259,7138))⟩, ⟨true,6601,(some (503,3024))⟩,
      ⟨false,5372,(some (5984,5462))⟩, ⟨true,5704,(some (5884,269))⟩,
      ⟨false,3909,(some (1445,8377))⟩, ⟨true,761,(some (2599,766))⟩,
      ⟨false,2570,(some (5533,5700))⟩, ⟨true,7350,(some (396,8057))⟩,
      ⟨true,4852,(some (4274,7150))⟩, ⟨true,8442,(some (2966,1533))⟩,
      ⟨true,8288,(some (1543,5946))⟩, ⟨true,6951,(some (2745,1431))⟩,
      ⟨true,5160,(some (0,1229))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h81 : encoded (81 • U) = (some (2218,8908)) :=
    verifyLadder U 5706 81 0 7734 _ [
      ⟨true,6153,(some (8660,1284))⟩, ⟨true,6521,(some (3575,3864))⟩,
      ⟨false,6179,(some (3049,1684))⟩, ⟨true,1568,(some (5627,7288))⟩,
      ⟨true,8001,(some (8927,3373))⟩, ⟨true,4734,(some (3328,7665))⟩,
      ⟨true,1458,(some (3840,7694))⟩, ⟨false,1027,(some (2218,8908))⟩] rfl rfl (by decide +kernel)
  have h3051 : encoded (3051 • U) = (some (6579,4863)) :=
    verifyLadder U 5706 3051 0 7734 _ [
      ⟨true,6153,(some (8660,1284))⟩, ⟨true,6521,(some (3575,3864))⟩,
      ⟨false,6179,(some (3049,1684))⟩, ⟨true,1568,(some (5627,7288))⟩,
      ⟨false,8098,(some (7632,6141))⟩, ⟨true,1927,(some (5309,6706))⟩,
      ⟨false,4288,(some (7485,2052))⟩, ⟨true,2249,(some (5825,2680))⟩,
      ⟨false,5320,(some (384,1913))⟩, ⟨true,3036,(some (2564,3264))⟩,
      ⟨false,1837,(some (1917,2159))⟩, ⟨true,1473,(some (5812,5789))⟩,
      ⟨true,7996,(some (276,773))⟩, ⟨false,332,(some (2392,4792))⟩,
      ⟨true,3503,(some (4841,2915))⟩, ⟨true,2696,(some (7667,5702))⟩,
      ⟨false,2104,(some (390,5265))⟩, ⟨true,1942,(some (6124,316))⟩,
      ⟨false,3889,(some (6579,4863))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=9153 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h9153)
    intro q prime div
    have f : q ∣ 3*3*3*3*113 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e113 (h : q∣113) : q=113 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=113 := by
      clear h9153 h81 h3051
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3051.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h81.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 9153 9153 189 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime8963,classCurve8963_5706,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 8963) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace8963_3979 : cm131TraceCheck 8963 189 3979 := by
  let E := cm131Model 8963 3979
  let classCurve8963_3979 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 6349 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h8775 : encoded (8775 • U) = none :=
    verifyLadder U 3979 8775 2 6349 _ [
      ⟨true,365,(some (7739,1954))⟩, ⟨true,3836,(some (98,8875))⟩,
      ⟨true,697,(some (1611,3161))⟩, ⟨true,6863,(some (5945,794))⟩,
      ⟨false,8950,(some (3185,8141))⟩, ⟨true,7254,(some (1336,4820))⟩,
      ⟨true,179,(some (2480,5516))⟩, ⟨true,2286,(some (4370,3073))⟩,
      ⟨false,2240,(some (2911,2555))⟩, ⟨true,8220,(some (8447,5639))⟩,
      ⟨true,5398,(some (723,1600))⟩, ⟨true,6658,(some (5483,8451))⟩,
      ⟨true,8748,(some (8370,2770))⟩, ⟨false,2597,(some (4824,1191))⟩,
      ⟨true,23,(some (8807,5793))⟩, ⟨false,2613,(some (7080,7432))⟩,
      ⟨true,5401,(some (2,2614))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h675 : encoded (675 • U) = (some (7181,2199)) :=
    verifyLadder U 3979 675 2 6349 _ [
      ⟨true,365,(some (7739,1954))⟩, ⟨true,3836,(some (98,8875))⟩,
      ⟨false,5068,(some (5529,1153))⟩, ⟨true,6437,(some (5888,418))⟩,
      ⟨true,2648,(some (25,890))⟩, ⟨false,4439,(some (4020,3082))⟩,
      ⟨true,5834,(some (3968,4507))⟩, ⟨true,3885,(some (560,6185))⟩,
      ⟨true,4091,(some (1240,8391))⟩, ⟨true,143,(some (43,1446))⟩,
      ⟨false,4034,(some (5266,985))⟩, ⟨true,2397,(some (7720,5468))⟩,
      ⟨false,2758,(some (7181,2199))⟩] rfl rfl (by decide +kernel)
  have h1755 : encoded (1755 • U) = (some (8448,3282)) :=
    verifyLadder U 3979 1755 2 6349 _ [
      ⟨true,365,(some (7739,1954))⟩, ⟨false,625,(some (6438,4501))⟩,
      ⟨true,8292,(some (7141,1136))⟩, ⟨true,2360,(some (7221,7250))⟩,
      ⟨false,8834,(some (455,7273))⟩, ⟨true,1179,(some (8829,5970))⟩,
      ⟨false,4682,(some (6721,4386))⟩, ⟨true,7530,(some (5446,5954))⟩,
      ⟨true,935,(some (2885,4423))⟩, ⟨false,4243,(some (2458,5775))⟩,
      ⟨true,3445,(some (5060,2298))⟩, ⟨false,7238,(some (3810,1535))⟩,
      ⟨true,4729,(some (2099,5158))⟩, ⟨true,4258,(some (3180,7889))⟩,
      ⟨false,8924,(some (7302,498))⟩, ⟨true,7357,(some (1214,807))⟩,
      ⟨false,5601,(some (8448,3282))⟩] rfl rfl (by decide +kernel)
  have h2925 : encoded (2925 • U) = (some (1281,6768)) :=
    verifyLadder U 3979 2925 2 6349 _ [
      ⟨true,365,(some (7739,1954))⟩, ⟨true,3836,(some (98,8875))⟩,
      ⟨false,5068,(some (5529,1153))⟩, ⟨true,6437,(some (5888,418))⟩,
      ⟨false,4782,(some (5984,6586))⟩, ⟨true,1794,(some (6677,4992))⟩,
      ⟨true,2776,(some (2568,656))⟩, ⟨false,8105,(some (7591,6838))⟩,
      ⟨true,1419,(some (8593,5404))⟩, ⟨false,8315,(some (7974,5782))⟩,
      ⟨true,5467,(some (7425,1959))⟩, ⟨true,615,(some (4855,1103))⟩,
      ⟨false,1916,(some (332,6707))⟩, ⟨true,5292,(some (4188,5055))⟩,
      ⟨false,3811,(some (8434,617))⟩, ⟨true,928,(some (1794,3722))⟩,
      ⟨true,3025,(some (4777,7407))⟩, ⟨false,6493,(some (1281,6768))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=8775 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h8775)
    intro q prime div
    have f : q ∣ 3*3*3*5*5*13 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=13 := by
      clear h8775 h675 h1755 h2925
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h2925.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1755.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h675.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 8775 8775 189 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime8963,classCurve8963_3979,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 8963) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime9539 : Fact (Nat.Prime 9539) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace9539_1397 : cm131TraceCheck 9539 195 1397 := by
  let E := cm131Model 9539 1397
  let classCurve9539_1397 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 7759 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h1947 : encoded (1947 • U) = none :=
    verifyLadder U 1397 1947 1 7759 _ [
      ⟨true,725,(some (978,8880))⟩, ⟨false,255,(some (6812,1073))⟩,
      ⟨true,9451,(some (3659,7633))⟩, ⟨false,7724,(some (9149,7540))⟩,
      ⟨true,844,(some (7230,5))⟩, ⟨false,1300,(some (3905,1328))⟩,
      ⟨true,4386,(some (8101,5286))⟩, ⟨true,2805,(some (1226,770))⟩,
      ⟨true,292,(some (6500,4540))⟩, ⟨false,751,(some (4238,5819))⟩,
      ⟨true,9530,(some (1144,4491))⟩, ⟨false,1491,(some (8888,934))⟩,
      ⟨true,4671,(some (3850,8390))⟩, ⟨true,7156,(some (4823,1831))⟩,
      ⟨false,8881,(some (8424,1955))⟩, ⟨true,689,(some (1,1780))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h33 : encoded (33 • U) = (some (6720,1729)) :=
    verifyLadder U 1397 33 1 7759 _ [
      ⟨true,725,(some (978,8880))⟩, ⟨true,3190,(some (5570,4083))⟩,
      ⟨true,8221,(some (8964,4957))⟩, ⟨true,7260,(some (5775,5569))⟩,
      ⟨true,2751,(some (1563,1297))⟩, ⟨false,2060,(some (6720,1729))⟩] rfl rfl (by decide +kernel)
  have h177 : encoded (177 • U) = (some (6243,6249)) :=
    verifyLadder U 1397 177 1 7759 _ [
      ⟨true,725,(some (978,8880))⟩, ⟨true,3190,(some (5570,4083))⟩,
      ⟨false,3187,(some (1902,558))⟩, ⟨true,480,(some (7199,3795))⟩,
      ⟨false,6941,(some (7870,3365))⟩, ⟨true,6386,(some (5109,309))⟩,
      ⟨true,1334,(some (4623,8902))⟩, ⟨true,8379,(some (894,5703))⟩,
      ⟨true,5568,(some (8625,7135))⟩, ⟨false,9008,(some (6243,6249))⟩] rfl rfl (by decide +kernel)
  have h649 : encoded (649 • U) = (some (7885,4660)) :=
    verifyLadder U 1397 649 1 7759 _ [
      ⟨true,725,(some (978,8880))⟩, ⟨true,3190,(some (5570,4083))⟩,
      ⟨false,3187,(some (1902,558))⟩, ⟨true,480,(some (7199,3795))⟩,
      ⟨true,8406,(some (604,2646))⟩, ⟨true,8337,(some (3207,6907))⟩,
      ⟨true,6009,(some (6091,5039))⟩, ⟨false,1049,(some (6863,5487))⟩,
      ⟨true,5727,(some (8799,898))⟩, ⟨true,2351,(some (5600,3219))⟩,
      ⟨true,7570,(some (2466,7207))⟩, ⟨false,4094,(some (7885,4660))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=1947 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h1947)
    intro q prime div
    have f : q ∣ 3*11*59 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=11 ∨ q=59 := by
      clear h1947 h33 h177 h649
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h649.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h177.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h33.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 1947 9735 195 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime9539,classCurve9539_1397,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 9539) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace9539_3411 : cm131TraceCheck 9539 195 3411 := by
  let E := cm131Model 9539 3411
  let classCurve9539_3411 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 6332 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h9735 : encoded (9735 • U) = none :=
    verifyLadder U 3411 9735 0 6332 _ [
      ⟨true,8686,(some (2645,8188))⟩, ⟨true,3464,(some (3483,7914))⟩,
      ⟨true,8342,(some (4532,7669))⟩, ⟨false,3328,(some (5812,5963))⟩,
      ⟨true,4680,(some (8310,7750))⟩, ⟨false,2110,(some (8155,4513))⟩,
      ⟨true,5077,(some (4319,1760))⟩, ⟨true,5217,(some (3223,2211))⟩,
      ⟨true,5573,(some (2438,3732))⟩, ⟨true,6887,(some (7524,5733))⟩,
      ⟨true,2131,(some (4627,5580))⟩, ⟨true,2099,(some (8607,6103))⟩,
      ⟨true,2492,(some (2039,1968))⟩, ⟨false,6772,(some (3972,4803))⟩,
      ⟨true,5884,(some (6020,2061))⟩, ⟨false,7968,(some (959,2634))⟩,
      ⟨true,4512,(some (0,3207))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h165 : encoded (165 • U) = (some (1927,5584)) :=
    verifyLadder U 3411 165 0 6332 _ [
      ⟨true,8686,(some (2645,8188))⟩, ⟨true,3464,(some (3483,7914))⟩,
      ⟨false,1326,(some (9156,5498))⟩, ⟨true,5504,(some (8457,7120))⟩,
      ⟨true,6093,(some (1025,3962))⟩, ⟨true,3863,(some (1723,8740))⟩,
      ⟨false,4901,(some (8415,7928))⟩, ⟨true,6185,(some (5083,5791))⟩,
      ⟨true,3176,(some (3626,4765))⟩, ⟨false,7726,(some (1927,5584))⟩] rfl rfl (by decide +kernel)
  have h885 : encoded (885 • U) = (some (4295,8719)) :=
    verifyLadder U 3411 885 0 6332 _ [
      ⟨true,8686,(some (2645,8188))⟩, ⟨false,2637,(some (6732,3002))⟩,
      ⟨true,1685,(some (2217,2190))⟩, ⟨true,7902,(some (4415,9272))⟩,
      ⟨false,5629,(some (2207,9321))⟩, ⟨true,4060,(some (5333,5067))⟩,
      ⟨false,7006,(some (548,8136))⟩, ⟨true,5446,(some (1069,6659))⟩,
      ⟨false,6434,(some (5566,969))⟩, ⟨true,6452,(some (8054,592))⟩,
      ⟨true,4448,(some (3788,1505))⟩, ⟨false,797,(some (1847,154))⟩,
      ⟨true,602,(some (5767,5678))⟩, ⟨true,8506,(some (6265,3189))⟩,
      ⟨false,1449,(some (4295,8719))⟩] rfl rfl (by decide +kernel)
  have h1947 : encoded (1947 • U) = (some (2220,30)) :=
    verifyLadder U 3411 1947 0 6332 _ [
      ⟨true,8686,(some (2645,8188))⟩, ⟨false,2637,(some (6732,3002))⟩,
      ⟨true,1685,(some (2217,2190))⟩, ⟨false,1887,(some (505,4172))⟩,
      ⟨true,872,(some (5793,1568))⟩, ⟨false,2563,(some (344,8662))⟩,
      ⟨true,7751,(some (691,1278))⟩, ⟨true,1391,(some (6621,1327))⟩,
      ⟨true,6144,(some (8749,2210))⟩, ⟨false,4497,(some (1119,7656))⟩,
      ⟨true,5146,(some (8353,6436))⟩, ⟨false,8059,(some (7155,4317))⟩,
      ⟨true,5207,(some (7779,8853))⟩, ⟨true,2463,(some (3085,740))⟩,
      ⟨false,1940,(some (2149,2690))⟩, ⟨true,9062,(some (3834,9318))⟩,
      ⟨false,6176,(some (2220,30))⟩] rfl rfl (by decide +kernel)
  have h3245 : encoded (3245 • U) = (some (6773,3050)) :=
    verifyLadder U 3411 3245 0 6332 _ [
      ⟨true,8686,(some (2645,8188))⟩, ⟨false,2637,(some (6732,3002))⟩,
      ⟨true,1685,(some (2217,2190))⟩, ⟨true,7902,(some (4415,9272))⟩,
      ⟨true,6023,(some (421,8310))⟩, ⟨false,4423,(some (7558,8368))⟩,
      ⟨true,5748,(some (370,4386))⟩, ⟨true,664,(some (1362,4656))⟩,
      ⟨false,6162,(some (3662,7237))⟩, ⟨true,5277,(some (4603,6464))⟩,
      ⟨true,4163,(some (8078,7313))⟩, ⟨false,6659,(some (6470,7140))⟩,
      ⟨true,3434,(some (8290,564))⟩, ⟨false,6756,(some (670,7712))⟩,
      ⟨true,3585,(some (1852,9212))⟩, ⟨true,5568,(some (6709,9155))⟩,
      ⟨false,2045,(some (6773,3050))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=9735 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h9735)
    intro q prime div
    have f : q ∣ 3*5*11*59 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=11 ∨ q=59 := by
      clear h9735 h165 h885 h1947 h3245
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3245.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1947.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h885.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h165.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 9735 9735 195 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime9539,classCurve9539_3411,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 9539) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace9539_8273 : cm131TraceCheck 9539 195 8273 := by
  let E := cm131Model 9539 8273
  let classCurve9539_8273 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 6106 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h9345 : encoded (9345 • U) = none :=
    verifyLadder U 8273 9345 0 6106 _ [
      ⟨true,2587,(some (5730,3529))⟩, ⟨true,6014,(some (3926,9423))⟩,
      ⟨true,681,(some (7576,4145))⟩, ⟨false,3388,(some (5090,5025))⟩,
      ⟨true,1437,(some (3904,1315))⟩, ⟨true,8042,(some (1075,8527))⟩,
      ⟨true,8491,(some (8708,6714))⟩, ⟨false,9412,(some (7421,1539))⟩,
      ⟨true,1682,(some (277,5068))⟩, ⟨true,5785,(some (2859,5675))⟩,
      ⟨true,8278,(some (929,2579))⟩, ⟨true,2734,(some (3861,3632))⟩,
      ⟨true,3303,(some (8549,3240))⟩, ⟨true,7602,(some (5122,7344))⟩,
      ⟨true,220,(some (0,3433))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h105 : encoded (105 • U) = (some (4001,1175)) :=
    verifyLadder U 8273 105 0 6106 _ [
      ⟨true,2587,(some (5730,3529))⟩, ⟨false,6547,(some (8291,8705))⟩,
      ⟨true,3467,(some (3445,3737))⟩, ⟨true,6590,(some (9221,2572))⟩,
      ⟨false,1091,(some (7763,4632))⟩, ⟨true,4131,(some (3442,7489))⟩,
      ⟨true,9274,(some (6107,2389))⟩, ⟨true,6489,(some (8839,2664))⟩,
      ⟨false,8481,(some (4001,1175))⟩] rfl rfl (by decide +kernel)
  have h1335 : encoded (1335 • U) = (some (1024,8905)) :=
    verifyLadder U 8273 1335 0 6106 _ [
      ⟨true,2587,(some (5730,3529))⟩, ⟨true,6014,(some (3926,9423))⟩,
      ⟨false,7720,(some (4341,1420))⟩, ⟨true,4519,(some (8758,3284))⟩,
      ⟨true,5825,(some (1964,3994))⟩, ⟨true,6273,(some (7765,7157))⟩,
      ⟨false,5640,(some (8348,5217))⟩, ⟨true,7088,(some (213,1947))⟩,
      ⟨false,6922,(some (9013,507))⟩, ⟨true,1006,(some (1954,3831))⟩,
      ⟨true,5053,(some (2537,7360))⟩, ⟨false,1136,(some (194,2446))⟩,
      ⟨true,3174,(some (704,444))⟩, ⟨false,2729,(some (6317,1313))⟩,
      ⟨true,7377,(some (6578,168))⟩, ⟨false,7447,(some (1024,8905))⟩] rfl rfl (by decide +kernel)
  have h1869 : encoded (1869 • U) = (some (8111,9467)) :=
    verifyLadder U 8273 1869 0 6106 _ [
      ⟨true,2587,(some (5730,3529))⟩, ⟨false,6547,(some (8291,8705))⟩,
      ⟨true,3467,(some (3445,3737))⟩, ⟨false,5180,(some (5287,3242))⟩,
      ⟨true,3563,(some (7064,8742))⟩, ⟨true,7807,(some (9528,4512))⟩,
      ⟨false,5348,(some (3193,2079))⟩, ⟨true,7436,(some (9205,1982))⟩,
      ⟨true,7804,(some (6108,4719))⟩, ⟨true,2255,(some (7600,7627))⟩,
      ⟨false,2336,(some (2527,5002))⟩, ⟨true,9359,(some (8268,7705))⟩,
      ⟨false,1845,(some (9412,8812))⟩, ⟨true,1732,(some (4832,6378))⟩,
      ⟨true,1423,(some (2536,8031))⟩, ⟨false,6083,(some (8111,9467))⟩] rfl rfl (by decide +kernel)
  have h3115 : encoded (3115 • U) = (some (5453,180)) :=
    verifyLadder U 8273 3115 0 6106 _ [
      ⟨true,2587,(some (5730,3529))⟩, ⟨false,6547,(some (8291,8705))⟩,
      ⟨true,3467,(some (3445,3737))⟩, ⟨true,6590,(some (9221,2572))⟩,
      ⟨true,44,(some (2572,3814))⟩, ⟨true,1226,(some (309,4314))⟩,
      ⟨true,6838,(some (6987,4254))⟩, ⟨false,2378,(some (809,6509))⟩,
      ⟨true,6950,(some (4925,4291))⟩, ⟨true,6835,(some (4431,4932))⟩,
      ⟨false,243,(some (6923,8))⟩, ⟨true,2492,(some (5407,420))⟩,
      ⟨true,8602,(some (8645,184))⟩, ⟨false,7561,(some (2388,5092))⟩,
      ⟨true,8450,(some (7848,7590))⟩, ⟨false,2154,(some (5453,180))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=9345 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h9345)
    intro q prime div
    have f : q ∣ 3*5*7*89 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e89 (h : q∣89) : q=89 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=7 ∨ q=89 := by
      clear h9345 h105 h1335 h1869 h3115
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3115.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1869.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1335.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h105.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 9345 9345 195 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime9539,classCurve9539_8273,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 9539) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace9539_7673 : cm131TraceCheck 9539 195 7673 := by
  let E := cm131Model 9539 7673
  let classCurve9539_7673 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 9148 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h649 : encoded (649 • U) = none :=
    verifyLadder U 7673 649 0 9148 _ [
      ⟨true,5918,(some (5055,8744))⟩, ⟨true,5818,(some (4181,1440))⟩,
      ⟨false,2177,(some (3804,8474))⟩, ⟨true,1667,(some (4971,1632))⟩,
      ⟨true,3020,(some (713,8495))⟩, ⟨true,6589,(some (1506,3339))⟩,
      ⟨true,3277,(some (4342,3614))⟩, ⟨false,3505,(some (3990,9154))⟩,
      ⟨true,7858,(some (3776,3133))⟩, ⟨true,7050,(some (6297,4513))⟩,
      ⟨true,3135,(some (0,391))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h11 : encoded (11 • U) = (some (3332,7154)) :=
    verifyLadder U 7673 11 0 9148 _ [
      ⟨true,5918,(some (5055,8744))⟩, ⟨true,5818,(some (4181,1440))⟩,
      ⟨false,2177,(some (3804,8474))⟩, ⟨true,1667,(some (4971,1632))⟩,
      ⟨false,9265,(some (3332,7154))⟩] rfl rfl (by decide +kernel)
  have h59 : encoded (59 • U) = (some (5827,8241)) :=
    verifyLadder U 7673 59 0 9148 _ [
      ⟨true,5918,(some (5055,8744))⟩, ⟨false,9003,(some (5610,2566))⟩,
      ⟨true,4849,(some (7024,9028))⟩, ⟨false,3205,(some (1037,5917))⟩,
      ⟨true,7727,(some (9393,6301))⟩, ⟨true,4888,(some (7180,3156))⟩,
      ⟨false,5324,(some (6966,1039))⟩, ⟨true,422,(some (1989,675))⟩,
      ⟨false,624,(some (5827,8241))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=649 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h649)
    intro q prime div
    have f : q ∣ 11*59 := div
    simp only [prime.dvd_mul] at f
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e59 (h : q∣59) : q=59 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=11 ∨ q=59 := by
      clear h649 h11 h59
      tauto
    rcases hs with rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h59.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h11.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 649 9735 195 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime9539,classCurve9539_7673,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 9539) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace9539_8190 : cm131TraceCheck 9539 195 8190 := by
  let E := cm131Model 9539 8190
  let classCurve9539_8190 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 6226 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h3115 : encoded (3115 • U) = none :=
    verifyLadder U 8190 3115 0 6226 _ [
      ⟨true,4213,(some (6829,2360))⟩, ⟨false,6992,(some (3399,8693))⟩,
      ⟨true,5818,(some (7493,837))⟩, ⟨true,4354,(some (7415,4910))⟩,
      ⟨true,3713,(some (6762,6312))⟩, ⟨true,6595,(some (1739,965))⟩,
      ⟨true,4743,(some (9148,9363))⟩, ⟨false,5286,(some (2456,3476))⟩,
      ⟨true,7542,(some (5334,1412))⟩, ⟨true,4295,(some (7009,6408))⟩,
      ⟨false,4366,(some (5564,6722))⟩, ⟨true,2137,(some (5538,1145))⟩,
      ⟨true,1304,(some (937,8067))⟩, ⟨false,5479,(some (8810,663))⟩,
      ⟨true,7911,(some (0,3313))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h35 : encoded (35 • U) = (some (5398,4460)) :=
    verifyLadder U 8190 35 0 6226 _ [
      ⟨true,4213,(some (6829,2360))⟩, ⟨true,1587,(some (5693,7140))⟩,
      ⟨true,3003,(some (1807,5860))⟩, ⟨true,7691,(some (6067,6484))⟩,
      ⟨false,1511,(some (6772,6168))⟩, ⟨true,4991,(some (9286,9321))⟩,
      ⟨false,6699,(some (5398,4460))⟩] rfl rfl (by decide +kernel)
  have h445 : encoded (445 • U) = (some (6318,2466)) :=
    verifyLadder U 8190 445 0 6226 _ [
      ⟨true,4213,(some (6829,2360))⟩, ⟨false,6992,(some (3399,8693))⟩,
      ⟨true,5818,(some (7493,837))⟩, ⟨true,4354,(some (7415,4910))⟩,
      ⟨false,3324,(some (4938,6020))⟩, ⟨true,2358,(some (8129,5412))⟩,
      ⟨false,3072,(some (4523,6980))⟩, ⟨true,6243,(some (8727,8315))⟩,
      ⟨false,3228,(some (4208,3425))⟩, ⟨true,9,(some (1204,4533))⟩,
      ⟨false,5188,(some (4621,1072))⟩, ⟨true,3071,(some (6806,4249))⟩,
      ⟨true,3632,(some (4453,4442))⟩, ⟨false,518,(some (6318,2466))⟩] rfl rfl (by decide +kernel)
  have h623 : encoded (623 • U) = (some (3932,1455)) :=
    verifyLadder U 8190 623 0 6226 _ [
      ⟨true,4213,(some (6829,2360))⟩, ⟨true,1587,(some (5693,7140))⟩,
      ⟨true,3003,(some (1807,5860))⟩, ⟨false,7385,(some (1955,7684))⟩,
      ⟨true,6267,(some (8855,9381))⟩, ⟨false,3189,(some (1831,2122))⟩,
      ⟨true,8678,(some (3156,3562))⟩, ⟨true,1398,(some (2136,1087))⟩,
      ⟨false,3146,(some (3237,7363))⟩, ⟨true,3494,(some (1181,2973))⟩,
      ⟨false,3850,(some (7252,3766))⟩, ⟨true,2279,(some (9199,4195))⟩,
      ⟨false,7048,(some (5071,5538))⟩, ⟨true,5014,(some (4328,9193))⟩,
      ⟨false,8506,(some (3932,1455))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=3115 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h3115)
    intro q prime div
    have f : q ∣ 5*7*89 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e89 (h : q∣89) : q=89 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=7 ∨ q=89 := by
      clear h3115 h35 h445 h623
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h623.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h445.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h35.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 3115 9345 195 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime9539,classCurve9539_8190,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 9539) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
private instance classQuinticPrime10133 : Fact (Nat.Prime 10133) := ⟨by norm_num⟩
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace10133_17 : cm131TraceCheck 10133 201 17 := by
  let E := cm131Model 10133 17
  let classCurve10133_17 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 3 9835 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h9933 : encoded (9933 • U) = none :=
    verifyLadder U 17 9933 3 9835 _ [
      ⟨true,4478,(some (9404,5235))⟩, ⟨true,5050,(some (9330,3677))⟩,
      ⟨true,6040,(some (4406,7061))⟩, ⟨false,4036,(some (1156,7970))⟩,
      ⟨true,325,(some (1983,6979))⟩, ⟨false,5280,(some (531,9166))⟩,
      ⟨true,7429,(some (4661,1921))⟩, ⟨true,281,(some (8841,9060))⟩,
      ⟨false,2661,(some (9376,6191))⟩, ⟨true,1853,(some (36,3798))⟩,
      ⟨false,9643,(some (7002,4854))⟩, ⟨true,1360,(some (1523,8964))⟩,
      ⟨true,2794,(some (980,8494))⟩, ⟨true,9484,(some (3788,91))⟩,
      ⟨false,59,(some (9823,8632))⟩, ⟨true,1728,(some (7502,9654))⟩,
      ⟨false,1435,(some (4854,484))⟩, ⟨true,955,(some (480,1890))⟩,
      ⟨true,7291,(some (3,298))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h231 : encoded (231 • U) = (some (5546,5303)) :=
    verifyLadder U 17 231 3 9835 _ [
      ⟨true,4478,(some (9404,5235))⟩, ⟨false,560,(some (203,9894))⟩,
      ⟨true,6512,(some (9266,6708))⟩, ⟨false,9100,(some (3988,2805))⟩,
      ⟨true,517,(some (5988,6894))⟩, ⟨true,5332,(some (5316,9394))⟩,
      ⟨true,7800,(some (969,2321))⟩, ⟨false,1230,(some (2111,1506))⟩,
      ⟨true,9312,(some (1041,1595))⟩, ⟨false,2374,(some (884,6335))⟩,
      ⟨true,1949,(some (7091,5157))⟩, ⟨false,1712,(some (5546,5303))⟩] rfl rfl (by decide +kernel)
  have h903 : encoded (903 • U) = (some (1985,2526)) :=
    verifyLadder U 17 903 3 9835 _ [
      ⟨true,4478,(some (9404,5235))⟩, ⟨false,560,(some (203,9894))⟩,
      ⟨true,6512,(some (9266,6708))⟩, ⟨false,9100,(some (3988,2805))⟩,
      ⟨true,517,(some (5988,6894))⟩, ⟨true,5332,(some (5316,9394))⟩,
      ⟨true,7800,(some (969,2321))⟩, ⟨true,1573,(some (10072,6722))⟩,
      ⟨true,7846,(some (1863,5877))⟩, ⟨false,1447,(some (4545,4341))⟩,
      ⟨true,7323,(some (3536,7742))⟩, ⟨false,7184,(some (9081,10067))⟩,
      ⟨true,8040,(some (5297,4160))⟩, ⟨false,9774,(some (1985,2526))⟩] rfl rfl (by decide +kernel)
  have h1419 : encoded (1419 • U) = (some (8351,5682)) :=
    verifyLadder U 17 1419 3 9835 _ [
      ⟨true,4478,(some (9404,5235))⟩, ⟨true,5050,(some (9330,3677))⟩,
      ⟨false,5137,(some (3237,5360))⟩, ⟨true,1602,(some (6414,1985))⟩,
      ⟨false,7625,(some (1187,801))⟩, ⟨true,7361,(some (796,9711))⟩,
      ⟨true,6925,(some (4677,7346))⟩, ⟨true,9808,(some (5074,83))⟩,
      ⟨true,2068,(some (483,9617))⟩, ⟨false,9837,(some (6066,1405))⟩,
      ⟨true,7355,(some (4072,2014))⟩, ⟨true,7931,(some (7219,6841))⟩,
      ⟨false,7091,(some (5246,162))⟩, ⟨true,5986,(some (1549,9741))⟩,
      ⟨false,2058,(some (8351,5682))⟩] rfl rfl (by decide +kernel)
  have h3311 : encoded (3311 • U) = (some (9495,8021)) :=
    verifyLadder U 17 3311 3 9835 _ [
      ⟨true,4478,(some (9404,5235))⟩, ⟨false,560,(some (203,9894))⟩,
      ⟨true,6512,(some (9266,6708))⟩, ⟨true,7226,(some (1461,2077))⟩,
      ⟨true,1665,(some (2994,9127))⟩, ⟨false,8842,(some (1872,1523))⟩,
      ⟨true,7023,(some (1474,7056))⟩, ⟨false,8099,(some (1415,4667))⟩,
      ⟨true,2468,(some (8394,7394))⟩, ⟨false,5033,(some (325,952))⟩,
      ⟨true,4853,(some (1867,4009))⟩, ⟨true,4242,(some (4755,6025))⟩,
      ⟨false,1317,(some (7121,9050))⟩, ⟨true,601,(some (2437,9326))⟩,
      ⟨false,3068,(some (6760,1940))⟩, ⟨true,5748,(some (2537,3329))⟩,
      ⟨false,4836,(some (7525,1376))⟩, ⟨true,7531,(some (6776,5395))⟩,
      ⟨false,1087,(some (9495,8021))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=9933 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h9933)
    intro q prime div
    have f : q ∣ 3*7*11*43 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e43 (h : q∣43) : q=43 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 ∨ q=11 ∨ q=43 := by
      clear h9933 h231 h903 h1419 h3311
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3311.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1419.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h903.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h231.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 9933 9933 201 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime10133,classCurve10133_17,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 10133) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace10133_6189 : cm131TraceCheck 10133 201 6189 := by
  let E := cm131Model 10133 6189
  let classCurve10133_6189 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 8327 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h9933 : encoded (9933 • U) = none :=
    verifyLadder U 6189 9933 1 8327 _ [
      ⟨true,174,(some (10008,3464))⟩, ⟨true,1835,(some (3319,9921))⟩,
      ⟨true,972,(some (5910,4877))⟩, ⟨false,1800,(some (1662,1241))⟩,
      ⟨true,9140,(some (9957,7698))⟩, ⟨false,2179,(some (5972,1769))⟩,
      ⟨true,5539,(some (6119,4771))⟩, ⟨true,4506,(some (5532,5671))⟩,
      ⟨false,7804,(some (7686,5293))⟩, ⟨true,5989,(some (2195,8854))⟩,
      ⟨false,4882,(some (9045,8612))⟩, ⟨true,5125,(some (3065,6829))⟩,
      ⟨true,8110,(some (2800,4258))⟩, ⟨true,7256,(some (3001,6571))⟩,
      ⟨false,5174,(some (6021,3168))⟩, ⟨true,2941,(some (4123,5700))⟩,
      ⟨false,2878,(some (99,3486))⟩, ⟨true,1257,(some (9236,2127))⟩,
      ⟨true,7680,(some (1,1806))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h231 : encoded (231 • U) = (some (6652,3184)) :=
    verifyLadder U 6189 231 1 8327 _ [
      ⟨true,174,(some (10008,3464))⟩, ⟨false,3175,(some (8547,4430))⟩,
      ⟨true,8639,(some (5948,3736))⟩, ⟨false,294,(some (9556,9610))⟩,
      ⟨true,8849,(some (8264,3407))⟩, ⟨true,7629,(some (1427,1515))⟩,
      ⟨true,966,(some (8199,2651))⟩, ⟨false,1354,(some (1176,1737))⟩,
      ⟨true,8775,(some (7739,3910))⟩, ⟨false,7664,(some (8421,8003))⟩,
      ⟨true,788,(some (6255,6594))⟩, ⟨false,2247,(some (6652,3184))⟩] rfl rfl (by decide +kernel)
  have h903 : encoded (903 • U) = (some (3304,8196)) :=
    verifyLadder U 6189 903 1 8327 _ [
      ⟨true,174,(some (10008,3464))⟩, ⟨false,3175,(some (8547,4430))⟩,
      ⟨true,8639,(some (5948,3736))⟩, ⟨false,294,(some (9556,9610))⟩,
      ⟨true,8849,(some (8264,3407))⟩, ⟨true,7629,(some (1427,1515))⟩,
      ⟨true,966,(some (8199,2651))⟩, ⟨true,7416,(some (9133,1777))⟩,
      ⟨true,596,(some (2561,3797))⟩, ⟨false,4471,(some (5003,1395))⟩,
      ⟨true,4200,(some (8707,6093))⟩, ⟨false,6506,(some (3920,9553))⟩,
      ⟨true,7212,(some (2548,5636))⟩, ⟨false,357,(some (3304,8196))⟩] rfl rfl (by decide +kernel)
  have h1419 : encoded (1419 • U) = (some (810,9786)) :=
    verifyLadder U 6189 1419 1 8327 _ [
      ⟨true,174,(some (10008,3464))⟩, ⟨true,1835,(some (3319,9921))⟩,
      ⟨false,4502,(some (8817,3135))⟩, ⟨true,4641,(some (8888,1743))⟩,
      ⟨false,7910,(some (8202,3362))⟩, ⟨true,7140,(some (4339,6565))⟩,
      ⟨true,6373,(some (3520,4560))⟩, ⟨true,237,(some (8597,8151))⟩,
      ⟨true,2803,(some (6806,6320))⟩, ⟨false,4108,(some (7545,7901))⟩,
      ⟨true,4649,(some (4688,62))⟩, ⟨true,9123,(some (7557,9723))⟩,
      ⟨false,4195,(some (9712,8954))⟩, ⟨true,4218,(some (8951,9049))⟩,
      ⟨false,5113,(some (810,9786))⟩] rfl rfl (by decide +kernel)
  have h3311 : encoded (3311 • U) = (some (6049,7981)) :=
    verifyLadder U 6189 3311 1 8327 _ [
      ⟨true,174,(some (10008,3464))⟩, ⟨false,3175,(some (8547,4430))⟩,
      ⟨true,8639,(some (5948,3736))⟩, ⟨true,6720,(some (3989,8110))⟩,
      ⟨true,6975,(some (4247,6147))⟩, ⟨false,7641,(some (4420,9516))⟩,
      ⟨true,1815,(some (2293,449))⟩, ⟨false,7026,(some (4539,6369))⟩,
      ⟨true,6335,(some (6600,8766))⟩, ⟨false,5485,(some (3880,4791))⟩,
      ⟨true,533,(some (2738,6048))⟩, ⟨true,1649,(some (8214,2664))⟩,
      ⟨false,156,(some (5988,70))⟩, ⟨true,6994,(some (2202,1685))⟩,
      ⟨false,7980,(some (2425,2183))⟩, ⟨true,8520,(some (2871,7905))⟩,
      ⟨false,1744,(some (8897,805))⟩, ⟨true,2022,(some (7357,2244))⟩,
      ⟨false,7778,(some (6049,7981))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=9933 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h9933)
    intro q prime div
    have f : q ∣ 3*7*11*43 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e43 (h : q∣43) : q=43 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=7 ∨ q=11 ∨ q=43 := by
      clear h9933 h231 h903 h1419 h3311
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3311.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h1419.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h903.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h231.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 9933 9933 201 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime10133,classCurve10133_6189,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 10133) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace10133_2658 : cm131TraceCheck 10133 201 2658 := by
  let E := cm131Model 10133 2658
  let classCurve10133_2658 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 0 6706 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h3445 : encoded (3445 • U) = none :=
    verifyLadder U 2658 3445 0 6706 _ [
      ⟨true,4914,(some (457,7255))⟩, ⟨false,7030,(some (1802,1617))⟩,
      ⟨true,9273,(some (6420,7860))⟩, ⟨true,239,(some (3749,2263))⟩,
      ⟨false,8129,(some (9732,330))⟩, ⟨true,9899,(some (4893,2240))⟩,
      ⟨true,582,(some (4682,9099))⟩, ⟨false,5673,(some (5972,9023))⟩,
      ⟨true,8658,(some (5352,8713))⟩, ⟨false,1267,(some (9056,31))⟩,
      ⟨true,92,(some (485,8260))⟩, ⟨false,7253,(some (5121,8392))⟩,
      ⟨true,2336,(some (5233,3567))⟩, ⟨true,8401,(some (123,2155))⟩,
      ⟨false,10096,(some (1246,8997))⟩, ⟨true,215,(some (3201,6397))⟩,
      ⟨true,1168,(some (0,3427))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h65 : encoded (65 • U) = (some (301,7037)) :=
    verifyLadder U 2658 65 0 6706 _ [
      ⟨true,4914,(some (457,7255))⟩, ⟨true,713,(some (805,8079))⟩,
      ⟨true,7358,(some (8068,2342))⟩, ⟨true,4222,(some (5467,5041))⟩,
      ⟨true,4989,(some (2672,6339))⟩, ⟨true,788,(some (7620,5975))⟩,
      ⟨false,89,(some (301,7037))⟩] rfl rfl (by decide +kernel)
  have h265 : encoded (265 • U) = (some (2040,5413)) :=
    verifyLadder U 2658 265 0 6706 _ [
      ⟨true,4914,(some (457,7255))⟩, ⟨true,713,(some (805,8079))⟩,
      ⟨true,7358,(some (8068,2342))⟩, ⟨true,4222,(some (5467,5041))⟩,
      ⟨true,4989,(some (2672,6339))⟩, ⟨false,8688,(some (8088,7238))⟩,
      ⟨true,5283,(some (7897,8781))⟩, ⟨true,868,(some (8054,6938))⟩,
      ⟨true,2685,(some (8820,3484))⟩, ⟨false,3784,(some (2040,5413))⟩] rfl rfl (by decide +kernel)
  have h689 : encoded (689 • U) = (some (4605,4236)) :=
    verifyLadder U 2658 689 0 6706 _ [
      ⟨true,4914,(some (457,7255))⟩, ⟨true,713,(some (805,8079))⟩,
      ⟨false,1122,(some (1587,6221))⟩, ⟨true,359,(some (4111,9766))⟩,
      ⟨true,1785,(some (6374,3979))⟩, ⟨false,3187,(some (7462,4184))⟩,
      ⟨true,4080,(some (3223,4038))⟩, ⟨false,7617,(some (4041,7184))⟩,
      ⟨true,4646,(some (4077,7954))⟩, ⟨true,3887,(some (2445,2505))⟩,
      ⟨true,3404,(some (307,9886))⟩, ⟨true,6132,(some (7380,7984))⟩,
      ⟨false,7983,(some (4605,4236))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=3445 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h3445)
    intro q prime div
    have f : q ∣ 5*13*53 := div
    simp only [prime.dvd_mul] at f
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e53 (h : q∣53) : q=53 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=5 ∨ q=13 ∨ q=53 := by
      clear h3445 h65 h265 h689
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h689.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h265.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h65.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 3445 10335 201 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime10133,classCurve10133_2658,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 10133) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace10133_2622 : cm131TraceCheck 10133 201 2622 := by
  let E := cm131Model 10133 2622
  let classCurve10133_2622 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 1 7314 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h10335 : encoded (10335 • U) = none :=
    verifyLadder U 2622 10335 1 7314 _ [
      ⟨true,9858,(some (4692,5953))⟩, ⟨true,5251,(some (1857,5388))⟩,
      ⟨false,2696,(some (1197,697))⟩, ⟨true,3527,(some (4144,1692))⟩,
      ⟨true,8870,(some (6133,7564))⟩, ⟨true,8573,(some (9680,3271))⟩,
      ⟨true,5901,(some (5719,3892))⟩, ⟨true,732,(some (7603,5241))⟩,
      ⟨false,5834,(some (1338,5171))⟩, ⟨true,6159,(some (2786,3770))⟩,
      ⟨true,8058,(some (3661,8181))⟩, ⟨false,8198,(some (1486,8655))⟩,
      ⟨true,9695,(some (6478,9379))⟩, ⟨false,2541,(some (5614,7450))⟩,
      ⟨true,4821,(some (5977,5669))⟩, ⟨false,7435,(some (7865,1389))⟩,
      ⟨true,4074,(some (4158,2759))⟩, ⟨false,5130,(some (7473,4598))⟩,
      ⟨true,2381,(some (1,2819))⟩, ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h195 : encoded (195 • U) = (some (7965,9735)) :=
    verifyLadder U 2622 195 1 7314 _ [
      ⟨true,9858,(some (4692,5953))⟩, ⟨false,233,(some (9064,8937))⟩,
      ⟨true,96,(some (1221,4282))⟩, ⟨true,4402,(some (866,8079))⟩,
      ⟨true,3986,(some (8053,663))⟩, ⟨true,6915,(some (3758,9572))⟩,
      ⟨true,152,(some (5455,6075))⟩, ⟨false,206,(some (6581,5161))⟩,
      ⟨true,6720,(some (2723,385))⟩, ⟨false,7506,(some (7965,9735))⟩] rfl rfl (by decide +kernel)
  have h795 : encoded (795 • U) = (some (9006,3208)) :=
    verifyLadder U 2622 795 1 7314 _ [
      ⟨true,9858,(some (4692,5953))⟩, ⟨false,233,(some (9064,8937))⟩,
      ⟨true,96,(some (1221,4282))⟩, ⟨true,4402,(some (866,8079))⟩,
      ⟨true,3986,(some (8053,663))⟩, ⟨true,6915,(some (3758,9572))⟩,
      ⟨false,3906,(some (2912,1679))⟩, ⟨true,3327,(some (8002,6267))⟩,
      ⟨false,2971,(some (3128,4463))⟩, ⟨true,2621,(some (3344,6982))⟩,
      ⟨true,343,(some (9631,5039))⟩, ⟨false,4235,(some (316,6350))⟩,
      ⟨true,22,(some (9985,3858))⟩, ⟨false,8184,(some (9006,3208))⟩] rfl rfl (by decide +kernel)
  have h2067 : encoded (2067 • U) = (some (4427,2534)) :=
    verifyLadder U 2622 2067 1 7314 _ [
      ⟨true,9858,(some (4692,5953))⟩, ⟨true,5251,(some (1857,5388))⟩,
      ⟨true,6240,(some (2900,1811))⟩, ⟨true,4364,(some (8922,3183))⟩,
      ⟨true,6840,(some (3961,4773))⟩, ⟨true,5229,(some (5818,2521))⟩,
      ⟨true,4979,(some (3620,7814))⟩, ⟨false,7000,(some (3324,7187))⟩,
      ⟨true,8363,(some (5288,3607))⟩, ⟨true,4642,(some (4963,5359))⟩,
      ⟨true,1168,(some (6609,7516))⟩, ⟨false,1420,(some (3456,1091))⟩,
      ⟨true,10013,(some (7488,6498))⟩, ⟨false,4366,(some (4427,2534))⟩] rfl rfl (by decide +kernel)
  have h3445 : encoded (3445 • U) = (some (5875,4120)) :=
    verifyLadder U 2622 3445 1 7314 _ [
      ⟨true,9858,(some (4692,5953))⟩, ⟨false,233,(some (9064,8937))⟩,
      ⟨true,96,(some (1221,4282))⟩, ⟨true,4402,(some (866,8079))⟩,
      ⟨false,8201,(some (2813,4315))⟩, ⟨true,9919,(some (9771,5279))⟩,
      ⟨true,2475,(some (6017,4043))⟩, ⟨false,4276,(some (8359,3102))⟩,
      ⟨true,5543,(some (5141,192))⟩, ⟨false,5073,(some (2500,1775))⟩,
      ⟨true,4551,(some (4882,53))⟩, ⟨false,7277,(some (4921,10001))⟩,
      ⟨true,1208,(some (403,6322))⟩, ⟨true,9863,(some (1163,6351))⟩,
      ⟨false,3060,(some (9677,2885))⟩, ⟨true,2212,(some (9750,7900))⟩,
      ⟨true,7913,(some (4528,1545))⟩, ⟨false,10031,(some (5875,4120))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=10335 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h10335)
    intro q prime div
    have f : q ∣ 3*5*13*53 := div
    simp only [prime.dvd_mul] at f
    have e3 (h : q∣3) : q=3 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e5 (h : q∣5) : q=5 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e13 (h : q∣13) : q=13 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e53 (h : q∣53) : q=53 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=3 ∨ q=5 ∨ q=13 ∨ q=53 := by
      clear h10335 h195 h795 h2067 h3445
      tauto
    rcases hs with rfl|rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h3445.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h2067.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h795.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h195.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 10335 10335 201 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime10133,classCurve10133_2622,?_,Or.inr ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 10133) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide
set_option maxRecDepth 8192 in
-- Reduce the binary scalar certificates one digit at a time.
set_option maxHeartbeats 1200000 in
-- Verify the point-order certificates over the indicated prime field.
private lemma trace10133_6316 : cm131TraceCheck 10133 201 6316 := by
  let E := cm131Model 10133 6316
  let classCurve10133_6316 : E.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
  let U : E.toAffine.Point :=
    .some 2 7099 (equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
  have h3311 : encoded (3311 • U) = none :=
    verifyLadder U 6316 3311 2 7099 _ [
      ⟨true,7353,(some (7050,9385))⟩, ⟨false,5409,(some (6391,8596))⟩,
      ⟨true,91,(some (5632,9808))⟩, ⟨true,6147,(some (8654,8013))⟩,
      ⟨true,2377,(some (9006,6455))⟩, ⟨false,207,(some (3442,264))⟩,
      ⟨true,5610,(some (2251,3599))⟩, ⟨false,1260,(some (4599,6890))⟩,
      ⟨true,3250,(some (4849,1383))⟩, ⟨false,5081,(some (2959,5756))⟩,
      ⟨true,4857,(some (5040,9694))⟩, ⟨true,4510,(some (3222,2022))⟩,
      ⟨false,782,(some (320,7683))⟩, ⟨true,3352,(some (7900,7854))⟩,
      ⟨false,45,(some (4256,4131))⟩, ⟨true,6740,(some (2982,10111))⟩,
      ⟨false,5972,(some (3773,8281))⟩, ⟨true,3249,(some (2,3034))⟩,
      ⟨false,0,none⟩] rfl rfl (by decide +kernel)
  have h77 : encoded (77 • U) = (some (5609,212)) :=
    verifyLadder U 6316 77 2 7099 _ [
      ⟨true,7353,(some (7050,9385))⟩, ⟨true,191,(some (2115,964))⟩,
      ⟨true,4510,(some (9072,4867))⟩, ⟨false,6875,(some (6372,4110))⟩,
      ⟨true,6565,(some (965,7079))⟩, ⟨false,6608,(some (1600,2036))⟩,
      ⟨true,6835,(some (895,3464))⟩, ⟨true,1736,(some (2405,9756))⟩,
      ⟨false,9004,(some (5609,212))⟩] rfl rfl (by decide +kernel)
  have h301 : encoded (301 • U) = (some (9800,1630)) :=
    verifyLadder U 6316 301 2 7099 _ [
      ⟨true,7353,(some (7050,9385))⟩, ⟨true,191,(some (2115,964))⟩,
      ⟨true,4510,(some (9072,4867))⟩, ⟨false,6875,(some (6372,4110))⟩,
      ⟨true,6565,(some (965,7079))⟩, ⟨true,6733,(some (6450,7334))⟩,
      ⟨false,2516,(some (812,1807))⟩, ⟨true,5058,(some (6048,2167))⟩,
      ⟨false,26,(some (4759,948))⟩, ⟨true,6579,(some (5813,5891))⟩,
      ⟨true,7675,(some (1003,6473))⟩, ⟨false,4170,(some (9800,1630))⟩] rfl rfl (by decide +kernel)
  have h473 : encoded (473 • U) = (some (1,9873)) :=
    verifyLadder U 6316 473 2 7099 _ [
      ⟨true,7353,(some (7050,9385))⟩, ⟨false,5409,(some (6391,8596))⟩,
      ⟨true,91,(some (5632,9808))⟩, ⟨false,823,(some (2917,5510))⟩,
      ⟨true,4146,(some (8047,4810))⟩, ⟨true,5352,(some (2085,5130))⟩,
      ⟨false,1079,(some (6992,9909))⟩, ⟨true,3106,(some (6902,6173))⟩,
      ⟨false,2235,(some (2885,4117))⟩, ⟨true,4920,(some (3026,1340))⟩,
      ⟨true,5383,(some (390,2048))⟩, ⟨true,1182,(some (8123,7645))⟩,
      ⟨false,6839,(some (1,9873))⟩] rfl rfl (by decide +kernel)
  have o : addOrderOf U=3311 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((zeroCode _).mp h3311)
    intro q prime div
    have f : q ∣ 7*11*43 := div
    simp only [prime.dvd_mul] at f
    have e7 (h : q∣7) : q=7 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e11 (h : q∣11) : q=11 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have e43 (h : q∣43) : q=43 := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp h
    have hs : q=7 ∨ q=11 ∨ q=43 := by
      clear h3311 h77 h301 h473
      tauto
    rcases hs with rfl|rfl|rfl
    · exact fun e ↦ Option.some_ne_none _ (h473.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h301.symm.trans ((zeroCode _).mpr e))
    · exact fun e ↦ Option.some_ne_none _ (h77.symm.trans ((zeroCode _).mpr e))
  have card := cardByOrder E U 3311 9933 201 o (by decide) (by decide) (by decide) (by decide)
  refine ⟨classQuinticPrime10133,classCurve10133_6316,?_,Or.inl ?_⟩
  · rw [WeierstrassCurve.j]; apply E.isUnit_Δ.mul_left_cancel
    have unit : E.Δ * (↑(E.Δ'⁻¹) : ZMod 10133) = 1 := by
      simpa only [WeierstrassCurve.coe_Δ'] using E.Δ'.mul_inv
    rw [← mul_assoc,unit,one_mul]; decide +kernel
  · rw [frobeniusTrace_eq,Nat.card_zmod,card]; decide

/-- The product of $X-j_k$ over the five $j$-invariants. -/
public noncomputable def cm131Factors (v : CM131Row) : (ZMod v.p)[X] :=
  (X-C (v.j 0 : ZMod v.p))*(X-C (v.j 1 : ZMod v.p))*(X-C (v.j 2 : ZMod v.p))*
    (X-C (v.j 3 : ZMod v.p))*(X-C (v.j 4 : ZMod v.p))
/-- An abscissa of a three-torsion kernel and the resulting Vélu target invariant. -/
public def cm131Velu (p j j' k : ℕ) : Prop :=
  let z : ZMod p := j; let x : ZMod p := k; let A := 3*z*(1728-z); let B := 2*z*(1728-z)^2
  let t := 6*x^2+2*A; let w := 4*(x^3+A*x+B)+t*x
  let a := A-5*t; let b := B-7*w
  3*x^4+6*A*x^2+12*B*x-A^2=0 ∧ 4*a^3+27*b^2≠0 ∧ (j':ZMod p)*(4*a^3+27*b^2)=1728*4*a^3
private def kernels : Fin 11 → Fin 5 → ℕ := ![![9,9,29,19,10],
  ![83,56,42,43,70],
  ![292,401,414,25,289],
  ![588,440,722,239,324],
  ![535,123,961,1395,986],
  ![1324,124,870,412,2277],
  ![2520,567,1866,2814,4425],
  ![3340,3842,1025,5292,5440],
  ![6725,7661,4948,6579,1717],
  ![7496,6312,5453,6420,456],
  ![9495,6049,2623,3050,1181]]
private lemma rowFactor53 : modQ 53 = cm131Factors (cm131Rows 0) := by
  have h : cm131Quintic =
      ((X-C (4:ℤ)) * (X-C (38:ℤ)) * (X-C (26:ℤ)) * (X-C (15:ℤ)) * (X-C (48:ℤ))) +
        C (53:ℤ) * (C (2726993177258306114625572249344:ℤ) + C (-1138767557338710820293583888:ℤ)
            * X^1 + C (2022744986487518001758212:ℤ) * X^2 + C (-12663719279796687816:ℤ) * X^3 + C
            (77933694190807:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 53)) (53:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor89 : modQ 89 = cm131Factors (cm131Rows 1) := by
  have h : cm131Quintic =
      ((X-C (12:ℤ)) * (X-C (16:ℤ)) * (X-C (19:ℤ)) * (X-C (33:ℤ)) * (X-C (32:ℤ))) +
        C (89:ℤ) * (C (1623939757243710382866913822720:ℤ) + C (-678142477965749140174829248:ℤ)
            * X^1 + C (1204556003189196113406228:ℤ) * X^2 + C (-7541315975609263515:ℤ) * X^3 + C
            (46409952720368:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 89)) (89:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor683 : modQ 683 = cm131Factors (cm131Rows 2) := by
  have h : cm131Quintic =
      ((X-C (229:ℤ)) * (X-C (449:ℤ)) * (X-C (233:ℤ)) * (X-C (610:ℤ)) * (X-C (661:ℤ))) +
        C (683:ℤ) * (C (211611476419751426185673713734:ℤ) + C (-88367028607542713925569067:ℤ) *
            X^1 + C (156962641704009450682000:ℤ) * X^2 + C (-982689783058896442:ℤ) * X^3 + C
            (6047563385234:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 683)) (683:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor1223 : modQ 1223 = cm131Factors (cm131Rows 3) := by
  have h : cm131Quintic =
      ((X-C (206:ℤ)) * (X-C (868:ℤ)) * (X-C (295:ℤ)) * (X-C (1190:ℤ)) * (X-C (998:ℤ))) +
        C (1223:ℤ) * (C (118177136872191516057073044704:ℤ) + C (-49349697905929414701227976:ℤ)
            * X^1 + C (87657795816711739048332:ℤ) * X^2 + C (-548795684243032810:ℤ) * X^3 + C
            (3377339159539:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 1223)) (1223:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor1439 : modQ 1439 = cm131Factors (cm131Rows 4) := by
  have h : cm131Quintic =
      ((X-C (384:ℤ)) * (X-C (738:ℤ)) * (X-C (481:ℤ)) * (X-C (402:ℤ)) * (X-C (1429:ℤ))) +
        C (1439:ℤ) * (C (100438247668304533810604995072:ℤ) + C (-41942099054170725641394508:ℤ)
            * X^1 + C (74499989078414493854948:ℤ) * X^2 + C (-466419125663119375:ℤ) * X^3 + C
            (2870386234966:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 1439)) (1439:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor2789 : modQ 2789 = cm131Factors (cm131Rows 5) := by
  have h : cm131Quintic =
      ((X-C (524:ℤ)) * (X-C (737:ℤ)) * (X-C (2353:ℤ)) * (X-C (2257:ℤ)) * (X-C (1698:ℤ))) +
        C (2789:ℤ) * (C (51821670274180791522999598264:ℤ) + C (-21640258350287447085223806:ℤ) *
            X^1 + C (38438682066632657624375:ℤ) * X^2 + C (-240651531670579393:ℤ) * X^3 + C
            (1480991678781:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 2789)) (2789:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor5003 : modQ 5003 = cm131Factors (cm131Rows 6) := by
  have h : cm131Quintic =
      ((X-C (445:ℤ)) * (X-C (506:ℤ)) * (X-C (1609:ℤ)) * (X-C (4890:ℤ)) * (X-C (1948:ℤ))) +
        C (5003:ℤ) * (C (28888794402296667504759080464:ℤ) + C (-12063697889056904392110476:ℤ) *
            X^1 + C (21428239912820006165128:ℤ) * X^2 + C (-134154931407006443:ℤ) * X^3 + C
            (825601797346:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 5003)) (5003:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor6353 : modQ 6353 = cm131Factors (cm131Rows 7) := by
  have h : cm131Quintic =
      ((X-C (1010:ℤ)) * (X-C (2607:ℤ)) * (X-C (1439:ℤ)) * (X-C (1857:ℤ)) * (X-C (3026:ℤ))) +
        C (6353:ℤ) * (C (22749982432660199176223182084:ℤ) + C (-9500185823855144974144768:ℤ) *
            X^1 + C (16874781093001499223321:ℤ) * X^2 + C (-105647272442824271:ℤ) * X^3 + C
            (650163039843:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 6353)) (6353:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor8963 : modQ 8963 = cm131Factors (cm131Rows 8) := by
  have h : cm131Quintic =
      ((X-C (2929:ℤ)) * (X-C (3261:ℤ)) * (X-C (6212:ℤ)) * (X-C (5706:ℤ)) * (X-C (3979:ℤ))) +
        C (8963:ℤ) * (C (16125252526463413053484493128:ℤ) + C (-6733758846251627580961678:ℤ) *
            X^1 + C (11960893036242247006611:ℤ) * X^2 + C (-74883088455808911:ℤ) * X^3 + C
            (460837419629:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 8963)) (8963:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor9539 : modQ 9539 = cm131Factors (cm131Rows 9) := by
  have h : cm131Quintic =
      ((X-C (1397:ℤ)) * (X-C (3411:ℤ)) * (X-C (8273:ℤ)) * (X-C (7673:ℤ)) * (X-C (8190:ℤ))) +
        C (9539:ℤ) * (C (15151550308700356582618080358:ℤ) + C (-6327149652893919479742649:ℤ) *
            X^1 + C (11238650202729848214234:ℤ) * X^2 + C (-70361371404711116:ℤ) * X^3 + C
            (433010356656:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 9539)) (9539:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma rowFactor10133 : modQ 10133 = cm131Factors (cm131Rows 10) := by
  have h : cm131Quintic =
      ((X-C (17:ℤ)) * (X-C (6189:ℤ)) * (X-C (2658:ℤ)) * (X-C (2622:ℤ)) * (X-C (6316:ℤ))) +
        C (10133:ℤ) * (C (14263361136355494789935419600:ℤ) + C (-5956249929828476353783804:ℤ) *
            X^1 + C (10579836601582823403044:ℤ) * X^2 + C (-66236763231948765:ℤ) * X^3 + C
            (407627138274:ℤ) * X^4) := by
    unfold cm131Quintic; simp only [map_neg,map_ofNat]; ring
  unfold modQ; rw [h]; simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  have zero : (Int.castRingHom (ZMod 10133)) (10133:ℤ)=0 := by decide +kernel
  rw [zero,C_0,zero_mul,add_zero]; simp only [Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,Int.cast_ofNat]; rfl
private lemma factorRows (i : Fin 11) : modQ (cm131Rows i).p = cm131Factors (cm131Rows i) := by
  fin_cases i <;> first
    | exact rowFactor53
    | exact rowFactor89
    | exact rowFactor683
    | exact rowFactor1223
    | exact rowFactor1439
    | exact rowFactor2789
    | exact rowFactor5003
    | exact rowFactor6353
    | exact rowFactor8963
    | exact rowFactor9539
    | exact rowFactor10133
private lemma boundQ (k : ℕ) : |cm131Quintic.coeff k| ≤ 2^110 := by
  by_cases h : 5<k
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (show cm131Quintic.natDegree≤5 by unfold cm131Quintic; compute_degree!) h)]; norm_num
  · interval_cases k <;> norm_num [cm131Quintic,coeff_X_pow,coeff_X,coeff_C]
set_option maxHeartbeats 2000000 in
-- Combine the fixed coprime moduli to obtain a signed difference divisor.
private lemma crtInteger (x y : ℤ) (hx : |x| ≤ 2 ^ 110) (hy : |y| ≤ 2 ^ 110)
    (d0 : (53 : ℤ) ∣ y - x)
    (d1 : (89 : ℤ) ∣ y - x)
    (d2 : (683 : ℤ) ∣ y - x)
    (d3 : (1223 : ℤ) ∣ y - x)
    (d4 : (1439 : ℤ) ∣ y - x)
    (d5 : (2789 : ℤ) ∣ y - x)
    (d6 : (5003 : ℤ) ∣ y - x)
    (d7 : (6353 : ℤ) ∣ y - x)
    (d8 : (8963 : ℤ) ∣ y - x)
    (d9 : (9539 : ℤ) ∣ y - x)
    (d10 : (10133 : ℤ) ∣ y - x)
    : x=y := by
  have m1 : (4717:ℤ) ∣ y-x :=
    (show IsCoprime (53:ℤ) 89 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (d0) d1
  have m2 : (3221711:ℤ) ∣ y-x :=
    (show IsCoprime (4717:ℤ) 683 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m1) d2
  have m3 : (3940152553:ℤ) ∣ y-x :=
    (show IsCoprime (3221711:ℤ) 1223 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m2) d3
  have m4 : (5669879523767:ℤ) ∣ y-x :=
    (show IsCoprime (3940152553:ℤ) 1439 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m3) d4
  have m5 : (15813293991786163:ℤ) ∣ y-x :=
    (show IsCoprime (5669879523767:ℤ) 2789 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m4) d5
  have m6 : (79113909840906173489:ℤ) ∣ y-x :=
    (show IsCoprime (15813293991786163:ℤ) 5003 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m5) d6
  have m7 : (502610669219276920175617:ℤ) ∣ y-x :=
    (show IsCoprime (79113909840906173489:ℤ) 6353 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m6) d7
  have m8 : (4504899428212379035534055171:ℤ) ∣ y-x :=
    (show IsCoprime (502610669219276920175617:ℤ) 8963 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m7) d8
  have m9 : (42972235645717883619959352276169:ℤ) ∣ y-x :=
    (show IsCoprime (4504899428212379035534055171:ℤ) 9539 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m8) d9
  have m10 : (435437663798059314721048116614420477:ℤ) ∣ y-x :=
    (show IsCoprime (42972235645717883619959352276169:ℤ) 10133 by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide +kernel).mul_dvd (m9) d10
  clear d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 m1 m2 m3 m4 m5 m6 m7 m8 m9
  have h := abs_le.mp hx; have z := abs_le.mp hy
  obtain ⟨t,e⟩ := m10; omega
private lemma uniqueQ (F : ℤ[X]) (bound : ∀ k, |F.coeff k| ≤ 2 ^ 110)
    (red : ∀ i, F.map (Int.castRingHom (ZMod (cm131Rows i).p)) = cm131Factors (cm131Rows i)) :
    F=cm131Quintic := by
  ext k
  have d (i : Fin 11) : ((cm131Rows i).p:ℤ) ∣ cm131Quintic.coeff k-F.coeff k := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
    simpa only [coeff_map,Int.coe_castRingHom] using
      congrArg (fun f : (ZMod (cm131Rows i).p)[X] ↦ f.coeff k) ((red i).trans (factorRows i).symm)
  exact crtInteger _ _ (bound k) (boundQ k)
    (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 10)

private lemma rowTrace53 (k : Fin 5) : cm131TraceCheck 53 9 ((cm131Rows 0).j k) := by
  fin_cases k <;> first
    | exact trace53_4
    | exact trace53_38
    | exact trace53_26
    | exact trace53_15
    | exact trace53_48
private lemma rowTrace89 (k : Fin 5) : cm131TraceCheck 89 15 ((cm131Rows 1).j k) := by
  fin_cases k <;> first
    | exact trace89_12
    | exact trace89_16
    | exact trace89_19
    | exact trace89_33
    | exact trace89_32
private lemma rowTrace683 (k : Fin 5) : cm131TraceCheck 683 51 ((cm131Rows 2).j k) := by
  fin_cases k <;> first
    | exact trace683_229
    | exact trace683_449
    | exact trace683_233
    | exact trace683_610
    | exact trace683_661
private lemma rowTrace1223 (k : Fin 5) : cm131TraceCheck 1223 69 ((cm131Rows 3).j k) := by
  fin_cases k <;> first
    | exact trace1223_206
    | exact trace1223_868
    | exact trace1223_295
    | exact trace1223_1190
    | exact trace1223_998
private lemma rowTrace1439 (k : Fin 5) : cm131TraceCheck 1439 75 ((cm131Rows 4).j k) := by
  fin_cases k <;> first
    | exact trace1439_384
    | exact trace1439_738
    | exact trace1439_481
    | exact trace1439_402
    | exact trace1439_1429
private lemma rowTrace2789 (k : Fin 5) : cm131TraceCheck 2789 105 ((cm131Rows 5).j k) := by
  fin_cases k <;> first
    | exact trace2789_524
    | exact trace2789_737
    | exact trace2789_2353
    | exact trace2789_2257
    | exact trace2789_1698
private lemma rowTrace5003 (k : Fin 5) : cm131TraceCheck 5003 141 ((cm131Rows 6).j k) := by
  fin_cases k <;> first
    | exact trace5003_445
    | exact trace5003_506
    | exact trace5003_1609
    | exact trace5003_4890
    | exact trace5003_1948
private lemma rowTrace6353 (k : Fin 5) : cm131TraceCheck 6353 159 ((cm131Rows 7).j k) := by
  fin_cases k <;> first
    | exact trace6353_1010
    | exact trace6353_2607
    | exact trace6353_1439
    | exact trace6353_1857
    | exact trace6353_3026
private lemma rowTrace8963 (k : Fin 5) : cm131TraceCheck 8963 189 ((cm131Rows 8).j k) := by
  fin_cases k <;> first
    | exact trace8963_2929
    | exact trace8963_3261
    | exact trace8963_6212
    | exact trace8963_5706
    | exact trace8963_3979
private lemma rowTrace9539 (k : Fin 5) : cm131TraceCheck 9539 195 ((cm131Rows 9).j k) := by
  fin_cases k <;> first
    | exact trace9539_1397
    | exact trace9539_3411
    | exact trace9539_8273
    | exact trace9539_7673
    | exact trace9539_8190
private lemma rowTrace10133 (k : Fin 5) : cm131TraceCheck 10133 201 ((cm131Rows 10).j k) := by
  fin_cases k <;> first
    | exact trace10133_17
    | exact trace10133_6189
    | exact trace10133_2658
    | exact trace10133_2622
    | exact trace10133_6316
/-- **The discriminant minus 131 quintic from eleven prime reductions.**
Let $H=X^5+4130485792112640X^4-671177121829224448000X^3$
$+107205484283838454093053952X^2-60354680538951673475558801408X$
$+144530638394690224075155326369792$. For each of the eleven primes
$p=53,89,683,1223,1439,2789,5003,6353,8963,9539,10133$, which satisfy $4p=t^2+131$, $H$ splits
modulo $p$ into five distinct linear factors whose roots are the $j$-invariants of curves with
trace $\pm t$, consecutive roots being linked by $3$-isogenies (Vélu). Every coefficient of $H$
has absolute value at most $2^{110}$, and the product of the primes exceeds $2^{111}$, so $H$ is
the only monic integer quintic with this bound and these reductions. The identification of the
CM reductions with the class polynomial is the lecture's class-field input.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2017, Problem Set 11, Problem 2(d), p. 4, accompanying Lecture 22, §22.4,
<https://math.mit.edu/classes/18.783/2017/ProblemSet11.pdf#page=4>. The class number and bound
are supplied; the residues, kernel witnesses, coefficients and reconstruction are derived. -/
public theorem class_quintic_minus_131_by_centered_crt :
    cm131Quintic.Monic ∧ cm131Quintic.natDegree=5 ∧ (∀ k,|cm131Quintic.coeff k|≤2^110) ∧
    (∀ i : Fin 11,let v := cm131Rows i
      4*v.p=v.t^2+131 ∧ v.p.Prime ∧ Function.Injective v.j ∧
      cm131Quintic.map (Int.castRingHom (ZMod v.p))=cm131Factors v ∧
      ∀ k : Fin 5,cm131TraceCheck v.p v.t (v.j k) ∧
        ∃ x,cm131Velu v.p (v.j k) (v.j (k+1)) x) ∧
    ∀ F : ℤ[X], (∀ k,|F.coeff k|≤2^110) →
      (∀ i,F.map (Int.castRingHom (ZMod (cm131Rows i).p))=cm131Factors (cm131Rows i)) →
      F=cm131Quintic := by
  refine ⟨by unfold cm131Quintic; monicity!, ?_, boundQ, ?_, uniqueQ⟩
  · unfold cm131Quintic; compute_degree!
  intro i; dsimp only
  have primes (i : Fin 11) : (cm131Rows i).p.Prime := by fin_cases i <;> norm_num [cm131Rows]
  have n : ∀ i : Fin 11,4*(cm131Rows i).p=(cm131Rows i).t^2+131 ∧
      ∀ k l, (cm131Rows i).j k=(cm131Rows i).j l → k=l := by decide +kernel
  refine ⟨(n i).1,primes i,fun _ _ e ↦ (n i).2 _ _ e,factorRows i,?_⟩
  intro k; constructor
  · fin_cases i
    · exact rowTrace53 k
    · exact rowTrace89 k
    · exact rowTrace683 k
    · exact rowTrace1223 k
    · exact rowTrace1439 k
    · exact rowTrace2789 k
    · exact rowTrace5003 k
    · exact rowTrace6353 k
    · exact rowTrace8963 k
    · exact rowTrace9539 k
    · exact rowTrace10133 k
  · exact ⟨kernels i k,(by unfold cm131Velu; decide +kernel : ∀ (i : Fin 11) (k : Fin 5),
      cm131Velu (cm131Rows i).p ((cm131Rows i).j k) ((cm131Rows i).j (k+1)) (kernels i k)) i k⟩

end MetaMathlibExt
