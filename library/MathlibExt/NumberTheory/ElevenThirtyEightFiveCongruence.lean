/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenThirtyEight
open WeierstrassCurve WeierstrassCurve.Affine Finset
/-- The integral models at conductors 11 and 38, in that order. -/
@[expose] public def W (b : Bool) : WeierstrassCurve ℤ :=
  if b then ⟨-1,-2,-2,0,0⟩ else ⟨0,-1,1,0,0⟩
private abbrev EQ (b : Bool) := ((W b)⁄ℚ).Point
private abbrev Ep (b : Bool) (p : ℕ) [Fact p.Prime] := ((W b)⁄(ZMod p)).Point
private lemma disc (b : Bool) : (W b).Δ=if b then -608 else -11 := by cases b <;> decide +kernel
private lemma nonsing (b : Bool) : ((W b)⁄ℚ).Nonsingular 0 0 := by
  let el : ((W b)⁄ℚ).IsElliptic := by
    apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr; cases b <;> decide +kernel
  rw [←Affine.equation_iff_nonsingular,equation_iff]; cases b <;> norm_num [W]
/-- The rational point (0,0) on either integral model. -/
public noncomputable def P (b : Bool) : ((W b)⁄ℚ).Point := .some 0 0 (nonsing b)
private lemma orderP (b : Bool) : addOrderOf (P b)=5 := by
  apply (addOrderOf_eq_iff (by decide : 0<5)).mpr; constructor
  · cases b <;> decide +kernel
  · intro n hn pos; interval_cases n <;> cases b <;> decide +kernel
private lemma fiveDvd (b : Bool) (p : ℕ) [Fact p.Prime] (nd : ¬(p:ℤ) ∣ (W b).Δ) (ne : p ≠ 5) :
    5∣Nat.card (Ep b p) := by
  have co : p.Coprime 5 := (Nat.coprime_primes Fact.out (by decide)).mpr ne
  let T := Submodule.torsionBy ℤ (EQ b) (5:ℤ)
  let v : T := ⟨P b,by rw [Submodule.mem_torsionBy_iff,show (5:ℤ)=(5:ℕ) by rfl,natCast_zsmul,
    ←orderP b,addOrderOf_nsmul_eq_zero]⟩
  let red := (Submodule.torsionBy ℤ (Ep b p) (5:ℤ)).subtype.toAddMonoidHom.comp
    ((W b).reduceRationalTorsion p nd co)
  have inj : Function.Injective red := Subtype.val_injective.comp
    ((W b).reduceRationalTorsion_injective p nd co)
  have k := addOrderOf_dvd_natCard (red v)
  have z := addOrderOf_nsmul_eq_zero (red v)
  rw [←map_nsmul,←map_zero red] at z
  have t := congrArg Subtype.val (inj z)
  change addOrderOf (red v) • P b=0 at t
  have d := addOrderOf_dvd_of_nsmul_eq_zero t
  rw [orderP] at d; exact d.trans k
private def good (b : Bool) (p : ℕ) := if b then p≠2 ∧ p≠19 else p≠11
private def eqn (b : Bool) {p : ℕ} (v : ZMod p × ZMod p) : Prop := if b then
  v.2^2+2*v.1^2=v.1^3+v.1*v.2+2*v.2 else v.2^2+v.2+v.1^2=v.1^3
private instance deqn (b : Bool) (p : ℕ) (v : ZMod p × ZMod p) : Decidable (eqn b v) := by
  unfold eqn; split <;> infer_instance
/-- Point-count expression, p minus the number of affine solutions. For prime p it is the
local trace: p + 1 minus the count of all affine solutions and the point at infinity. -/
public def tr (b : Bool) (p : ℕ) [NeZero p] : ℤ := (p:ℤ) -
  Fintype.card {v : ZMod p × ZMod p // eqn b v}
private lemma card (b : Bool) (p : ℕ) [Fact p.Prime] (nd : ¬(p:ℤ)∣(W b).Δ) :
    (Nat.card (Ep b p):ℤ)=p+1-tr b p := by
  let el : ((W b)⁄(ZMod p)).IsElliptic := by
    rw [isElliptic_iff]; change IsUnit (((W b).map (Int.castRingHom (ZMod p))).Δ)
    rw [map_Δ,isUnit_iff_ne_zero]; exact fun z => nd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one, Nat.cast_add, Nat.cast_one, tr]
  have e : Nat.card {v : ZMod p × ZMod p // (((W b)⁄(ZMod p)).Equation v.1 v.2)}=
      Fintype.card {v : ZMod p × ZMod p // eqn b v} := by
    rw [← Nat.card_eq_fintype_card]; apply Nat.card_congr; apply Equiv.subtypeEquivRight
    intro v; rw [equation_iff]
    cases b <;> simp only [W,eqn,Bool.false_eq_true,ite_false,ite_true,baseChange_a₁,
      algebraMap_int_eq,eq_intCast,baseChange_a₃,baseChange_a₂,baseChange_a₄,baseChange_a₆,
      Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one,zero_mul,add_zero] <;>
      constructor <;> intro h <;> linear_combination h
  rw [e]; ring
private lemma fiveTrace (b : Bool) : (tr b 5 : ZMod 5) = (5:ℕ)+1 := by cases b <;> decide +kernel
private lemma commonTrace (b : Bool) (p : ℕ) [hp : Fact p.Prime] (h : good b p) :
    (tr b p : ZMod 5)=p+1 := by
  by_cases special : p=5
  · subst p; exact fiveTrace b
  have nd : ¬(p:ℤ)∣(W b).Δ := by
    rw [disc]; cases b <;> simp only [good] at h <;> norm_num <;> intro dv
    · exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 11)).mp
      (by exact_mod_cast dv))
    · have d : p∣2^5*19 := by exact_mod_cast dv
      rcases hp.out.dvd_mul.mp d with a|a
      · exact h.1 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow a))
      · exact h.2 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp a)
  have eq := card b p nd; have v := fiveDvd b p nd special
  have z : ((Nat.card (Ep b p):ℕ):ZMod 5)=0 := (ZMod.natCast_eq_zero_iff ..).mpr v
  have E := congrArg (fun x : ℤ => (x:ZMod 5)) eq; push_cast at E; linear_combination E-z

/-- For d>0, the coefficient of f(q)−c f(qᵈ) at n. -/
public def stab {K : Type*} [Ring K] (d : ℕ) (c : K) (f : ℕ → K) (n : ℕ) :=
  f n - c*(if d∣n then f (n/d) else 0)
private def mult {K : Type*} [CommRing K] (f : ℕ → K) :=
  ∀ a b : ℕ,a.Coprime b → f (a*b)=f a*f b
private lemma preserve {K : Type*} [CommRing K] {p : ℕ} (hp : p.Prime) (c : K)
    {f : ℕ → K} (hf : mult f) : mult (stab p c f) := by
  intro a b cop; unfold stab; rw [hf a b cop]
  by_cases d : p∣a
  · have nb : ¬p∣b := fun db => hp.not_dvd_one (cop ▸ Nat.dvd_gcd d db)
    have cp := cop.of_dvd_left (Nat.div_dvd_of_dvd d)
    rw [ite_eq_left (dvd_mul_of_dvd_left d b),ite_eq_left d,ite_eq_right nb,
      show a*b/p=(a/p)*b by rw [Nat.mul_comm a b,Nat.mul_div_assoc _ d,Nat.mul_comm],
        hf _ _ cp]; ring
  · by_cases b' : p∣b
    · have cp := cop.of_dvd_right (Nat.div_dvd_of_dvd b')
      rw [ite_eq_left (dvd_mul_of_dvd_right b' a),ite_eq_right d,ite_eq_left b',
        Nat.mul_div_assoc _ b',hf _ _ cp]; ring
    · rw [ite_eq_right (fun dv => (hp.dvd_mul.mp dv).elim d b'),ite_eq_right d,ite_eq_right b']
      ring
private lemma off {K : Type*} [CommRing K] {p q : ℕ} (hq : q.Prime) (hp : p.Prime) (ne : q ≠ p)
    (c : K) (f : ℕ → K) (n : ℕ) : stab q c f (p ^ n) = f (p ^ n) := by
  have nd : ¬q∣p^n := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
  simp [stab,nd]
private lemma atPow {K : Type*} [CommRing K] {p : ℕ} (hp : p.Prime) (c : K) (f : ℕ → K)
    (n : ℕ) : stab p c f (p^(n+1))=f (p^(n+1))-c*f (p^n) := by
  simp [stab,pow_succ,dvd_mul_left,Nat.mul_div_cancel _ hp.pos]
private lemma firstOrder {K : Type*} [CommRing K] (a e c : K) (f : ℕ → K) (one : f 0 = 1)
    (first : f 1 = a) (rec : ∀ n, f (n + 2) = a * f (n + 1) - e * f n) (matchRoot : c * (a - c) = e)
    (n : ℕ) : f (n+1)-c*f n=(a-c)^(n+1) := by
  induction n with
  | zero => simp [one,first]
  | succ n ih => rw [rec,pow_succ,←ih,←matchRoot]; ring
/-- The unramified Hecke polynomial has constant term p;
at a multiplicative prime it is zero in the recurrence. -/
public def eps (b : Bool) (p : ℕ) : ℤ := if (if b then p=2 ∨ p=19 else p=11) then 0 else p
/-- The normalized multiplicative Fourier coefficients specified by the elliptic Hecke
  correspondence. -/
public def Euler (b : Bool) (f : ℕ → ℤ) := f 0 = 0 ∧ f 1 = 1 ∧
  (∀ a d : ℕ,a.Coprime d → f (a*d)=f a*f d) ∧
  ∀ (p : ℕ) [Fact p.Prime], f p=tr b p ∧ ∀ n : ℕ,
    f (p^(n+2))=tr b p*f (p^(n+1))-eps b p*f (p^n)
private def U (h : ℕ → ℤ) := stab 19 1 (stab 2 2 h)
private def V (h : ℕ → ℤ) := stab 11 1 h
private def bar (f : ℕ → ℤ) (n : ℕ) : ZMod 5 := f n
private lemma barStab (p : ℕ) (c : ℤ) (f : ℕ → ℤ) : bar (stab p c f) = stab p (c:ZMod 5)
    (bar f) := by
  funext n; unfold bar stab; split_ifs <;> push_cast <;> rfl
private def U' (h : ℕ → ZMod 5) := stab 19 1 (stab 2 2 h)
private def V' (h : ℕ → ZMod 5) := stab 11 1 h
private lemma false2 : tr false 2 = -2 := by decide +kernel
private lemma true2 : tr true 2 = 1 := by decide +kernel
private lemma false11 : tr false 11 = 1 := by decide +kernel
private lemma true11 : tr true 11 = 2 := by decide +kernel
private lemma false19 : tr false 19 = 0 := by decide +kernel
private lemma true19 : tr true 19 = -1 := by decide +kernel
private lemma allCoeffs (h k : ℕ → ℤ) (H : Euler false h) (K : Euler true k) : bar (U h) = bar
    (V k) := by
  let a := bar h; let b := bar k
  have recurrence (f : ℕ→ℤ) (i : Bool) (p : ℕ) [Fact p.Prime] (hyp : Euler i f) (n : ℕ) :
      bar f (p^(n+2))=(tr i p:ZMod 5)*bar f (p^(n+1))-(eps i p:ZMod 5)*bar f (p^n) := by
    simpa only [bar,Int.cast_sub,Int.cast_mul] using congrArg (fun x : ℤ => (x:ZMod 5))
      ((hyp.2.2.2 p).2 n)
  have a1 : a 1=1 := by simp [a,bar,H.2.1]
  have b1 : b 1=1 := by simp [b,bar,K.2.1]
  have ap (p : ℕ) [Fact p.Prime] : a p=(tr false p:ZMod 5) := congrArg (fun x : ℤ =>
    (x:ZMod 5)) (H.2.2.2 p).1
  have bp (p : ℕ) [Fact p.Prime] : b p=(tr true p:ZMod 5) := congrArg (fun x : ℤ =>
    (x:ZMod 5)) (K.2.2.2 p).1
  have mu (f : ℕ→ℤ) (m : mult f) : mult (bar f) := by intro x y co; simp [bar,m x y co]
  have hu := preserve (by decide : Nat.Prime 19) 1 (preserve Nat.prime_two 2 (mu _ H.2.2.1))
  have hv := preserve (by decide : Nat.Prime 11) 1 (mu _ K.2.2.1)
  have base : U' a 1=V' b 1 := by simp [U',V',stab,a1,b1]
  have same (p : ℕ) (hp : p.Prime) (n : ℕ) : U' a (p^n)=V' b (p^n) := by
    let ip : Fact p.Prime := ⟨hp⟩
    rcases n with _|n
    · simpa using base
    have matchA (c : ZMod 5) (ww : c*((tr false p:ZMod 5)-c)=(eps false p:ZMod 5)) : a
      (p^(n+1))-c*a (p^n)=((tr false p:ZMod 5)-c)^(n+1) :=
      firstOrder (tr false p:ZMod 5) (eps false p:ZMod 5) c (fun j => a (p^j))
        (by simpa using a1) (by simpa using ap p) (recurrence h false p H) ww n
    have matchB (c : ZMod 5) (ww : c*((tr true p:ZMod 5)-c)=(eps true p:ZMod 5)) : b
      (p^(n+1))-c*b (p^n)=((tr true p:ZMod 5)-c)^(n+1) :=
      firstOrder (tr true p:ZMod 5) (eps true p:ZMod 5) c (fun j => b (p^j))
        (by simpa using b1) (by simpa using bp p) (recurrence k true p K) ww n
    unfold U' V'; by_cases t : p=2
    · subst p
      rw [off (q:=19) (by decide) hp (by decide),off (q:=11) (by decide) hp (by decide),atPow hp]
      rw [matchA 2 (by rw [false2]; decide +kernel),←sub_zero (b (2^(n+1))),←zero_mul (b
        (2^n)),matchB 0 (by rw [true2]; decide +kernel)]
      exact congrArg (fun x : ZMod 5 => x^(n+1)) (by rw [false2,true2]; decide +kernel)
    by_cases t' : p=19
    · subst p
      rw [atPow hp,off Nat.prime_two hp (by decide),off Nat.prime_two hp (by decide),off
        (by decide) hp (by decide)]
      rw [matchA 1 (by rw [false19]; decide +kernel),←sub_zero (b (19^(n+1))),←zero_mul (b
        (19^n)),matchB 0 (by rw [true19]; decide +kernel)]
      exact congrArg (fun x : ZMod 5 => x^(n+1)) (by rw [false19,true19]; decide +kernel)
    by_cases t'' : p=11
    · subst p; rw [off (by decide) hp (by decide),off Nat.prime_two hp (by decide),atPow hp]
      rw [matchB 1 (by rw [true11]; decide +kernel),←sub_zero (a (11^(n+1))),←zero_mul (a
        (11^n)),matchA 0 (by rw [false11]; decide +kernel)]
      exact congrArg (fun x : ZMod 5 => x^(n+1)) (by rw [false11,true11]; decide +kernel)
    rw [off (by decide) hp (Ne.symm t'),off Nat.prime_two hp (Ne.symm t),off (by decide) hp
      (Ne.symm t'')]
    have trEq := (commonTrace false p t'').trans (commonTrace true p ⟨t,t'⟩).symm
    have epsEq : eps false p=eps true p := by simp [eps,t,t',t'']
    have all (m : ℕ) : a (p^m)=b (p^m) := by
      induction m using Nat.twoStepInduction with
      | zero => simpa using a1.trans b1.symm
      | one => simpa using (ap p).trans (trEq.trans (bp p).symm)
      | more m i j =>
        dsimp only [a,b] at i j
        rw [show a (p^(m+2))=_ from recurrence _ _ _ H m,show b (p^(m+2))=_ from recurrence _ _
        _ K m,trEq,epsEq,i,j]
    exact all _
  funext n; change bar (stab 19 1 (stab 2 2 h)) n=bar (stab 11 1 k) n
  simp only [barStab,Int.cast_one,Int.cast_ofNat]; change U' a n=V' b n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [U',V',stab,a,b,bar,H.1,K.1]
  | prime_pow p n hp => exact same p hp n
  | coprime x y _ _ cop hx hy => exact (hu x y cop).trans ((congrArg₂ (·*·) hx hy).trans
      (hv x y cop).symm)

private def eqVal {K : Type*} [Ring K] (b : Bool) (x y : K) := if b then
  y^2-x*y-2*y-x^3+2*x^2 else y^2+y-x^3+x^2
private lemma fibers : (∀ x y : ZMod 2,eqVal true x y=y*(y+x)-x^3) ∧
    (∀ x y : ZMod 11,eqVal false (8+x) (5+y)=(y-x)*(y+x)-x^3) ∧
    (∀ x y : ZMod 19,eqVal true (10+x) (6+y)=y^2-x*y-9*x^2-x^3) ∧
    (∀ x y : ZMod 19,y^2-x*y-9*x^2=0 → x=0 ∧ y=0) := by decide +kernel
private lemma sharp (h k : ℕ → ℤ) (H : Euler false h) (K : Euler true k) : U h 2 - V k 2 = -5 := by
  have i2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ah := (H.2.2.2 2).1.trans false2; have ak := (K.2.2.2 2).1.trans true2
  norm_num [U,V,stab,H.2.1,K.2.1,ah,ak]
end ElevenThirtyEight
open ElevenThirtyEight

/-- **A sharp mod-five congruence between forms of levels eleven and thirty-eight.**
Let h be the normalized form of y²+y=x³−x² and k that of y²−xy−2y=x³−2x². Their
discriminants are −11 and −608=−2⁵·19. Both curves have a rational point of order five
at (0,0). In the second curve the tangent forms at 2 and 19 are y(y+x) and y²−xy−9x²,
split and nonsplit respectively. In the first curve the tangent at 11 is (y−x)(y+x).
All bad fibers are multiplicative, with conductors 11 and 38 by the semistable conductor
formula. Modularity and the normalized Hecke recurrences identify the Fourier coefficients
with the multiplicative systems computed from the point counts. No congruence between
the forms is assumed.

Write Vᵈf(q)=f(qᵈ). The two level-418 forms H=(1−2V²)(1−V¹⁹)h and K=(1−V¹¹)k
agree modulo five at every coefficient, and their integral difference has content five:
H₂−K₂=−5. At a prime of good reduction the trace is congruent to p+1 mod 5,
including p=5 where the traces are 1 and −4. At 2,11,19 the stabilized local factors
match with surviving roots 1,1,−1 respectively in 𝔽₅.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§§3–4, pp. 5–8](https://arxiv.org/pdf/math/9503219#page=6) and
[§6, p. 13](https://arxiv.org/pdf/math/9503219#page=13), gives the conductor-eleven
example and the trace interpretation. The level-38 example and congruence are derived here. -/
public theorem a_sharp_mod_five_congruence_between_forms_of_levels_eleven_and_thirty_eight
    (h k : ℕ → ℤ) (H : Euler false h) (K : Euler true k) :
    (W false).Δ= -11 ∧ (W true).Δ= -608 ∧ (W false).c₄=16 ∧ (W true).c₄=1 ∧
    (∀ b,addOrderOf (P b)=5) ∧ tr false 5=1 ∧ tr true 5= -4 ∧
    (∀ (p : ℕ) [Fact p.Prime],p≠2 → p≠11 → p≠19 →
      (tr false p:ZMod 5)=p+1 ∧ (tr true p:ZMod 5)=p+1) ∧
    (∀ n : ℕ,5∣stab 19 1 (stab 2 2 h) n-stab 11 1 k n) ∧
    stab 19 1 (stab 2 2 h) 2-stab 11 1 k 2= -5 := by
  refine ⟨disc false,disc true,by decide +kernel,by decide +kernel,orderP,by decide +kernel,
    by decide +kernel,fun p _ hp q r => ⟨commonTrace false p q,commonTrace true p ⟨hp,r⟩⟩,
    ?_,sharp h k H K⟩
  intro n; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; rw [Int.cast_sub,sub_eq_zero]
  exact congrFun (allCoeffs h k H K) n
end MetaMathlibExt
