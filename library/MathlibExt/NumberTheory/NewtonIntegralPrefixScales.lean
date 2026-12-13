/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Preperiodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NewtonScales
open Function Polynomial

/-- For B ≠ 0, the conjugate of f 1 (the Newton map) under multiplication by B, with division
totalised. -/
@[expose] public def f (B z : ℚ) := (z^2+B^2)/(2*z)
/-- The fractional linear coordinate w taking the Newton map f 1 to squaring:
w (f 1 z) = (w z)² for z ≠ 0, 1. At z = 0 the totalised values are −1 and 1. -/
@[expose] public def w (z : ℚ) := (z+1)/(z-1)
/-- The double exponential on the orbit of 2 under squaring. -/
@[expose] public def t (n : ℕ) := 2^(2^n)
/-- The exact denominator at index n for the unscaled orbit. -/
@[expose] public def b (n : ℕ) := t n-1
private lemma gt (n : ℕ) : 1<t n := Nat.one_lt_pow (by positivity) (by decide)
private lemma tstep (n : ℕ) : t (n+1)=t n*t n := by
  unfold t; rw [pow_succ (2:ℕ) n,mul_two,pow_add]
private lemma plus (n : ℕ) : b n+1=t n := Nat.sub_add_cancel (gt n).le
private lemma step (n : ℕ) : b (n+1)=b n*(t n+1) := by
  have h := plus (n+1); rw [tstep,←plus n] at h; rw [←plus n]; nlinarith
private lemma increasing : StrictMono b := strictMono_nat_of_lt_succ fun n => by
  rw [step]; have pos : 0<b n := by have h := gt n; unfold b; omega
  have h := gt n; nlinarith
private lemma divides (i j : ℕ) (h : i ≤ j) : b i ∣ b j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact ih.trans (step j ▸ dvd_mul_right _ _)
private lemma coprime (n : ℕ) : (b n).Coprime (t n+1) := by
  have even : 2∣t n := dvd_pow_self _ (by positivity : 2^n≠0)
  have e := plus n; let g := Nat.gcd (b n) (t n+1)
  have v : g∣2 := by
    have z := Nat.dvd_sub (Nat.gcd_dvd_right (b n) (t n+1)) (Nat.gcd_dvd_left (b n) (t n+1))
    convert z using 1; omega
  rcases (Nat.dvd_prime Nat.prime_two).mp v with eq|eq
  · exact eq
  · have d : 2∣b n := eq ▸ Nat.gcd_dvd_left _ _; omega
private lemma orbit (B : ℕ) (hb : 0 < B) (n : ℕ) :
    (f B)^[n] (3*B)=B*((t n:ℚ)+1)/(b n:ℚ) := by
  induction n with
  | zero => norm_num [t,b]; ring
  | succ n ih =>
    rw [iterate_succ_apply',ih,step,tstep]; push_cast
    have e : (b n:ℚ)+1=(t n:ℚ) := by exact_mod_cast plus n
    have bt : (0:ℚ)<b n := by exact_mod_cast (show 0<b n by have h := gt n; unfold b; omega)
    have nz : (B:ℚ)≠0 := by exact_mod_cast hb.ne'
    have nt : (t n:ℚ)+1≠0 := by positivity
    unfold f; field_simp [nz,bt.ne',nt]; rw [←e]; ring
/-- The indices of integral terms, starting at the index zero. -/
public def integralAt (B n : ℕ) := ∃ z : ℤ,(f B)^[n] (3*B)=(z:ℚ)
private lemma intIff (B : ℕ) (hb : 0 < B) (n : ℕ) : integralAt B n ↔ b n ∣ B := by
  unfold integralAt; rw [orbit B hb n]; have bp : (b n:ℚ)≠0 := by
    have h : 0<b n := by have e := gt n; unfold b; omega
    exact_mod_cast h.ne'
  constructor
  · rintro ⟨z,e⟩; have eq : (B:ℤ)*(t n+1)=z*(b n:ℤ) := by exact_mod_cast (div_eq_iff bp).mp e
    have d : (b n:ℤ)∣(B:ℤ)*(t n+1) := ⟨z,by rw [eq,mul_comm]⟩
    exact (coprime n).dvd_of_dvd_mul_right (by exact_mod_cast d)
  · rintro ⟨k,e⟩; refine ⟨k*(t n+1:ℕ),?_⟩; rw [e]; push_cast; field_simp
private lemma antitone (B : ℕ) (hB : 0 < B) : StrictAnti fun n => (f B)^[n] (3 * B) := by
  apply strictAnti_nat_of_succ_lt; intro n; rw [orbit B hB,orbit B hB,step,tstep]; push_cast
  have e : (b n:ℚ)+1=(t n:ℚ) := by exact_mod_cast plus n
  have bp : (0:ℚ)<b n := by exact_mod_cast (show 0<b n by have h := gt n; unfold b; omega)
  have bg : (0:ℚ)<B := by exact_mod_cast hB
  rw [div_lt_div_iff₀ (by positivity) bp,←e]
  nlinarith [mul_pos bg bp,mul_pos bg (sq_pos_of_pos bp)]
private lemma prefixCount (B N : ℕ) (hb : 0 < B) (hn : 0 < N) :
    N≤Nat.card {n // integralAt B n} ↔ b (N-1)∣B := by
  classical
  have pos (n : ℕ) : 0<b n := by have h := gt n; unfold b; omega
  have size (n : ℕ) : n≤b n := increasing.id_le n
  let I := Finset.Icc 0 B |>.filter fun n => integralAt B n
  have mem (n : ℕ) : n∈I ↔ integralAt B n := by
    simp only [I,Finset.mem_filter,Finset.mem_Icc,zero_le,true_and,and_iff_right_iff_imp]
    exact fun h => (size n).trans (Nat.le_of_dvd hb ((intIff _ hb _).mp h))
  have card : Nat.card {n // integralAt B n}=I.card := by
    rw [←Nat.card_congr (Equiv.subtypeEquivRight mem),Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [card]; constructor
  · intro le; by_contra notD
    have sub : I⊆Finset.range (N-1) := by
      intro n h; rw [Finset.mem_range]; by_contra! big
      exact notD ((divides _ n big).trans ((intIff _ hb _).mp ((mem _).mp h)))
    have bd := Finset.card_le_card sub; rw [Finset.card_range] at bd; omega
  · intro d; rw [←Finset.card_range N]; apply Finset.card_le_card; intro n h
    exact (mem n).mpr ((intIff _ hb _).mpr ((divides n (N-1) (by
      have r := Finset.mem_range.mp h; omega)).trans d))
private lemma optimal (n : ℕ) : Nat.card {i // integralAt (b n) i}=n+1 ∧
    IsLeast {B : ℕ | 0<B ∧ n+1≤Nat.card {i // integralAt B i}} (b n) := by
  have pos : 0<b n := by have h := gt n; unfold b; omega
  have low := (prefixCount _ _ pos (by omega : 0<n+1)).mpr (dvd_refl (b n))
  have hi : ¬n+2≤Nat.card {i // integralAt (b n) i} := by
    intro k; have d := (prefixCount _ _ pos (by omega : 0<n+2)).mp k
    rw [show n+2-1=n+1 by omega] at d
    exact (not_le_of_gt (increasing (Nat.lt_succ_self n))) (Nat.le_of_dvd pos d)
  exact ⟨by omega,⟨pos,low⟩,fun B h =>
    Nat.le_of_dvd h.1 ((prefixCount B (n+1) h.1 (by omega)).mp h.2)⟩
private lemma doubleLog (n : ℕ) : Real.log (Real.log (b n+1:ℕ)/Real.log 2)/Real.log 2=n := by
  rw [plus]; simp only [t,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];
  have nz : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  field_simp [nz]; rw [Real.log_pow]; ring
private lemma second (B z : ℚ) (h : z ≠ 0) (hb : B ≠ 0) :
    f B (f B z)=(z^4+6*B^2*z^2+B^4)/(4*z*(z^2+B^2)) := by
  have gt : 0<z^2+B^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  unfold f; field_simp [h,gt.ne']; ring
end NewtonScales
open NewtonScales Function Polynomial

/-- **Exact integral prefixes and least scales in a quadratic Newton orbit.**
For ψ(z)=(z²+1)/(2z), put f(z)=(z²+B²)/(2z) with B a positive integer, and start at 3B.
The coordinate w=(z+1)/(z−1) takes ψ to squaring, and w(3)=2. Put tₙ=2^(2ⁿ) and bₙ=tₙ−1.
Then fⁿ(3B)=B(tₙ+1)/bₙ. The sequence strictly decreases, so it is wandering.
The two odd integers tₙ+1 and bₙ are coprime. Hence the nth term is integral precisely when
bₙ divides B, and bₙ₊₁=bₙ(tₙ+1). The integral terms form an initial segment. For N≥1 its
length is at least N exactly when bₙ divides B for n=N−1. The least such B is bₙ, and then
there are exactly N integral terms and log(log(B+1)/log 2)/log 2=N−1.
For B=255 the integral terms are 765,425,289,257; the fifth is not integral.
The second iterate (z⁴+6B²z²+B⁴)/(4z(z²+B²)) has a genuine finite pole at zero.

Source: J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School 2010,
[§7.2, Proposition 31 and Exercise Q, p. 27](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=27).
The least scale and exact prefix length are derived for this Newton map. -/
public theorem exact_integral_prefixes_and_least_scales_in_a_quadratic_newton_orbit :
    w 3=2 ∧ (∀ z : ℚ,z≠0 → z≠1 → w (f 1 z)=w z^2) ∧
    (∀ n : ℕ,(b n).Coprime (t n+1) ∧ b (n+1)=b n*(t n+1)) ∧
    (∀ B : ℕ,0<B → (StrictAnti fun n => (f B)^[n] (3*B)) ∧ ¬IsPreperiodicPt (f B) (3*B) ∧
      (∀ n,(f B)^[n] (3*B)=B*((t n:ℚ)+1)/(b n:ℚ)) ∧
      (∀ n,integralAt B n ↔ b n∣B) ∧
      (∀ N,0<N → (N≤Nat.card {i // integralAt B i} ↔ b (N-1)∣B))) ∧
    (∀ n,Nat.card {i // integralAt (b n) i}=n+1 ∧
      IsLeast {B : ℕ | 0<B ∧ n+1≤Nat.card {i // integralAt B i}} (b n) ∧
      Real.log (Real.log (b n+1:ℕ)/Real.log 2)/Real.log 2=n) ∧
    (∀ B z : ℚ,z≠0 → B≠0 → f B (f B z)=(z^4+6*B^2*z^2+B^4)/(4*z*(z^2+B^2))) ∧
    (∀ B : ℚ,B≠0 → ¬∃ p : ℚ[X],p*(4*X*(X^2+C B^2))=X^4+6*C B^2*X^2+C B^4) ∧
    (![ (f 255)^[0] (3*255),(f 255)^[1] (3*255),(f 255)^[2] (3*255),
      (f 255)^[3] (3*255) ] : Fin 4 → ℚ)=![765,425,289,257] ∧ ¬integralAt 255 4 := by
  refine ⟨by decide +kernel,?_,fun n => ⟨coprime n,step n⟩,?_,
    fun n => ⟨(optimal n).1,(optimal n).2,doubleLog n⟩,second,?_,?_,?_⟩
  · intro z nz ne; have d : z-1≠0 := sub_ne_zero.mpr ne
    have s : z^2+1-2*z≠0 := by convert pow_ne_zero 2 d using 1; ring
    have fn : f 1 z-1≠0 := by
      unfold f; intro h; apply s; field_simp [nz] at h; linear_combination h
    unfold w; rw [div_eq_iff fn]; unfold f; field_simp [nz,d]; ring
  · intro B hb; refine ⟨antitone B hb,?_,orbit B hb,intIff B hb,fun N => prefixCount B N hb⟩
    rw [isPreperiodicPt_iff_exists_eq_iterate]; rintro ⟨m,n,lt,e⟩
    exact lt.ne ((antitone B hb).injective e)
  · rintro B hb ⟨p,h⟩
    have e := congrArg (Polynomial.eval (0:ℚ)) h; simp [eval_ofNat] at e
    exact (pow_ne_zero 4 hb) e.symm
  · funext i; fin_cases i <;> decide +kernel
  · rw [intIff 255 (by decide)]; decide +kernel
end MetaMathlibExt
