/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibility
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FibonacciPrimitive
open Function Finset Mathlib.Tactic.Primality
/-- The Fibonacci step on consecutive values. -/
public def step {K : Type*} [Add K] (z : K × K) := (z.2, z.1 + z.2)
/-- The actual least positive return of the initial Fibonacci pair, or zero in its absence. -/
public noncomputable abbrev period (p : ℕ) :=
  MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibilityWanted.pisanoPeriod p
/-- For prime p, a generating root of the Fibonacci characteristic polynomial. -/
public def IsGen (p : ℕ) (r : ZMod p) := r^2=r+1 ∧ orderOf r=p-1
public noncomputable instance decGen (p : ℕ) (x : ZMod p) : Decidable (IsGen p x) :=
    Classical.propDecidable _
private lemma coord {K : Type*} [Field K] (x : K) (hx : x ^ 2 = x + 1) (n : ℕ) :
    let z := (step (K:=K))^[n] (0,1)
    z.2+(x-1)*z.1=x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := (step (K:=K))^[n] (0,1); change z.2+(x-1)*z.1=x^n at ih
    rw [iterate_succ_apply',pow_succ]; change z.1+z.2+(x-1)*z.2=_
    linear_combination x*ih-z.1*hx
private lemma pairPeriod {K : Type*} [Field K] (r s : K) (ne : r ≠ s) (hr : r ^ 2 = r + 1)
    (hs : s ^ 2 = s + 1) :
    minimalPeriod (step (K:=K)) (0,1)=(orderOf r).lcm (orderOf s) := by
  have iff (n : ℕ) : IsPeriodicPt (step (K:=K)) n (0,1) ↔ r^n=1 ∧ s^n=1 := by
    let z := (step (K:=K))^[n] (0,1); have R := coord r hr n; have S := coord s hs n
    change z.2+(r-1)*z.1=r^n at R; change z.2+(s-1)*z.1=s^n at S
    change z=(0,1) ↔ _; constructor
    · intro h; rw [h] at R S; simpa using And.intro R.symm S.symm
    · rintro ⟨u,v⟩; rw [u] at R; rw [v] at S
      have e : (r-s)*z.1=0 := by linear_combination R-S
      have a := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
      exact Prod.ext a (by rw [a] at R; simpa using R)
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    exact (iff _).mpr ⟨orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left ..),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right ..)⟩
  · have e := (iff _).mp (isPeriodicPt_minimalPeriod (step (K:=K)) (0,1))
    exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one e.1) (orderOf_dvd_of_pow_eq_one e.2)
private lemma signedLcm {p : ℕ} [hp : Fact p.Prime] (odd : Odd p) (r s : ZMod p) (rs : r * s = -1) :
    (orderOf r).lcm (orderOf s)=(orderOf r).lcm 2 := by
  have nr : (-1:ZMod p)≠1 := by
    intro h; have e : (2:ZMod p)=0 := by linear_combination -h
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp e
    rcases (Nat.dvd_prime Nat.prime_two).mp dv with v|v
    · exact hp.out.ne_one v
    · subst p; exact (by decide : ¬Odd 2) odd
  have powiff (k : ℕ) : r^k=1 ∧ s^k=1 ↔ r^k=1 ∧ 2∣k := by
    constructor
    · rintro ⟨a,b⟩; refine ⟨a,even_iff_two_dvd.mp ((neg_one_pow_eq_one_iff_even nr).mp ?_)⟩
      rw [←rs,mul_pow,a,b,one_mul]
    · rintro ⟨a,b⟩; have w := even_iff_two_dvd.mpr b; have e := congrArg (·^k) rs
      rw [mul_pow,a,one_mul,w.neg_one_pow] at e; exact ⟨a,e⟩
  have iff (k : ℕ) : (orderOf r).lcm (orderOf s)∣k ↔ (orderOf r).lcm 2∣k := by
    rw [Nat.lcm_dvd_iff,Nat.lcm_dvd_iff,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one]
    exact powiff k
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)
private lemma dich (a N : ℕ) (h : a.lcm 2 = N) : a = N ∨ (Odd a ∧ 2 * a = N) := by
  rcases Nat.even_or_odd a with even|odd
  · exact Or.inl (by rwa [Nat.lcm_eq_left (even_iff_two_dvd.mp even)] at h)
  · have c : a.Coprime 2 := Nat.coprime_two_right.mpr odd
    exact Or.inr ⟨odd,by simpa [c.lcm_eq_mul,Nat.mul_comm] using h⟩
private lemma splitLaw (p : ℕ) [hp : Fact p.Prime] (odd : Odd p) (r s : ZMod p)
    (hr : r ^ 2 = r + 1) (hs : s ^ 2 = s + 1) (ne : r ≠ s) :
    s=1-r ∧ s= -r⁻¹ ∧ period p=(orderOf r).lcm (orderOf s) ∧
    (period p=p-1 ↔ IsGen p r ∨ IsGen p s) ∧
    (period p=p-1 → (if IsGen p r then 1 else 0)+(if IsGen p s then 1 else 0)=if p%4=1 then 2
      else 1) := by
  have e : (r-s)*(s+r-1)=0 := by linear_combination hr-hs
  have su := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  have prod : r*s= -1 := by linear_combination r*su-hr
  have nr : r≠0 := by intro z; simp [z] at hr
  have ns : s≠0 := by intro z; simp [z] at hs
  have d (x : ZMod p) (nx : x ≠ 0) : orderOf x ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using FiniteField.pow_card_sub_one_eq_one x nx
  have per : period p=(orderOf r).lcm (orderOf s) := pairPeriod r s ne hr hs
  have R := signedLcm odd r s prod; have S := signedLcm odd s r ((mul_comm ..).trans prod)
  rw [Nat.lcm_comm (orderOf s) (orderOf r)] at S
  have poss (v : period p=p-1) : (orderOf r=p-1 ∨ Odd (orderOf r) ∧ 2*orderOf r=p-1) ∧
      (orderOf s=p-1 ∨ Odd (orderOf s) ∧ 2*orderOf s=p-1) := ⟨dich _ _
        ((per.trans R).symm.trans v),dich _ _ ((per.trans S).symm.trans v)⟩
  have one : period p=p-1 ↔ IsGen p r ∨ IsGen p s := by
    constructor
    · intro v; rcases poss v with ⟨h|⟨u,h⟩,j|⟨w,j⟩⟩
      · exact Or.inl ⟨hr,h⟩
      · exact Or.inl ⟨hr,h⟩
      · exact Or.inr ⟨hs,j⟩
      · have same : orderOf r=orderOf s := by omega
        rw [per,same,Nat.lcm_self] at v; have pos := hp.out.one_lt; omega
    · rintro (⟨_,v⟩|⟨_,v⟩)
      · rw [per,v,Nat.lcm_eq_left (d s ns)]
      · rw [per,v,Nat.lcm_eq_right (d r nr)]
  refine ⟨by linear_combination su,by field_simp [nr]; linear_combination prod,per,one,?_⟩
  intro v; by_cases four : p%4=1
  · have force (k : ℕ) (H : k=p-1 ∨ Odd k ∧ 2*k=p-1) : k=p-1 := by
      rcases H with o|⟨⟨j,jh⟩,jh'⟩
      · exact o
      · omega
    have gr : IsGen p r := ⟨hr,force _ (poss v).1⟩
    have gs : IsGen p s := ⟨hs,force _ (poss v).2⟩
    rw [ite_eq_left gr,ite_eq_left gs,ite_eq_left four]
  · have oddHalf : Odd ((p-1)/2) := by rw [Nat.odd_iff]; obtain ⟨k,e⟩ := odd; omega
    have notBoth : ¬(orderOf r=p-1 ∧ orderOf s=p-1) := by
      rintro ⟨ro,so⟩; let m := (p-1)/2; have hm : 2*m=p-1 := by
        obtain ⟨k,h⟩ := odd; dsimp [m]; omega
      have minus (x : ZMod p) (o : orderOf x=p-1) : x^m= -1 := by
        have e : (x^m)^2=1 := by rw [←pow_mul,Nat.mul_comm,hm,←o,pow_orderOf_eq_one]
        apply (sq_eq_one_iff.mp e).resolve_left; intro e; have dv := orderOf_dvd_of_pow_eq_one e
        rw [o] at dv; have q := hp.out.one_lt
        have le := Nat.le_of_dvd (by dsimp [m]; omega : 0<m) dv; omega
      have e := congrArg (·^m) prod; rw [mul_pow,minus r ro,minus s so,oddHalf.neg_one_pow] at e
      have z : (2:ZMod p)=0 := by linear_combination e
      have dv := (ZMod.natCast_eq_zero_iff 2 p).mp z
      rcases (Nat.dvd_prime Nat.prime_two).mp dv with bad|two
      · exact hp.out.ne_one bad
      · subst p; exact (by decide : ¬ Odd 2) odd
    rw [ite_eq_right four]
    by_cases gr : IsGen p r
    · have gs : ¬IsGen p s := fun h => notBoth ⟨gr.2,h.2⟩; simp [gr,gs]
    · have gs := (one.mp v).resolve_left gr; simp [gr,gs]
private def check (g p d : ℕ) : Bool := d != 0 && powMod g d p == 1 &&
  d.primeFactorsList.all (fun q => powMod g (d/q) p != 1)
private lemma powerOne (g p n : ℕ) (hp : 1 < p) :
    powMod g n p=1 ↔ (g:ZMod p)^n=1 := by
  have e := ZMod.natCast_eq_natCast_iff' (g^n) 1 p
  simpa only [powMod_def,Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hp] using e.symm
private lemma sound {g p d : ℕ} (hp : 1 < p) (ok : check g p d = true) : orderOf
    (g:ZMod p) = d := by
  simp only [check,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at ok
  apply orderOf_eq_of_pow_and_pow_div_prime ((powerOne _ _ _ hp).mp ok.1.2)
  intro q hq hd
  exact fun e => ok.2 q ((Nat.mem_primeFactorsList ok.1.1).mpr ⟨hq,hd⟩) ((powerOne _ _ _ hp).mpr e)
private lemma checkIff {p x : ℕ} (hp : 1 < p) : check x p (p - 1) = true
    ↔ orderOf (x:ZMod p) = p - 1 := by
  refine ⟨sound hp,?_⟩; intro e
  simp only [check,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true]
  refine ⟨⟨by omega,(powerOne _ _ _ hp).mpr (e ▸ pow_orderOf_eq_one _)⟩,?_⟩
  intro q h w
  obtain ⟨hq,d⟩ := (Nat.mem_primeFactorsList (by omega : p-1≠0)).mp h
  have dv := orderOf_dvd_of_pow_eq_one ((powerOne _ _ _ hp).mp w)
  rw [e] at dv
  have pd : 0<(p-1)/q := Nat.div_pos (Nat.le_of_dvd (by omega) d) hq.pos
  exact (Nat.not_le_of_gt (Nat.div_lt_self (by omega) hq.one_lt)) (Nat.le_of_dvd pd dv)
private def rootTest (x p : ℕ) := x^2%p==(x+1)%p
private lemma rootTest_iff {p x : ℕ} : rootTest x p=true ↔ (x:ZMod p)^2=x+1 := by
  rw [rootTest, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff']
  push_cast; rfl
/-- For prime p, the least nonnegative representatives of the generating Fibonacci roots modulo
p. -/
public noncomputable def roots (p : ℕ) := (range p).filter fun (x : ℕ) => IsGen p (x:ZMod p)
private def computed (p : ℕ) := (List.range p).filter fun x => rootTest x p && check x p (p-1)
private lemma rootsEq (p : ℕ) (hp : 1 < p) : roots p = (computed p).toFinset := by
  ext x; change (x∈(range p).filter (fun (x : ℕ) => IsGen p (x:ZMod p))) ↔ _
  rw [Finset.mem_filter,Finset.mem_range]; simp only [computed,List.mem_toFinset,List.mem_filter,
    List.mem_range,Bool.and_eq_true,rootTest_iff,checkIff hp,IsGen]
private lemma cardEq (p : ℕ) (hp : 1 < p) : (roots p).card = (computed p).length := by
  rw [rootsEq p hp,computed,List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
private def eligible (p : ℕ) := decide (3≤p ∧ p.minFac=p)
private lemma eligible_iff (p : ℕ) : eligible p=true ↔ 3≤p ∧ p.Prime := by
  simp only [eligible,decide_eq_true_eq,Nat.prime_def_minFac]; omega
private def predicted0 : Array (ℕ) :=
  #[3, 3, 3, 0, 3, 1, 3, 0, 3, 3, 3, 1, 3, 0, 3, 3, 3, 0, 3, 1, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0,
    3, 1]
private def predicted1 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 0, 3, 3, 3, 2, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 2,
    3, 3]
private def predicted2 : Array (ℕ) :=
  #[3, 3, 3, 0, 3, 3, 3, 1, 3, 0, 3, 3, 3, 3, 3, 1, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3,
    3, 3]
private def predicted3 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 2, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 0]
private def predicted4 : Array (ℕ) :=
  #[3, 3, 3, 1, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 0, 3, 3, 3, 3, 3, 0,
    3, 3]
private def predicted5 : Array (ℕ) :=
  #[3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 1]
private def predicted6 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 0]
private def predicted7 : Array (ℕ) :=
  #[3, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3,
    3, 3]
private def predicted8 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 2, 3, 1, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3,
    3, 3]
private def predicted9 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 1, 3, 0, 3, 3, 3, 0,
    3, 3]
private def predicted10 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0,
    3, 3]
private def predicted11 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 3,
    3, 0]
private def predicted12 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3,
    3, 3]
private def predicted13 : Array (ℕ) :=
  #[3, 3, 3, 1, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 0, 3, 3, 3, 3, 3, 1, 3, 3, 3, 0, 3, 3,
    3, 3]
private def predicted14 : Array (ℕ) :=
  #[3, 2, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 1]
private def predicted15 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0,
    3, 3]
private def predicted16 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0,
    3, 3]
private def predicted17 : Array (ℕ) :=
  #[3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 2, 3, 1, 3, 3,
    3, 3]
private def predicted18 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 2, 3, 3, 3, 3,
    3, 0]
private def predicted19 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3,
    3, 3]
private def predicted20 : Array (ℕ) :=
  #[3, 2, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 1, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3]
private def predicted21 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
    3, 3]
private def predicted22 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0,
    3, 3]
private def predicted23 : Array (ℕ) :=
  #[3, 3, 3, 1, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3,
    3, 3]
private def predicted24 : Array (ℕ) :=
  #[3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0,
    3, 3]
private def predicted25 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 0, 3, 3, 3, 0, 3, 0,
    3, 3]
private def predicted26 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3,
    3, 0]
private def predicted27 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3,
    3, 3]
private def predicted28 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3,
    3, 3]
private def predicted29 : Array (ℕ) :=
  #[3, 2, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3,
    3, 3]
private def predicted30 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 1, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3,
    3, 0]
private def predicted31 : Array (ℕ) :=
  #[3, 3, 3, 3, 3, 0, 3, 3, 3]
private def predicted (p : ℕ) : ℕ :=
  ((if p<512 then
    (if p<256 then
      (if p<128 then
        (if p<64 then
          (if p<32 then
            predicted0 else
            predicted1) else
          (if p<96 then
            predicted2 else
            predicted3)) else
        (if p<192 then
          (if p<160 then
            predicted4 else
            predicted5) else
          (if p<224 then
            predicted6 else
            predicted7))) else
      (if p<384 then
        (if p<320 then
          (if p<288 then
            predicted8 else
            predicted9) else
          (if p<352 then
            predicted10 else
            predicted11)) else
        (if p<448 then
          (if p<416 then
            predicted12 else
            predicted13) else
          (if p<480 then
            predicted14 else
            predicted15)))) else
    (if p<768 then
      (if p<640 then
        (if p<576 then
          (if p<544 then
            predicted16 else
            predicted17) else
          (if p<608 then
            predicted18 else
            predicted19)) else
        (if p<704 then
          (if p<672 then
            predicted20 else
            predicted21) else
          (if p<736 then
            predicted22 else
            predicted23))) else
      (if p<896 then
        (if p<832 then
          (if p<800 then
            predicted24 else
            predicted25) else
          (if p<864 then
            predicted26 else
            predicted27)) else
        (if p<960 then
          (if p<928 then
            predicted28 else
            predicted29) else
          (if p<992 then
            predicted30 else
            predicted31)))))).getD (p%32) 3
private def verify (p : ℕ) := if p>1000 then true else if eligible p then predicted p ==
    (computed p).length else predicted p == 3
private lemma certifiedAt0 : (List.range' 0 32).all verify=true := by decide +kernel
private lemma certifiedAt1 : (List.range' 32 32).all verify=true := by decide +kernel
private lemma certifiedAt2 : (List.range' 64 32).all verify=true := by decide +kernel
private lemma certifiedAt3 : (List.range' 96 32).all verify=true := by decide +kernel
private lemma certifiedAt4 : (List.range' 128 32).all verify=true := by decide +kernel
private lemma certifiedAt5 : (List.range' 160 32).all verify=true := by decide +kernel
private lemma certifiedAt6 : (List.range' 192 32).all verify=true := by decide +kernel
private lemma certifiedAt7 : (List.range' 224 32).all verify=true := by decide +kernel
private lemma certifiedAt8 : (List.range' 256 32).all verify=true := by decide +kernel
private lemma certifiedAt9 : (List.range' 288 32).all verify=true := by decide +kernel
private lemma certifiedAt10 : (List.range' 320 32).all verify=true := by decide +kernel
private lemma certifiedAt11 : (List.range' 352 32).all verify=true := by decide +kernel
private lemma certifiedAt12 : (List.range' 384 32).all verify=true := by decide +kernel
private lemma certifiedAt13 : (List.range' 416 32).all verify=true := by decide +kernel
private lemma certifiedAt14 : (List.range' 448 32).all verify=true := by decide +kernel
private lemma certifiedAt15 : (List.range' 480 32).all verify=true := by decide +kernel
private lemma certifiedAt16 : (List.range' 512 32).all verify=true := by decide +kernel
private lemma certifiedAt17 : (List.range' 544 32).all verify=true := by decide +kernel
private lemma certifiedAt18 : (List.range' 576 32).all verify=true := by decide +kernel
private lemma certifiedAt19 : (List.range' 608 32).all verify=true := by decide +kernel
private lemma certifiedAt20 : (List.range' 640 32).all verify=true := by decide +kernel
private lemma certifiedAt21 : (List.range' 672 32).all verify=true := by decide +kernel
private lemma certifiedAt22 : (List.range' 704 32).all verify=true := by decide +kernel
private lemma certifiedAt23 : (List.range' 736 32).all verify=true := by decide +kernel
private lemma certifiedAt24 : (List.range' 768 32).all verify=true := by decide +kernel
private lemma certifiedAt25 : (List.range' 800 32).all verify=true := by decide +kernel
private lemma certifiedAt26 : (List.range' 832 32).all verify=true := by decide +kernel
private lemma certifiedAt27 : (List.range' 864 32).all verify=true := by decide +kernel
private lemma certifiedAt28 : (List.range' 896 32).all verify=true := by decide +kernel
private lemma certifiedAt29 : (List.range' 928 32).all verify=true := by decide +kernel
private lemma certifiedAt30 : (List.range' 960 32).all verify=true := by decide +kernel
private lemma certifiedAt31 : (List.range' 992 32).all verify=true := by decide +kernel
private lemma certified (p : ℕ) (hp : p ≤ 1000) : verify p = true := by
  let j : Fin 32 := ⟨p/32,by omega⟩
  have v : ∀ k : Fin 32,(List.range' (k.val*32) 32).all verify=true := by
    intro k; fin_cases k
    · exact certifiedAt0
    · exact certifiedAt1
    · exact certifiedAt2
    · exact certifiedAt3
    · exact certifiedAt4
    · exact certifiedAt5
    · exact certifiedAt6
    · exact certifiedAt7
    · exact certifiedAt8
    · exact certifiedAt9
    · exact certifiedAt10
    · exact certifiedAt11
    · exact certifiedAt12
    · exact certifiedAt13
    · exact certifiedAt14
    · exact certifiedAt15
    · exact certifiedAt16
    · exact certifiedAt17
    · exact certifiedAt18
    · exact certifiedAt19
    · exact certifiedAt20
    · exact certifiedAt21
    · exact certifiedAt22
    · exact certifiedAt23
    · exact certifiedAt24
    · exact certifiedAt25
    · exact certifiedAt26
    · exact certifiedAt27
    · exact certifiedAt28
    · exact certifiedAt29
    · exact certifiedAt30
    · exact certifiedAt31
  apply List.all_eq_true.mp (v j) p
  rw [List.mem_range']; refine ⟨p%32,Nat.mod_lt _ (by decide),?_⟩
  change p = p/32*32+1*(p%32); omega

/-- The odd primes up to 1000 with a specified number of generating roots. -/
public noncomputable def primes (j : ℕ) :=
  (range 1001).filter fun p => 3≤p ∧ p.Prime ∧ (roots p).card=j
private def tally (j : ℕ) := (range 1001).filter fun p => predicted p=j
private lemma eqTally (j : Fin 3) : primes j=tally j := by
  ext p; simp only [primes,tally,mem_filter,mem_range]
  by_cases hp : p<1001
  · have e := certified p (by omega)
    by_cases ok : eligible p=true
    · have ⟨sz,prime⟩ := (eligible_iff p).mp ok
      have z : predicted p=(computed p).length := by simpa [verify,show ¬p>1000 by omega,ok] using e
      rw [cardEq p (by omega),z]; simp [sz,prime]
    · have bad : ¬(3≤p ∧ p.Prime) := fun h => ok ((eligible_iff p).mpr h)
      have z : predicted p=3 := by simpa [verify,show ¬p>1000 by omega,ok] using e
      rw [z]; have h : (3:ℕ)≠j := by omega
      simp [h]; tauto
  · simp [hp]
end FibonacciPrimitive
open FibonacciPrimitive

/-- **Fibonacci primitive roots and maximal split Fibonacci periods.**
For an odd prime p and distinct roots r,s of x²=x+1 in 𝔽p, one has s=1−r=−1/r.
The Fibonacci pair begins at (0,1) and changes by (u,v)↦(v,u+v). Its least positive
return time π(p) is lcm(ord(r),ord(s)). Thus π(p)=p−1 exactly when at least one root
generates the multiplicative group. In that case both generate if p≡1 mod 4, and
exactly one generates if p≡3 mod 4. At p=5 there is instead a double root 3 of order 4.
Among all 167 odd primes p≤1000, precisely 121, 31 and 15 have respectively zero, one
and two generating roots. At 11 the only generator satisfying the equation is 8;
at 41 they are 7 and 35.

Source: Pieter Moree, *Artin’s primitive root conjecture — a survey*,
[§9.7.24, p. 48](https://arxiv.org/pdf/math/0412262#page=48), discusses primitive roots
satisfying the Fibonacci equation. The period relation and bounded counts are derived here. -/
public theorem fibonacci_primitive_roots_and_maximal_split_fibonacci_periods :
    (∀ (p : ℕ) [Fact p.Prime],Odd p → ∀ r s : ZMod p, r^2=r+1 → s^2=s+1 → r≠s →
      s=1-r ∧ s= -r⁻¹ ∧ period p=(orderOf r).lcm (orderOf s) ∧
      (period p=p-1 ↔ IsGen p r ∨ IsGen p s) ∧ (period p=p-1 →
        (if IsGen p r then 1 else 0)+(if IsGen p s then 1 else 0)=if p%4=1 then 2 else 1)) ∧
    (∀ x : ZMod 5,x^2-x-1=(x-3)^2) ∧ orderOf (3:ZMod 5)=4 ∧
    (∀ j : Fin 3,(primes j).card=(![121,31,15]:Fin 3 → ℕ) j) ∧ roots 11={8} ∧
    roots 41={7,35} := by
  refine ⟨splitLaw,by decide +kernel,sound (by decide) (by decide +kernel),?_,?_,?_⟩
  · intro j; rw [eqTally]; exact (by decide +kernel : ∀ i : Fin 3,
      (tally i).card=(![121,31,15]:Fin 3 → ℕ) i) j
  · rw [rootsEq 11 (by decide)]; decide +kernel
  · rw [rootsEq 41 (by decide)]; decide +kernel
end MetaMathlibExt
