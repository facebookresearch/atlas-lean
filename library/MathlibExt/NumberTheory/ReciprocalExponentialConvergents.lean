/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Filter GenContFract MeasureTheory
open scoped Topology Interval

variable (k : ℝ)
private abbrev u (t : ℝ) := t * (k*t-1)
private abbrev term (n : ℕ) (t : ℝ) := Real.exp t * (u k t)^n
private abbrev I (n : ℕ) := ∫ t in (0:ℝ)..k⁻¹, term k n t
private abbrev T (n : ℕ) := I k n / n.factorial
private lemma cont (n : ℕ) : Continuous (term k n) := by unfold term u; fun_prop
private lemma coeffD (t : ℝ) : HasDerivAt (u k) (2*k*t-1) t := by
  convert! (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul k).sub_const 1) using 1
  simp; ring
private lemma integralRec (hk : k ≠ 0) (n : ℕ) :
    I k (n+2) = k*(4*(n:ℝ)+6)*(n+2)*I k (n+1)+(n+2)*(n+1)*I k n := by
  let A : ℝ := k*(4*(n:ℝ)+6)*(n+2); let B : ℝ := (n+2)*(n+1)
  let H (t : ℝ) := Real.exp t*((u k t)^(n+2)-((n:ℝ)+2)*(u k t)^(n+1)*(2*k*t-1))
  have d (t : ℝ) : HasDerivAt H (term k (n+2) t - A*term k (n+1) t - B*term k n t) t := by
    have p := (coeffD k t).pow (n+2); have q := ((coeffD k t).pow (n+1)).const_mul ((n:ℝ)+2)
    have l := ((hasDerivAt_id t).const_mul (2*k)).sub_const 1
    convert! (Real.hasDerivAt_exp t).mul (p.sub (q.mul l)) using 1
    dsimp [term,H,A,B,u]; push_cast; simp only [pow_succ]; ring
  have hN (m : ℕ) := (cont k m).intervalIntegrable (a := (0:ℝ)) (b := k⁻¹) (μ := volume)
  have hA := (hN (n+1)).const_mul A; have hB := (hN n).const_mul B
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
    (((hN (n+2)).sub hA).sub hB)
  rw [intervalIntegral.integral_sub ((hN (n+2)).sub hA) hB,
    intervalIntegral.integral_sub (hN (n+2)) hA,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at eq
  change I k (n+2)-A*I k (n+1)-B*I k n=H k⁻¹-H 0 at eq
  have e0 : H 0=0 := by simp [H,u]
  have e1 : H k⁻¹=0 := by simp [H,u,hk]
  rw [e0,e1,sub_self] at eq; dsimp [A,B] at eq; linarith only [eq]
private lemma tr (hk : k ≠ 0) (n : ℕ) : T k (n+2)=k*(4*(n:ℝ)+6)*T k (n+1)+T k n := by
  dsimp only [T]; rw [integralRec k hk,Nat.factorial_succ,Nat.factorial_succ]; push_cast
  field_simp; ring
private lemma t0 : T k 0=Real.exp k⁻¹-1 := by simp [T,I,term,integral_exp]
private lemma t1 (hk : k ≠ 0) : T k 1=(2*k-1)*Real.exp k⁻¹-(2*k+1) := by
  let H (t : ℝ) := Real.exp t*(k*t^2-(2*k+1)*t+(2*k+1))
  have d (t : ℝ) : HasDerivAt H (term k 1 t) t := by
    convert! (Real.hasDerivAt_exp t).mul
      (((((hasDerivAt_id t).pow 2).const_mul k).sub
        ((hasDerivAt_id t).const_mul (2*k+1))).add_const (2*k+1)) using 1
    dsimp [H,term,u]; ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
    ((cont k 1).intervalIntegrable (μ := volume) (a := 0) (b := k⁻¹))
  have val : H k⁻¹-H 0=(2*k-1)*Real.exp k⁻¹-(2*k+1) := by dsimp [H]; simp; field_simp; ring
  simpa [T,I] using eq.trans val
private lemma tlim (hk : 1 ≤ k) : Tendsto (T k) atTop (𝓝 0) := by
  have kp : 0<k := by linarith
  have ib : k⁻¹≤1 := (inv_le_one₀ kp).mpr hk
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have bound (n : ℕ) : ‖I k n‖ ≤ Real.exp 1 := by
    have h (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) k⁻¹) : ‖term k n t‖ ≤ Real.exp 1 := by
      rw [Set.uIoc_of_le (inv_nonneg.mpr kp.le)] at ht
      have tk : t*k≤1 := by simpa [kp.ne'] using mul_le_mul_of_nonneg_right ht.2 kp.le
      have hu : ‖u k t‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]; dsimp [u]; constructor <;>
          nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr tk),sq_nonneg t,
            mul_nonneg kp.le (sq_nonneg t),ht.2.trans ib]
      rw [term,norm_mul,norm_pow,Real.norm_of_nonneg (Real.exp_pos t).le]
      exact (mul_le_of_le_one_right (Real.exp_pos t).le (pow_le_one₀ (norm_nonneg _) hu)).trans
        (Real.exp_le_exp.mpr (ht.2.trans ib))
    have H := intervalIntegral.norm_integral_le_of_norm_le_const h
    simpa only [sub_zero,abs_of_nonneg (inv_nonneg.mpr kp.le)] using
      H.trans (show Real.exp 1*|k⁻¹-0|≤Real.exp 1 by
        rw [sub_zero,abs_of_nonneg (inv_nonneg.mpr kp.le)]
        nlinarith [Real.exp_pos 1,mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr ib)])
  apply squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.exp 1)).comp factorial_tendsto_atTop)
  change ‖I k n / (n.factorial:ℝ)‖ ≤ Real.exp 1 / (n.factorial:ℝ)
  rw [norm_div,Real.norm_natCast]; exact div_le_div_of_nonneg_right (bound n) (by positivity)

private def digit (j : ℕ) : ℝ := if j%3=0 then (2*(j/3:ℕ)+1)*k-1 else 1
private abbrev g : GenContFract ℝ := ⟨1,Stream'.Seq.ofStream (fun j ↦ ⟨1,digit k j⟩)⟩
private lemma recNum (n : ℕ) : (g k).nums (n+2)=digit k (n+1)*(g k).nums (n+1)+(g k).nums n := by
  change digit k (n+1)*(g k).nums (n+1) + 1*(g k).nums n = _; rw [one_mul]
private lemma recDen (n : ℕ) : (g k).dens (n+2)=digit k (n+1)*(g k).dens (n+1)+(g k).dens n := by
  change digit k (n+1)*(g k).dens (n+1) + 1*(g k).dens n = _; rw [one_mul]
private noncomputable abbrev err (n : ℕ) := (g k).dens n*Real.exp k⁻¹-(g k).nums n
private lemma ex (n : ℕ) : err k (n+2)=digit k (n+1)*err k (n+1)+err k n := by
  rw [err,recNum,recDen]; dsimp [err]; ring
private lemma middle (s : ℕ → ℝ)
    (H : ∀ n, s (n + 2) = digit k (n + 1) * s (n + 1) + s n) (n : ℕ) :
    s (3*n+2)=s (3*n+1)+s (3*n) ∧ s (3*n+3)=2*s (3*n+1)+s (3*n) := by
  have E := H (3*n); have F := H (3*n+1)
  have h1 : digit k (3*n+1)=1 := by simp [digit,Nat.add_mod]
  have h2 : digit k (3*n+2)=1 := by simp [digit,Nat.add_mod]
  rw [h1,one_mul] at E; rw [h2,one_mul] at F; exact ⟨E,by linarith⟩
private lemma collapse (s : ℕ → ℝ)
    (H : ∀ n, s (n + 2) = digit k (n + 1) * s (n + 1) + s n) (n : ℕ) :
    s (3*(n+2))=k*(4*(n:ℝ)+6)*s (3*(n+1))+s (3*n) := by
  obtain ⟨a,b⟩ := middle k s H n; have c := (middle k s H (n+1)).2
  have d := H (3*n+2); have dig : digit k (3*n+3)=(2*((n:ℝ)+1)+1)*k-1 := by
    rw [digit,ite_eq_left (by omega),show (3*n+3)/3=n+1 by omega]; push_cast; ring
  rw [dig] at d; simp only [Nat.mul_succ] at c ⊢; linear_combination c + 2*d + 2*a - b
private lemma starts : (g k).nums 0=1 ∧ (g k).dens 0=1 ∧
    (g k).nums 3=2*k+1 ∧ (g k).dens 3=2*k-1 := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [recNum k 1,recNum k 0]; change _*(_*(digit k 0*1+1*1)+1)+(digit k 0*1+1*1)=_
    norm_num [digit]; ring
  · rw [recDen k 1,recDen k 0]; change _*(_*(digit k 0*1+1*0)+1)+(digit k 0*1+1*0)=_
    norm_num [digit]; ring
private lemma errorId (hk : k ≠ 0) (n : ℕ) : err k (3*n)=T k n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [t0]; change 1*Real.exp k⁻¹-1=_; ring
  | one =>
    rw [t1 k hk]; change (g k).dens 3*Real.exp k⁻¹-(g k).nums 3=_
    rw [(starts k).2.2.2,(starts k).2.2.1]
  | more n h₀ h₁ => rw [collapse k _ (ex k),tr k hk,h₀,h₁]
private lemma den_one (hk : 1 ≤ k) (n : ℕ) : 1 ≤ (g k).dens (n+2) := by
  have d (i : ℕ) : 1 ≤ digit k (i+2) := by
    dsimp [digit]; split_ifs with h
    · have hd : 1 ≤ (i+2)/3 := by omega
      have hv : (1:ℝ) ≤ ((i+2)/3:ℕ) := by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hk)]
    · rfl
  induction n using Nat.twoStepInduction with
  | zero => change 1≤1*(digit k 0*1+1*0)+1*1; norm_num [digit]; linarith
  | one => rw [(starts k).2.2.2]; linarith
  | more n ih jh =>
    rw [recDen k (n+2)]; have Z := mul_nonneg (zero_le_one.trans (d (n+1))) (zero_le_one.trans jh)
    linarith
private lemma allErrors (hk : 1 ≤ k) : Tendsto (err k) atTop (𝓝 0) := by
  have t : Tendsto (fun n ↦ err k (3*n)) atTop (𝓝 0) :=
    (tlim k hk).congr fun n ↦ (errorId k (by linarith) n).symm
  have t' : Tendsto (fun n ↦ err k (3*(n+1))) atTop (𝓝 0) := t.comp (tendsto_add_atTop_nat 1)
  have one (n : ℕ) : (err k (3*(n+1))-err k (3*n))/2=err k (3*n+1) := by
    rw [Nat.mul_succ,(middle k _ (ex k) n).2]; ring
  have two (n : ℕ) : (err k (3*(n+1))+err k (3*n))/2=err k (3*n+2) := by
    rw [Nat.mul_succ,(middle k _ (ex k) n).2,(middle k _ (ex k) n).1]; ring
  have t1 : Tendsto (fun n ↦ err k (3*n+1)) atTop (𝓝 0) := by
    simpa only [sub_zero,zero_div] using ((t'.sub t).div_const 2).congr one
  have t2 : Tendsto (fun n ↦ err k (3*n+2)) atTop (𝓝 0) := by
    simpa only [add_zero,zero_div] using ((t'.add t).div_const 2).congr two
  apply Metric.tendsto_atTop.mpr; intro ε he
  obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp t ε he
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp t1 ε he
  obtain ⟨C,hC⟩ := Metric.tendsto_atTop.mp t2 ε he
  refine ⟨3*(A+B+C),fun n hn ↦ ?_⟩
  rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega) with h|h|h
  · simpa only [← h] using hA (n/3) (by omega)
  · simpa only [← h] using hB (n/3) (by omega)
  · simpa only [← h] using hC (n/3) (by omega)
private lemma limit (hk : 1 ≤ k) : Tendsto (g k).convs atTop (𝓝 (Real.exp k⁻¹)) := by
  apply Metric.tendsto_atTop.mpr; intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (allErrors k hk) ε he
  refine ⟨N+2,fun n hn ↦ ?_⟩
  have h := hN n (by omega); rw [dist_zero_right,Real.norm_eq_abs] at h
  have q : 1≤(g k).dens n := by simpa [show n-2+2=n by omega] using den_one k hk (n-2)
  have pos : 0<(g k).dens n := by linarith
  change dist ((g k).nums n / (g k).dens n) (Real.exp k⁻¹)<ε
  rw [Real.dist_eq]; have eq : (g k).nums n/(g k).dens n-Real.exp k⁻¹ = -err k n/(g k).dens n := by
    dsimp only [err]; field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos pos]; exact (div_le_self (abs_nonneg _) q).trans_lt h

/-- **The continued fractions of the reciprocal-integer exponentials.**
For positive integral k, the continued fraction starts at one and its successive blocks are an
odd multiple of k minus one followed by two ones. Its convergents tend to the exponential of
the reciprocal of k. Every third numerator and denominator obey the same three-term recurrence.
At indices 3n, the denominator-weighted signed error equals a scaled definite integral of a
polynomial times exp(t). For k equal to one the first zero digit
is interpreted using the continuant recurrence.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §5.8, Exercise 5.6(a–d), pp. 121–122,
<https://wstein.org/ent/ent.pdf#page=128>. The coefficients and the endpoint evaluations are
derived from the recurrence and integral in the exercise. -/
public theorem reciprocal_integer_exponential_convergents_and_integral_error (a : ℕ) (ha : 0 < a) :
    let k : ℝ := a
    let d (j : ℕ) : ℝ := if j % 3 = 0 then (2*(j/3:ℕ)+1)*k-1 else 1
    let c : GenContFract ℝ := ⟨1,Stream'.Seq.ofStream (fun j ↦ ⟨1,d j⟩)⟩
    Tendsto c.convs atTop (𝓝 (Real.exp k⁻¹)) ∧
    (c.nums 0=1 ∧ c.dens 0=1 ∧ c.nums 3=2*k+1 ∧ c.dens 3=2*k-1) ∧
    (∀ n, c.nums (3*(n+2))=k*(4*(n:ℝ)+6)*c.nums (3*(n+1))+c.nums (3*n)) ∧
    (∀ n, c.dens (3*(n+2))=k*(4*(n:ℝ)+6)*c.dens (3*(n+1))+c.dens (3*n)) ∧
    ∀ n, c.dens (3*n)*Real.exp k⁻¹-c.nums (3*n) =
      (∫ t in (0:ℝ)..k⁻¹, (k*t)^n*(k*t-1)^n*Real.exp t/n.factorial)/k^n := by
  let k : ℝ := a; have hk : 1≤k := by dsimp [k]; exact_mod_cast (by omega : 1≤a)
  refine ⟨limit k hk,starts k,collapse k _ (recNum k),collapse k _ (recDen k),?_⟩
  intro n; change err k (3*n)=_; rw [errorId k (by linarith)]; dsimp only [T,I,term,u]
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [mul_pow,mul_pow]
  field_simp [show k≠0 by linarith]; ring

end
end MetaMathlibExt
