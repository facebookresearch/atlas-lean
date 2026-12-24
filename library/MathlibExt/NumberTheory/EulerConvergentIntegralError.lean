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

/-!
# Euler's continued fraction and the exact error of its third convergents

Two integrations by parts can be combined into one boundary identity. The resulting
recurrence for the integrals matches the recurrence for every third continuant of the
padded fraction. The intervening errors are half the sum or difference of adjacent
third errors, which also proves convergence of the unpadded fraction.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §§5.4.1–5.4.3,
  pp. 107–110, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter GenContFract MeasureTheory
open scoped Topology Interval

private abbrev u (t : ℝ) := t*(t-1)
private noncomputable abbrev term (n : ℕ) (t : ℝ) := Real.exp t*(u t)^n
private noncomputable abbrev I (n : ℕ) := ∫ t in (0:ℝ)..1, term n t
private noncomputable abbrev T (n : ℕ) := I n / n.factorial
private lemma cont (n : ℕ) : Continuous (term n) := by unfold term u; fun_prop
private lemma coeffD (t : ℝ) : HasDerivAt u (2*t-1) t := by
  convert! (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1) using 1; simp; ring

private lemma integralRec (n : ℕ) : I (n+2) = (4*(n:ℝ)+6)*(n+2)*I (n+1) + (n+2)*(n+1)*I n := by
  let A : ℝ := (4*(n:ℝ)+6)*(n+2); let B : ℝ := (n+2)*(n+1)
  let H (t : ℝ) := Real.exp t*((u t)^(n+2)-((n:ℝ)+2)*(u t)^(n+1)*(2*t-1))
  have d (t : ℝ) : HasDerivAt H (term (n+2) t - A * term (n+1) t - B * term n t) t := by
    have p := (coeffD t).pow (n+2); have q := ((coeffD t).pow (n+1)).const_mul ((n:ℝ)+2)
    have l := ((hasDerivAt_id t).const_mul 2).sub_const 1
    convert! (Real.hasDerivAt_exp t).mul (p.sub (q.mul l)) using 1
    dsimp [term,H,A,B,u]; push_cast; simp only [pow_succ]; ring
  have hN (m : ℕ) := (cont m).intervalIntegrable (a := (0:ℝ)) (b := 1) (μ := volume)
  have hA := (hN (n+1)).const_mul A; have hB := (hN n).const_mul B
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
    (((hN (n+2)).sub hA).sub hB)
  rw [intervalIntegral.integral_sub ((hN (n+2)).sub hA) hB,
    intervalIntegral.integral_sub (hN (n+2)) hA,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at eq
  change I (n+2) - A*I (n+1) - B*I n = H 1-H 0 at eq
  have e0 : H 0=0 := by simp [H,u]
  have e1 : H 1=0 := by simp [H,u]
  rw [e0,e1,sub_self] at eq; dsimp [A,B] at eq; linarith only [eq]

private lemma tr (n : ℕ) : T (n+2)=(4*(n:ℝ)+6)*T (n+1)+T n := by
  dsimp only [T]; rw [integralRec,Nat.factorial_succ,Nat.factorial_succ]; push_cast
  field_simp; ring
private lemma t0 : T 0=Real.exp 1-1 := by simp [T,I,term,integral_exp]
private lemma t1 : T 1=Real.exp 1-3 := by
  let H (t : ℝ) := Real.exp t*(t^2-3*t+3)
  have d (t : ℝ) : HasDerivAt H (term 1 t) t := by
    convert! (Real.hasDerivAt_exp t).mul
      ((((hasDerivAt_id t).pow 2).sub ((hasDerivAt_id t).const_mul 3)).add_const 3) using 1
    dsimp [H,term,u]; ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
    ((cont 1).intervalIntegrable (μ := volume) (a := 0) (b := 1))
  simpa [T,H,I] using eq
private lemma tlim : Tendsto T atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have bound (n : ℕ) : ‖I n‖ ≤ Real.exp 1 := by
    have h (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖term n t‖ ≤ Real.exp 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht; have h0 := ht.1; have h1 := ht.2
      have hu : ‖u t‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]; dsimp [u]
        constructor <;> nlinarith [sq_nonneg (t-1),mul_nonneg h0.le (sub_nonneg.mpr h1)]
      rw [term,norm_mul,norm_pow,Real.norm_of_nonneg (Real.exp_pos t).le]
      exact (mul_le_of_le_one_right (Real.exp_pos t).le (pow_le_one₀ (norm_nonneg _) hu)).trans
        (Real.exp_le_exp.mpr h1)
    simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const h
  apply squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.exp 1)).comp factorial_tendsto_atTop)
  change ‖I n / (n.factorial:ℝ)‖ ≤ Real.exp 1 / (n.factorial:ℝ)
  rw [norm_div,Real.norm_natCast]; exact div_le_div_of_nonneg_right (bound n) (by positivity)

private noncomputable def digit (j : ℕ) : ℝ := if j%3=0 then 2*(j/3:ℕ) else 1
private noncomputable abbrev padded : GenContFract ℝ :=
  ⟨1,Stream'.Seq.ofStream (fun j ↦ ⟨1,digit j⟩)⟩
private noncomputable abbrev regular : GenContFract ℝ :=
  ⟨2,Stream'.Seq.ofStream (fun j ↦ ⟨1,digit (j+2)⟩)⟩
private lemma recNum (n : ℕ) : padded.nums (n+2)=digit (n+1)*padded.nums (n+1)+padded.nums n := by
  change digit (n+1)*padded.nums (n+1) + 1*padded.nums n = _; rw [one_mul]
private lemma recDen (n : ℕ) : padded.dens (n+2)=digit (n+1)*padded.dens (n+1)+padded.dens n := by
  change digit (n+1)*padded.dens (n+1) + 1*padded.dens n = _; rw [one_mul]
private noncomputable abbrev err (n : ℕ) := padded.dens n*Real.exp 1-padded.nums n
private lemma ex (n : ℕ) : err (n+2)=digit (n+1)*err (n+1)+err n := by
  rw [err,recNum,recDen]; dsimp [err]; ring
private lemma middle (s : ℕ → ℝ)
    (H : ∀ n, s (n + 2) = digit (n + 1) * s (n + 1) + s n) (n : ℕ) :
    s (3*n+2)=s (3*n+1)+s (3*n) ∧ s (3*n+3)=2*s (3*n+1)+s (3*n) := by
  have E := H (3*n); have F := H (3*n+1)
  have h1 : digit (3*n+1)=1 := by simp [digit,Nat.add_mod]
  have h2 : digit (3*n+2)=1 := by simp [digit,Nat.add_mod]
  rw [h1,one_mul] at E; rw [h2,one_mul] at F; exact ⟨E,by linarith⟩
private lemma collapse (s : ℕ → ℝ)
    (H : ∀ n, s (n + 2) = digit (n + 1) * s (n + 1) + s n) (n : ℕ) :
    s (3*(n+2))=(4*(n:ℝ)+6)*s (3*(n+1))+s (3*n) := by
  obtain ⟨a,b⟩ := middle s H n; have c := (middle s H (n+1)).2
  have d := H (3*n+2); have k : digit (3*n+3)=2*((n:ℝ)+1) := by
    rw [digit,ite_eq_left (by omega),show (3*n+3)/3=n+1 by omega]; push_cast; ring
  rw [k] at d; simp only [Nat.mul_succ] at c ⊢; linear_combination c + 2*d + 2*a - b
private lemma errorId (n : ℕ) : err (3*n)=T n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [t0]; change 1*Real.exp 1-1=_; ring
  | one =>
    rw [t1]; change err 3=_
    have d0 : padded.dens 0=1 := rfl
    have d1 : padded.dens 1=0 := by change digit 0*1+1*0=0; norm_num [digit]
    have p0 : padded.nums 0=1 := rfl
    have p1 : padded.nums 1=1 := by change digit 0*1+1*1=1; norm_num [digit]
    rw [err,recDen 1,recDen 0,recNum 1,recNum 0,d1,d0,p1,p0]; norm_num [digit]
  | more n h₀ h₁ => rw [collapse err ex,tr,h₀,h₁]

private lemma shift (n : ℕ) : regular.contsAux n = padded.contsAux (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change (⟨1,0⟩ : GenContFract.Pair ℝ) = ⟨digit 0*1+1*1,digit 0*1+1*0⟩
    norm_num [digit]
  | one =>
    change (⟨2,1⟩ : GenContFract.Pair ℝ) =
      ⟨digit 1*(digit 0*1+1*1)+1*1,digit 1*(digit 0*1+1*0)+1*1⟩
    norm_num [digit]
  | more n h₀ h₁ =>
    change nextConts 1 (digit (n+2)) _ _ = nextConts 1 (digit (n+2)) _ _
    rw [h₀,h₁]

private lemma den_one (n : ℕ) : 1 ≤ padded.dens (n+2) := by
  have d (k : ℕ) : 1 ≤ digit (k+2) := by
    dsimp [digit]; split_ifs with h
    · have : 1 ≤ (k+2)/3 := by omega
      exact_mod_cast (by omega : 1 ≤ 2*((k+2)/3))
    · rfl
  induction n using Nat.twoStepInduction with
  | zero =>
    change 1 ≤ digit 1*(digit 0*1+1*0)+1*1; norm_num [digit]
  | one =>
    change 1 ≤ digit 2*(digit 1*(digit 0*1+1*0)+1*1)+1*(digit 0*1+1*0); norm_num [digit]
  | more n ih jh =>
    rw [recDen (n+2)]; have Z := mul_nonneg (zero_le_one.trans (d (n+1))) (zero_le_one.trans jh)
    linarith

private lemma allErrors : Tendsto err atTop (𝓝 0) := by
  have t : Tendsto (fun n ↦ err (3*n)) atTop (𝓝 0) := tlim.congr fun n ↦ (errorId n).symm
  have t' : Tendsto (fun n ↦ err (3*(n+1))) atTop (𝓝 0) := t.comp (tendsto_add_atTop_nat 1)
  have one (n : ℕ) : (err (3*(n+1))-err (3*n))/2=err (3*n+1) := by
    rw [Nat.mul_succ,(middle err ex n).2]; ring
  have two (n : ℕ) : (err (3*(n+1))+err (3*n))/2=err (3*n+2) := by
    rw [Nat.mul_succ,(middle err ex n).2,(middle err ex n).1]; ring
  have t1 : Tendsto (fun n ↦ err (3*n+1)) atTop (𝓝 0) := by
    simpa only [sub_zero,zero_div] using ((t'.sub t).div_const 2).congr one
  have t2 : Tendsto (fun n ↦ err (3*n+2)) atTop (𝓝 0) := by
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
private lemma reglim : Tendsto regular.convs atTop (𝓝 (Real.exp 1)) := by
  apply Metric.tendsto_atTop.mpr; intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp allErrors ε he
  refine ⟨N,fun n hn ↦ ?_⟩
  have h := hN (n+2) (by omega); rw [dist_zero_right,Real.norm_eq_abs] at h
  have q := den_one n; have pos : 0<padded.dens (n+2) := by linarith
  change dist ((regular.contsAux (n+1)).a/(regular.contsAux (n+1)).b) (Real.exp 1)<ε
  rw [shift,Real.dist_eq]; change |padded.nums (n+2)/padded.dens (n+2)-Real.exp 1| < ε
  have eq : padded.nums (n+2)/padded.dens (n+2)-Real.exp 1 = -err (n+2)/padded.dens (n+2) := by
    dsimp only [err]; field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos pos]; apply lt_of_le_of_lt _ h
  exact div_le_self (abs_nonneg _) q

/-- **Euler's continued fraction for e with its exact every-third-convergent error.**
The continued fraction $[2;1,2,1,1,4,1,1,6,\ldots]$ converges to $e$. For the padded
continued fraction $[1;0,1,1,2,1,1,4,\ldots]$, write $P_j,Q_j$ for its continuants. Then for
every $n\ge0$, $Q_{3n}e-P_{3n}$ is exactly the integral of $e^t t^n(t-1)^n/n!$ on the unit
interval.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
§§5.4.1–5.4.3, pp. 107–110, <https://wstein.org/ent/ent.pdf>. The boundary identity
used here combines the two integrations by parts in Stein's proof. -/
public theorem euler_convergent_integral_error :
    let d (j : ℕ) : ℝ := if j % 3 = 0 then 2 * (j / 3 : ℕ) else 1
    let g : GenContFract ℝ := ⟨2,Stream'.Seq.ofStream (fun j ↦ ⟨1,d (j+2)⟩)⟩
    let h : GenContFract ℝ := ⟨1,Stream'.Seq.ofStream (fun j ↦ ⟨1,d j⟩)⟩
    Tendsto g.convs atTop (𝓝 (Real.exp 1)) ∧ ∀ n : ℕ,
      h.dens (3*n) * Real.exp 1 - h.nums (3*n) =
        (∫ t in (0:ℝ)..1, Real.exp t * (t*(t-1))^n) / n.factorial :=
  ⟨reglim,errorId⟩

end MathlibExt.NumberTheory
