/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinApprox

public def accurate (T : ℕ) (q : ℚ) : Prop :=
  |q + 2004| < 1 / (T : ℚ) ∧ padicNorm 7 (q - 1) < 1 / (T : ℚ) ∧
    padicNorm 11 (q - 2) < 1 / (T : ℚ)

private lemma localDvd (p n T : ℕ) [hp : Fact p.Prime] (c : ℤ) (q : ℚ)
    (bound : p ^ n ≤ T) (h : padicNorm p (q - c) < 1 / (T : ℚ)) :
    (↑(p ^ (n + 1)) : ℤ) ∣ q.num - c * q.den := by
  let z := q.num - c * q.den
  have ce : (z : ℚ) = (q - c) * q.den := by
    dsimp [z]; push_cast; rw [sub_mul, Rat.mul_den_eq_num]
  have norm : padicNorm p z < 1 / (T : ℚ) := by
    rw [ce, padicNorm.mul]; apply lt_of_le_of_lt _ h
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _)
  apply padicNorm.dvd_iff_norm_le.mpr
  by_cases hz : (z : ℚ) = 0
  · change padicNorm p z ≤ _; rw [hz, padicNorm.zero]; positivity
  obtain ⟨e, he⟩ := padicNorm.values_discrete (p := p) hz
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have lhs : (p : ℚ) ^ (-e) < (p : ℚ) ^ (-(n : ℤ)) := by
    rw [← he, zpow_neg, zpow_natCast, ← one_div]
    exact norm.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast bound))
  have ex := (zpow_lt_zpow_iff_right₀ hp1).mp lhs
  change padicNorm p z ≤ _; rw [he]; apply (zpow_le_zpow_iff_right₀ hp1).mpr; omega

private lemma errorBounds (T : ℕ) (pos : 0 < T) (q : ℚ) (h : accurate T q) :
    -(q.den : ℤ) < (T : ℤ) * (q.num + 2004 * q.den) ∧
    (T : ℤ) * (q.num + 2004 * q.den) < q.den := by
  have b : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have e := (abs_lt.mp h.1); have t : (0 : ℚ) < T := by exact_mod_cast pos
  have c : (q + 2004) * q.den = q.num + 2004 * q.den := by
    rw [add_mul, Rat.mul_den_eq_num]
  obtain ⟨lo,hi⟩ := e
  have upper := (lt_div_iff₀ t).mp hi
  have lower := (lt_div_iff₀ t).mp (show -(q + 2004) < 1 / (T : ℚ) by linarith)
  constructor
  · exact_mod_cast (show -(q.den : ℚ) < (T : ℚ) * (q.num + 2004 * q.den) by
      rw [← c]; nlinarith [mul_lt_mul_of_pos_right lower b])
  · exact_mod_cast (show (T : ℚ) * (q.num + 2004 * q.den) < q.den by
      rw [← c]; nlinarith [mul_lt_mul_of_pos_right upper b])

public def optimal (T b : ℕ) (a : ℤ) : Prop :=
  accurate T ((a : ℚ) / b) ∧ ((a : ℚ) / b).den = b ∧
    ∀ q : ℚ, accurate T q → b ≤ q.den ∧ (q.den = b → q = (a : ℚ) / b)

private instance seven : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

set_option maxHeartbeats 2000000 in
-- Check the short interval of possible signed error numerators at this precision.
private lemma case0 : optimal 10 145 (-290572) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · have eq : ((-290572 : ℤ) : ℚ) / ((145 : ℕ) : ℚ) - 1 = ((-290717 : ℤ) : ℚ) /
      ((145 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 7) 145).mpr (by decide),div_one]
      have dvd : (↑(7^2 : ℕ) : ℤ) ∣ -290717 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
    · have eq : ((-290572 : ℤ) : ℚ) / ((145 : ℕ) : ℚ) - 2 = ((-290862 : ℤ) : ℚ) /
      ((145 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 11) 145).mpr (by decide),div_one]
      have dvd : (↑(11^1 : ℕ) : ℤ) ∣ -290862 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
  intro r good
  by_cases cap : r.den ≤ 145
  · let a := r.num; let b : ℤ := r.den; let t := a + 2004 * b
    have h₇ := localDvd 7 1 10 1 r (by decide) (by simpa using good.2.1)
    have h₁₁ := localDvd 11 0 10 2 r (by decide) (by simpa using good.2.2)
    change 49 ∣ a - 1 * b at h₇; change 11 ∣ a - 2 * b at h₁₁
    obtain ⟨u,hu⟩ := h₇; obtain ⟨v,hv⟩ := h₁₁
    have eq : b - 355 * t = 539 * ((-64739) * u + (14526) * v) := by dsimp [t]; omega
    have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
    have hc : b ≤ 145 := by dsimp [b]; exact_mod_cast cap
    have remn : (355 * t) % 539 = b := by omega
    have bd := errorBounds 10 (by decide) r good
    change -b < 10 * t ∧ 10 * t < b at bd
    have bot : -14 ≤ t := by omega
    have top : t ≤ 14 := by omega
    let l : Fin 29 := ⟨(t+14).toNat, by omega⟩
    have lift : (l.val : ℤ)-14=t := by dsimp [l]; omega
    have table : ∀ l : Fin 29, let t := (l.val : ℤ)-14; let b := (355*t)%539
        0 < b → b ≤ 145 → -b < 10*t → 10*t < b →
        (t-2004*b).natAbs.Coprime b.toNat → b=145 ∧ t-2004*b=-290572 := by decide +kernel
    have red : (t-2004*b).natAbs.Coprime b.toNat := by
      simpa only [t,a,b,add_sub_cancel_right,Int.toNat_natCast] using r.reduced
    have e := table l; dsimp only at e; rw [lift,remn] at e
    obtain ⟨bval,aval⟩ := e hb hc bd.1 bd.2 red
    have bv : r.den=145 := by dsimp [b] at bval; exact_mod_cast bval
    have av : r.num=-290572 := by change a=-290572; dsimp [t] at aval; omega
    refine ⟨bv.ge, fun _ => ?_⟩; rw [← Rat.num_div_den r, av, bv]
  · exact ⟨by omega,by omega⟩

set_option maxHeartbeats 2000000 in
-- Check the short interval of possible signed error numerators at this precision.
private lemma case1 : optimal 100 1236 (-2476939) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · have eq : ((-2476939 : ℤ) : ℚ) / ((1236 : ℕ) : ℚ) - 1 = ((-2478175 : ℤ) : ℚ) /
      ((1236 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 7) 1236).mpr (by decide),div_one]
      have dvd : (↑(7^3 : ℕ) : ℤ) ∣ -2478175 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
    · have eq : ((-2476939 : ℤ) : ℚ) / ((1236 : ℕ) : ℚ) - 2 = ((-2479411 : ℤ) : ℚ) /
      ((1236 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 11) 1236).mpr (by decide),div_one]
      have dvd : (↑(11^2 : ℕ) : ℤ) ∣ -2479411 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
  intro r good
  by_cases cap : r.den ≤ 1236
  · let a := r.num; let b : ℤ := r.den; let t := a + 2004 * b
    have h₇ := localDvd 7 2 100 1 r (by decide) (by simpa using good.2.1)
    have h₁₁ := localDvd 11 1 100 2 r (by decide) (by simpa using good.2.2)
    change 343 ∣ a - 1 * b at h₇; change 121 ∣ a - 2 * b at h₁₁
    obtain ⟨u,hu⟩ := h₇; obtain ⟨v,hv⟩ := h₁₁
    have eq : b - 25149 * t = 41503 * ((-416933) * u + (147008) * v) := by dsimp [t]; omega
    have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
    have hc : b ≤ 1236 := by dsimp [b]; exact_mod_cast cap
    have remn : (25149 * t) % 41503 = b := by omega
    have bd := errorBounds 100 (by decide) r good
    change -b < 100 * t ∧ 100 * t < b at bd
    have bot : -12 ≤ t := by omega
    have top : t ≤ 12 := by omega
    let l : Fin 25 := ⟨(t+12).toNat, by omega⟩
    have lift : (l.val : ℤ)-12=t := by dsimp [l]; omega
    have table : ∀ l : Fin 25, let t := (l.val : ℤ)-12; let b := (25149*t)%41503
        0 < b → b ≤ 1236 → -b < 100*t → 100*t < b →
        (t-2004*b).natAbs.Coprime b.toNat → b=1236 ∧ t-2004*b=-2476939 := by decide +kernel
    have red : (t-2004*b).natAbs.Coprime b.toNat := by
      simpa only [t,a,b,add_sub_cancel_right,Int.toNat_natCast] using r.reduced
    have e := table l; dsimp only at e; rw [lift,remn] at e
    obtain ⟨bval,aval⟩ := e hb hc bd.1 bd.2 red
    have bv : r.den=1236 := by dsimp [b] at bval; exact_mod_cast bval
    have av : r.num=-2476939 := by change a=-2476939; dsimp [t] at aval; omega
    refine ⟨bv.ge, fun _ => ?_⟩; rw [← Rat.num_div_den r, av, bv]
  · exact ⟨by omega,by omega⟩

set_option maxHeartbeats 2000000 in
-- Check the short interval of possible signed error numerators at this precision.
private lemma case2 : optimal 1000 29000 (-58116017) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · have eq : ((-58116017 : ℤ) : ℚ) / ((29000 : ℕ) : ℚ) - 1 = ((-58145017 : ℤ) : ℚ) /
      ((29000 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 7) 29000).mpr (by decide),div_one]
      have dvd : (↑(7^4 : ℕ) : ℤ) ∣ -58145017 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
    · have eq : ((-58116017 : ℤ) : ℚ) / ((29000 : ℕ) : ℚ) - 2 = ((-58174017 : ℤ) : ℚ) /
      ((29000 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 11) 29000).mpr (by decide),div_one]
      have dvd : (↑(11^3 : ℕ) : ℤ) ∣ -58174017 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
  intro r good
  by_cases cap : r.den ≤ 29000
  · let a := r.num; let b : ℤ := r.den; let t := a + 2004 * b
    have h₇ := localDvd 7 3 1000 1 r (by decide) (by simpa using good.2.1)
    have h₁₁ := localDvd 11 2 1000 2 r (by decide) (by simpa using good.2.2)
    change 2401 ∣ a - 1 * b at h₇; change 1331 ∣ a - 2 * b at h₁₁
    obtain ⟨u,hu⟩ := h₇; obtain ⟨v,hv⟩ := h₁₁
    have eq : b - 938215 * t = 3195731 * ((-1414019) * u + (783474) * v) := by dsimp [t]; omega
    have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
    have hc : b ≤ 29000 := by dsimp [b]; exact_mod_cast cap
    have remn : (938215 * t) % 3195731 = b := by omega
    have bd := errorBounds 1000 (by decide) r good
    change -b < 1000 * t ∧ 1000 * t < b at bd
    have bot : -29 ≤ t := by omega
    have top : t ≤ 29 := by omega
    let l : Fin 59 := ⟨(t+29).toNat, by omega⟩
    have lift : (l.val : ℤ)-29=t := by dsimp [l]; omega
    have table : ∀ l : Fin 59, let t := (l.val : ℤ)-29; let b := (938215*t)%3195731
        0 < b → b ≤ 29000 → -b < 1000*t → 1000*t < b →
        (t-2004*b).natAbs.Coprime b.toNat → b=29000 ∧ t-2004*b=-58116017 := by decide +kernel
    have red : (t-2004*b).natAbs.Coprime b.toNat := by
      simpa only [t,a,b,add_sub_cancel_right,Int.toNat_natCast] using r.reduced
    have e := table l; dsimp only at e; rw [lift,remn] at e
    obtain ⟨bval,aval⟩ := e hb hc bd.1 bd.2 red
    have bv : r.den=29000 := by dsimp [b] at bval; exact_mod_cast bval
    have av : r.num=-58116017 := by change a=-58116017; dsimp [t] at aval; omega
    refine ⟨bv.ge, fun _ => ?_⟩; rw [← Rat.num_div_den r, av, bv]
  · exact ⟨by omega,by omega⟩

set_option maxHeartbeats 2000000 in
-- Check the short interval of possible signed error numerators at this precision.
private lemma case3 : optimal 10000 675172 (-1353044643) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · have eq : ((-1353044643 : ℤ) : ℚ) / ((675172 : ℕ) : ℚ) - 1 = ((-1353719815 : ℤ) : ℚ) /
      ((675172 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 7) 675172).mpr (by decide),div_one]
      have dvd : (↑(7^5 : ℕ) : ℤ) ∣ -1353719815 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
    · have eq : ((-1353044643 : ℤ) : ℚ) / ((675172 : ℕ) : ℚ) - 2 = ((-1354394987 : ℤ) : ℚ) /
      ((675172 : ℕ) : ℚ) := by norm_num
      rw [eq,padicNorm.div, (padicNorm.nat_eq_one_iff (p := 11) 675172).mpr (by decide),div_one]
      have dvd : (↑(11^4 : ℕ) : ℤ) ∣ -1354394987 := by decide
      exact (padicNorm.dvd_iff_norm_le.mp dvd).trans_lt (by norm_num)
  intro r good
  by_cases cap : r.den ≤ 675172
  · let a := r.num; let b : ℤ := r.den; let t := a + 2004 * b
    have h₇ := localDvd 7 4 10000 1 r (by decide) (by simpa using good.2.1)
    have h₁₁ := localDvd 11 3 10000 2 r (by decide) (by simpa using good.2.2)
    change 16807 ∣ a - 1 * b at h₇; change 14641 ∣ a - 2 * b at h₁₁
    obtain ⟨u,hu⟩ := h₇; obtain ⟨v,hv⟩ := h₁₁
    have eq : b - 240618040 * t = 246071287 * ((-32967679) * u + (28704657) * v) := by
      dsimp [t]; omega
    have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
    have hc : b ≤ 675172 := by dsimp [b]; exact_mod_cast cap
    have remn : (240618040 * t) % 246071287 = b := by omega
    have bd := errorBounds 10000 (by decide) r good
    change -b < 10000 * t ∧ 10000 * t < b at bd
    have bot : -67 ≤ t := by omega
    have top : t ≤ 67 := by omega
    let l : Fin 135 := ⟨(t+67).toNat, by omega⟩
    have lift : (l.val : ℤ)-67=t := by dsimp [l]; omega
    have table : ∀ l : Fin 135, let t := (l.val : ℤ)-67; let b := (240618040*t)%246071287
        0 < b → b ≤ 675172 → -b < 10000*t → 10000*t < b →
        (t-2004*b).natAbs.Coprime b.toNat → b=675172 ∧ t-2004*b=-1353044643 := by decide +kernel
    have red : (t-2004*b).natAbs.Coprime b.toNat := by
      simpa only [t,a,b,add_sub_cancel_right,Int.toNat_natCast] using r.reduced
    have e := table l; dsimp only at e; rw [lift,remn] at e
    obtain ⟨bval,aval⟩ := e hb hc bd.1 bd.2 red
    have bv : r.den=675172 := by dsimp [b] at bval; exact_mod_cast bval
    have av : r.num=-1353044643 := by change a=-1353044643; dsimp [t] at aval; omega
    refine ⟨bv.ge, fun _ => ?_⟩; rw [← Rat.num_div_den r, av, bv]
  · exact ⟨by omega,by omega⟩

end SteinApprox
open SteinApprox

/-- **Least denominators for approximation at seven, eleven and infinity.**
For the targets $1,2,-2004$ at $7,11,\infty$, respectively, strict errors less than
$10^{-s}$ for $s=1,2,3,4$ give least denominators $145,1236,29000,675172$.
The corresponding numerators are $-290572,-2476939,-58116017,-1353044643$.
In each case exactly one rational number attains the least denominator.

Source: posed as an exercise in William Stein, *Algebraic Number Theory, a Computational Approach*,
[Ch. 20, second Exercise 6, p. 209](https://wstein.org/books/ant/ant.pdf#page=209).
The exercise asks for one approximation with error less than $1/10$.
The four minima and their uniqueness are derived here. -/
public theorem least_denominators_for_approximation_at_seven_eleven_and_infinity :
    optimal 10 145 (-290572) ∧ optimal 100 1236 (-2476939) ∧
    optimal 1000 29000 (-58116017) ∧ optimal 10000 675172 (-1353044643) :=
  ⟨case0, case1, case2, case3⟩
end MetaMathlibExt
