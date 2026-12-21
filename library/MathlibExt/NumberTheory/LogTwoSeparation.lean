/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# An effective separation of the multiples of $\ln 2$ from the integers

For natural numbers $M \ge 1$ and $j \le M + 1$, the distance from $M \ln 2$ to $j$ is at least
$2^{-1000 (M + 2)^3}$. The bound is exponentially weak, but explicit: it is what an algorithm
needs to compute $\lfloor M \ln 2 \rfloor$ from a rational approximation of $\ln 2$ to a
polynomial number of bits.

The proof follows Hermite's proof that $e^j$ is irrational. For a prime $P$ with $j < P$, the
polynomial $h = X^{P-1} (X - j)^P$ gives integers $n$ and $G$ with $P \nmid n$ and
$|n e^j - P G| \le e^j j^{2P} / (P - 1)!$, from the integral identity of the analytic part of
the Lindemann–Weierstrass theorem. Comparing with the integer $n 2^M - P G$, which is not
divisible by the odd prime $P$, bounds $|e^j - 2^M|$ from below; a prime $P$ of size
$O(j^2)$ from Bertrand's postulate makes the error term small.

## Main results

* `MetaMathlibExt.LogTwoSeparation.abs_exp_sub_two_pow_ge`: the lower bound on $|e^j - 2^M|$.
* `MetaMathlibExt.LogTwoSeparation.one_div_two_pow_le_abs_mul_log_two_sub`: the separation of
  $M \ln 2$ from every integer $j \le M + 1$.

## References

* C. Hermite, *Sur la fonction exponentielle*, Comptes rendus de l'Académie des Sciences 77
  (1873).
* N. Jacobson, *Basic Algebra I*, 2nd edition, W. H. Freeman, 1985, Section 4.12.
-/

@[expose] public section

namespace MetaMathlibExt.LogTwoSeparation

open Polynomial
open scoped Nat

set_option autoImplicit false

/-! ### Hermite's integers -/

-- The auxiliary polynomial `X ^ (P - 1) * (X - j) ^ P`.
private noncomputable def hermitePoly (j P : ℕ) : ℤ[X] := X ^ (P - 1) * (X - C (j : ℤ)) ^ P

private theorem natDegree_hermitePoly_lt (j P : ℕ) (hP : 0 < P) :
    (hermitePoly j P).natDegree < 2 * P := by
  unfold hermitePoly
  have h1 : (X ^ (P - 1) : ℤ[X]).natDegree ≤ P - 1 := natDegree_X_pow_le _
  have h2 : ((X - C (j : ℤ)) ^ P).natDegree ≤ P := by
    refine (natDegree_pow_le).trans ?_
    rw [natDegree_X_sub_C, mul_one]
  have := natDegree_mul_le (p := (X ^ (P - 1) : ℤ[X])) (q := (X - C (j : ℤ)) ^ P)
  omega

private theorem abs_coeff_hermitePoly_le (j P i : ℕ) (hj : 1 ≤ j) :
    |(hermitePoly j P).coeff i| ≤ 2 ^ P * (j : ℤ) ^ P := by
  unfold hermitePoly
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, abs_mul, abs_pow, abs_neg, Nat.abs_cast,
      Nat.abs_cast]
    have hc : ((P.choose (i - (P - 1)) : ℕ) : ℤ) ≤ 2 ^ P := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hp : (j : ℤ) ^ (P - (i - (P - 1))) ≤ (j : ℤ) ^ P :=
      pow_le_pow_right₀ (by exact_mod_cast hj) (Nat.sub_le _ _)
    have h0 : (0 : ℤ) ≤ (j : ℤ) ^ (P - (i - (P - 1))) := by positivity
    have h0' : (0 : ℤ) ≤ ((P.choose (i - (P - 1)) : ℕ) : ℤ) := by positivity
    nlinarith
  · simp only [abs_zero]
    positivity

-- The value at `0` of the sum of all derivatives of `hermitePoly`.
private theorem abs_eval_zero_sumIDeriv_le (j P : ℕ) (hP : 0 < P) (hj : 1 ≤ j) :
    |(sumIDeriv (hermitePoly j P)).eval 0| ≤ 2 * P * (2 * P)! * (2 ^ P * (j : ℤ) ^ P) := by
  rw [sumIDeriv_apply_of_lt (natDegree_hermitePoly_lt j P hP), ← coeff_zero_eq_eval_zero,
    finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (2 * P),
      |(derivative^[i] (hermitePoly j P)).coeff 0| ≤ (2 * P)! * (2 ^ P * (j : ℤ) ^ P) := by
    intro i hi
    rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, abs_mul,
      Nat.abs_cast]
    have hf : ((i ! : ℕ) : ℤ) ≤ ((2 * P)! : ℕ) := by
      exact_mod_cast Nat.factorial_le (Finset.mem_range.mp hi).le
    have hc := abs_coeff_hermitePoly_le j P i hj
    have h0 : (0 : ℤ) ≤ |(hermitePoly j P).coeff i| := abs_nonneg _
    have h1 : (0 : ℤ) ≤ 2 ^ P * (j : ℤ) ^ P := by positivity
    have h2 : (0 : ℤ) ≤ ((i ! : ℕ) : ℤ) := by positivity
    nlinarith
  calc |∑ i ∈ Finset.range (2 * P), (derivative^[i] (hermitePoly j P)).coeff 0|
      ≤ ∑ i ∈ Finset.range (2 * P), |(derivative^[i] (hermitePoly j P)).coeff 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (2 * P), (2 * P)! * (2 ^ P * (j : ℤ) ^ P) :=
        Finset.sum_le_sum hterm
    _ = 2 * P * (2 * P)! * (2 ^ P * (j : ℤ) ^ P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

-- The integral identity `∫₀ᵇ e^{-x} f(x) dx = F(0) - e^{-b} F(b)` for the sum `F` of all
-- derivatives of a real polynomial `f`.
private theorem integral_exp_neg_mul_eval (f : ℝ[X]) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, Real.exp (-x) * f.eval x =
      (sumIDeriv f).eval 0 - Real.exp (-b) * (sumIDeriv f).eval b := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x => -(Real.exp (-x) * (sumIDeriv f).eval x))
        (Real.exp (-x) * f.eval x) x := by
    intro x _
    have h1 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * -1) x :=
      (hasDerivAt_neg x).exp
    have h2 := (sumIDeriv f).hasDerivAt x
    convert (h1.mul h2).neg using 1
    have hF := congrArg (fun p => p.eval x) (sumIDeriv_eq_self_add f)
    simp only [eval_add] at hF
    linear_combination (-Real.exp (-x)) * hF
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_exp.comp continuous_neg).mul
      (Polynomial.continuous f)).intervalIntegrable _ _)]
  simp only [neg_zero, Real.exp_zero, one_mul]
  ring

/-- **Hermite's approximation of $e^j$.** For natural numbers $j \ge 1$ and a prime $P > j$,
there are integers $n$ and $G$ with $P \nmid n$, $|n| \le 2P \, (2P)! \, 2^P j^P$ and
$|n e^j - P G| \le e^j j^{2P} / (P-1)!$.

Source: derived here, following Hermite's method (C. Hermite, *Sur la fonction exponentielle*,
Comptes rendus 77 (1873)) as presented in N. Jacobson, *Basic Algebra I*, Section 4.12. -/
theorem exists_hermite_approx (j P : ℕ) (hj : 1 ≤ j) (hP : P.Prime) (hjP : j < P) :
    ∃ n G : ℤ, ¬ (P : ℤ) ∣ n ∧ |n| ≤ 2 * P * (2 * P)! * (2 ^ P * (j : ℤ) ^ P) ∧
      |(n : ℝ) * Real.exp j - P * G| ≤ Real.exp j * (j : ℝ) ^ (2 * P) / (P - 1)! := by
  set h := hermitePoly j P with hh
  obtain ⟨g', -, hg'⟩ := eval_sumIDeriv_of_pos h hP.pos
  obtain ⟨gp, -, hgp⟩ := aeval_sumIDeriv ℝ h P
  have h0 := hg' 0 (p' := (X - C (j : ℤ)) ^ P) (by rw [C_0, sub_zero]; rfl)
  set n : ℤ := (-(j : ℤ)) ^ P + P * g'.eval 0 with hn
  have hfact : (P ! : ℤ) = P * ((P - 1)! : ℕ) := by
    rw [← Nat.mul_factorial_pred hP.ne_zero]
    push_cast
    ring
  have hsum0 : (sumIDeriv h).eval 0 = ((P - 1)! : ℕ) * n := by
    rw [h0, nsmul_eq_mul, nsmul_eq_mul, hn, eval_pow, eval_sub, eval_X, eval_C, zero_sub]
    push_cast [hfact]
    ring
  refine ⟨n, gp.eval (j : ℤ), ?_, ?_, ?_⟩
  · -- `P` divides the second summand of `n` but not `j ^ P`.
    intro hdiv
    rw [hn, dvd_add_left (dvd_mul_right _ _)] at hdiv
    have hdj : (P : ℤ) ∣ (j : ℤ) := dvd_neg.mp (Int.Prime.dvd_pow' hP hdiv)
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdj)
    omega
  · have hb := abs_eval_zero_sumIDeriv_le j P hP.pos hj
    rw [hsum0, abs_mul, Nat.abs_cast] at hb
    have hf1 : (1 : ℤ) ≤ ((P - 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
    have : |n| ≤ ((P - 1)! : ℕ) * |n| := le_mul_of_one_le_left (abs_nonneg _) hf1
    linarith
  · -- The integral identity on `[0, j]`.
    have hdiv : ((X : ℝ[X]) - C ((j : ℕ) : ℝ)) ^ P ∣ h.map (algebraMap ℤ ℝ) := by
      rw [hh, hermitePoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_sub, map_X, map_C]
      exact dvd_mul_left _ (X ^ (P - 1))
    have hj' := hgp ((j : ℕ) : ℝ) hdiv
    have hcast : ∀ (g : ℤ[X]) (z : ℤ), aeval (z : ℝ) g = ((g.eval z : ℤ) : ℝ) := by
      intro g z
      rw [aeval_def, eval₂_at_intCast]
      rfl
    have hgpj : aeval ((j : ℕ) : ℝ) gp = (Int.cast (gp.eval (j : ℤ)) : ℝ) := by
      rw [← hcast]; push_cast; rfl
    have hF0 : (sumIDeriv (h.map (algebraMap ℤ ℝ))).eval 0 = (((P - 1)! : ℕ) : ℝ) * n := by
      rw [← aeval_sumIDeriv_eq_eval, show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, hcast, hsum0]
      push_cast; ring
    have hFj : (sumIDeriv (h.map (algebraMap ℤ ℝ))).eval ((j : ℕ) : ℝ) =
        (P ! : ℝ) * (Int.cast (gp.eval (j : ℤ)) : ℝ) := by
      rw [← aeval_sumIDeriv_eq_eval, hj', hgpj, nsmul_eq_mul]
    have hint := integral_exp_neg_mul_eval (h.map (algebraMap ℤ ℝ)) j
    rw [hF0, hFj] at hint
    -- Bound the integral.
    have hbound : ‖∫ x in (0 : ℝ)..j, Real.exp (-x) * (h.map (algebraMap ℤ ℝ)).eval x‖ ≤
        (j : ℝ) ^ (2 * P - 1) * |(j : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hj0 : (0 : ℝ) ≤ j := by positivity
      rw [Set.uIoc_of_le hj0] at hx
      obtain ⟨hx0, hx1⟩ := hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), eval_map_algebraMap, hh,
        hermitePoly]
      simp only [map_mul, map_pow, map_sub, aeval_X, map_natCast, norm_mul, norm_pow,
        Real.norm_eq_abs]
      have hn1 : |x| ≤ j := by rw [abs_of_pos hx0]; exact hx1
      have hn2 : |x - j| ≤ j := by rw [abs_of_nonpos (by linarith)]; linarith
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hp1 : |x| ^ (P - 1) ≤ (j : ℝ) ^ (P - 1) := pow_le_pow_left₀ (abs_nonneg _) hn1 _
      have hp2 : |x - j| ^ P ≤ (j : ℝ) ^ P := pow_le_pow_left₀ (abs_nonneg _) hn2 _
      have hjj : (j : ℝ) ^ (2 * P - 1) = (j : ℝ) ^ (P - 1) * (j : ℝ) ^ P := by
        rw [← pow_add]; congr 1; have := hP.pos; omega
      rw [hjj]
      have h3 : 0 ≤ |x| ^ (P - 1) * |x - j| ^ P := by positivity
      calc Real.exp (-x) * (|x| ^ (P - 1) * |x - j| ^ P)
          ≤ 1 * (|x| ^ (P - 1) * |x - j| ^ P) := mul_le_mul_of_nonneg_right he h3
        _ ≤ (j : ℝ) ^ (P - 1) * (j : ℝ) ^ P := by
            rw [one_mul]
            exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
    set I := ∫ x in (0 : ℝ)..j, Real.exp (-x) * (h.map (algebraMap ℤ ℝ)).eval x
    -- `(P - 1)! (n e^j - P G) = e^j I`.
    have hreal : (((P - 1)! : ℕ) : ℝ) * ((n : ℝ) * Real.exp j -
        P * (Int.cast (gp.eval (j : ℤ)) : ℝ)) =
        Real.exp j * I := by
      have hfactR : (P ! : ℝ) = P * (((P - 1)! : ℕ) : ℝ) := by exact_mod_cast hfact
      have he : Real.exp j * Real.exp (-j) = 1 := by rw [← Real.exp_add]; simp
      rw [hint, hfactR]
      linear_combination ((P : ℝ) * (((P - 1)! : ℕ) : ℝ) * (Int.cast (gp.eval (j : ℤ)) : ℝ)) * he
    have hfpos : (0 : ℝ) < ((P - 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
    rw [le_div_iff₀' hfpos, ← abs_of_pos hfpos, ← abs_mul, hreal, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hjj : (j : ℝ) ^ (2 * P) = (j : ℝ) ^ (2 * P - 1) * j := by
      rw [← pow_succ]; congr 1; have := hP.pos; omega
    rw [hjj]
    have hj0 : (0 : ℝ) ≤ j := by positivity
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hj0] at hbound
    exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

/-! ### Choosing the prime -/

-- `2 · 3 ^ J · J ^ (2Q + 2) · 3 ^ Q ≤ Q ^ Q` once `18 J² ≤ Q`.
private theorem nat_bound {J Q : ℕ} (hJ : 1 ≤ J) (hQ : 18 * J ^ 2 ≤ Q) :
    2 * 3 ^ J * J ^ (2 * Q + 2) * 3 ^ Q ≤ Q ^ Q := by
  have ha : 3 ^ Q * J ^ (2 * Q) * 6 ^ Q ≤ Q ^ Q := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) Q
  have hb : 2 * 3 ^ J * J ^ 2 ≤ 6 ^ Q := by
    have h1 : J ^ 2 < 2 ^ (J ^ 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (J ^ 2) ≤ 6 ^ (J ^ 2) := Nat.pow_le_pow_left (by norm_num) _
    have h3 : 2 * 3 ^ J ≤ 6 ^ J := by
      have : 2 ≤ 2 ^ J := Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num)
      calc 2 * 3 ^ J ≤ 2 ^ J * 3 ^ J := Nat.mul_le_mul_right _ this
        _ = 6 ^ J := by rw [← mul_pow]; norm_num
    have h4 : 6 ^ (J + J ^ 2) ≤ 6 ^ Q := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    calc 2 * 3 ^ J * J ^ 2 ≤ 6 ^ J * 6 ^ (J ^ 2) := Nat.mul_le_mul h3 (by omega)
      _ = 6 ^ (J + J ^ 2) := by rw [pow_add]
      _ ≤ 6 ^ Q := h4
  calc 2 * 3 ^ J * J ^ (2 * Q + 2) * 3 ^ Q
      = (2 * 3 ^ J * J ^ 2) * (3 ^ Q * J ^ (2 * Q)) := by rw [pow_add]; ring
    _ ≤ 6 ^ Q * (3 ^ Q * J ^ (2 * Q)) := Nat.mul_le_mul_right _ hb
    _ = 3 ^ Q * J ^ (2 * Q) * 6 ^ Q := by ring
    _ ≤ Q ^ Q := ha

-- The error term of Hermite's approximation is at most `1 / 2` for a prime `P > 18 (j + 1)²`.
private theorem error_le_half {j P : ℕ} (hP : 18 * (j + 1) ^ 2 < P) :
    Real.exp j * (j : ℝ) ^ (2 * P) / (P - 1)! ≤ 1 / 2 := by
  set Q := P - 1 with hQdef
  have hQ : 18 * (j + 1) ^ 2 ≤ Q := by omega
  have hPQ : 2 * P = 2 * Q + 2 := by omega
  have hQpos : 0 < Q := by have : 0 < (j + 1) ^ 2 := by positivity
                           omega
  have hfpos : (0 : ℝ) < (Q ! : ℕ) := by exact_mod_cast Nat.factorial_pos _
  -- `Q ^ Q / Q! ≤ e ^ Q ≤ 3 ^ Q`.
  have hfac : (Q : ℝ) ^ Q ≤ 3 ^ Q * (Q ! : ℕ) := by
    have h := Real.pow_div_factorial_le_exp (x := (Q : ℝ)) (by positivity) Q
    rw [div_le_iff₀ hfpos] at h
    have he : Real.exp (Q : ℝ) ≤ 3 ^ Q := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le Q
    nlinarith
  have hej : Real.exp j ≤ 3 ^ (j + 1) := by
    rw [← Real.exp_one_pow]
    calc Real.exp 1 ^ j ≤ 3 ^ j := pow_le_pow_left₀ (Real.exp_pos 1).le
          Real.exp_one_lt_three.le j
      _ ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hjJ : (j : ℝ) ^ (2 * P) ≤ ((j + 1 : ℕ) : ℝ) ^ (2 * Q + 2) := by
    rw [hPQ]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  have hnat := nat_bound (J := j + 1) (Q := Q) (by omega) hQ
  have hnatR : (2 : ℝ) * 3 ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ (2 * Q + 2) * 3 ^ Q ≤
      (Q : ℝ) ^ Q := by exact_mod_cast hnat
  rw [div_le_iff₀ hfpos]
  have h1 : Real.exp j * (j : ℝ) ^ (2 * P) ≤ 3 ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ (2 * Q + 2) :=
    mul_le_mul hej hjJ (by positivity) (by positivity)
  have h3 : (0 : ℝ) < 3 ^ Q := by positivity
  nlinarith

/-! ### The separation -/

/-- **Lower bound on $|e^j - 2^M|$.** For natural numbers $j \ge 1$ and $M$, and for a prime $P$
with $18 (j+1)^2 < P$,
$|e^j - 2^M| \ge 1 / (4 P \, (2P)! \, 2^P j^P)$.

Source: derived here from C. Hermite, *Sur la fonction exponentielle*, Comptes rendus 77 (1873). -/
theorem abs_exp_sub_two_pow_ge (j M P : ℕ) (hj : 1 ≤ j) (hP : P.Prime)
    (hPj : 18 * (j + 1) ^ 2 < P) :
    1 / (4 * P * (2 * P)! * (2 ^ P * (j : ℝ) ^ P)) ≤ |Real.exp j - 2 ^ M| := by
  have hjP : j < P := by nlinarith
  obtain ⟨n, G, hndvd, hnle, happrox⟩ := exists_hermite_approx j P hj hP hjP
  have herr := happrox.trans (error_le_half hPj)
  -- The integer `n 2 ^ M - P G` is not divisible by `P`, hence nonzero.
  have hP2 : P ≠ 2 := by intro h; rw [h] at hPj; nlinarith
  have hz : n * 2 ^ M - P * G ≠ 0 := by
    intro hz0
    have hdvd : (P : ℤ) ∣ n * 2 ^ M := ⟨G, by linarith⟩
    rcases Int.Prime.dvd_mul' hP hdvd with h | h
    · exact hndvd h
    · have h2 : (P : ℤ) ∣ 2 := Int.Prime.dvd_pow' hP h
      have := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp (by exact_mod_cast h2)
      exact hP2 this
  have hz1 : (1 : ℝ) ≤ |((n * 2 ^ M - P * G : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  push_cast at hz1
  -- `|n| |e ^ j - 2 ^ M| ≥ 1 / 2`.
  have hkey : (1 : ℝ) / 2 ≤ |(n : ℝ)| * |Real.exp j - 2 ^ M| := by
    rw [← abs_mul]
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * 2 ^ M - P * G) ((n : ℝ) * Real.exp j - P * G)
    have heq : (n : ℝ) * 2 ^ M - P * G - ((n : ℝ) * Real.exp j - P * G) =
        -((n : ℝ) * (Real.exp j - 2 ^ M)) := by ring
    rw [heq, abs_neg] at htri
    linarith
  have hB : |(n : ℝ)| ≤ 2 * P * (2 * P)! * (2 ^ P * (j : ℝ) ^ P) := by
    rw [← Int.cast_abs]
    exact_mod_cast hnle
  have hBpos : (0 : ℝ) < 2 * P * (2 * P)! * (2 ^ P * (j : ℝ) ^ P) := by
    have : (0 : ℝ) < P := by exact_mod_cast hP.pos
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    positivity
  have hd0 := abs_nonneg (Real.exp j - 2 ^ M)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

-- The bound `4 P (2P)! 2 ^ P j ^ P 2 ^ M · 4 ≤ 2 ^ (1000 (M + 2) ^ 3)` for `j ≤ M + 1` and
-- `P ≤ 36 (j + 1) ^ 2`.
private theorem big_bound (M j P : ℕ) (hj : j ≤ M + 1) (hP : P ≤ 36 * (j + 1) ^ 2) :
    4 * (4 * P * (2 * P)! * (2 ^ P * j ^ P)) * 2 ^ M ≤ 2 ^ (1000 * (M + 2) ^ 3) := by
  set x := M + 2 with hx
  have hx2 : 2 ≤ x := by omega
  have hJ : j + 1 ≤ x := by omega
  have hP' : P ≤ 36 * x ^ 2 := hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ 2))
  have hxlt : x < 2 ^ x := Nat.lt_two_pow_self
  -- `72 x² ≤ 2 ^ (9 x)`.
  have h72 : 72 * x ^ 2 ≤ 2 ^ (9 * x) := by
    have h1 : 72 ≤ 2 ^ (7 * x) := le_trans (by norm_num : 72 ≤ 2 ^ 7)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : x ^ 2 ≤ 2 ^ (2 * x) :=
      calc x ^ 2 ≤ (2 ^ x) ^ 2 := Nat.pow_le_pow_left hxlt.le 2
        _ = 2 ^ (2 * x) := by rw [← pow_mul, mul_comm]
    calc 72 * x ^ 2 ≤ 2 ^ (7 * x) * 2 ^ (2 * x) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (9 * x) := by rw [← pow_add]; ring_nf
  have h2P : 2 * P ≤ 72 * x ^ 2 := by omega
  have hfac : (2 * P)! ≤ (2 ^ (9 * x)) ^ (72 * x ^ 2) :=
    (Nat.factorial_le h2P).trans ((Nat.factorial_le_pow _).trans
      ((Nat.pow_le_pow_left h72 _)))
  have h4P : 4 * P ≤ 2 ^ (9 * x + 1) := by
    rw [pow_succ]; omega
  have h2pow : 2 ^ P ≤ 2 ^ (36 * x ^ 2) := Nat.pow_le_pow_right (by norm_num) hP'
  have hjpow : j ^ P ≤ (2 ^ x) ^ (36 * x ^ 2) :=
    (Nat.pow_le_pow_left (show j ≤ 2 ^ x by omega) P).trans
      (Nat.pow_le_pow_right (Nat.one_le_two_pow) hP')
  have hM : 4 * 2 ^ M ≤ 2 ^ x := by rw [hx, pow_add]; omega
  calc 4 * (4 * P * (2 * P)! * (2 ^ P * j ^ P)) * 2 ^ M
      = (4 * P) * (2 * P)! * 2 ^ P * j ^ P * (4 * 2 ^ M) := by ring
    _ ≤ 2 ^ (9 * x + 1) * (2 ^ (9 * x)) ^ (72 * x ^ 2) * 2 ^ (36 * x ^ 2) *
        (2 ^ x) ^ (36 * x ^ 2) * 2 ^ x := by gcongr
    _ = 2 ^ (9 * x + 1 + 9 * x * (72 * x ^ 2) + 36 * x ^ 2 + x * (36 * x ^ 2) + x) := by
        simp only [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (1000 * x ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **Effective separation of $M \ln 2$ from the integers.** For natural numbers $M \ge 1$ and
$j \le M + 1$, the distance from $M \ln 2$ to $j$ is at least $2^{-1000 (M+2)^3}$.

Source: derived here from C. Hermite, *Sur la fonction exponentielle*, Comptes rendus 77 (1873). -/
theorem one_div_two_pow_le_abs_mul_log_two_sub (M j : ℕ) (hM : 1 ≤ M) (hj : j ≤ M + 1) :
    1 / (2 : ℝ) ^ (1000 * (M + 2) ^ 3) ≤ |(M : ℝ) * Real.log 2 - j| := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (1000 * (M + 2) ^ 3) := ⟨_, rfl⟩
  rw [← hE]
  have h4E : (4 : ℝ) ≤ E := by
    have h1 : 2 ≤ 1000 * (M + 2) ^ 3 := by
      have : 1 ≤ (M + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [hE]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (1000 * (M + 2) ^ 3) := pow_le_pow_right₀ (by norm_num) h1
  have hEpos : (0 : ℝ) < E := by linarith
  have hsmall : 1 / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4E
  have hlog : 1 / 4 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · -- `j = 0`: the distance is `M ln 2 ≥ ln 2`.
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h0 : 0 ≤ (M : ℝ) * Real.log 2 := by positivity
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg h0]
    have : Real.log 2 ≤ M * Real.log 2 := by nlinarith
    linarith
  set δ := (M : ℝ) * Real.log 2 - j with hδ
  by_cases hbig : 1 ≤ |δ|
  · linarith
  push Not at hbig
  obtain ⟨P, hP, hPlo, hPhi⟩ := Nat.exists_prime_lt_and_le_two_mul (18 * (j + 1) ^ 2)
    (by positivity)
  have hsep := abs_exp_sub_two_pow_ge j M P hj1 hP hPlo
  -- `|e ^ j - 2 ^ M| = 2 ^ M |e ^ (-δ) - 1| ≤ 2 ^ M · 2 |δ|`.
  have hexpj : Real.exp j = 2 ^ M * Real.exp (-δ) := by
    rw [show (j : ℝ) = M * Real.log 2 + -δ by rw [hδ]; ring, Real.exp_add, Real.exp_nat_mul,
      Real.exp_log two_pos]
  have hdiff : |Real.exp j - 2 ^ M| ≤ 2 ^ M * (2 * |δ|) := by
    rw [hexpj, show (2 : ℝ) ^ M * Real.exp (-δ) - 2 ^ M = 2 ^ M * (Real.exp (-δ) - 1) by ring,
      abs_mul, abs_of_pos (by positivity)]
    have h := Real.abs_exp_sub_one_le (x := -δ) (by rw [abs_neg]; exact hbig.le)
    rw [abs_neg] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hbb := big_bound M j P hj (by omega)
  have hbbR : 4 * (4 * (P : ℝ) * (2 * P)! * (2 ^ P * (j : ℝ) ^ P)) * 2 ^ M ≤ E := by
    rw [hE]; exact_mod_cast hbb
  set B := 4 * (P : ℝ) * (2 * P)! * (2 ^ P * (j : ℝ) ^ P) with hB
  have hBpos : 0 < B := by
    have : (0 : ℝ) < P := by exact_mod_cast hP.pos
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    positivity
  have h1 : 1 / B ≤ 2 ^ M * (2 * |δ|) := hsep.trans hdiff
  rw [div_le_iff₀ hBpos] at h1
  rw [div_le_iff₀ hEpos]
  have hx : 0 ≤ |δ| * B * 2 ^ M := by positivity
  calc (1 : ℝ) ≤ 2 ^ M * (2 * |δ|) * B := h1
    _ = 2 * (|δ| * B * 2 ^ M) := by ring
    _ ≤ 4 * (|δ| * B * 2 ^ M) := by linarith
    _ = |δ| * (4 * B * 2 ^ M) := by ring
    _ ≤ |δ| * E := mul_le_mul_of_nonneg_left hbbR (abs_nonneg δ)

end MetaMathlibExt.LogTwoSeparation
