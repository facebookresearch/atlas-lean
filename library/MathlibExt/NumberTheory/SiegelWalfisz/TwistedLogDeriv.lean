/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.SiegelWalfisz.PartialSummation
import MathlibExt.NumberTheory.SiegelWalfisz.LowerBound
import MathlibExt.NumberTheory.SiegelWalfisz.LogDerivative

/-!
# Derivatives of `-L'/L(s, χ)` right of `Re s = 1`

For a non-principal Dirichlet character `χ` modulo `q` and `1 < Re s`, the Dirichlet series
`∑ χ(n) Λ(n) n^{-s}` equals `-L'(s, χ) / L(s, χ)`. Combining the general bound for derivatives
of a logarithmic derivative with upper bounds for the derivatives of `L(s, χ)` (partial
summation) and a lower bound for `|L(s, χ)|` (from `3 + 4 cos θ + cos 2θ ≥ 0` and Siegel's
theorem), we bound every derivative of this Dirichlet series on `1 < Re s ≤ 2` by
`C q^ε log(q(|Im s| + 3))^K`.

## Main result

* `exists_norm_iteratedDeriv_LSeries_twist_vonMangoldt_le`: the bound above.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapters 14 and 21)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory

/-- Near a point with `1 < Re s`, the Dirichlet series of `χ Λ` agrees with `-L'/L(·, χ)`. -/
private lemma LSeries_twist_vonMangoldt_eventuallyEq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) =ᶠ[nhds s]
      fun z => -(deriv (LFunction χ) z / LFunction χ z) := by
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hU.mem_nhds hs] with z hz
  have h1 : LFunction χ =ᶠ[nhds z] LSeries (fun n => χ n) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact LFunction_eq_LSeries χ hw
  rw [h1.deriv_eq, LFunction_eq_LSeries χ hz, ← neg_div]
  exact LSeries_twist_vonMangoldt_eq χ hz

/-- `1 ≤ log(q(|t| + 3))` for `q ≥ 1`. -/
private lemma one_le_log_mul {q : ℕ} [NeZero q] (t : ℝ) :
    1 ≤ Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have : Real.log 3 ≤ Real.log ((q : ℝ) * (|t| + 3)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  linarith

/-- **Derivatives of $-L'/L(s, \chi)$ right of `Re s = 1`.** For every $\varepsilon > 0$ and
$k \ge 0$ there are $C > 0$ and $K$ such that for every non-principal Dirichlet character $\chi$
modulo $q \ge 1$ and every $s$ with $1 < \operatorname{Re} s \le 2$, the Dirichlet series
$F(s) = \sum_n \chi(n) \Lambda(n) n^{-s}$ satisfies
$|F^{(k)}(s)| \le C q^{\varepsilon} \log\bigl(q(|\operatorname{Im} s| + 3)\bigr)^K$.

Source: derived here, from `exists_norm_iteratedDeriv_logDeriv_le`,
`exists_norm_iteratedDeriv_LFunction_le` and `exists_le_norm_LFunction`, the last of which rests
on Siegel's theorem
([H. Davenport, *Multiplicative Number Theory* (Chapter 21)][davenport1980multiplicative]). -/
theorem exists_norm_iteratedDeriv_LSeries_twist_vonMangoldt_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
        ‖iteratedDeriv k (LSeries (fun n => χ n * (Λ n : ℂ))) s‖ ≤
          C * (q : ℝ) ^ ε * Real.log ((q : ℝ) * (|s.im| + 3)) ^ K := by
  choose Cj hCj0 hCj using exists_norm_iteratedDeriv_LFunction_le
  obtain ⟨Ck, hCk0, hCk⟩ := exists_norm_iteratedDeriv_logDeriv_le k
  have hε' : 0 < ε / (k + 1) := by positivity
  obtain ⟨c, K₀, hc0, hc⟩ := exists_le_norm_LFunction hε'
  set C : ℝ := ∑ j ∈ Finset.range (k + 2), Cj j with hCdef
  have hC0 : 0 < C := Finset.sum_pos (fun j _ => hCj0 j) ⟨0, by simp⟩
  refine ⟨Ck * (C / c) ^ (k + 1), ((k : ℝ) + 2 + |K₀|) * (k + 1), by positivity, ?_⟩
  intro q _ χ hχ s hs1 hs2
  set L := Real.log ((q : ℝ) * (|s.im| + 3)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_mul s.im
  have hL0 : 0 < L := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set e := ε / (k + 1) with he
  have hlow : c * (q : ℝ) ^ (-e) ≤ L ^ K₀ * ‖LFunction χ s‖ := hc q χ hχ s hs1 hs2
  have hqe : 0 < (q : ℝ) ^ (-e) := Real.rpow_pos_of_pos hq0 _
  have hqq : (q : ℝ) ^ e * (q : ℝ) ^ (-e) = 1 := by
    rw [← Real.rpow_add hq0]; simp
  have hfpos : 0 < ‖LFunction χ s‖ := by
    rcases (norm_nonneg (LFunction χ s)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hlow; nlinarith [mul_pos hc0 hqe]
  have hf0 : LFunction χ s ≠ 0 := norm_pos_iff.mp hfpos
  set M := C * L ^ (k + 2) with hMdef
  have hM : ∀ j ≤ k + 1, ‖iteratedDeriv j (LFunction χ) s‖ ≤ M := by
    intro j hj
    calc _ ≤ Cj j * L ^ (j + 1) := (hCj j q s hs1 hs2).1 χ hχ
      _ ≤ C * L ^ (k + 2) := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ hL1 (by omega)) (by positivity) hC0.le
        exact Finset.single_le_sum (fun i _ => (hCj0 i).le) (Finset.mem_range.mpr (by omega))
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have key := hCk (LFunction χ) _ s M hU (differentiable_LFunction hχ).differentiableOn hs1 hf0 hM
  rw [(LSeries_twist_vonMangoldt_eventuallyEq χ hs1).iteratedDeriv_eq, iteratedDeriv_fun_neg,
    norm_neg]
  set E : ℝ := (k : ℝ) + 2 + |K₀| with hE
  have hbound : M / ‖LFunction χ s‖ ≤ C / c * (q : ℝ) ^ e * L ^ E := by
    rw [div_le_iff₀ hfpos]
    have hLE : L ^ E = L ^ (k + 2) * L ^ |K₀| := by
      rw [hE, Real.rpow_add hL0, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hKK : L ^ K₀ ≤ L ^ |K₀| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
    calc M = C / c * L ^ (k + 2) * (q : ℝ) ^ e * (c * (q : ℝ) ^ (-e)) := by
          rw [show C / c * L ^ (k + 2) * (q : ℝ) ^ e * (c * (q : ℝ) ^ (-e)) =
            C * L ^ (k + 2) * ((q : ℝ) ^ e * (q : ℝ) ^ (-e)) * (c / c) by ring, hqq,
            div_self hc0.ne']
          ring
      _ ≤ C / c * L ^ (k + 2) * (q : ℝ) ^ e * (L ^ K₀ * ‖LFunction χ s‖) := by
          gcongr
      _ ≤ C / c * L ^ (k + 2) * (q : ℝ) ^ e * (L ^ |K₀| * ‖LFunction χ s‖) := by
          gcongr
      _ = C / c * (q : ℝ) ^ e * L ^ E * ‖LFunction χ s‖ := by rw [hLE]; ring
  calc _ ≤ Ck * (M / ‖LFunction χ s‖) ^ (k + 1) := key
    _ ≤ Ck * (C / c * (q : ℝ) ^ e * L ^ E) ^ (k + 1) := by
        gcongr
    _ = Ck * (C / c) ^ (k + 1) * (q : ℝ) ^ (e * ((k + 1 : ℕ) : ℝ)) *
          L ^ (E * ((k + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_mul_natCast hq0.le, Real.rpow_mul_natCast hL0.le]; ring
    _ = Ck * (C / c) ^ (k + 1) * (q : ℝ) ^ ε * L ^ (((k : ℝ) + 2 + |K₀|) * (k + 1)) := by
        congr 3
        · rw [he]; push_cast; field_simp
        · push_cast; rfl

end MathlibExt.NumberTheory.SiegelWalfisz
