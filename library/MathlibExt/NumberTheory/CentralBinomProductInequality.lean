/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
import MathlibExt.NumberTheory.CentralBinomProductEquationOne

/-!
# Bounds for central binomial products and binomial coefficients

We prove Allen's upper bound and characterize equality by comparing consecutive products
on the diagonal `x = a`, then increasing the positive shift `x`. We also prove Stănică's
strict bounds for `C(m * n, r * n)` when `1 ≤ r < m` and `1 ≤ n`. When `m = 2` and `r = 1`,
we keep the difference between the remainders at `n` and `2 * n` in the lower bound;
otherwise the two denominator remainders already sum to at most `1 / (8 * n)`.

## References

* Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
  INTEGERS 26 (2026), Article A26, pp. 1–11, Proposition 1 (p. 2) and Lemma 6 (p. 5).
  https://math.colgate.edu/~integers/aa26/aa26.pdf
* Pantelimon Stănică, *Good Lower and Upper Bounds on Binomial Coefficients*,
  Journal of Inequalities in Pure and Applied Mathematics 2 (2001), no. 3, Article 30,
  pp. 1–5, Theorem 2.6 (p. 4). https://www.maths.tcd.ie/EMIS/journals/JIPAM/images/043_00_JIPAM/043_00.pdf
* Herbert Robbins, *A Remark on Stirling's Formula*, American Mathematical Monthly 62
  (1955), pp. 26–29. The logarithmic factorial remainder is used through
  `MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv`.
-/

namespace MetaMathlibExt

namespace centralBinom_add_le_centralBinom_mul_choose_of_le

/-- For positive `a` and `b`, increasing `a` on the diagonal makes the bound strict. -/
private theorem diagonal_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (a + b).centralBinom ≤ a.centralBinom * (a + 2 * b).choose b) :
    (a + 1 + b).centralBinom < (a + 1).centralBinom * (a + 1 + 2 * b).choose b := by
  let k := a + b
  let n := a + 2 * b
  change k.centralBinom ≤ a.centralBinom * n.choose b at h
  rw [show a + 1 + b = k + 1 by omega, show a + 1 + 2 * b = n + 1 by omega]
  have hc : n.choose b * (n + 1) = (n + 1).choose b * (k + 1) := by
    rw [Nat.choose_mul_succ_eq, show n + 1 - b = k + 1 by dsimp [n, k]; omega]
  have hg : (a + 1) * (2 * (2 * k + 1)) < (2 * (2 * a + 1)) * (n + 1) := by
    dsimp [k, n]
    nlinarith [Nat.mul_pos ha hb]
  apply Nat.lt_of_mul_lt_mul_left (a := (a + 1) * (k + 1))
  calc
    _ = ((a + 1) * (2 * (2 * k + 1))) * k.centralBinom := by
      rw [mul_assoc, Nat.succ_mul_centralBinom_succ, ← mul_assoc]
    _ < ((2 * (2 * a + 1)) * (n + 1)) * k.centralBinom :=
      Nat.mul_lt_mul_of_pos_right hg (Nat.centralBinom_pos k)
    _ ≤ ((2 * (2 * a + 1)) * (n + 1)) * (a.centralBinom * n.choose b) :=
      Nat.mul_le_mul_left _ h
    _ = ((2 * (2 * a + 1)) * a.centralBinom) * (n.choose b * (n + 1)) := by ac_rfl
    _ = _ := by rw [← Nat.succ_mul_centralBinom_succ, hc]; ac_rfl

private theorem diagonal (a b : ℕ) (hb : 0 < b) :
    (a + b).centralBinom ≤ a.centralBinom * (a + 2 * b).choose b ∧
      ((a + b).centralBinom = a.centralBinom * (a + 2 * b).choose b ↔ a ≤ 1) := by
  induction a with
  | zero => simp [Nat.centralBinom]
  | succ a ih =>
    obtain rfl | ha := a.eq_zero_or_pos
    · have heq := (centralBinom_add_eq_centralBinom_mul_choose_one_iff 1 b (by decide) hb).2 rfl
      simp [heq]
    · have hlt := diagonal_step ha hb ih.1
      exact ⟨hlt.le, iff_of_false hlt.ne (by omega)⟩

end centralBinom_add_le_centralBinom_mul_choose_of_le

/-- **Allen's inequality for central binomial products.** Let $x$ and $b$ be positive integers
and let $a$ be a nonnegative integer with $a \le x$. Then
$\binom{2(a+b)}{a+b} \le \binom{2a}{a}\binom{x+2b}{b}$, and equality holds if and only if
$x = 1$ and $a = 1$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Proposition 1 (`integers-2026-A26-prop-1`). -/
public theorem centralBinom_add_le_centralBinom_mul_choose_of_le (x a b : ℕ) (hx : 0 < x)
    (hb : 0 < b) (hax : a ≤ x) :
    (a + b).centralBinom ≤ a.centralBinom * (x + 2 * b).choose b ∧
      ((a + b).centralBinom = a.centralBinom * (x + 2 * b).choose b ↔ x = 1 ∧ a = 1) := by
  obtain ⟨hle, heq⟩ := centralBinom_add_le_centralBinom_mul_choose_of_le.diagonal a b hb
  rcases eq_or_lt_of_le hax with rfl | hlt
  · exact ⟨hle, heq.trans (by omega)⟩
  · have hchoose : (a + 2 * b).choose b < (x + 2 * b).choose b := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      calc
        _ < (a + 2 * (c + 1) + 1).choose (c + 1) := by
          rw [Nat.choose_succ_succ]
          exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))
        _ ≤ _ := Nat.choose_le_choose _ (by omega)
    have h := hle.trans_lt (Nat.mul_lt_mul_of_pos_left hchoose (Nat.centralBinom_pos a))
    exact ⟨h.le, iff_of_false h.ne (by omega)⟩

private theorem stirlingRemainder_choose_bounds (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) :
    -(1 / (8 * n : ℝ)) <
      stirlingRemainder ((a + b) * n) - stirlingRemainder (a * n) - stirlingRemainder (b * n) ∧
    stirlingRemainder ((a + b) * n) - stirlingRemainder (a * n) -
      stirlingRemainder (b * n) < 0 := by
  have ha' := Nat.mul_pos ha hn
  have hb' := Nat.mul_pos hb hn
  have hab' := Nat.mul_pos (by omega : 0 < a + b) hn
  have hA := stirlingRemainder_bounds (a * n) ha'
  have hB := stirlingRemainder_bounds (b * n) hb'
  have hM := stirlingRemainder_bounds ((a + b) * n) hab'
  have hMpos : 0 < stirlingRemainder ((a + b) * n) := (by positivity :
    0 < 1 / (12 * ((a + b) * n : ℕ) + 1 : ℝ)).trans_le hM.1
  have hBpos : 0 < stirlingRemainder (b * n) := (by positivity :
    0 < 1 / (12 * (b * n : ℕ) + 1 : ℝ)).trans_le hB.1
  have hMA : 1 / (12 * ((a + b) * n : ℕ) : ℝ) < 1 / (12 * (a * n : ℕ) + 1 : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul hb₁ hn₁ (by norm_num) (by positivity)]
  refine ⟨?_, by linarith only [hM.2, hA.1, hMA, hBpos]⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    simp only [one_mul] at hA ⊢
    have hdiff := stirlingRemainder_sub_lt hn (show n < (1 + 1) * n by omega)
    simp only [Nat.reduceAdd, Nat.cast_mul, Nat.cast_ofNat] at hdiff ⊢
    have he : 1 / (12 * n : ℝ) + (1 / (12 * n) - 1 / (12 * (2 * n))) = 1 / (8 * n) := by
      field_simp
      ring
    linarith only [hA.2, hdiff, he]
  · have hbound (c d : ℕ) (hc : 0 < c) (hd : 2 ≤ d) :
        stirlingRemainder (c * n) + stirlingRemainder (d * n) ≤ 1 / (8 * n : ℝ) := by
      have hc' : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hc₁ : 1 / (12 * (c * n : ℕ) : ℝ) ≤ 1 / (12 * n : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hc' hn'.le]
      have hd₂ : 1 / (12 * (d * n : ℕ) : ℝ) ≤ 1 / (24 * n : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hd' hn'.le]
      have he : 1 / (12 * n : ℝ) + 1 / (24 * n) = 1 / (8 * n) := by
        field_simp
        ring
      have hcB := (stirlingRemainder_bounds _ (Nat.mul_pos hc hn)).2.trans hc₁
      have hdB := (stirlingRemainder_bounds _ (Nat.mul_pos (by omega : 0 < d) hn)).2.trans hd₂
      linarith only [hcB, hdB, he]
    have hsum : stirlingRemainder (a * n) + stirlingRemainder (b * n) ≤ 1 / (8 * n : ℝ) := by
      rcases (show 2 ≤ a ∨ 2 ≤ b by omega) with ha₂ | hb₂
      · simpa only [add_comm] using hbound b a hb ha₂
      · exact hbound a b ha hb₂
    linarith only [hsum, hMpos]

private noncomputable def scaledPower (n m : ℕ) : ℝ :=
  (m : ℝ) ^ (m * n) * Real.sqrt m

private theorem log_factorial_scaled (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Real.log ((m * n).factorial : ℝ) =
      Real.log (scaledPower n m) + Real.log (Real.sqrt (2 * Real.pi) * Real.sqrt n) +
        (m : ℝ) * n * (Real.log n - 1) + stirlingRemainder (m * n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [log_factorial_stirlingRemainder (m * n) (Nat.mul_pos hm hn), scaledPower]
  push_cast
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_sqrt, Nat.cast_mul]
  ring

/-- **Stănică's bounds for the binomial coefficient $\binom{mn}{rn}$.** Let $m$, $n$ and $r$ be
natural numbers with $1 \le r < m$ and $n \ge 1$, and put

$$B = \frac{m^{mn + 1/2}}{(m-r)^{(m-r)n + 1/2}\, r^{rn + 1/2}}.$$

Then

$$\frac{e^{-1/(8n)}}{\sqrt{2\pi}\,\sqrt{n}}\, B < \binom{mn}{rn} <
\frac{1}{\sqrt{2\pi}\,\sqrt{n}}\, B.$$

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 6 (`integers-2026-A26-lem-6`), quoting Stănică. -/
public theorem choose_mul_mul_bounds (m n r : ℕ) (hr : 1 ≤ r) (hrm : r < m)
    (hn : 1 ≤ n) :
    Real.exp (-(1 / (8 * (n : ℝ)))) / (Real.sqrt (2 * Real.pi) * Real.sqrt n) *
          ((m : ℝ) ^ (m * n) * Real.sqrt m /
            (((m - r : ℕ) : ℝ) ^ ((m - r) * n) * Real.sqrt ((m - r : ℕ) : ℝ) *
              ((r : ℝ) ^ (r * n) * Real.sqrt r))) <
        ((m * n).choose (r * n) : ℝ) ∧
      ((m * n).choose (r * n) : ℝ) <
        1 / (Real.sqrt (2 * Real.pi) * Real.sqrt n) *
          ((m : ℝ) ^ (m * n) * Real.sqrt m /
            (((m - r : ℕ) : ℝ) ^ ((m - r) * n) * Real.sqrt ((m - r : ℕ) : ℝ) *
              ((r : ℝ) ^ (r * n) * Real.sqrt r))) := by
  have hn₀ : 0 < n := by omega
  have hr₀ : 0 < r := by omega
  have hm₀ : 0 < m := by omega
  let s := m - r
  have hs₀ : 0 < s := Nat.sub_pos_of_lt hrm
  have hm : r + s = m := Nat.add_sub_of_le hrm.le
  let c := Real.sqrt (2 * Real.pi) * Real.sqrt n
  let B := scaledPower n m / (scaledPower n s * scaledPower n r)
  let E := stirlingRemainder (m * n) - stirlingRemainder (r * n) - stirlingRemainder (s * n)
  have hc : 0 < c := by dsimp [c]; positivity
  have hP (t : ℕ) (ht : 0 < t) : 0 < scaledPower n t := by unfold scaledPower; positivity
  have hB : 0 < B := div_pos (hP m hm₀) (mul_pos (hP s hs₀) (hP r hr₀))
  have hmn : r * n ≤ m * n := Nat.mul_le_mul_right n hrm.le
  have hsub : m * n - r * n = s * n := (Nat.sub_mul m r n).symm
  have hfac := Nat.choose_mul_factorial_mul_factorial hmn
  rw [hsub] at hfac
  have hfac' := congrArg (fun t : ℕ => Real.log (t : ℝ)) hfac
  push_cast at hfac'
  have hchoose : (0 : ℝ) < (m * n).choose (r * n) := by exact_mod_cast Nat.choose_pos hmn
  simp (disch := positivity) only [Real.log_mul] at hfac'
  rw [log_factorial_scaled n m hn₀ hm₀, log_factorial_scaled n r hn₀ hr₀,
    log_factorial_scaled n s hn₀ hs₀] at hfac'
  have hnorm : ((m * n).choose (r * n) : ℝ) = Real.exp E / c * B := by
    apply Real.log_injOn_pos hchoose (mul_pos (div_pos (Real.exp_pos _) hc) hB)
    rw [Real.log_mul (by positivity) hB.ne', Real.log_div (Real.exp_ne_zero _) hc.ne', Real.log_exp]
    have hm' : (r : ℝ) + s = m := by exact_mod_cast hm
    have hB' : Real.log B = Real.log (scaledPower n m) -
        (Real.log (scaledPower n s) + Real.log (scaledPower n r)) := by
      dsimp [B]
      rw [Real.log_div (hP m hm₀).ne' (mul_pos (hP s hs₀) (hP r hr₀)).ne',
        Real.log_mul (hP s hs₀).ne' (hP r hr₀).ne']
    rw [hB']
    dsimp only [E, c]
    rw [← hm'] at hfac'
    linarith only [hfac']
  have hE : -(1 / (8 * n : ℝ)) < E ∧ E < 0 := by
    simpa only [hm, E] using stirlingRemainder_choose_bounds r s n hr₀ hs₀ hn₀
  change Real.exp (-(1 / (8 * (n : ℝ)))) / c * B < _ ∧ _ < 1 / c * B
  rw [hnorm]
  refine ⟨mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hE.1) hc) hB, ?_⟩
  simpa only [Real.exp_zero] using
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hE.2) hc) hB

end MetaMathlibExt
