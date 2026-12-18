/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.NumberTheory.SiegelWalfisz.SmoothedSum

/-!
# From logarithmically weighted sums to partial sums

With $S(y) = \sum_{1 \le n \le y} a_n \log(y/n)$, the difference $S(xe^h) - S(x)$ equals
$h \sum_{n \le x} a_n$ up to the terms with $x < n \le xe^h$, each of which carries a weight in
$[0, h]$. Hence a bound for $S$ gives a bound for the partial sums of $a$ at the cost of a factor
$1/h$ and an error of size $h \cdot \max|a_n| \cdot x$ (`norm_sum_le_of_sum_mul_log`).

Combined with `exists_norm_sum_mul_log_le` on the line $\operatorname{Re} s = 1 + 1/\log x$, this
turns uniform bounds for the derivatives of a Dirichlet series right of $\operatorname{Re} s = 1$
into a bound for its partial sums (`exists_norm_sum_le_of_iteratedDeriv_le`).

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, Chapter 17.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex

/-- **Desmoothing.** Let $x, h > 0$ and $L \ge 0$ with $|a_n| \le L$ for $1 \le n \le xe^h$, and
let $S(y) = \sum_{1 \le n \le y} a_n \log(y/n)$. Then
$$\Bigl|\sum_{1 \le n \le x} a_n\Bigr| \le \frac{|S(xe^h)| + |S(x)|}{h} +
  L\bigl((e^h - 1)x + 1\bigr).$$

Source: derived here. -/
theorem norm_sum_le_of_sum_mul_log (a : ℕ → ℂ) {x h L : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hL0 : 0 ≤ L) (hL : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x * Real.exp h → ‖a n‖ ≤ L) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (‖∑ n ∈ Finset.Icc 1 ⌊x * Real.exp h⌋₊, a n * (Real.log (x * Real.exp h / n) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (Real.log (x / n) : ℂ)‖) / h +
      L * ((Real.exp h - 1) * x + 1) := by
  set N₁ := ⌊x⌋₊
  set N₂ := ⌊x * Real.exp h⌋₊
  have hxe : x ≤ x * Real.exp h := le_mul_of_one_le_right hx.le (Real.one_le_exp hh.le)
  have hN : N₁ ≤ N₂ := Nat.floor_le_floor hxe
  have hsplit : ∑ n ∈ Finset.Icc 1 N₂, a n * (Real.log (x * Real.exp h / n) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N₁, a n * (Real.log (x * Real.exp h / n) : ℂ) +
        ∑ n ∈ Finset.Ioc N₁ N₂, a n * (Real.log (x * Real.exp h / n) : ℂ) := by
    have hI : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI, hI, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hN]
  have hfirst : ∑ n ∈ Finset.Icc 1 N₁, a n * (Real.log (x * Real.exp h / n) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N₁, a n * (Real.log (x / n) : ℂ) + h * ∑ n ∈ Finset.Icc 1 N₁, a n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast this
    rw [show x * Real.exp h / n = x / n * Real.exp h by ring,
      Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]
    push_cast; ring
  have hR : ‖∑ n ∈ Finset.Ioc N₁ N₂, a n * (Real.log (x * Real.exp h / n) : ℂ)‖ ≤
      L * h * ((Real.exp h - 1) * x + 1) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc N₁ N₂, ‖a n * (Real.log (x * Real.exp h / n) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc N₁ N₂, L * h := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
          have hxn : x < n := by
            have := Nat.lt_floor_add_one x
            have : (N₁ : ℝ) + 1 ≤ n := by exact_mod_cast h1
            linarith
          have hn2 : (n : ℝ) ≤ x * Real.exp h :=
            (Nat.le_floor_iff (by positivity)).mp h2
          have hn0 : (0 : ℝ) < n := by linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlog0 : 0 ≤ Real.log (x * Real.exp h / n) :=
            Real.log_nonneg ((one_le_div hn0).mpr hn2)
          have hlogh : Real.log (x * Real.exp h / n) ≤ h := by
            rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hn0]
            nlinarith [Real.exp_pos h]
          rw [abs_of_nonneg hlog0]
          exact mul_le_mul (hL n (by omega) hn2) hlogh hlog0 hL0
      _ = (N₂ - N₁ : ℕ) * (L * h) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ ((Real.exp h - 1) * x + 1) * (L * h) := by
          gcongr
          rw [Nat.cast_sub hN]
          have h1 : (N₂ : ℝ) ≤ x * Real.exp h := Nat.floor_le (by positivity)
          have h2 : x - 1 < N₁ := by have := Nat.lt_floor_add_one x; linarith
          nlinarith
      _ = L * h * ((Real.exp h - 1) * x + 1) := by ring
  have hkey : (h : ℂ) * ∑ n ∈ Finset.Icc 1 N₁, a n =
      ∑ n ∈ Finset.Icc 1 N₂, a n * (Real.log (x * Real.exp h / n) : ℂ) -
        ∑ n ∈ Finset.Icc 1 N₁, a n * (Real.log (x / n) : ℂ) -
        ∑ n ∈ Finset.Ioc N₁ N₂, a n * (Real.log (x * Real.exp h / n) : ℂ) := by
    rw [hsplit, hfirst]; ring
  have hnorm : h * ‖∑ n ∈ Finset.Icc 1 N₁, a n‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N₂, a n * (Real.log (x * Real.exp h / n) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc 1 N₁, a n * (Real.log (x / n) : ℂ)‖ +
        L * h * ((Real.exp h - 1) * x + 1) := by
    have : ‖(h : ℂ) * ∑ n ∈ Finset.Icc 1 N₁, a n‖ = h * ‖∑ n ∈ Finset.Icc 1 N₁, a n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    rw [← this, hkey]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hR)
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith

/-- `y ^ (1 + 1 / log x) ≤ e³ x` for `e ≤ x ≤ y ≤ e x`. -/
private lemma rpow_one_add_inv_log_le {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ x * Real.exp 1) : y ^ (1 + 1 / Real.log x) ≤ Real.exp 3 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have hly : Real.log y ≤ Real.log x + 1 := by
    have := Real.log_le_log hy0 hy
    rwa [Real.log_mul hx0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  rw [Real.rpow_add hy0, Real.rpow_one, Real.rpow_def_of_pos hy0]
  have h2 : Real.log y * (1 / Real.log x) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  calc y * Real.exp (Real.log y * (1 / Real.log x)) ≤ (x * Real.exp 1) * Real.exp 2 := by
        gcongr
    _ = Real.exp 3 * x := by
        rw [mul_assoc, ← Real.exp_add]; norm_num; ring

/-- **Partial sums from derivative bounds on `Re s = 1 + 1/log x`.** For every $k \ge 0$ and
$K \ge 0$ there is $C > 0$ with the following property. Let $|a_n| \le \log n + 1$ for all $n$, let
$F(s) = \sum_n a_n n^{-s}$ converge absolutely for $\operatorname{Re} s > 1$, let $x \ge e$,
$0 < h \le 1$, $Q \ge 1$, $M \ge 0$, and suppose that
$|F^{(j)}(1 + 1/\log x + it)| \le M \log(Q(|t| + 3))^K$ for all real $t$ and $0 \le j \le k$.
Then
$$\Bigl|\sum_{1 \le n \le x} a_n\Bigr| \le \frac{C x M \log(3Q)^K}{h (\log x)^k} +
(\log x + 2)\bigl((e^h - 1)x + 1\bigr).$$

Source: Perron's formula with the kernel $1/s^2$, integration by parts and desmoothing;
compare H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 17. -/
theorem exists_norm_sum_le_of_iteratedDeriv_le (k : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (Q M x h : ℝ), 1 ≤ Q → 0 ≤ M → Real.exp 1 ≤ x → 0 < h →
      h ≤ 1 → (∀ n : ℕ, ‖a n‖ ≤ Real.log n + 1) →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) →
      (∀ j ≤ k, ∀ t : ℝ, ‖iteratedDeriv j (LSeries a) ((1 + 1 / Real.log x : ℝ) + t * I)‖ ≤
        M * Real.log (Q * (|t| + 3)) ^ K) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
        C * x * M * Real.log (3 * Q) ^ K / (h * Real.log x ^ k) +
          (Real.log x + 2) * ((Real.exp h - 1) * x + 1) := by
  obtain ⟨CS, hCS, hS⟩ := exists_norm_sum_mul_log_le k hK
  refine ⟨2 * CS * Real.exp 3, by positivity, ?_⟩
  intro a Q M x h hQ hM hx hh0 hh1 ha hsum hder
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlx : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by simp only [σ]; have : 0 < 1 / Real.log x := by positivity
                         linarith
  have hσ2 : σ ≤ 2 := by
    simp only [σ]; have : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; exact hlx
    linarith
  have hL3 : 0 ≤ Real.log (3 * Q) ^ K := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hlogk : 0 < Real.log x ^ k := pow_pos (by linarith) k
  -- bound for the weighted sums at `y = x` and `y = x e^h`
  have hSy : ∀ y : ℝ, x ≤ y → y ≤ x * Real.exp 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * (Real.log (y / n) : ℂ)‖ ≤
        CS * Real.exp 3 * x * M * Real.log (3 * Q) ^ K / Real.log x ^ k := by
    intro y hxy hy
    have hy1 : 1 < y := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) (hx.trans hxy)
    have h1 := hS a σ Q M y hσ1 hσ2 hQ hy1 hsum (fun j hj t => by simpa [σ] using hder j hj t)
    have hlogy : Real.log x ^ k ≤ Real.log y ^ k :=
      pow_le_pow_left₀ (by linarith) (Real.log_le_log hx0 hxy) k
    have hyσ := rpow_one_add_inv_log_le hx hxy hy
    calc _ ≤ CS * y ^ σ * M * Real.log (3 * Q) ^ K / Real.log y ^ k := h1
      _ ≤ CS * (Real.exp 3 * x) * M * Real.log (3 * Q) ^ K / Real.log x ^ k := by
          gcongr
      _ = _ := by ring
  have hxe : x * Real.exp h ≤ x * Real.exp 1 := by gcongr
  have hxle : x ≤ x * Real.exp h := le_mul_of_one_le_right hx0.le (Real.one_le_exp hh0.le)
  have hD := norm_sum_le_of_sum_mul_log a hx0 hh0 (L := Real.log x + 2) (by linarith)
    (fun n hn hnx => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have : Real.log n ≤ Real.log x + h := by
        have := Real.log_le_log hn0 hnx
        rwa [Real.log_mul hx0.ne' (Real.exp_pos h).ne', Real.log_exp] at this
      linarith [ha n])
  have h1 := hSy (x * Real.exp h) hxle hxe
  have h2 := hSy x le_rfl (le_mul_of_one_le_right hx0.le (Real.one_le_exp zero_le_one))
  refine hD.trans (add_le_add_left ?_ _)
  rw [div_le_div_iff₀ hh0 (by positivity)]
  have : (‖∑ n ∈ Finset.Icc 1 ⌊x * Real.exp h⌋₊, a n * (Real.log (x * Real.exp h / n) : ℂ)‖ +
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (Real.log (x / n) : ℂ)‖) ≤
      2 * (CS * Real.exp 3 * x * M * Real.log (3 * Q) ^ K / Real.log x ^ k) := by linarith
  calc _ ≤ 2 * (CS * Real.exp 3 * x * M * Real.log (3 * Q) ^ K / Real.log x ^ k) *
        (h * Real.log x ^ k) := by gcongr
    _ = 2 * CS * Real.exp 3 * x * M * Real.log (3 * Q) ^ K * h := by
        field_simp

end MathlibExt.NumberTheory.SiegelWalfisz
