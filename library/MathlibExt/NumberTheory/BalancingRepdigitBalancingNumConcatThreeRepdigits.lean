/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BalancingRepdigit
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DiophantineApproximation.BakerDavenportNearestIntegerCore

/-!
# Balancing numbers that are concatenations of three repdigits

This file proves `MetaMathlibExt.balancingNum_concatThreeRepdigits`: for every natural number
$k$, if the balancing number $B_k$ is a concatenation of three repdigits, then $B_k = 204$ or
$B_k = 1189$.

## References

* Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
  Repdigits*, INTEGERS 25 (2025), Article A15, Lemma 4.
-/

namespace MetaMathlibExt

namespace balancingNum_concatThreeRepdigits

section

/-! ### The real numbers `α = 3 + 2√2` and `β = 3 - 2√2` -/

/-- The larger root $3 + 2\sqrt{2}$ of the characteristic polynomial $X^2 - 6X + 1$. -/
@[expose] public noncomputable def alp : ℝ := 3 + 2 * Real.sqrt 2

/-- The smaller root $3 - 2\sqrt{2}$ of the characteristic polynomial $X^2 - 6X + 1$. -/
@[expose] public noncomputable def bet : ℝ := 3 - 2 * Real.sqrt 2

private theorem sqrt_two_bounds : 1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

private theorem bet_pos : 0 < bet := by unfold bet; linarith [sqrt_two_bounds.2]
private theorem bet_lt : bet < 0.172 := by unfold bet; linarith [sqrt_two_bounds.1]

/-- The larger root $3 + 2\sqrt{2}$ exceeds $5.8284$. -/
public theorem alp_gt : 5.8284 < alp := by unfold alp; linarith [sqrt_two_bounds.1]

private theorem alp_sq : alp ^ 2 = 6 * alp - 1 := by unfold alp; nlinarith [sqrt_two_sq]
private theorem bet_sq : bet ^ 2 = 6 * bet - 1 := by unfold bet; nlinarith [sqrt_two_sq]

/-- Binet's formula for the balancing numbers. -/
private theorem balancingNum_binet (n : ℕ) :
    (balancingNum n : ℝ) * (4 * Real.sqrt 2) = alp ^ n - bet ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [balancingNum]
  | one => simp [balancingNum, alp, bet]; ring
  | more n ih₀ ih₁ =>
    have e : (balancingNum (n + 2) : ℝ) = 6 * balancingNum (n + 1) - balancingNum n := by
      rw [balancingNum]; push_cast; ring
    rw [e, pow_add alp n 2, pow_add bet n 2, alp_sq, bet_sq]
    linear_combination 6 * ih₁ - ih₀

/-- For every natural number $n$, the difference of $(9\sqrt{2}/8)(3+2\sqrt{2})^n$
and $(9\sqrt{2}/8)(3-2\sqrt{2})^n$ is $9B_n$. -/
public theorem nine_mul_add (n : ℕ) :
    9 * Real.sqrt 2 / 8 * alp ^ n = 9 * (balancingNum n : ℝ) + 9 * Real.sqrt 2 / 8 * bet ^ n := by
  have h := balancingNum_binet n
  have : alp ^ n = (balancingNum n : ℝ) * (4 * Real.sqrt 2) + bet ^ n := by linarith
  rw [this]; ring_nf; rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]; ring

/-- The term $(9\sqrt{2}/8)(3-2\sqrt{2})^n$ is positive for all natural numbers $n$. -/
public theorem t_pos (n : ℕ) : 0 < 9 * Real.sqrt 2 / 8 * bet ^ n := by
  have := bet_pos; have := sqrt_two_bounds.1; positivity

/-- For $n \ge 1$, the term $(9\sqrt{2}/8)(3-2\sqrt{2})^n$ is less than $0.3$. -/
public theorem t_lt (n : ℕ) (hn : 1 ≤ n) : 9 * Real.sqrt 2 / 8 * bet ^ n < 0.3 := by
  have h1 : bet ^ n ≤ bet := by
    calc bet ^ n ≤ bet ^ 1 := pow_le_pow_of_le_one bet_pos.le (by linarith [bet_lt]) hn
      _ = bet := pow_one _
  have := bet_lt; have := sqrt_two_bounds.2; have := bet_pos
  have h2 : 0 ≤ bet ^ n := by positivity
  nlinarith

/-! ### Growth and the real identity for a concatenation -/

/-- Every balancing number is nonnegative. -/
public theorem balancingNum_nonneg (n : ℕ) : 0 ≤ balancingNum n := by
  have h := balancingNum_binet n
  have hb : bet ^ n ≤ alp ^ n := pow_le_pow_left₀ bet_pos.le (by linarith [bet_lt, alp_gt]) n
  have hs : (0 : ℝ) < 4 * Real.sqrt 2 := by have := sqrt_two_bounds.1; positivity
  have : (0 : ℝ) ≤ balancingNum n := by nlinarith
  exact_mod_cast this

/-- For $n \ge 1$, the balancing number $B_n$ is at least $(3 + 2\sqrt{2})^{n-1}$. -/
public theorem alp_pow_pred_le (n : ℕ) (hn : 1 ≤ n) : alp ^ (n - 1) ≤ balancingNum n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := balancingNum_binet (m + 1)
  simp only [Nat.add_sub_cancel]
  have hab : alp - 4 * Real.sqrt 2 = bet := by unfold alp bet; ring
  have hb : bet ^ m ≤ alp ^ m := pow_le_pow_left₀ bet_pos.le (by linarith [bet_lt, alp_gt]) m
  have hs : (0 : ℝ) < 4 * Real.sqrt 2 := by have := sqrt_two_bounds.1; positivity
  have hbp := bet_pos
  -- B * 4√2 = α^{m+1} - β^{m+1} ≥ 4√2 α^m
  have key : (balancingNum (m + 1) : ℝ) * (4 * Real.sqrt 2) - 4 * Real.sqrt 2 * alp ^ m =
      bet * (alp ^ m - bet ^ m) := by
    rw [h, pow_succ, pow_succ, ← hab]; ring
  have : 0 ≤ bet * (alp ^ m - bet ^ m) := mul_nonneg hbp.le (by linarith)
  nlinarith

/-- The real identity behind a concatenation of three repdigits. -/
private theorem real_eq_of_concat {k d₁ d₂ d₃ m₁ m₂ m₃ : ℕ}
    (heq : 9 * (balancingNum k).toNat = d₁ * (10 ^ m₁ - 1) * 10 ^ (m₂ + m₃) +
      d₂ * (10 ^ m₂ - 1) * 10 ^ m₃ + d₃ * (10 ^ m₃ - 1)) :
    9 * (balancingNum k : ℝ) = d₁ * ((10 : ℝ) ^ m₁ - 1) * 10 ^ (m₂ + m₃) +
      d₂ * ((10 : ℝ) ^ m₂ - 1) * 10 ^ m₃ + d₃ * ((10 : ℝ) ^ m₃ - 1) := by
  have h1 : 1 ≤ 10 ^ m₁ := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 10 ^ m₂ := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 10 ^ m₃ := Nat.one_le_pow _ _ (by norm_num)
  have hc := congrArg (Nat.cast : ℕ → ℝ) heq
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3] at hc
  have hn : ((balancingNum k).toNat : ℝ) = balancingNum k := by
    have := Int.toNat_of_nonneg (balancingNum_nonneg k)
    exact_mod_cast this
  rw [hn] at hc
  exact hc

/-- For real $u$ with $|u| \le 9$ and natural $e$, one has $|u 10^e| \le 9 \cdot 10^e$. -/
public theorem abs_mul_pow_le {u : ℝ} (hu : |u| ≤ 9) (e : ℕ) :
    |u * (10 : ℝ) ^ e| ≤ 9 * 10 ^ e := by
  rw [abs_mul]
  simpa only [abs_pow, abs_of_pos (show (0 : ℝ) < 10 by norm_num)] using
    mul_le_mul_of_nonneg_right hu (abs_nonneg ((10 : ℝ) ^ e))

/-! ### Certified logarithms -/

open Real

/-- Partial sums of the series of `log (1 + y) - log (1 - y)`. -/
private noncomputable def atS (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 2 * (1 / (2 * (j : ℝ) + 1)) * y ^ (2 * j + 1)

private theorem atanh_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    atS y n ≤ log (1 + y) - log (1 - y) ∧
    log (1 + y) - log (1 - y) ≤
      atS y n + 2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2)) := by
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have h := hasSum_log_sub_log_of_abs_lt_one habs
  have hf0 : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) := fun k => by positivity
  constructor
  · exact sum_le_hasSum (Finset.range n) (fun i _ => hf0 i) h
  · have htail := (hasSum_nat_add_iff' n).mpr h
    have hy2 : y ^ 2 < 1 := by nlinarith
    have hg : HasSum (fun k : ℕ => 2 * y ^ (2 * n + 1) / (2 * n + 1) * (y ^ 2) ^ k)
        (2 * y ^ (2 * n + 1) / (2 * n + 1) * (1 - y ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left _
    have hle := hasSum_le (fun k => ?_) htail hg
    · have h1y : 0 < 1 - y ^ 2 := by linarith
      have : 2 * y ^ (2 * n + 1) / (2 * n + 1) * (1 - y ^ 2)⁻¹ =
          2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2)) := by
        field_simp
      unfold atS; linarith
    · push_cast
      have h1 : y ^ (2 * (k + n) + 1) = y ^ (2 * n + 1) * (y ^ 2) ^ k := by ring
      rw [h1]
      have hk : (1 : ℝ) / (2 * ((k : ℝ) + n) + 1) ≤ 1 / (2 * n + 1) := by
        apply one_div_le_one_div_of_le (by positivity); have : (0 : ℝ) ≤ k := by positivity
        linarith
      have hp : 0 ≤ y ^ (2 * n + 1) * (y ^ 2) ^ k := by positivity
      calc 2 * (1 / (2 * ((k : ℝ) + n) + 1)) * (y ^ (2 * n + 1) * (y ^ 2) ^ k)
          ≤ 2 * (1 / (2 * n + 1)) * (y ^ (2 * n + 1) * (y ^ 2) ^ k) := by gcongr
        _ = 2 * y ^ (2 * n + 1) / (2 * n + 1) * (y ^ 2) ^ k := by ring

/-- Rational partial sums of the same series. -/
private def atQ (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atQ y n + 2 * (1 / (2 * n + 1)) * y ^ (2 * n + 1)

private theorem atQ_cast (y : ℚ) (n : ℕ) : ((atQ y n : ℚ) : ℝ) = atS (y : ℝ) n := by
  have term (i : ℕ) :
      ((2 * (1 / (2 * i + 1)) * y ^ (2 * i + 1) : ℚ) : ℝ) =
      2 * (1 / (2 * (i : ℝ) + 1)) * (y : ℝ) ^ (2 * i + 1) := by push_cast; ring
  induction n with
  | zero => simp [atQ, atS]
  | succ n ih =>
    rw [atQ, Rat.cast_add, term, ih]
    exact (Finset.sum_range_succ _ n).symm

private theorem log_bounds_of (y : ℚ) (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) (lo hi : ℚ)
    (hlo : lo ≤ atQ y n)
    (hhi : atQ y n + 2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2)) ≤ hi) :
    (lo : ℝ) ≤ Real.log (1 + y) - Real.log (1 - y) ∧
      Real.log (1 + y) - Real.log (1 - y) ≤ hi := by
  have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hy1' : (y : ℝ) < 1 := by exact_mod_cast hy1
  obtain ⟨h1, h2⟩ := atanh_bounds hy0' hy1' n
  rw [← atQ_cast] at h1 h2
  have hlo' : (lo : ℝ) ≤ atQ y n := by exact_mod_cast hlo
  have hhi' : ((atQ y n + 2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2)) : ℚ) : ℝ) ≤ hi := by
    exact_mod_cast hhi
  push_cast at hhi'
  exact ⟨hlo'.trans h1, h2.trans hhi'⟩

private def u2lo : ℚ :=
  (693147180559945309417232121458176568075500134360255254120 * 10 ^ 58 +
    6800094933936219696947156058633269964186875420014810205706 : ℚ) / 10 ^ 115
private def u2hi : ℚ :=
  (693147180559945309417232121458176568075500134360255254120 * 10 ^ 58 +
    6800094933936219696947156058633269964186875420014810205707 : ℚ) / 10 ^ 115
private def u3lo : ℚ :=
  (405465108108164381978013115464349136571990423462494197614 * 10 ^ 58 +
    143241441006712489142512677524278173134012459685480453871 : ℚ) / 10 ^ 115
private def u3hi : ℚ :=
  (405465108108164381978013115464349136571990423462494197614 * 10 ^ 58 +
    143241441006712489142512677524278173134012459685480453872 : ℚ) / 10 ^ 115
private def u5lo : ℚ :=
  (223143551314209755766295090309834503374601085548007213671 * 10 ^ 58 +
    2878724873917437682683334184072241003422357159633409805741 : ℚ) / 10 ^ 115
private def u5hi : ℚ :=
  (223143551314209755766295090309834503374601085548007213671 * 10 ^ 58 +
    2878724873917437682683334184072241003422357159633409805742 : ℚ) / 10 ^ 115
private def u7lo : ℚ :=
  (133531392624522623146343620931349974589415673498904573902 * 10 ^ 58 +
    6498785426010031570148790299314824013845356329427488558609 : ℚ) / 10 ^ 115
private def u7hi : ℚ :=
  (133531392624522623146343620931349974589415673498904573902 * 10 ^ 58 +
    6498785426010031570148790299314824013845356329427488558610 : ℚ) / 10 ^ 115
private def ualo : ℚ :=
  (1762747174039086050465218649959584618056320656523270821506 * 10 ^ 58 +
    5912173067543684440521756674137838205120857134796323842128 : ℚ) / 10 ^ 115
private def uahi : ℚ :=
  (1762747174039086050465218649959584618056320656523270821506 * 10 ^ 58 +
    5912173067543684440521756674137838205120857134796323842130 : ℚ) / 10 ^ 115
private def s2lo : ℚ :=
  (1414213562373095048801688724209698078569671875376948073176 * 10 ^ 58 +
    6797379907324784621070388503875343276415727350138462309122 : ℚ) / 10 ^ 115
private def s2hi : ℚ :=
  (1414213562373095048801688724209698078569671875376948073176 * 10 ^ 58 +
    6797379907324784621070388503875343276415727350138462309123 : ℚ) / 10 ^ 115

private theorem u2_bounds : (u2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ u2hi := by
  have h := log_bounds_of (1 / 3) (by norm_num) (by norm_num) 125 u2lo u2hi
    (by decide +kernel) (by decide +kernel)
  have e : Real.log (1 + ((1 / 3 : ℚ) : ℝ)) - Real.log (1 - ((1 / 3 : ℚ) : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rwa [e] at h

private theorem u3_bounds : (u3lo : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ u3hi := by
  have h := log_bounds_of (1 / 5) (by norm_num) (by norm_num) 90 u3lo u3hi
    (by decide +kernel) (by decide +kernel)
  have e : Real.log (1 + ((1 / 5 : ℚ) : ℝ)) - Real.log (1 - ((1 / 5 : ℚ) : ℝ)) =
      Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rwa [e] at h

private theorem u5_bounds : (u5lo : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ u5hi := by
  have h := log_bounds_of (1 / 9) (by norm_num) (by norm_num) 65 u5lo u5hi
    (by decide +kernel) (by decide +kernel)
  have e : Real.log (1 + ((1 / 9 : ℚ) : ℝ)) - Real.log (1 - ((1 / 9 : ℚ) : ℝ)) =
      Real.log (5 / 4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rwa [e] at h

private theorem u7_bounds : (u7lo : ℝ) ≤ Real.log (8 / 7) ∧ Real.log (8 / 7) ≤ u7hi := by
  have h := log_bounds_of (1 / 15) (by norm_num) (by norm_num) 55 u7lo u7hi
    (by decide +kernel) (by decide +kernel)
  have e : Real.log (1 + ((1 / 15 : ℚ) : ℝ)) - Real.log (1 - ((1 / 15 : ℚ) : ℝ)) =
      Real.log (8 / 7) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rwa [e] at h

/-- `Σ_{j<n} (1/2)^j / (2j+1)`. -/
private def tQ : ℕ → ℚ
  | 0 => 0
  | n + 1 => tQ n + (1 / 2) ^ n / (2 * n + 1)

private theorem atS_sqrt_half (n : ℕ) :
    atS (Real.sqrt 2 / 2) n = Real.sqrt 2 * ((tQ n : ℚ) : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp [atS, tQ]
  | succ n ih =>
    unfold atS at ih ⊢
    rw [Finset.sum_range_succ, ih, tQ]
    push_cast
    have : (Real.sqrt 2 / 2) ^ (2 * n + 1) = Real.sqrt 2 / 2 * (1 / 2) ^ n := by
      rw [pow_succ, pow_mul, div_pow, hs]; ring
    rw [this]; ring

private theorem sqrt2_bounds : (s2lo : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ s2hi := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    have : s2lo ^ 2 ≤ 2 := by decide +kernel
    exact_mod_cast this
  · rw [Real.sqrt_le_left]
    · have : 2 ≤ s2hi ^ 2 := by decide +kernel
      exact_mod_cast this
    · have : (0 : ℚ) ≤ s2hi := by decide +kernel
      exact_mod_cast this

private theorem ua_bounds :
    (ualo : ℝ) ≤ Real.log (3 + 2 * Real.sqrt 2) ∧ Real.log (3 + 2 * Real.sqrt 2) ≤ uahi := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hy1 : Real.sqrt 2 / 2 < 1 := by linarith
  obtain ⟨h1, h2⟩ := atanh_bounds (by positivity) hy1 380
  have e : Real.log (1 + Real.sqrt 2 / 2) - Real.log (1 - Real.sqrt 2 / 2) =
      Real.log (3 + 2 * Real.sqrt 2) := by
    rw [← Real.log_div (by positivity) (by linarith)]
    congr 1
    rw [div_eq_iff (by linarith)]
    linear_combination hs
  rw [e, atS_sqrt_half] at h1 h2
  have herr : ∀ n : ℕ, 2 * (Real.sqrt 2 / 2) ^ (2 * n + 1) /
      ((2 * (n : ℕ) + 1) * (1 - (Real.sqrt 2 / 2) ^ 2)) =
      Real.sqrt 2 * (((2 * (1 / 2) ^ n / (2 * n + 1) : ℚ)) : ℝ) := by
    intro n
    have hq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, hs]; norm_num
    rw [pow_succ (Real.sqrt 2 / 2) (2 * n), pow_mul (Real.sqrt 2 / 2) 2 n, hq]
    push_cast
    field_simp
    ring
  rw [herr 380] at h2
  obtain ⟨sl, sh⟩ := sqrt2_bounds
  have ht0 : (0 : ℝ) ≤ ((tQ 380 : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ tQ 380 := by decide +kernel
    exact_mod_cast this
  have hE0 : (0 : ℝ) ≤ (((2 * (1 / 2) ^ 380 / (2 * 380 + 1) : ℚ)) : ℝ) := by positivity
  constructor
  · have hq : ualo ≤ s2lo * tQ 380 := by decide +kernel
    have hq' : (ualo : ℝ) ≤ s2lo * tQ 380 := by exact_mod_cast hq
    nlinarith
  · have hq : s2hi * (tQ 380 + 2 * (1 / 2) ^ 380 / (2 * 380 + 1)) ≤ uahi := by decide +kernel
    have hq' : (s2hi : ℝ) * ((tQ 380 : ℝ) + ((2 * (1 / 2) ^ 380 / (2 * 380 + 1) : ℚ) : ℝ)) ≤
        uahi := by
      exact_mod_cast hq
    nlinarith

end

section

open Real

private theorem num_bounds :
    (6931 / 10000) ≤ Real.log 2 ∧ Real.log 2 ≤ (6932 / 10000) ∧ (4054 / 10000) ≤ Real.log (3 / 2) ∧
    Real.log (3 / 2) ≤ (4055 / 10000) ∧ (2231 / 10000) ≤ Real.log (5 / 4) ∧
    Real.log (5 / 4) ≤ (2232 / 10000) ∧
    (17627 / 10000) ≤ Real.log alp ∧ Real.log alp ≤ (17628 / 10000) := by
  obtain ⟨a1, a2⟩ := u2_bounds
  obtain ⟨b1, b2⟩ := u3_bounds
  obtain ⟨c1, c2⟩ := u5_bounds
  obtain ⟨d1, d2⟩ := ua_bounds
  have e1 : (6931 / 10000 : ℝ) ≤ u2lo := by
    have : (6931 / 10000 : ℚ) ≤ u2lo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e2 : (u2hi : ℝ) ≤ (6932 / 10000) := by
    have : u2hi ≤ (6932 / 10000 : ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e3 : (4054 / 10000 : ℝ) ≤ u3lo := by
    have : (4054 / 10000 : ℚ) ≤ u3lo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e4 : (u3hi : ℝ) ≤ (4055 / 10000) := by
    have : u3hi ≤ (4055 / 10000 : ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e5 : (2231 / 10000 : ℝ) ≤ u5lo := by
    have : (2231 / 10000 : ℚ) ≤ u5lo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e6 : (u5hi : ℝ) ≤ (2232 / 10000) := by
    have : u5hi ≤ (2232 / 10000 : ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e7 : (17627 / 10000 : ℝ) ≤ ualo := by
    have : (17627 / 10000 : ℚ) ≤ ualo := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have e8 : (uahi : ℝ) ≤ (17628 / 10000) := by
    have : uahi ≤ (17628 / 10000 : ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have ha : alp = 3 + 2 * Real.sqrt 2 := rfl
  rw [ha]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

end

section

open Real

/-! ### Interval arithmetic on linear forms in the base logarithms -/

/-- Lower bound of `c * v` for `v ∈ [lo, hi]`. -/
private def lbt (c lo hi : ℚ) : ℚ := if 0 ≤ c then c * lo else c * hi

private theorem lbt_le (c lo hi : ℚ) (v : ℝ) (h1 : (lo : ℝ) ≤ v) (h2 : v ≤ hi) :
    ((lbt c lo hi : ℚ) : ℝ) ≤ c * v := by
  unfold lbt
  split_ifs with h
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast h)
  · push_cast
    have : (c : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    nlinarith

/-- Lower bound of `c2 log 2 + c3 log (3/2) + c5 log (5/4) + c7 log (8/7) + ca log α + cw w`. -/
private def LB (c2 c3 c5 c7 ca cw wlo whi : ℚ) : ℚ :=
  lbt c2 u2lo u2hi + lbt c3 u3lo u3hi + lbt c5 u5lo u5hi + lbt c7 u7lo u7hi +
    lbt ca ualo uahi + lbt cw wlo whi

private theorem LB_le (c2 c3 c5 c7 ca cw wlo whi : ℚ) (w : ℝ) (hw1 : (wlo : ℝ) ≤ w)
    (hw2 : w ≤ whi) :
    ((LB c2 c3 c5 c7 ca cw wlo whi : ℚ) : ℝ) ≤ c2 * Real.log 2 + c3 * Real.log (3 / 2) +
      c5 * Real.log (5 / 4) + c7 * Real.log (8 / 7) + ca * Real.log alp + cw * w := by
  unfold LB
  push_cast
  have a2 := lbt_le c2 _ _ _ u2_bounds.1 u2_bounds.2
  have a3 := lbt_le c3 _ _ _ u3_bounds.1 u3_bounds.2
  have a5 := lbt_le c5 _ _ _ u5_bounds.1 u5_bounds.2
  have a7 := lbt_le c7 _ _ _ u7_bounds.1 u7_bounds.2
  have aa := lbt_le ca _ _ _ ua_bounds.1 ua_bounds.2
  have aw := lbt_le cw _ _ _ hw1 hw2
  have ha : alp = 3 + 2 * Real.sqrt 2 := rfl
  rw [ha]
  linarith

private def mid (lo hi : ℚ) : ℚ := (lo + hi) / 2

/-- An upper bound for `|q log α - p log 10|`. -/
private def Uq (q p : ℤ) : ℚ := max (-LB (3 * p) 0 p 0 (-q) 0 0 0) (-LB (-3 * p) 0 (-p) 0 q 0 0 0)

/-- The integer part of an approximation of `q μ`. -/
private def nq (q : ℤ) (c2 c3 c5 c7 cw wlo whi : ℚ) : ℤ :=
  ⌊(q : ℚ) * (c2 * mid u2lo u2hi + c3 * mid u3lo u3hi + c5 * mid u5lo u5hi +
    c7 * mid u7lo u7hi + cw * mid wlo whi) / (3 * mid u2lo u2hi + mid u5lo u5hi)⌋

/-- The check of one reduction case: the numerator of `μ` is
`c2 log 2 + c3 log (3/2) + c5 log (5/4) + c7 log (8/7) + cw w`, its denominator `log 10`,
and `κ = log α / log 10`. -/
private def checkCase (q p : ℤ) (M δ0 c2 c3 c5 c7 cw wlo whi : ℚ) : Bool :=
  let U := Uq q p
  let δ := δ0 + M * U * (10000 / 23024)
  let n := nq q c2 c3 c5 c7 cw wlo whi
  decide (0 ≤ U) &&
  decide (0 ≤ LB (q * c2 - 3 * (n + δ)) (q * c3) (q * c5 - (n + δ)) (q * c7) 0 (q * cw) wlo whi) &&
  decide (0 ≤ LB (3 * (n + 1 - δ) - q * c2) (-(q * c3)) ((n + 1 - δ) - q * c5) (-(q * c7)) 0
    (-(q * cw)) wlo whi)

private theorem Uq_spec (q p : ℤ) :
    (q : ℝ) * Real.log alp - p * (3 * Real.log 2 + Real.log (5 / 4)) ≤ Uq q p ∧
    (p : ℝ) * (3 * Real.log 2 + Real.log (5 / 4)) - q * Real.log alp ≤ Uq q p := by
  have z0 : ((0 : ℚ) : ℝ) ≤ 0 := by simp
  have k1 := LB_le (3 * p) 0 p 0 (-q) 0 0 0 0 z0 (by simp)
  have k2 := LB_le (-3 * p) 0 (-p) 0 q 0 0 0 0 z0 (by simp)
  have m1 : ((-LB (3 * p) 0 p 0 (-q) 0 0 0 : ℚ) : ℝ) ≤ Uq q p := by
    unfold Uq; exact_mod_cast le_max_left _ _
  have m2 : ((-LB (-3 * p) 0 (-p) 0 q 0 0 0 : ℚ) : ℝ) ≤ Uq q p := by
    unfold Uq; exact_mod_cast le_max_right _ _
  push_cast at k1 k2 m1 m2
  constructor <;> linarith

private theorem log_ten_eq' : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
  rw [Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

private theorem log_ten_pos' : 2.3024 ≤ Real.log 10 := by
  have a := u2_bounds.1; have b := u5_bounds.1
  have e1 : ((6931 / 10000 : ℚ) : ℝ) ≤ u2lo := by
    have : (6931 / 10000 : ℚ) ≤ u2lo := by decide +kernel
    exact_mod_cast this
  have e2 : ((2231 / 10000 : ℚ) : ℝ) ≤ u5lo := by
    have : (2231 / 10000 : ℚ) ≤ u5lo := by decide +kernel
    exact_mod_cast this
  push_cast at e1 e2
  rw [log_ten_eq']; linarith

private theorem dist_round_ge (x : ℝ) (n : ℤ) (δ : ℝ) (h1 : n + δ ≤ x) (h2 : x ≤ n + 1 - δ) :
    δ ≤ |x - round x| := by
  rcases le_or_gt (round x) n with h | h
  · have : ((round x : ℤ) : ℝ) ≤ n := by exact_mod_cast h
    have := le_abs_self (x - round x); linarith
  · have : (n : ℝ) + 1 ≤ round x := by exact_mod_cast h
    have := neg_abs_le (x - round x); linarith

/-- Soundness of `checkCase`. -/
private theorem checkCase_sound (q : ℕ) (hq : 0 < q) (p : ℤ) (M : ℕ)
    (δ0 c2 c3 c5 c7 cw wlo whi : ℚ) (w : ℝ)
    (hw1 : (wlo : ℝ) ≤ w) (hw2 : w ≤ whi)
    (h : checkCase q p M δ0 c2 c3 c5 c7 cw wlo whi = true)
    (u : ℕ) (hu : u ≤ M) (v : ℤ) (m : ℕ)
    (hlt : |(u : ℝ) * (Real.log alp / Real.log 10) - v +
      (c2 * Real.log 2 + c3 * Real.log (3 / 2) + c5 * Real.log (5 / 4) +
        c7 * Real.log (8 / 7) + cw * w) / Real.log 10| < 9.6 / 10 ^ m) :
    (10 : ℝ) ^ m * δ0 < 9.6 * q := by
  simp only [checkCase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hU0, hA⟩, hB⟩ := h
  have hUs := Uq_spec q p
  generalize Uq q p = U at hU0 hA hB hUs
  generalize nq q c2 c3 c5 c7 cw wlo whi = n at hA hB
  have hL10 := log_ten_eq'
  have hL10p := log_ten_pos'
  set num := c2 * Real.log 2 + c3 * Real.log (3 / 2) + c5 * Real.log (5 / 4) +
    c7 * Real.log (8 / 7) + cw * w with hnum
  have hUa : (q : ℝ) * Real.log alp - p * Real.log 10 ≤ U := by
    have := hUs.1; push_cast at this; rw [hL10]; linarith
  have hUb : (p : ℝ) * Real.log 10 - q * Real.log alp ≤ U := by
    have := hUs.2; push_cast at this; rw [hL10]; linarith
  -- the position of `q μ`
  have hA'' := le_trans (Rat.cast_le.mpr hA) (LB_le _ _ _ _ _ _ wlo whi w hw1 hw2)
  have hB'' := le_trans (Rat.cast_le.mpr hB) (LB_le _ _ _ _ _ _ wlo whi w hw1 hw2)
  push_cast at hA'' hB''
  set δ : ℚ := δ0 + M * U * (10000 / 23024) with hδ
  have hpos : 0 < Real.log 10 := by linarith
  have e1 : (n : ℝ) + δ ≤ num / Real.log 10 * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, hL10, hnum, hδ]; push_cast; linarith
  have e2 : num / Real.log 10 * q ≤ n + 1 - δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, hL10, hnum, hδ]; push_cast; linarith
  have hd := dist_round_ge _ n δ e1 e2
  -- the position of `q κ`
  have hk : |Real.log alp / Real.log 10 * q - round (Real.log alp / Real.log 10 * q)| ≤
      U / 2.3024 := by
    refine le_trans (round_le _ p) ?_
    rw [show Real.log alp / Real.log 10 * q - p = (q * Real.log alp - p * Real.log 10) /
      Real.log 10 by field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hU0' : (0 : ℝ) ≤ U := by exact_mod_cast hU0
    have : |(q : ℝ) * Real.log alp - p * Real.log 10| ≤ U := abs_le.mpr ⟨by linarith, hUa⟩
    calc |(q : ℝ) * Real.log alp - p * Real.log 10| ≤ U := this
      _ ≤ U / 2.3024 * Real.log 10 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith
  have core := nearestInteger_reduction_core q M u (Real.log alp / Real.log 10) (num / Real.log 10)
    v hu _ rfl
  have hM : (0 : ℝ) ≤ M := by positivity
  have hε : (δ0 : ℝ) ≤ |num / Real.log 10 * q - round (num / Real.log 10 * q)| -
      M * |Real.log alp / Real.log 10 * q - round (Real.log alp / Real.log 10 * q)| := by
    have := mul_le_mul_of_nonneg_left hk hM
    rw [hδ] at hd; push_cast at hd
    have e : (M : ℝ) * (U / 2.3024) = M * U * (10000 / 23024) := by ring
    linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have := mul_le_mul_of_nonneg_left hlt.le hq0
  have h10 : (0 : ℝ) < 10 ^ m := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : (δ0 : ℝ) < 9.6 * q / 10 ^ m := by
    calc (δ0 : ℝ) ≤ q * |(u : ℝ) * (Real.log alp / Real.log 10) - v + num / Real.log 10| :=
          le_trans hε core
      _ < q * (9.6 / 10 ^ m) := mul_lt_mul_of_pos_left hlt hqr
      _ = 9.6 * q / 10 ^ m := by ring
  rw [lt_div_iff₀ h10] at hf; linarith

/-! ### The first reduction -/

private def q0 : ℕ := 40996083654365229123881437643538362289164843225821
private def p0 : ℤ := 31384608033936033681158242427399883326254064755347
private def q1 : ℕ := 234623226316364793130070640598694739671955806867513
private def p1 : ℤ := 179616132498854171777444482362306784341147368087810

/-- The index bound $6 \cdot 10^{48}$ used in the logarithmic reductions. -/
@[expose] public def M0 : ℕ := 6 * 10 ^ 48

/-- Coefficients of `log d` in `log 2, log (3/2), log (5/4), log (8/7)`. -/
private def ld : ℕ → ℚ × ℚ × ℚ × ℚ
  | 2 => (1, 0, 0, 0)
  | 3 => (1, 1, 0, 0)
  | 4 => (2, 0, 0, 0)
  | 5 => (2, 0, 1, 0)
  | 6 => (2, 1, 0, 0)
  | 7 => (3, 0, 0, -1)
  | 8 => (3, 0, 0, 0)
  | 9 => (2, 2, 0, 0)
  | _ => (0, 0, 0, 0)

private def checkR1 (d : ℕ) : Bool :=
  checkCase q0 p0 M0 (1 / 100) (-1 / 2 - (ld d).1) (2 - (ld d).2.1) (-(ld d).2.2.1)
    (-(ld d).2.2.2) 0 0 0

private theorem checkR1_all : ∀ d : Fin 10, 1 ≤ d.val → checkR1 d.val = true := by
  decide +kernel

/-! ### The second reduction -/

/-- The rational `y` with `(1 + y) / (1 - y) = D₂ / (d₁ 10^m₁)`. -/
private def yR2 (d1 d2 m1 : ℕ) : ℚ := ((d2 : ℚ) - d1) / (2 * d1 * 10 ^ m1 - d1 + d2)

private def nR2 (m1 : ℕ) : ℕ := 62 / m1 + 2

private def errQ (y : ℚ) (n : ℕ) : ℚ := 2 * y ^ (2 * n + 1) / ((2 * n + 1) * (1 - y ^ 2))

/-- Bounds for `log ((1 + y) / (1 - y))`. -/
private def wlo (y : ℚ) (n : ℕ) : ℚ :=
  if 0 ≤ y then atQ y n else -(atQ (-y) n + errQ (-y) n)
private def whi (y : ℚ) (n : ℕ) : ℚ :=
  if 0 ≤ y then atQ y n + errQ y n else -atQ (-y) n

private def checkR2case (d1 d2 m1 : ℕ) : Bool :=
  let y := yR2 d1 d2 m1
  let n := nR2 m1
  let c2 := -1 / 2 - (ld d1).1 - 3 * m1
  let c3 := 2 - (ld d1).2.1
  let c5 := -(ld d1).2.2.1 - m1
  let c7 := -(ld d1).2.2.2
  checkCase q0 p0 M0 (1 / 10 ^ 4) c2 c3 c5 c7 (-1) (wlo y n) (whi y n) ||
  checkCase q1 p1 M0 (1 / 10 ^ 4) c2 c3 c5 c7 (-1) (wlo y n) (whi y n)

/-- The second-reduction cases with first digit `d1`. -/
private def checkR2row (d1 : ℕ) : Bool :=
  (List.range 10).all fun d2 =>
    (d1 == d2) || (List.range 52).all fun i => checkR2case d1 d2 (i + 1)

private theorem checkR2_row1 : checkR2row 1 = true := by decide +kernel

private theorem checkR2_row2 : checkR2row 2 = true := by decide +kernel

private theorem checkR2_row3 : checkR2row 3 = true := by decide +kernel

private theorem checkR2_row4 : checkR2row 4 = true := by decide +kernel

private theorem checkR2_row5 : checkR2row 5 = true := by decide +kernel

private theorem checkR2_row6 : checkR2row 6 = true := by decide +kernel

private theorem checkR2_row7 : checkR2row 7 = true := by decide +kernel

private theorem checkR2_row8 : checkR2row 8 = true := by decide +kernel

private theorem checkR2_row9 : checkR2row 9 = true := by decide +kernel

private theorem checkR2_rows (d1 : ℕ) (h1 : 1 ≤ d1) (h9 : d1 ≤ 9) : checkR2row d1 = true := by
  interval_cases d1
  · exact checkR2_row1
  · exact checkR2_row2
  · exact checkR2_row3
  · exact checkR2_row4
  · exact checkR2_row5
  · exact checkR2_row6
  · exact checkR2_row7
  · exact checkR2_row8
  · exact checkR2_row9

end

section

/-- The Lucas-balancing sequence with $C_0=1$ and $C_1=3$, given by
`cb n = lucasBalancingNum (n + 1)` in the shifted indexing. -/
public abbrev cb (n : ℕ) : ℤ := lucasBalancingNum (n + 1)

private theorem step_B (n : ℕ) : balancingNum (n + 1) = 3 * balancingNum n + cb n ∧
    cb (n + 1) = 8 * balancingNum n + 3 * cb n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e1 : balancingNum (n + 2) = 6 * balancingNum (n + 1) - balancingNum n := rfl
    have e2 : cb (n + 2) = 6 * cb (n + 1) - cb n := rfl
    change balancingNum (n + 2) = 3 * balancingNum (n + 1) + cb (n + 1) ∧
      cb (n + 2) = 8 * balancingNum (n + 1) + 3 * cb (n + 1)
    rw [e1, e2, ih.1, ih.2]
    constructor <;> ring

private theorem add_B (m n : ℕ) :
    balancingNum (m + n) = balancingNum m * cb n + cb m * balancingNum n ∧
    cb (m + n) = cb m * cb n + 8 * balancingNum m * balancingNum n := by
  induction n with
  | zero => simp [balancingNum, show cb 0 = 1 from rfl]
  | succ n ih =>
    rw [← add_assoc, (step_B (m + n)).1, (step_B (m + n)).2, ih.1, ih.2, (step_B n).1,
      (step_B n).2]
    constructor <;> ring

private theorem pell_B (n : ℕ) : cb n ^ 2 - 8 * balancingNum n ^ 2 = 1 := by
  induction n with
  | zero => simp [balancingNum, show cb 0 = 1 from rfl]
  | succ n ih => rw [(step_B n).1, (step_B n).2]; linear_combination ih

private theorem cb_odd (n : ℕ) : Odd (cb n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rw [(step_B n).2]
    obtain ⟨t, ht⟩ := ih
    exact ⟨4 * balancingNum n + 3 * t + 1, by rw [ht]; ring⟩

/-- `B_{2^j} = 2^j × odd` and `C_{2^j} ≡ 1 (mod 2^{j+1})`. -/
private theorem pow_two_facts (j : ℕ) : (∃ t : ℤ, balancingNum (2 ^ j) = 2 ^ j * (2 * t + 1)) ∧
    (∃ s : ℤ, cb (2 ^ j) = 1 + 2 ^ (j + 1) * s) := by
  induction j with
  | zero => exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | succ j ih =>
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := ih
    have hd := add_B (2 ^ j) (2 ^ j)
    rw [← two_mul, ← pow_succ'] at hd
    have hp := pell_B (2 ^ j)
    constructor
    · refine ⟨t + 2 ^ j * s * (2 * t + 1), ?_⟩
      rw [hd.1, ht, hs]; ring
    · refine ⟨2 * s * (1 + 2 ^ j * s), ?_⟩
      rw [hd.2]
      have h8 : 8 * balancingNum (2 ^ j) ^ 2 = cb (2 ^ j) ^ 2 - 1 := by linarith
      have : cb (2 ^ j) * cb (2 ^ j) + 8 * balancingNum (2 ^ j) * balancingNum (2 ^ j) =
          2 * cb (2 ^ j) ^ 2 - 1 := by nlinarith
      rw [this, hs]; ring

/-- Shifting the index by `2^j` adds `2^j` modulo `2^{j+1}`. -/
private theorem shift (j k : ℕ) :
    balancingNum (k + 2 ^ j) ≡ balancingNum k + 2 ^ j [ZMOD 2 ^ (j + 1)] := by
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := pow_two_facts j
  obtain ⟨o, ho⟩ := cb_odd k
  rw [(add_B k (2 ^ j)).1, ht, hs, ho]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  refine ⟨balancingNum k * s + (o * (2 * t + 1) + t), ?_⟩
  ring

private theorem period (j k : ℕ) : balancingNum (k + 2 ^ j) ≡ balancingNum k [ZMOD 2 ^ j] := by
  have h := shift j k
  have h2 : (2 : ℤ) ^ j ∣ 2 ^ (j + 1) := pow_dvd_pow 2 (Nat.le_succ j)
  have := Int.ModEq.of_dvd h2 h
  refine this.trans ?_
  rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩

private theorem period_mod (j k : ℕ) : balancingNum k ≡ balancingNum (k % 2 ^ j) [ZMOD 2 ^ j] := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 2 ^ j
    · rw [Nat.mod_eq_of_lt hk]
    · have hle : 2 ^ j ≤ k := Nat.le_of_not_lt hk
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 ^ j := ⟨k - 2 ^ j, by omega⟩
      have hr : r < r + 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
      rw [Nat.add_mod_right]
      exact (period j r).trans (ih r hr)

private theorem no_shift (j a : ℕ)
    (h : balancingNum a ≡ balancingNum (a + 2 ^ j) [ZMOD 2 ^ (j + 1)]) : False := by
  have hs := shift j a
  have h1 : balancingNum a + 2 ^ j ≡ balancingNum a + 0 [ZMOD 2 ^ (j + 1)] := by
    rw [add_zero]; exact hs.symm.trans h.symm
  have h2 := Int.ModEq.add_left_cancel' _ h1
  have h3 : (2 : ℤ) ^ (j + 1) ∣ 2 ^ j := (Int.modEq_zero_iff_dvd).mp h2
  have h4 := Int.le_of_dvd (by positivity) h3
  have : (0 : ℤ) < 2 ^ j := by positivity
  rw [pow_succ] at h4; linarith

/-- For any natural $j$, if $B_k$ and $B_l$ are congruent modulo $2^j$, then their
natural indices $k$ and $l$ are congruent modulo $2^j$. -/
public theorem inj_mod (j : ℕ) : ∀ k l : ℕ, balancingNum k ≡ balancingNum l [ZMOD 2 ^ j] →
    k ≡ l [MOD 2 ^ j] := by
  induction j with
  | zero => intro k l _; simp [Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    intro k l h
    have h2 : (2 : ℤ) ^ j ∣ 2 ^ (j + 1) := pow_dvd_pow 2 (Nat.le_succ j)
    have hj := ih k l (Int.ModEq.of_dvd h2 h)
    -- reduce to residues modulo 2^(j+1)
    have hk := period_mod (j + 1) k
    have hl := period_mod (j + 1) l
    set a := k % 2 ^ (j + 1) with ha
    set b := l % 2 ^ (j + 1) with hb
    have hab : balancingNum a ≡ balancingNum b [ZMOD 2 ^ (j + 1)] := (hk.symm.trans h).trans hl
    have ha2 : a < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
    have hb2 : b < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
    have hamod : a ≡ k [MOD 2 ^ j] := by
      rw [ha]; exact (Nat.mod_modEq k (2 ^ (j + 1))).of_dvd (pow_dvd_pow 2 (Nat.le_succ j))
    have hbmod : b ≡ l [MOD 2 ^ j] := by
      rw [hb]; exact (Nat.mod_modEq l (2 ^ (j + 1))).of_dvd (pow_dvd_pow 2 (Nat.le_succ j))
    have hab' : a ≡ b [MOD 2 ^ j] := (hamod.trans hj).trans hbmod.symm
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    -- a = b or they differ by 2^j
    have diff : ∀ x y : ℕ, x < y → y < 2 ^ (j + 1) → x ≡ y [MOD 2 ^ j] → y = x + 2 ^ j := by
      intro x y hxy hy hxy'
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hxy.le).mp hxy'
      have h0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc; omega
        · exact h0
      have h1 : c < 2 := by
        by_contra hc2; push Not at hc2
        have : 2 ^ j * 2 ≤ 2 ^ j * c := Nat.mul_le_mul_left _ hc2
        omega
      have : c = 1 := by omega
      rw [this, mul_one] at hc
      omega
    have key : a = b := by
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · exfalso
        have := diff a b hlt hb2 hab'
        rw [this] at hab
        exact no_shift j a hab
      · exact heq
      · exfalso
        have := diff b a hgt ha2 hab'.symm
        rw [this] at hab
        exact no_shift j b hab.symm
    rw [ha, hb] at key
    exact key

/-- `bcMod M f n` starts from $(0,1)$ and uses up to $f$ binary digits of $n$, keeping
the low digits if $n \ge 2^f$. Each doubling and optional increment reduces the pair
of balancing and Lucas-balancing values modulo $M$. -/
@[expose] public def bcMod (M : ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (0, 1)
  | f + 1, n =>
    if n = 0 then (0, 1) else
      let b := (bcMod M f (n / 2)).1
      let c := (bcMod M f (n / 2)).2
      let b2 := 2 * b * c % M
      let c2 := (c * c + 8 * b * b) % M
      if n % 2 = 1 then ((3 * b2 + c2) % M, (8 * b2 + 3 * c2) % M) else (b2, c2)

/-- For every integer modulus $M$ and natural numbers $f,n$ with $n < 2^f$, the
components of `bcMod M f n` are congruent modulo $M$ to $B_n$ and `cb n`, respectively. -/
public theorem bcMod_spec (M : ℤ) : ∀ f n, n < 2 ^ f →
    (bcMod M f n).1 ≡ balancingNum n [ZMOD M] ∧ (bcMod M f n).2 ≡ cb n [ZMOD M] := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp only [bcMod, ↓reduceIte]; exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
    simp only [bcMod, h0, ↓reduceIte]
    have hm : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    obtain ⟨hb, hc⟩ := ih (n / 2) hm
    set m := n / 2
    have hd := add_B m m
    have hb2 : 2 * (bcMod M f m).1 * (bcMod M f m).2 % M ≡ balancingNum (m + m) [ZMOD M] := by
      refine (Int.mod_modEq _ _).trans ?_
      rw [hd.1]
      have := (hb.mul_left 2).mul hc
      refine this.trans ?_
      rw [show 2 * balancingNum m * cb m =
        balancingNum m * cb m + cb m * balancingNum m by ring]
    have hc2 : ((bcMod M f m).2 * (bcMod M f m).2 + 8 * (bcMod M f m).1 * (bcMod M f m).1) % M ≡
        cb (m + m) [ZMOD M] := by
      refine (Int.mod_modEq _ _).trans ?_
      rw [hd.2]
      exact (hc.mul hc).add (((hb.mul_left 8)).mul hb)
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hn2 : n = m + m + 1 := by omega
      rw [hn2, (step_B (m + m)).1, (step_B (m + m)).2]
      exact ⟨(Int.mod_modEq _ _).trans ((hb2.mul_left 3).add hc2),
        (Int.mod_modEq _ _).trans ((hb2.mul_left 8).add (hc2.mul_left 3))⟩
    · simp only [hodd, ↓reduceIte]
      have hn2 : n = m + m := by omega
      rw [hn2]
      exact ⟨hb2, hc2⟩

/-- The residues `r` with `9 B_r + d ≡ 0 (mod 2^200)`. -/
private def resid : ℕ → ℕ
  | 1 => 1304367304166300737067947590520079915131575444014219718751239
  | 2 => 1079756312371285975046531787041596319787857901211547781853402
  | 3 => 1359002534844121626576925747249671979832059278513271278219829
  | 4 => 738535370574796544073136974914745888192824765907261038991476
  | 5 => 113916501505498166740188360948763233300635251176221851659971
  | 6 => 78662924663935639968133097952761512545135882370816959993230
  | 7 => 1591840751421099644736868673275700621790689104101096798684657
  | 8 => 92218661681918517968974304605060814224070693315569487435496
  | 9 => 1606938044258990275541962092341162602522202993782792835301375
  | _ => 0

private theorem resid_spec : ∀ d : Fin 10, 1 ≤ d.val →
    (9 * (bcMod (2 ^ 200) 201 (resid d.val)).1 + d.val) % 2 ^ 200 = 0 ∧
      resid d.val < 2 ^ 200 ∧ 2 ^ 195 ≤ resid d.val := by
  decide +kernel

/-- For $1 \le k < 2^{195}$ and any decimal digit $d$, including zero,
$2^{200}$ does not divide $9B_k + d$. -/
public theorem caseA (k d : ℕ) (hd : d ≤ 9) (hk : 1 ≤ k) (hkM : k < 2 ^ 195)
    (h : (2 : ℤ) ^ 200 ∣ 9 * balancingNum k + d) : False := by
  have hg : Int.gcd ((2 : ℤ) ^ 200) 9 = 1 := by decide +kernel
  have key : ∀ r : ℕ, r < 2 ^ 200 → (2 : ℤ) ^ 200 ∣ 9 * balancingNum r + d → k = r := by
    intro r hr hdr
    have h1 : (2 : ℤ) ^ 200 ∣ 9 * (balancingNum k - balancingNum r) := by
      have := dvd_sub h hdr
      have e : 9 * balancingNum k + (d : ℤ) - (9 * balancingNum r + d) =
          9 * (balancingNum k - balancingNum r) := by ring
      rwa [e] at this
    have h2 : (2 : ℤ) ^ 200 ∣ balancingNum k - balancingNum r :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h1 hg
    have h3 : balancingNum r ≡ balancingNum k [ZMOD 2 ^ 200] := Int.modEq_iff_dvd.mpr h2
    have h4 := inj_mod 200 r k h3
    unfold Nat.ModEq at h4
    have hk200 : k < 2 ^ 200 := lt_trans hkM (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hk200] at h4
    exact h4.symm
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    have h00 : (2 : ℤ) ^ 200 ∣ 9 * balancingNum 0 + ((0 : ℕ) : ℤ) := by
      rw [show (9 : ℤ) * balancingNum 0 + ((0 : ℕ) : ℤ) = 0 by rfl]; exact dvd_zero _
    have := key 0 (Nat.two_pow_pos 200) h00
    clear h h00 key
    omega
  · obtain ⟨h1, h2, h3⟩ := resid_spec ⟨d, Nat.lt_of_le_of_lt hd (by norm_num)⟩ hd0
    have h201 : resid d < 2 ^ 201 := lt_trans h2 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    have hb := (bcMod_spec (2 ^ 200) 201 (resid d) h201).1
    have h0 : (2 : ℤ) ^ 200 ∣ 9 * (bcMod (2 ^ 200) 201 (resid d)).1 + d :=
      Int.dvd_of_emod_eq_zero h1
    have hm : 9 * (bcMod (2 ^ 200) 201 (resid d)).1 + d ≡ 9 * balancingNum (resid d) + d
        [ZMOD 2 ^ 200] := (hb.mul_left 9).add_right _
    have hdr : (2 : ℤ) ^ 200 ∣ 9 * balancingNum (resid d) + d := by
      have := dvd_add hm.dvd h0
      rwa [sub_add_cancel] at this
    have := key (resid d) h2 hdr
    rw [← this] at h3
    clear h hdr h0 hm hb h1 key
    omega

end

section

open Real

private theorem log_three_eq' : Real.log 3 = Real.log 2 + Real.log (3 / 2) :=
  (congrArg Real.log (show (3 : ℝ) = 2 * (3 / 2) by norm_num)).trans
    (Real.log_mul (by norm_num) (by norm_num))

/-- Logarithms of the nonzero digits in the base logarithms. -/
private theorem log_digit (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) :
    Real.log d = ((ld d).1 : ℝ) * Real.log 2 + ((ld d).2.1 : ℝ) * Real.log (3 / 2) +
      ((ld d).2.2.1 : ℝ) * Real.log (5 / 4) + ((ld d).2.2.2 : ℝ) * Real.log (8 / 7) := by
  have h3 := log_three_eq'
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 * 2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have h7 : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
    rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast; ring
  interval_cases d <;> simp only [ld] <;> push_cast
  · simp
  · ring
  · rw [h3]; ring
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  · rw [h5]; ring
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), h3]; ring
  · rw [h7]; ring
  · rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, h3]; push_cast; ring

private theorem log_nine_sqrt_two :
    Real.log (9 * Real.sqrt 2 / 8) = -1 / 2 * Real.log 2 + 2 * Real.log (3 / 2) := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, log_three_eq']
  push_cast; ring

/-- From a small `Γ` to a small linear form. -/
private theorem lin_form_small (k e D m : ℕ) (hD : 1 ≤ D) (hm : 2 ≤ m)
    (hΓ : |9 * Real.sqrt 2 / 8 * alp ^ k / (D * 10 ^ e) - 1| ≤ 11 / 10 ^ m) :
    |(k : ℝ) * (Real.log alp / Real.log 10) - e +
      (Real.log (9 * Real.sqrt 2 / 8) - Real.log D) / Real.log 10| < 9.6 / 10 ^ m := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl10 : 2.3 < Real.log 10 := by
    have := log_ten_pos'; linarith
  have h10m : (100 : ℝ) ≤ 10 ^ m := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ m := pow_le_pow_right₀ (by norm_num) hm
  set Γ := 9 * Real.sqrt 2 / 8 * alp ^ k / (D * 10 ^ e) - 1 with hΓdef
  have hΓ2 : |Γ| ≤ 1 / 2 := by
    have : (11 : ℝ) / 10 ^ m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hpos : 0 < 1 + Γ := by
    have := neg_abs_le Γ; linarith
  -- log (1 + Γ)
  have hlog : |Real.log (1 + Γ)| ≤ 2 * |Γ| := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -Γ) (by rw [abs_neg]; linarith) 0
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, abs_neg,
      sub_neg_eq_add] at h
    calc |Real.log (1 + Γ)| ≤ |Γ| / (1 - |Γ|) := h
      _ ≤ 2 * |Γ| := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg Γ]
  have hX : 0 < 9 * Real.sqrt 2 / 8 * alp ^ k := by
    have := alp_gt; have : 0 < Real.sqrt 2 := by positivity
    positivity
  have h1Γ : 1 + Γ = 9 * Real.sqrt 2 / 8 * alp ^ k / (D * 10 ^ e) := by rw [hΓdef]; ring
  have hL : Real.log (1 + Γ) = Real.log (9 * Real.sqrt 2 / 8) + k * Real.log alp -
      Real.log D - e * Real.log 10 := by
    have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hA0 : alp ^ k ≠ 0 := (pow_pos (by linarith [alp_gt]) k).ne'
    rw [h1Γ, Real.log_div hX.ne' (by positivity), Real.log_mul (by positivity) hA0,
      Real.log_mul hD0 (by positivity), Real.log_pow, Real.log_pow]
    ring
  have key : |(k : ℝ) * (Real.log alp / Real.log 10) - e +
      (Real.log (9 * Real.sqrt 2 / 8) - Real.log D) / Real.log 10| =
      |Real.log (1 + Γ)| / Real.log 10 := by
    have hl0 : Real.log 10 ≠ 0 := by linarith
    have : (k : ℝ) * (Real.log alp / Real.log 10) - e +
        (Real.log (9 * Real.sqrt 2 / 8) - Real.log D) / Real.log 10 =
        Real.log (1 + Γ) / Real.log 10 := by
      rw [hL]; field_simp; ring
    rw [this, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.log 10)]
  rw [key, div_lt_iff₀ (by linarith)]
  calc |Real.log (1 + Γ)| ≤ 2 * |Γ| := hlog
    _ ≤ 2 * (11 / 10 ^ m) := by linarith
    _ < 9.6 / 10 ^ m * Real.log 10 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_lt_div_iff_of_pos_right (by positivity)]
      linarith

end

section

open Real

/-! ### Bounds for the logarithm in the second reduction -/

private theorem w_bounds (d1 d2 m1 : ℕ) (h1 : 1 ≤ d1) (h9 : d1 ≤ 9) (hd2 : d2 ≤ 9) (hm1 : 1 ≤ m1) :
    (wlo (yR2 d1 d2 m1) (nR2 m1) : ℝ) ≤
      Real.log ((d1 : ℝ) * 10 ^ m1 - d1 + d2) - Real.log d1 - m1 * Real.log 10 ∧
    Real.log ((d1 : ℝ) * 10 ^ m1 - d1 + d2) - Real.log d1 - m1 * Real.log 10 ≤
      (whi (yR2 d1 d2 m1) (nR2 m1) : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d1 := by exact_mod_cast h1
  have hd1' : (d1 : ℝ) ≤ 9 := by exact_mod_cast h9
  have hd2' : (d2 : ℝ) ≤ 9 := by exact_mod_cast hd2
  have hd20 : (0 : ℝ) ≤ d2 := Nat.cast_nonneg _
  have hp : (10 : ℝ) ≤ 10 ^ m1 := by
    calc (10 : ℝ) = 10 ^ 1 := (pow_one _).symm
      _ ≤ 10 ^ m1 := pow_le_pow_right₀ (by norm_num) hm1
  have hden0 : (11 : ℝ) ≤ 2 * d1 * 10 ^ m1 - d1 + d2 := by nlinarith
  have hy : ((yR2 d1 d2 m1 : ℚ) : ℝ) = ((d2 : ℝ) - d1) / (2 * d1 * 10 ^ m1 - d1 + d2) := by
    simp only [yR2]; push_cast; ring
  have hD2 : 0 < (d1 : ℝ) * 10 ^ m1 - d1 + d2 := by nlinarith
  have hw : ∀ y : ℝ, y = ((d2 : ℝ) - d1) / (2 * d1 * 10 ^ m1 - d1 + d2) →
      Real.log (1 + y) - Real.log (1 - y) =
        Real.log ((d1 : ℝ) * 10 ^ m1 - d1 + d2) - Real.log d1 - m1 * Real.log 10 := by
    intro y hy
    have hne : (2 * d1 * 10 ^ m1 - d1 + d2 : ℝ) ≠ 0 := by linarith
    have h1y : 1 + y = 2 * ((d1 : ℝ) * 10 ^ m1 - d1 + d2) / (2 * d1 * 10 ^ m1 - d1 + d2) := by
      rw [hy, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    have h2y : 1 - y = 2 * ((d1 : ℝ) * 10 ^ m1) / (2 * d1 * 10 ^ m1 - d1 + d2) := by
      rw [hy, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
    rw [h1y, h2y, Real.log_div (by positivity) hne, Real.log_div (by positivity) hne,
      Real.log_mul (by norm_num) hD2.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  -- the size of `y`
  have hyabs : |((yR2 d1 d2 m1 : ℚ) : ℝ)| < 1 := by
    have hden : (0 : ℝ) < 2 * d1 * 10 ^ m1 - d1 + d2 := by linarith
    rw [hy, abs_div, abs_of_pos hden, div_lt_one hden]
    rw [abs_lt]; constructor <;> linarith
  rcases le_or_gt 0 (yR2 d1 d2 m1) with hy0 | hy0
  · have hy1 : yR2 d1 d2 m1 < 1 := by
      have : ((yR2 d1 d2 m1 : ℚ) : ℝ) < 1 := (abs_lt.mp hyabs).2
      exact_mod_cast this
    obtain ⟨b1, b2⟩ := log_bounds_of (yR2 d1 d2 m1) hy0 hy1 (nR2 m1) (atQ (yR2 d1 d2 m1) (nR2 m1))
      (atQ (yR2 d1 d2 m1) (nR2 m1) + errQ (yR2 d1 d2 m1) (nR2 m1)) le_rfl
      (by unfold errQ; exact le_rfl)
    rw [hw _ hy] at b1 b2
    simp only [wlo, whi, hy0, ↓reduceIte]
    exact ⟨b1, b2⟩
  · have hz0 : 0 ≤ -yR2 d1 d2 m1 := by linarith
    have hz1 : -yR2 d1 d2 m1 < 1 := by
      have : -1 < ((yR2 d1 d2 m1 : ℚ) : ℝ) := (abs_lt.mp hyabs).1
      have : -1 < yR2 d1 d2 m1 := by exact_mod_cast this
      linarith
    obtain ⟨b1, b2⟩ := log_bounds_of (-yR2 d1 d2 m1) hz0 hz1 (nR2 m1)
      (atQ (-yR2 d1 d2 m1) (nR2 m1))
      (atQ (-yR2 d1 d2 m1) (nR2 m1) + errQ (-yR2 d1 d2 m1) (nR2 m1)) le_rfl
      (by unfold errQ; exact le_rfl)
    have e := hw _ hy
    push_cast at b1 b2
    simp only [wlo, whi, not_le.mpr hy0, ↓reduceIte]
    push_cast
    constructor
    · have : Real.log (1 + -(yR2 d1 d2 m1 : ℝ)) - Real.log (1 - -(yR2 d1 d2 m1 : ℝ)) =
          -(Real.log (1 + (yR2 d1 d2 m1 : ℝ)) - Real.log (1 - (yR2 d1 d2 m1 : ℝ))) := by ring_nf
      rw [this, e] at b2; linarith
    · have : Real.log (1 + -(yR2 d1 d2 m1 : ℝ)) - Real.log (1 - -(yR2 d1 d2 m1 : ℝ)) =
          -(Real.log (1 + (yR2 d1 d2 m1 : ℝ)) - Real.log (1 - (yR2 d1 d2 m1 : ℝ))) := by ring_nf
      rw [this, e] at b1; linarith

end

section

open Real

/-! ### The two reductions applied -/

private theorem q0_pos : 0 < q0 := by unfold q0; norm_num
private theorem q1_pos : 0 < q1 := by unfold q1; norm_num

/-- Let $1 \le d \le 9$, $0 \le k \le 6 \cdot 10^{48}$, $m \ge 2$, and $c \ge 0$ be integers.
If the relative error of $(9\sqrt{2}/8)(3+2\sqrt{2})^k$ with respect to $d \cdot 10^c$
is at most $11/10^m$, then $m \le 52$. -/
public theorem reduce_R1 (d1 : ℕ) (h1 : 1 ≤ d1) (h9 : d1 ≤ 9) (k c m : ℕ) (hk : k ≤ M0)
    (hm : 2 ≤ m)
    (hΓ : |9 * Real.sqrt 2 / 8 * alp ^ k / (d1 * 10 ^ c) - 1| ≤ 11 / 10 ^ m) : m ≤ 52 := by
  have hlin := lin_form_small k c d1 m h1 hm hΓ
  have hnum : Real.log (9 * Real.sqrt 2 / 8) - Real.log d1 =
      ((-1 / 2 - (ld d1).1 : ℚ) : ℝ) * Real.log 2 + ((2 - (ld d1).2.1 : ℚ) : ℝ) * Real.log (3 / 2) +
      ((-(ld d1).2.2.1 : ℚ) : ℝ) * Real.log (5 / 4) +
      ((-(ld d1).2.2.2 : ℚ) : ℝ) * Real.log (8 / 7) +
      ((0 : ℚ) : ℝ) * 0 := by
    rw [log_nine_sqrt_two, log_digit d1 h1 h9]; push_cast; ring
  rw [hnum] at hlin
  have hc := checkR1_all ⟨d1, by omega⟩ h1
  simp only [checkR1] at hc
  have key := checkCase_sound q0 q0_pos p0 M0 (1 / 100) _ _ _ _ 0 0 0 0 (by simp) (by simp) hc k hk
    (c : ℤ) m (by rw [Int.cast_natCast]; exact hlin)
  have h53 : (10 : ℝ) ^ m < 10 ^ 53 := by
    have : (9.6 : ℝ) * q0 < 10 ^ 53 / 100 := by unfold q0; norm_num
    push_cast at key; linarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp h53
  omega

private theorem checkR2_get (d1 d2 m1 : ℕ) (h1 : 1 ≤ d1) (h9 : d1 ≤ 9) (hd2 : d2 ≤ 9)
    (h12 : d1 ≠ d2)
    (hm1 : 1 ≤ m1) (hm1' : m1 ≤ 52) : checkR2case d1 d2 m1 = true := by
  have h := checkR2_rows d1 h1 h9
  simp only [checkR2row, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rcases h d2 (by omega) with h' | h'
  · exact absurd h' h12
  · have := h' (m1 - 1) (by omega)
    rwa [show m1 - 1 + 1 = m1 by omega] at this

private theorem reduce_R2 (d1 d2 m1 : ℕ) (h1 : 1 ≤ d1) (h9 : d1 ≤ 9) (hd2 : d2 ≤ 9) (h12 : d1 ≠ d2)
    (hm1 : 1 ≤ m1) (hm1' : m1 ≤ 52) (k b m : ℕ) (hk : k ≤ M0) (hm : 2 ≤ m)
    (hΓ : |9 * Real.sqrt 2 / 8 * alp ^ k / ((d1 * 10 ^ m1 - d1 + d2 : ℕ) * 10 ^ b) - 1| ≤
      11 / 10 ^ m) : m ≤ 55 := by
  have hle : d1 ≤ d1 * 10 ^ m1 := Nat.le_mul_of_pos_right _ (by positivity)
  have h10 : 10 ≤ 10 ^ m1 := by
    calc 10 = 10 ^ 1 := rfl
      _ ≤ 10 ^ m1 := Nat.pow_le_pow_right (by norm_num) hm1
  have hD : 1 ≤ d1 * 10 ^ m1 - d1 + d2 := by
    have : d1 * 10 ≤ d1 * 10 ^ m1 := Nat.mul_le_mul_left _ h10
    omega
  have hlin := lin_form_small k b _ m hD hm hΓ
  have hDr : ((d1 * 10 ^ m1 - d1 + d2 : ℕ) : ℝ) = (d1 : ℝ) * 10 ^ m1 - d1 + d2 := by
    rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [hDr] at hlin
  obtain ⟨w1, w2⟩ := w_bounds d1 d2 m1 h1 h9 hd2 hm1
  set w := Real.log ((d1 : ℝ) * 10 ^ m1 - d1 + d2) - Real.log d1 - m1 * Real.log 10 with hw
  have hnum : Real.log (9 * Real.sqrt 2 / 8) - Real.log ((d1 : ℝ) * 10 ^ m1 - d1 + d2) =
      ((-1 / 2 - (ld d1).1 - 3 * m1 : ℚ) : ℝ) * Real.log 2 +
      ((2 - (ld d1).2.1 : ℚ) : ℝ) * Real.log (3 / 2) +
      ((-(ld d1).2.2.1 - m1 : ℚ) : ℝ) * Real.log (5 / 4) +
      ((-(ld d1).2.2.2 : ℚ) : ℝ) * Real.log (8 / 7) + ((-1 : ℚ) : ℝ) * w := by
    rw [hw, log_nine_sqrt_two, log_digit d1 h1 h9, log_ten_eq']; push_cast; ring
  rw [hnum] at hlin
  have hc := checkR2_get d1 d2 m1 h1 h9 hd2 h12 hm1 hm1'
  simp only [checkR2case, Bool.or_eq_true] at hc
  have hbound : (10 : ℝ) ^ m * (1 / 10 ^ 4) < 9.6 * q1 := by
    rcases hc with hc | hc
    · have key := checkCase_sound q0 q0_pos p0 M0 (1 / 10 ^ 4) _ _ _ _ (-1) _ _ w w1 w2 hc k hk
        (b : ℤ) m (by rw [Int.cast_natCast]; exact hlin)
      have : (q0 : ℝ) ≤ q1 := by unfold q0 q1; norm_num
      push_cast at key; linarith
    · have key := checkCase_sound q1 q1_pos p1 M0 (1 / 10 ^ 4) _ _ _ _ (-1) _ _ w w1 w2 hc k hk
        (b : ℤ) m (by rw [Int.cast_natCast]; exact hlin)
      push_cast at key; exact key
  have h56 : (10 : ℝ) ^ m < 10 ^ 56 := by
    have : (9.6 : ℝ) * q1 < 10 ^ 56 / 10 ^ 4 := by unfold q1; norm_num
    linarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 10)).mp h56
  omega

end

section

open Real

/-! ### Reduction for indices up to `6 · 10^48` -/

private theorem gamma_bounds {k d₁ d₂ d₃ m₁ m₂ m₃ : ℕ} (hk : 1 ≤ k)
    (h1 : 1 ≤ d₁) (h1' : d₁ ≤ 9) (h2 : d₂ ≤ 9) (h3 : d₃ ≤ 9)
    (hm1 : 1 ≤ m₁) (hm2 : 1 ≤ m₂) (hm3 : 1 ≤ m₃)
    (hE : 9 * (balancingNum k : ℝ) = d₁ * ((10 : ℝ) ^ m₁ - 1) * 10 ^ (m₂ + m₃) +
      d₂ * ((10 : ℝ) ^ m₂ - 1) * 10 ^ m₃ + d₃ * ((10 : ℝ) ^ m₃ - 1)) :
    |9 * Real.sqrt 2 / 8 * alp ^ k / (d₁ * 10 ^ (m₁ + m₂ + m₃)) - 1| ≤ 11 / 10 ^ m₁ ∧
    |9 * Real.sqrt 2 / 8 * alp ^ k / ((d₁ * 10 ^ m₁ - d₁ + d₂ : ℕ) * 10 ^ (m₂ + m₃)) - 1| ≤
      11 / 10 ^ m₂ ∧
    ((k : ℝ) - 1) * Real.log alp < (m₁ + m₂ + m₃ : ℕ) * Real.log 10 := by
  have hd1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast h1
  have hd1' : (d₁ : ℝ) ≤ 9 := by exact_mod_cast h1'
  have hd2 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast h2
  have hd3 : (d₃ : ℝ) ≤ 9 := by exact_mod_cast h3
  have hd20 : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg _
  have hd30 : (0 : ℝ) ≤ d₃ := Nat.cast_nonneg _
  have ht0 := t_pos k
  have ht1 := t_lt k hk
  have hXt := nine_mul_add k
  have hp1 : (10 : ℝ) ≤ 10 ^ m₁ := by
    calc (10 : ℝ) = 10 ^ 1 := (pow_one _).symm
      _ ≤ 10 ^ m₁ := pow_le_pow_right₀ (by norm_num) hm1
  have hp2 : (10 : ℝ) ≤ 10 ^ m₂ := by
    calc (10 : ℝ) = 10 ^ 1 := (pow_one _).symm
      _ ≤ 10 ^ m₂ := pow_le_pow_right₀ (by norm_num) hm2
  have hp3 : (10 : ℝ) ≤ 10 ^ m₃ := by
    calc (10 : ℝ) = 10 ^ 1 := (pow_one _).symm
      _ ≤ 10 ^ m₃ := pow_le_pow_right₀ (by norm_num) hm3
  have hp23 : (10 : ℝ) ^ (m₂ + m₃) = 10 ^ m₂ * 10 ^ m₃ := pow_add _ _ _
  have hp123 : (10 : ℝ) ^ (m₁ + m₂ + m₃) = 10 ^ m₁ * (10 ^ m₂ * 10 ^ m₃) := by ring
  have hP3 : (0 : ℝ) < 10 ^ m₃ := by positivity
  have a2 := abs_mul_pow_le (abs_sub_le_of_nonneg_of_le hd20 hd2 hd30 hd3) m₃
  refine ⟨?_, ?_, ?_⟩
  · -- the first linear form
    set X := 9 * Real.sqrt 2 / 8 * alp ^ k
    have hz : X - d₁ * 10 ^ (m₁ + m₂ + m₃) =
        -((d₁ : ℝ) - d₂) * 10 ^ (m₂ + m₃) - ((d₂ : ℝ) - d₃) * 10 ^ m₃ - d₃ +
          9 * Real.sqrt 2 / 8 * bet ^ k := by
      linear_combination hXt + hE
    have a1 := abs_mul_pow_le (abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) hd1' hd20 hd2)
      (m₂ + m₃)
    have hb : (10 : ℝ) ^ m₃ * 10 ≤ 10 ^ (m₂ + m₃) := by rw [hp23]; nlinarith
    have hb2 : (100 : ℝ) ≤ 10 ^ (m₂ + m₃) := by rw [hp23]; nlinarith
    have hR : |X - d₁ * 10 ^ (m₁ + m₂ + m₃)| ≤ 11 * 10 ^ (m₂ + m₃) := by
      rw [hz]; rw [abs_le] at a1 a2 ⊢; constructor <;> nlinarith
    have hpos : (0 : ℝ) < d₁ * 10 ^ (m₁ + m₂ + m₃) := by positivity
    have e : X / (d₁ * 10 ^ (m₁ + m₂ + m₃)) - 1 =
        (X - d₁ * 10 ^ (m₁ + m₂ + m₃)) / (d₁ * 10 ^ (m₁ + m₂ + m₃)) := by
      rw [sub_div, div_self hpos.ne']
    rw [e, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
    calc |X - d₁ * 10 ^ (m₁ + m₂ + m₃)| * 10 ^ m₁ ≤ 11 * 10 ^ (m₂ + m₃) * 10 ^ m₁ :=
          mul_le_mul_of_nonneg_right hR (by positivity)
      _ ≤ 11 * (d₁ * 10 ^ (m₁ + m₂ + m₃)) := by
        rw [hp123, hp23]
        have h := mul_le_mul_of_nonneg_left hd1
          (by positivity : (0 : ℝ) ≤ 11 * (10 ^ m₁ * (10 ^ m₂ * 10 ^ m₃)))
        linarith
  · -- the second linear form
    set X := 9 * Real.sqrt 2 / 8 * alp ^ k
    have hle : d₁ ≤ d₁ * 10 ^ m₁ := Nat.le_mul_of_pos_right _ (by positivity)
    have hDr : ((d₁ * 10 ^ m₁ - d₁ + d₂ : ℕ) : ℝ) = (d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂ := by
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
    rw [hDr]
    have hz : X - ((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃) =
        -((d₂ : ℝ) - d₃) * 10 ^ m₃ - d₃ + 9 * Real.sqrt 2 / 8 * bet ^ k := by
      linear_combination hXt + hE
    have hR : |X - ((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)| ≤ 11 * 10 ^ m₃ := by
      rw [hz]; rw [abs_le] at a2 ⊢; constructor <;> nlinarith
    have hD1 : (1 : ℝ) ≤ (d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂ := by
      have := mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ d₁)
      linarith
    have hpos : (0 : ℝ) < ((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃) := by positivity
    have e : X / (((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)) - 1 =
        (X - ((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)) /
          (((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)) := by
      rw [sub_div, div_self hpos.ne']
    rw [e, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
    calc |X - ((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)| * 10 ^ m₂ ≤
          11 * 10 ^ m₃ * 10 ^ m₂ := mul_le_mul_of_nonneg_right hR (by positivity)
      _ ≤ 11 * (((d₁ : ℝ) * 10 ^ m₁ - d₁ + d₂) * 10 ^ (m₂ + m₃)) := by
        rw [hp23]
        have h := mul_le_mul_of_nonneg_left hD1
          (by positivity : (0 : ℝ) ≤ 11 * (10 ^ m₂ * 10 ^ m₃))
        linarith
  · -- the size of `k`
    have hB := alp_pow_pred_le k hk
    have hBlt : (balancingNum k : ℝ) < 10 ^ (m₁ + m₂ + m₃) := by
      have : 9 * (balancingNum k : ℝ) ≤ 9 * (10 ^ (m₁ + m₂ + m₃) - 1) := by
        rw [hE, hp123, hp23]
        have e1 : (d₁ : ℝ) * ((10 : ℝ) ^ m₁ - 1) * 10 ^ (m₂ + m₃) ≤
            9 * ((10 : ℝ) ^ m₁ - 1) * 10 ^ (m₂ + m₃) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd1' (by linarith)) (by positivity)
        have e2 : (d₂ : ℝ) * ((10 : ℝ) ^ m₂ - 1) * 10 ^ m₃ ≤ 9 * ((10 : ℝ) ^ m₂ - 1) * 10 ^ m₃ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd2 (by linarith)) (by positivity)
        have e3 : (d₃ : ℝ) * ((10 : ℝ) ^ m₃ - 1) ≤ 9 * ((10 : ℝ) ^ m₃ - 1) :=
          mul_le_mul_of_nonneg_right hd3 (by linarith)
        rw [hp23] at e1
        linarith
      linarith
    have hlt : alp ^ (k - 1) < 10 ^ (m₁ + m₂ + m₃) := lt_of_le_of_lt hB hBlt
    have := Real.log_lt_log (pow_pos (by linarith [alp_gt]) _) hlt
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub hk] at this
    push_cast at this ⊢
    linarith

private theorem index_lt_of_bound {k : ℕ} (hkM : k ≤ M0)
    (h : IsConcatThreeRepdigits (balancingNum k).toNat) : k < 1000 := by
  by_contra hk
  push Not at hk
  obtain ⟨d₁, d₂, d₃, m₁, m₂, m₃, h1, h1', h2, h3, hm1, hm2, hm3, h12, h23, heq⟩ := h
  have hE := real_eq_of_concat heq
  have hk1 : 1 ≤ k := by omega
  obtain ⟨G1, G2, G3⟩ := gamma_bounds hk1 h1 h1' h2 h3 hm1 hm2 hm3 hE
  -- the first block
  have hb1 : m₁ ≤ 52 := by
    rcases Nat.lt_or_ge m₁ 2 with h | h
    · omega
    · exact reduce_R1 d₁ h1 h1' k (m₁ + m₂ + m₃) m₁ hkM h G1
  -- the second block
  have hb2 : m₂ ≤ 55 := by
    rcases Nat.lt_or_ge m₂ 2 with h | h
    · omega
    · exact reduce_R2 d₁ d₂ m₁ h1 h1' h2 h12 hm1 hb1 k (m₂ + m₃) m₂ hkM h G2
  -- the last block
  have hb3 : m₃ < 200 := by
    by_contra h200
    push Not at h200
    apply caseA k d₃ h3 hk1 (lt_of_le_of_lt hkM (by unfold M0; norm_num))
    -- 2^200 divides 9 B_k + d₃
    have hW : 9 * (balancingNum k : ℤ) + d₃ =
        10 ^ m₃ * ((d₁ * (10 ^ m₁ - 1) * 10 ^ m₂ + d₂ * (10 ^ m₂ - 1) + d₃ : ℕ) : ℤ) := by
      have h1p : 1 ≤ 10 ^ m₁ := Nat.one_le_pow _ _ (by norm_num)
      have h2p : 1 ≤ 10 ^ m₂ := Nat.one_le_pow _ _ (by norm_num)
      have hr : (9 * (balancingNum k : ℝ) + d₃) =
          10 ^ m₃ * ((d₁ * (10 ^ m₁ - 1) * 10 ^ m₂ + d₂ * (10 ^ m₂ - 1) + d₃ : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub h1p, Nat.cast_sub h2p]
        rw [hE]; ring
      exact_mod_cast hr
    rw [hW]
    have : (2 : ℤ) ^ 200 ∣ 10 ^ m₃ := by
      have h1 : (2 : ℤ) ^ 200 ∣ 2 ^ m₃ := pow_dvd_pow 2 h200
      have h2 : (2 : ℤ) ^ m₃ ∣ 10 ^ m₃ := pow_dvd_pow_of_dvd (by norm_num) m₃
      exact h1.trans h2
    exact Dvd.dvd.mul_right this _
  -- the total length is at most 306, so `k ≤ 400`
  have hc : m₁ + m₂ + m₃ ≤ 306 := by omega
  obtain ⟨_, _, _, _, _, _, laa, _⟩ := num_bounds
  have hl10 : Real.log 10 ≤ 2.3028 := by
    obtain ⟨_, l2b, _, _, _, l5b, _, _⟩ := num_bounds
    rw [log_ten_eq']; linarith
  have hcr : ((m₁ + m₂ + m₃ : ℕ) : ℝ) ≤ 306 := by exact_mod_cast hc
  have hkr : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have : ((k : ℝ) - 1) * 1.7627 ≤ ((k : ℝ) - 1) * Real.log alp :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have : ((m₁ + m₂ + m₃ : ℕ) : ℝ) * Real.log 10 ≤ 306 * 2.3028 :=
    mul_le_mul hcr hl10 (by have := log_ten_pos'; linarith) (by norm_num)
  linarith

end

/-- Read at most `fuel` decimal digits of `n` from right to left, stopping at zero quotient.
Count changes from the preceding digit, starting with `e` (use `10` to count the first digit). -/
@[expose] public def runsAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, e =>
    if n = 0 then 0 else (if n % 10 = e then 0 else 1) + runsAux fuel (n / 10) (n % 10)

/-- The number of maximal runs of equal decimal digits of a positive natural number,
with value zero at zero. -/
@[expose] public def runs (n : ℕ) : ℕ := runsAux n n 10

/-- The sum $d(1 + 10 + \cdots + 10^{m-1})$, taken as zero for $m = 0$.
For a decimal digit $d$, this gives the value of a block of $m$ copies of $d$. -/
@[expose] public def rep (d m : ℕ) : ℕ := (fun x => d + 10 * x)^[m] 0

private theorem rep_succ (d m : ℕ) : rep d (m + 1) = d + 10 * rep d m :=
  Function.iterate_succ_apply' _ _ _

/-- For all natural numbers $d,m$, multiplying `rep d m` by nine gives $d(10^m - 1)$. -/
public theorem mul_pow_sub_one (d m : ℕ) : d * (10 ^ m - 1) = 9 * rep d m := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ^ (m + 1) - 1 = 10 * (10 ^ m - 1) + 9 := by rw [pow_succ]; omega
    rw [h2, rep_succ, mul_add, mul_left_comm, ih]
    ring

/-- If $d \ge 1$, then `rep d m` is at least $m$ for every natural number $m$. -/
public theorem le_rep {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : m ≤ rep d m := by
  have inc : StrictMono (rep d) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [rep_succ]
    omega
  exact inc.id_le m

/-- At zero, `runsAux` returns zero for every fuel and preceding digit. -/
public theorem runsAux_zero (fuel e : ℕ) : runsAux fuel 0 e = 0 := by
  cases fuel <;> simp [runsAux]

/-- Reading a digit `d ≤ 9` in front of a nonzero number, or a nonzero digit, opens one new run
unless `d` is the digit read just before. -/
private theorem runsAux_succ (d e X fuel : ℕ) (hd : d ≤ 9) (h : d ≠ 0 ∨ X ≠ 0) :
    runsAux (fuel + 1) (d + 10 * X) e = (if d = e then 0 else 1) + runsAux fuel X d := by
  have hne : d + 10 * X ≠ 0 := by omega
  have hmod : (d + 10 * X) % 10 = d := by omega
  have hdiv : (d + 10 * X) / 10 = X := by omega
  rw [runsAux, ite_eq_right hne, hmod, hdiv]

/-- Reading `m` further copies of the digit `d` after a `d` opens no new run. -/
private theorem runsAux_rep_add (d x : ℕ) (hd : d ≤ 9) (h : d ≠ 0 ∨ x ≠ 0) :
    ∀ m fuel, m ≤ fuel → runsAux fuel (rep d m + 10 ^ m * x) d = runsAux (fuel - m) x d
  | 0, fuel, _ => by simp [rep]
  | m + 1, fuel + 1, hm => by
    have key : rep d (m + 1) + 10 ^ (m + 1) * x = d + 10 * (rep d m + 10 ^ m * x) := by
      rw [rep_succ, pow_succ]; ring
    have hX : d ≠ 0 ∨ rep d m + 10 ^ m * x ≠ 0 := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by have := Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 10) m)
                            (Nat.pos_of_ne_zero h); omega)
    rw [key, runsAux_succ d d _ fuel hd hX, ite_eq_left rfl, zero_add,
      runsAux_rep_add d x hd h m fuel (by omega), Nat.add_sub_add_right]

/-- With fuel at least $m \ge 1$, reading a suffix of $m$ copies of a decimal digit $d$ from
`rep d m + 10 ^ m * x` adds one run if $d \ne e$ and zero otherwise. The remaining count
uses $x$ with preceding digit $d$ and fuel reduced by $m$. This requires $d$ or $x$ nonzero. -/
public theorem runsAux_block (d e x : ℕ) (hd : d ≤ 9) (h : d ≠ 0 ∨ x ≠ 0) {m fuel : ℕ}
    (hm : 1 ≤ m) (hf : m ≤ fuel) :
    runsAux fuel (rep d m + 10 ^ m * x) e = (if d = e then 0 else 1) + runsAux (fuel - m) x d := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨fuel, rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have key : rep d (m + 1) + 10 ^ (m + 1) * x = d + 10 * (rep d m + 10 ^ m * x) := by
    rw [rep_succ, pow_succ]; ring
  have hX : d ≠ 0 ∨ rep d m + 10 ^ m * x ≠ 0 := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by have := Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 10) m)
                          (Nat.pos_of_ne_zero h); omega)
  rw [key, runsAux_succ d e _ fuel hd hX, runsAux_rep_add d x hd h m fuel (by omega),
    Nat.add_sub_add_right]

/-- A concatenation of three repdigits has exactly three runs of equal decimal digits. -/
private theorem runs_eq_three {n : ℕ} (h : IsConcatThreeRepdigits n) : runs n = 3 := by
  obtain ⟨d₁, d₂, d₃, m₁, m₂, m₃, h1, h1', h2, h3, hm1, hm2, hm3, h12, h23, heq⟩ := h
  rw [mul_pow_sub_one, mul_pow_sub_one, mul_pow_sub_one] at heq
  have hn : n = rep d₃ m₃ + 10 ^ m₃ * (rep d₂ m₂ + 10 ^ m₂ * (rep d₁ m₁ + 10 ^ m₁ * 0)) := by
    have : 9 * n =
        9 * (rep d₃ m₃ + 10 ^ m₃ * (rep d₂ m₂ + 10 ^ m₂ * (rep d₁ m₁ + 10 ^ m₁ * 0))) := by
      rw [heq, pow_add]; ring
    omega
  have e1 := le_rep h1 m₁
  have hY : rep d₁ m₁ + 10 ^ m₁ * 0 ≠ 0 := by omega
  have hX : rep d₂ m₂ + 10 ^ m₂ * (rep d₁ m₁ + 10 ^ m₁ * 0) ≠ 0 := by
    have := Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 10) m₂) (Nat.pos_of_ne_zero hY)
    omega
  have hlen : m₁ + m₂ + m₃ ≤ n := by
    have e2 : m₂ + m₃ < 10 ^ (m₂ + m₃) := Nat.lt_pow_self (by norm_num)
    have e3 : rep d₁ m₁ * 10 ^ (m₂ + m₃) ≤ n := by
      rw [hn, pow_add]
      nlinarith [Nat.zero_le (rep d₃ m₃), Nat.zero_le (rep d₂ m₂), Nat.zero_le (10 ^ m₃),
        Nat.zero_le (10 ^ m₂ * rep d₁ m₁), Nat.zero_le (rep d₂ m₂ * 10 ^ m₃)]
    nlinarith
  have key : ∀ fuel, m₁ + m₂ + m₃ ≤ fuel → runsAux fuel
      (rep d₃ m₃ + 10 ^ m₃ * (rep d₂ m₂ + 10 ^ m₂ * (rep d₁ m₁ + 10 ^ m₁ * 0))) 10 = 3 := by
    intro fuel hf
    rw [runsAux_block d₃ 10 _ h3 (Or.inr hX) hm3 (by omega),
      runsAux_block d₂ d₃ _ h2 (Or.inr hY) hm2 (by omega),
      runsAux_block d₁ d₂ 0 h1' (Or.inl (by omega)) hm1 (by omega), runsAux_zero]
    simp [h12, h23, show d₃ ≠ 10 by omega]
  have := key n hlen
  rw [← hn] at this
  exact this

/-- `check n k x y` holds when `x` and `y` are the balancing numbers of index `k` and `k + 1` and,
for each index `j` from `k` to `k + n - 1`, the balancing number of index `j` does not have
exactly three runs of equal decimal digits unless `j` is `4` or `5`. -/
private def check : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, k, x, y => (runs x.toNat != 3 || k == 4 || k == 5) && check n (k + 1) y (6 * y - x)

private theorem of_check : ∀ n k, check n k (balancingNum k) (balancingNum (k + 1)) = true →
    ∀ j, k ≤ j → j < k + n → runs (balancingNum j).toNat = 3 → j = 4 ∨ j = 5
  | 0, k, _, j, hj, hj', _ => by omega
  | n + 1, k, h, j, hj, hj', hr => by
    have h6 : 6 * balancingNum (k + 1) - balancingNum k = balancingNum (k + 2) := rfl
    simp only [check, h6, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rcases h.1 with (h1 | h1) | h1
      · exact absurd hr h1
      · exact Or.inl h1
      · exact Or.inr h1
    · exact of_check n (k + 1) h.2 j hlt (by omega) hr

private theorem check_eq : check 1000 0 0 1 = true := by
  decide +kernel

section

open Finset fwdDiff

/-! ### Finite differences for the balancing unit -/

private abbrev R := Zsqrtd 2
private def A : R := ⟨3, 2⟩

private lemma extrapolate (m n : ℕ) (f : ℕ → R)
    (h : ∀ x, 2 ^ m ∣ Δ_[1]^[n] f x) (h₀ : ∀ x < n, 2 ^ m ∣ f x) : ∀ x, 2 ^ m ∣ f x := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    have d := ih (fun x => f (x + 1) - f x) h
      (fun x hx => dvd_sub (h₀ _ (by omega)) (h₀ _ (by omega)))
    intro x
    induction x with
    | zero => exact h₀ _ (by omega)
    | succ x ihx => simpa using dvd_add (d x) ihx

private lemma diff_dvd (q : R) (hq : 2 ∣ q - 1) (n m t x : ℕ) (hn : m + t ≤ n) :
    2 ^ m ∣ Δ_[1]^[n] (fun y : ℕ => (y : R) ^ t * q ^ y) x := by
  induction n generalizing m t with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases h : m = 0
    · simp [h]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have e : Δ_[1] (fun y : ℕ => (y : R) ^ t * q ^ y) =
        (q - 1) • (fun y : ℕ => (y : R) ^ t * q ^ y) +
          ∑ j ∈ range t, (q * (t.choose j : R)) • (fun y : ℕ => (y : R) ^ j * q ^ y) := by
      funext y
      simp only [fwdDiff, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Nat.cast_add, Nat.cast_one, add_pow, sum_range_succ, Nat.choose_self, pow_succ,
        add_mul, sum_mul]
      simp only [one_pow, mul_one]
      rw [show ∑ i ∈ range t, (y : R) ^ i * (t.choose i : R) * (q ^ y * q) =
          ∑ i ∈ range t, (q * (t.choose i : R)) * (y ^ i * q ^ y) from
        sum_congr rfl (fun i _ => by ring)]
      ring
    rw [Function.iterate_succ_apply, e]
    simp only [fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_finsetSum, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply dvd_add
    · rw [pow_succ']; exact mul_dvd_mul hq (ih r t (by omega))
    · exact dvd_sum fun j hj =>
        dvd_mul_of_dvd_right (ih (r + 1) j (by have := mem_range.mp hj; omega)) _

private lemma dvd_pair (m : ℕ) (z : R) : (2 : R) ^ m ∣ z ↔
    (2 : ℤ) ^ m ∣ z.re ∧ (2 : ℤ) ^ m ∣ z.im := by
  simpa using Zsqrtd.intCast_dvd (2 ^ m) z

private def expSum {S T : ℕ} (c : Fin S → Fin T → ℤ) (x : ℕ) : R :=
  ∑ s, ∑ t, (c s t : R) * ((x : R) ^ t.val * (A ^ s.val) ^ x)

/-- Small coefficients annihilating the exponential polynomial modulo `2^m`. -/
private lemma aux_poly (S T m L b : ℕ) (hl : m + T ≤ L) (hc : 2 * m * L < b * T * S) :
    ∃ c : Fin S → Fin T → ℤ, (∃ s t, c s t ≠ 0) ∧ (∀ s t, (c s t).natAbs ≤ 2 ^ b) ∧
      ∀ x, (2 : R) ^ m ∣ expSum c x := by
  let score (c : Fin S → Fin T → Fin (2 ^ b)) (x : Fin L) :=
    let z := expSum (fun s t => ((c s t).val : ℤ)) x.val
    ((z.re : ZMod (2 ^ m)), (z.im : ZMod (2 ^ m)))
  have hcard : Fintype.card (Fin L → ZMod (2 ^ m) × ZMod (2 ^ m)) <
      Fintype.card (Fin S → Fin T → Fin (2 ^ b)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← pow_add,
      ← pow_mul]
    rw [← two_mul]; exact Nat.pow_lt_pow_right (by decide) hc
  obtain ⟨u, v, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt score hcard
  let c := fun s t => ((u s t).val : ℤ) - (v s t).val
  refine ⟨c, ?_, ?_, extrapolate m L _ ?_ ?_⟩
  · by_contra! h
    exact hne (by funext s t; apply Fin.ext; have := h s t; unfold c at this; omega)
  · intro s t; dsimp [c]; omega
  · intro x
    have heq : expSum c = ∑ s, ∑ t, (c s t : R) •
        (fun y : ℕ => (y : R) ^ t.val * (A ^ s.val) ^ y) := by
      funext y
      simp only [expSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    simp only [fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine dvd_sum fun s _ => dvd_sum fun t _ => dvd_mul_of_dvd_right ?_ _
    have ha : (2 : R) ∣ A - 1 := ⟨⟨1, 1⟩, by rfl⟩
    have hs := ha.trans (sub_dvd_pow_sub_pow A 1 s.val)
    rw [one_pow] at hs
    exact diff_dvd _ hs L m t.val x (by omega)
  · intro x hx
    have e := congrFun he.symm ⟨x, hx⟩
    have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 ^ m)).mp (congrArg Prod.fst e)
    have h₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 ^ m)).mp (congrArg Prod.snd e)
    push_cast at h₁ h₂
    have eq : expSum c x = expSum (fun s t => ((u s t).val : ℤ)) x -
        expSum (fun s t => ((v s t).val : ℤ)) x := by
      simp only [c, expSum, Int.cast_sub, sub_mul, sum_sub_distrib]
    rw [eq, dvd_pair, Zsqrtd.re_sub, Zsqrtd.im_sub]
    exact ⟨h₁, h₂⟩

end

section

open Finset Matrix Polynomial

/-! ### The interpolation grid -/

private noncomputable def shifts {S : ℕ} (p : Fin S → ℝ[X]) (a : ℝ) : Matrix (Fin S) (Fin S) ℝ[X] :=
  Matrix.of fun r s => C ((a ^ s.val) ^ r.val) * (p s).comp (X + C (r.val : ℝ))

/-- The top coefficient of the shifted determinant is a scaled Vandermonde determinant. -/
private lemma shifts_det {S : ℕ} (p : Fin S → ℝ[X]) (a : ℝ) (ha : 1 < a) (hp : ∀ s, p s ≠ 0) :
    (shifts p a).det ≠ 0 ∧ (shifts p a).det.natDegree ≤ ∑ s, (p s).natDegree := by
  classical
  let N := ∑ s, (p s).natDegree
  let v := fun s : Fin S => a ^ s.val
  let d := fun s => (p s).leadingCoeff
  have ha0 : 0 < a := by linarith
  have deg (r s : Fin S) : (shifts p a r s).natDegree = (p s).natDegree := by
    simp only [shifts, Matrix.of_apply, natDegree_C_mul (by positivity : (a ^ s.val) ^ r.val ≠ 0),
      natDegree_comp, natDegree_X_add_C, mul_one]
  have lc (r s : Fin S) : (shifts p a r s).leadingCoeff = d s * vandermonde v s r := by
    simp only [shifts, Matrix.of_apply, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp
      (by rw [natDegree_X_add_C]; decide : (X + C (r.val : ℝ)).natDegree ≠ 0),
      leadingCoeff_X_add_C, one_pow, one_mul,
      vandermonde_apply, v, d, mul_comm]
  have dn (σ : Equiv.Perm (Fin S)) : (∏ i, shifts p a (σ i) i).natDegree = N := by
    rw [natDegree_prod _ _ (fun i _ => by
      rw [← leadingCoeff_ne_zero, lc]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hp i))
        (by rw [vandermonde_apply]; unfold v; positivity))]
    simp only [deg, N]
  have top : ((shifts p a).det).coeff N =
      (Matrix.of fun r s => d s * (vandermonde v)ᵀ r s).det := by
    rw [det_apply', finsetSum_coeff, det_apply']
    refine sum_congr rfl fun σ _ => ?_
    rw [← map_intCast (C : ℝ →+* ℝ[X]), coeff_C_mul, ← dn σ, coeff_natDegree, leadingCoeff_prod]
    simp only [lc, Matrix.of_apply, Matrix.transpose_apply]
  constructor
  · have hv : Function.Injective v := (pow_right_strictMono₀ ha).injective.comp Fin.val_injective
    rw [det_mul_row d (vandermonde v)ᵀ, det_transpose] at top
    have hdn : (∏ i, d i) * (vandermonde v).det ≠ 0 := mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hp i))
      (det_vandermonde_ne_zero_iff.mpr hv)
    intro hz
    rw [hz, coeff_zero] at top
    exact hdn top.symm
  · rw [det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    rw [← map_intCast (C : ℝ →+* ℝ[X])]
    exact (natDegree_C_mul_le _ _).trans (dn σ).le

private lemma grid_zero {S T I J k : ℕ} (hS : 0 < S) (hT : 0 < T) (hi : I ≤ k)
    (hcard : S * T ≤ (I - S) * J) (p : Fin S → ℝ[X]) (hp : ∀ s, (p s).natDegree < T)
    (a b : ℝ) (ha : 1 < a) (hb : b ≠ 0)
    (he : ∀ i < I, ∀ j < J, ∑ s : Fin S,
      eval (↑(i + k * j) : ℝ) (p s) * (a ^ i * b ^ j) ^ s.val = 0) :
    ∀ s, p s = 0 := by
  classical
  by_contra! hf
  obtain ⟨s₀, h₀⟩ := hf
  let q := fun s => if p s = 0 then (1 : ℝ[X]) else p s
  obtain ⟨hne, hdeg⟩ := shifts_det q a ha (by
    intro s
    unfold q
    split
    · exact one_ne_zero
    · assumption)
  let f : Fin (I - S) × Fin J → ℝ := fun z => ((z.1.val + k * z.2.val : ℕ) : ℝ)
  have fi : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    dsimp [f] at e
    have h : i.val + k * j.val = i'.val + k * j'.val := by exact_mod_cast e
    have hj : j.val = j'.val := by
      rcases lt_trichotomy j.val j'.val with h' | h' | h'
      · have := Nat.mul_le_mul_left k (show j.val + 1 ≤ j'.val from h')
        rw [Nat.mul_succ] at this; omega
      · exact h'
      · have := Nat.mul_le_mul_left k (show j'.val + 1 ≤ j.val from h')
        rw [Nat.mul_succ] at this; omega
    rw [hj] at h
    exact Prod.ext (Fin.ext (Nat.add_right_cancel h)) (Fin.ext hj)
  apply hne
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ fi ?_ ?_
  · rintro ⟨i, j⟩
    let x := i.val + k * j.val
    let y := a ^ i.val * b ^ j.val
    let v := fun s : Fin S => if p s = 0 then (0 : ℝ) else y ^ s.val
    have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ hb)
    have hn : v ≠ 0 := fun h => by
      have := congrFun h s₀; simp only [v, ite_eq_right h₀, Pi.zero_apply] at this
      exact pow_ne_zero _ hy this
    change evalRingHom (x : ℝ) (shifts q a).det = 0
    rw [RingHom.map_det]
    by_contra h
    apply hn
    apply Matrix.eq_zero_of_mulVec_eq_zero h
    ext r
    rw [mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans ?_ (he (i.val + r.val) (by omega) j.val j.isLt)
    apply sum_congr rfl
    intro s _
    change eval (x : ℝ) (C ((a ^ s.val) ^ r.val) * (q s).comp (X + C (r.val : ℝ))) * v s = _
    by_cases hs : p s = 0
    · simp [v, hs]
    · simp only [q, v, ite_eq_right hs, eval_mul, eval_C, eval_comp, eval_add, eval_X,
        show i.val + r.val + k * j.val = x + r.val by unfold x; omega, Nat.cast_add, pow_add, y]
      rw [← pow_mul, mul_comm s.val r.val, pow_mul, mul_pow, mul_pow]
      ring
  · simp only [Fintype.card_prod, Fintype.card_fin]
    refine hdeg.trans_lt (lt_of_lt_of_le ?_ hcard)
    have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    calc ∑ s, (q s).natDegree < ∑ _ : Fin S, T := by
            apply sum_lt_sum_of_nonempty univ_nonempty
            intro s _; unfold q; split
            · simpa using hT
            · exact hp s
      _ = S * T := by simp

private lemma grid_nonzero {S T I J k : ℕ} (hS : 0 < S) (hT : 0 < T) (hi : I ≤ k)
    (hcard : S * T ≤ (I - S) * J) (c : Fin S → Fin T → ℤ) (hn : ∃ s t, c s t ≠ 0)
    (a b : ℝ) (ha : 1 < a) (hb : b ≠ 0)
    (he : ∀ i < I, ∀ j < J, ∑ s : Fin S, ∑ t : Fin T,
      (c s t : ℝ) * ((↑(i + k * j) : ℝ) ^ t.val * (a ^ i * b ^ j) ^ s.val) = 0) : False := by
  let p := fun s => ∑ t : Fin T, C (c s t : ℝ) * X ^ t.val
  have hp : ∀ s, (p s).natDegree < T := by
    intro s
    apply lt_of_le_of_lt _ (show T - 1 < T by omega)
    apply natDegree_sum_le_of_forall_le
    intro t _; apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]; omega
  have h := grid_zero hS hT hi hcard p hp a b ha hb (by
    intro i hi' j hj
    refine Eq.trans ?_ (he i hi' j hj)
    apply sum_congr rfl; intro s _
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul, mul_assoc])
  obtain ⟨s, t, hst⟩ := hn
  have hc := congrArg (fun z : ℝ[X] => z.coeff t.val) (h s)
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero, sum_ite_eq,
    mem_univ, ↓reduceIte] at hc
  exact hst (by exact_mod_cast hc)

end

section

open Finset

/-! ### Small congruences in the quadratic ring -/

/-- A choice of square root respecting all the indicated small congruences. -/
private lemma small_root (m N W : ℕ) (C : ℤ) (hW : (2 : ℤ) ^ m ∣ C ^ 2 - W)
    (h : (W + 2) * N ^ 2 < 2 ^ m) :
    ∃ w : ℝ, w ^ 2 = W ∧ ∀ u v : ℤ, u.natAbs ≤ N → v.natAbs ≤ N →
      (2 : ℤ) ^ m ∣ u + v * C → (u : ℝ) + v * w = 0 := by
  have sq (u v : ℤ) (hu : u.natAbs ≤ N) (hv : v.natAbs ≤ N)
      (hd : (2 : ℤ) ^ m ∣ u + v * C) : (u : ℝ) ^ 2 = W * (v : ℝ) ^ 2 := by
    have eq : u ^ 2 - (W : ℤ) * v ^ 2 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (d := (2 : ℤ) ^ m)
      · rw [show u ^ 2 - (W : ℤ) * v ^ 2 = (u + v * C) * (u - v * C) + (C ^ 2 - W) * v ^ 2 by ring]
        exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hW _)
      · apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
        simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs 2 = 2 by rfl]
        apply lt_of_le_of_lt _ h
        calc _ ≤ N ^ 2 + W * N ^ 2 := by gcongr
          _ ≤ _ := by nlinarith
    exact_mod_cast sub_eq_zero.mp eq
  by_cases ex : ∃ u v : ℤ, u.natAbs ≤ N ∧ v.natAbs ≤ N ∧ (2 : ℤ) ^ m ∣ u + v * C ∧ v ≠ 0
  · obtain ⟨a, b, ha, hb, hd, hb0⟩ := ex
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    refine ⟨-(a : ℝ) / b, ?_, ?_⟩
    · rw [div_pow, neg_sq, sq a b ha hb hd, mul_div_cancel_right₀ _ (by positivity)]
    · intro u v hu hv huv
      have cross : u * b - v * a = 0 := by
        apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (2 : ℤ) ^ m)
        · rw [show u * b - v * a = (u + v * C) * b - (a + b * C) * v by ring]
          exact dvd_sub (dvd_mul_of_dvd_left huv _) (dvd_mul_of_dvd_left hd _)
        · apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
          simp only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 by rfl]
          apply lt_of_le_of_lt _ h
          calc _ ≤ N * N + N * N := by gcongr
            _ ≤ _ := by nlinarith
      have ce : (u : ℝ) * b = v * a := by exact_mod_cast sub_eq_zero.mp cross
      field_simp; linarith
  · refine ⟨Real.sqrt W, Real.sq_sqrt (by positivity), ?_⟩
    intro u v hu hv hd
    have hv0 : v = 0 := by by_contra h'; exact ex ⟨u, v, hu, hv, hd, h'⟩
    have hs := sq u v hu hv hd
    rw [hv0] at hs ⊢; push_cast at hs ⊢; nlinarith

private def wt (u : R) := u.re.natAbs + 2 * u.im.natAbs

private lemma wt_add (u v : R) : wt (u + v) ≤ wt u + wt v := by
  simp only [wt, Zsqrtd.re_add, Zsqrtd.im_add]
  have := Int.natAbs_add_le u.re v.re
  have := Int.natAbs_add_le u.im v.im
  omega

private lemma wt_mul (u v : R) : wt (u * v) ≤ wt u * wt v := by
  simp only [wt, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h := Int.natAbs_add_le (u.re * v.re) (2 * u.im * v.im)
  have h' := Int.natAbs_add_le (u.re * v.im) (u.im * v.re)
  simp only [Int.natAbs_mul, show Int.natAbs 2 = 2 by rfl] at h h'
  nlinarith [Nat.zero_le (u.im.natAbs * v.im.natAbs)]

private noncomputable def valR : R →+* ℝ := Zsqrtd.toReal (by decide : (0 : ℤ) ≤ 2)

/-- A real value and a congruent residue, represented by the same small coefficients. -/
private def Lift (m W : ℕ) (C : ℤ) (w : ℝ) (N : ℕ) (z : R) (y : ℝ) : Prop :=
  ∃ u v : R, (2 : R) ^ m ∣ z - (u + v * C) ∧ y = valR u + valR v * w ∧ wt u + W * wt v ≤ N

variable {m W : ℕ} {C : ℤ} {w : ℝ} {N M : ℕ} {z z' : R} {y y' : ℝ}

private lemma Lift.mono (h : Lift m W C w N z y) (h' : N ≤ M) : Lift m W C w M z y := by
  obtain ⟨u, v, hd, he, hb⟩ := h
  exact ⟨u, v, hd, he, hb.trans h'⟩

private lemma Lift.base (z : R) : Lift m W C w (wt z) z (valR z) :=
  ⟨z, 0, by simp, by simp, by simp [wt]⟩

private lemma Lift.int (a : ℤ) : Lift m W C w a.natAbs a a := by
  simpa [wt] using (Lift.base (m := m) (C := C) (W := W) (w := w) (a : R))

private lemma Lift.add (h : Lift m W C w N z y) (h' : Lift m W C w M z' y') :
    Lift m W C w (N + M) (z + z') (y + y') := by
  obtain ⟨u, v, hu, rfl, hb⟩ := h
  obtain ⟨u', v', hu', rfl, hb'⟩ := h'
  refine ⟨u + u', v + v', ?_, by simp only [map_add]; ring, ?_⟩
  · convert dvd_add hu hu' using 1; ring
  · have := wt_add u u'
    have := Nat.mul_le_mul_left W (wt_add v v')
    nlinarith

private lemma Lift.mul (hW : (2 : ℤ) ^ m ∣ C ^ 2 - W) (hw : w ^ 2 = W) (h1 : 1 ≤ W)
    (h : Lift m W C w N z y) (h' : Lift m W C w M z' y') :
    Lift m W C w (N * M) (z * z') (y * y') := by
  obtain ⟨u, v, hu, rfl, hb⟩ := h
  obtain ⟨u', v', hu', rfl, hb'⟩ := h'
  refine ⟨u * u' + v * v' * W, u * v' + v * u', ?_, ?_, ?_⟩
  · have hc : (2 : R) ^ m ∣ (C : R) ^ 2 - W := by
      obtain ⟨d, hd⟩ := hW
      refine ⟨d, ?_⟩
      have hcast := congrArg (Int.cast : ℤ → R) hd
      push_cast at hcast; exact hcast
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left hu z') (dvd_mul_of_dvd_right hu' (u + v * C)))
      (dvd_mul_of_dvd_right hc (v * v')) using 1
    ring
  · simp only [map_add, map_mul, map_natCast]
    linear_combination valR v * valR v' * hw
  · have e : wt (W : R) = W := by simp [wt]
    calc
      _ ≤ wt u * wt u' + wt v * wt v' * W + W * (wt u * wt v' + wt v * wt u') := by
        gcongr
        · apply (wt_add _ _).trans
          apply Nat.add_le_add (wt_mul _ _)
          apply (wt_mul _ _).trans; rw [e]; exact Nat.mul_le_mul_right _ (wt_mul _ _)
        · exact (wt_add _ _).trans (Nat.add_le_add (wt_mul _ _) (wt_mul _ _))
      _ ≤ (wt u + W * wt v) * (wt u' + W * wt v') := by
        have := Nat.mul_le_mul_left (wt v * wt v' * W) h1
        nlinarith
      _ ≤ _ := Nat.mul_le_mul hb hb'

private lemma Lift.pow (hW : (2 : ℤ) ^ m ∣ C ^ 2 - W) (hw : w ^ 2 = W) (h1 : 1 ≤ W)
    (h : Lift m W C w N z y) (n : ℕ) : Lift m W C w (N ^ n) (z ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using (Lift.int (m := m) (W := W) (w := w) (C := C) 1)
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact ih.mul hW hw h1 h

private lemma Lift.sum {ι : Type} [Fintype ι] {f : ι → R} {g : ι → ℝ}
    (h : ∀ i, Lift m W C w N (f i) (g i)) :
    Lift m W C w (Fintype.card ι * N) (∑ i, f i) (∑ i, g i) := by
  classical
  have aux (s : Finset ι) : Lift m W C w (s.card * N) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Lift.int (m := m) (W := W) (w := w) (C := C) 0)
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact (h i).add ih
  simpa using aux univ

private lemma Lift.zero_of_dvd (h : Lift m W C w N z y) (hd : (2 : R) ^ m ∣ z) (h1 : 1 ≤ W)
    (hr : ∀ a b : ℤ, a.natAbs ≤ N → b.natAbs ≤ N → (2 : ℤ) ^ m ∣ a + b * C →
      (a : ℝ) + b * w = 0) : y = 0 := by
  obtain ⟨u, v, he, rfl, hb⟩ := h
  have hv : wt v ≤ W * wt v := Nat.le_mul_of_pos_left _ h1
  have hu : (2 : R) ^ m ∣ u + v * C := by simpa using dvd_sub hd he
  rw [dvd_pair] at hu
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, mul_zero, add_zero, zero_add] at hu
  unfold wt at hv hb
  have hr' := hr u.re v.re (by omega) (by omega) hu.1
  have hi' := hr u.im v.im (by omega) (by omega) hu.2
  simp only [valR, Zsqrtd.toReal_apply]
  linear_combination hr' + Real.sqrt (↑(2 : ℤ)) * hi'

end

section

open Finset

/-! ### Interpolation with a common denominator -/

private lemma scale_term {B : Type} [CommRing B] (a b c x : B) (u v : ℕ) (i j s t L : ℕ)
    (h : j * s ≤ L) (he : u = i + v * j) (hb : b = a ^ v) :
    c * (x ^ t * (a ^ s) ^ u) * 9 ^ L =
      c * (x ^ t * (a ^ (i * s) * ((9 * b) ^ (j * s) * 9 ^ (L - j * s)))) := by
  rw [hb, he, mul_pow, mul_comm (9 ^ (j * s) : B), mul_assoc ((a ^ v) ^ (j * s)), ← pow_add,
    Nat.add_sub_of_le h, ← pow_mul, ← pow_mul, ← mul_assoc (a ^ (i * s)), ← pow_add]
  rw [show s * (i + v * j) = i * s + v * (j * s) by ring]; ring

private lemma scaled_lift {m W H D l T I J S k i j s t : ℕ} {C : ℤ} {w b : ℝ}
    (hW : (2 : ℤ) ^ m ∣ C ^ 2 - W) (hw : w ^ 2 = W) (h1 : 1 ≤ W)
    (hb : Lift m W C w (2 ^ (4 * H)) (9 * A ^ k) (9 * b))
    (hi : i < I) (hj : j < J) (hs : s < S) (ht : t < T)
    (hx : i + k * j ≤ 2 ^ (2 * l))
    (hsize : 2 * l * T + 3 * (I * S) + 4 * H * (J * S) + 4 * (J * S) ≤ 5 * D)
    (c : ℤ) (hc : c.natAbs ≤ 2 ^ (9 * D)) :
    Lift m W C w (2 ^ (14 * D))
      ((c : R) * (((i + k * j : ℕ) : R) ^ t * (A ^ s) ^ (i + k * j)) * 9 ^ (J * S))
      ((c : ℝ) * (((i + k * j : ℕ) : ℝ) ^ t * (valR A ^ i * b ^ j) ^ s) * 9 ^ (J * S)) := by
  have hjs := Nat.mul_le_mul hj.le hs.le
  let x := i + k * j
  have lx : Lift m W C w (2 ^ (2 * l)) (x : R) (x : ℝ) := by
    have e : Lift m W C w x (x : R) (x : ℝ) := by simpa using
      (Lift.int (m := m) (C := C) (W := W) (w := w) (x : ℤ))
    exact e.mono hx
  have la : Lift m W C w (2 ^ 3) A (valR A) := (Lift.base A).mono (by decide)
  have l9 : Lift m W C w (2 ^ 4) 9 9 := by
    have e := (Lift.int (m := m) (C := C) (W := W) (w := w) 9).mono (M := 2 ^ 4) (by decide)
    simpa using e
  have l₁ := (hb.pow hW hw h1 (j * s)).mul hW hw h1 (l9.pow hW hw h1 (J * S - j * s))
  have l₂ := (la.pow hW hw h1 (i * s)).mul hW hw h1 l₁
  have l₃ := (lx.pow hW hw h1 t).mul hW hw h1 l₂
  have l₄ := ((Lift.int c).mono hc).mul hW hw h1 l₃
  rw [scale_term A (A ^ k) (c : R) (x : R) (i + k * j) k i j s t (J * S) hjs rfl rfl]
  have e : (valR A ^ i * b ^ j) ^ s * 9 ^ (J * S) =
      valR A ^ (i * s) * ((9 * b) ^ (j * s) * 9 ^ (J * S - j * s)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_comm (9 ^ (j * s) : ℝ),
      mul_assoc (b ^ (j * s)), ← pow_add, Nat.add_sub_of_le hjs, mul_assoc]
  rw [mul_assoc (c : ℝ), mul_assoc _ _ ((9 : ℝ) ^ (J * S)), e]
  apply l₄.mono
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := Nat.mul_le_mul_left (2 * l) ht.le
  have h₂ := Nat.mul_le_mul hi.le hs.le
  have h₃ := Nat.mul_le_mul_left (4 * H) hjs
  omega

private lemma interpolation {m W H D l T I J S k : ℕ} {C : ℤ} {w b : ℝ}
    (hW : (2 : ℤ) ^ m ∣ C ^ 2 - W) (hw : w ^ 2 = W) (h1 : 1 ≤ W)
    (hb : Lift m W C w (2 ^ (4 * H)) (9 * A ^ k) (9 * b)) (hb0 : b ≠ 0)
    (hr : ∀ u v : ℤ, u.natAbs ≤ 2 ^ (15 * D) → v.natAbs ≤ 2 ^ (15 * D) →
      (2 : ℤ) ^ m ∣ u + v * C → (u : ℝ) + v * w = 0)
    (hi : I ≤ k) (hj : J ≤ I) (hk : k < 2 ^ l) (hS : 0 < S) (hT : 0 < T)
    (hcard : S * T ≤ (I - S) * J) (hp : 2 * m * (m + T) < 9 * D * T * S) (hn : S + T ≤ D)
    (hsize : 2 * l * T + 3 * (I * S) + 4 * H * (J * S) + 4 * (J * S) ≤ 5 * D) : False := by
  obtain ⟨c, hc, hb', he⟩ := aux_poly S T m (m + T) (9 * D) le_rfl hp
  have ha : 1 < valR A := by
    simp only [valR, A, Zsqrtd.toReal_apply]
    norm_num; linarith [Real.sqrt_nonneg 2]
  apply grid_nonzero hS hT hi hcard c hc (valR A) b ha hb0
  intro i hi' j hj'
  have hx : i + k * j ≤ 2 ^ (2 * l) := by
    calc i + k * j ≤ k * (j + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ (2 ^ l) * (2 ^ l) := Nat.mul_le_mul hk.le (by omega)
      _ = _ := by rw [← pow_add, two_mul]
  have e := Lift.sum fun s : Fin S => Lift.sum fun t : Fin T =>
    scaled_lift hW hw h1 hb hi' hj' s.isLt t.isLt hx hsize (c s t) (hb' s t)
  simp only [← sum_mul, Fintype.card_fin] at e
  have count : S * (T * 2 ^ (14 * D)) ≤ 2 ^ (15 * D) := by
    calc _ ≤ 2 ^ S * (2 ^ T * 2 ^ (14 * D)) := by
            gcongr <;> exact (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (15 * D) := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ed := (e.mono count).zero_of_dvd (dvd_mul_of_dvd_left (he (i + k * j)) _) h1 hr
  exact (mul_eq_zero.mp ed).resolve_right (by positivity)

end

section

/-! ### The precision of a suffix of a balancing number -/

private lemma A_pow (k : ℕ) : A ^ k = (⟨cb k, 2 * balancingNum k⟩ : R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ih, (step_B k).1, (step_B k).2]
    ext <;> simp only [A, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma lift_A {a : ℤ} {k m H W : ℕ} (e : W = 81 + 8 * a.natAbs ^ 2)
    (ha : a.natAbs ≤ 2 ^ H) (hH : 8 ≤ H)
    (hd : (2 : ℤ) ^ m ∣ 9 * balancingNum k - a) :
    (2 : ℤ) ^ m ∣ (9 * cb k) ^ 2 - W ∧ W + 2 ≤ 2 ^ (4 * H) ∧
    ∀ w : ℝ, w ^ 2 = W → ∃ b : ℝ, b ≠ 0 ∧
      Lift m W (9 * cb k) w (2 ^ (4 * H)) (9 * A ^ k) (9 * b) := by
  have hw : (W : ℤ) = 81 + 8 * a ^ 2 := by
    rw [e]; push_cast; rw [sq_abs]
  have hpow : 256 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide : 0 < 2) hH
  have hbound : W + 4 * a.natAbs + 2 ≤ 2 ^ (4 * H) := by
    rw [e, mul_comm 4 H, pow_mul]
    calc 81 + 8 * a.natAbs ^ 2 + 4 * a.natAbs + 2
          ≤ 81 + 8 * (2 ^ H) ^ 2 + 4 * 2 ^ H + 2 := by gcongr
      _ ≤ (2 ^ H) ^ 4 := by
        have hq : 256 ≤ (2 ^ H) ^ 2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left ((2 ^ H) ^ 2) hq]
  refine ⟨?_, by omega, ?_⟩
  · rw [hw, show (9 * cb k) ^ 2 - (81 + 8 * a ^ 2) =
        (9 * balancingNum k - a) * (8 * (9 * balancingNum k + a))
        by linear_combination 81 * pell_B k]
    exact dvd_mul_of_dvd_left hd _
  · intro w hw'
    let b := ((2 : ℝ) * a * Real.sqrt 2 + w) / 9
    refine ⟨b, ?_, ⟨0, 2 * a⟩, 1, ?_, ?_, ?_⟩
    · intro hz
      have h1 : w = -2 * (a : ℝ) * Real.sqrt 2 := by unfold b at hz; linarith
      have h2 : (W : ℝ) = 81 + 8 * (a : ℝ) ^ 2 := by exact_mod_cast hw
      rw [h1, mul_pow, Real.sq_sqrt (by norm_num), h2] at hw'; nlinarith
    · rw [A_pow, dvd_pair]
      change (2 : ℤ) ^ m ∣ 9 * cb k + 2 * 0 * (2 * balancingNum k)
          - (0 + (1 * (9 * cb k) + 2 * 0 * 0)) ∧
        (2 : ℤ) ^ m ∣ 9 * (2 * balancingNum k) + 0 * cb k - (2 * a + (1 * 0 + 0 * (9 * cb k)))
      constructor
      · ring_nf; simp
      · convert dvd_mul_of_dvd_right hd 2 using 1; ring
    · simp only [b, map_one, valR, Zsqrtd.toReal_apply]; push_cast; ring
    · simp only [wt, Int.natAbs_zero, Int.natAbs_mul, Zsqrtd.re_one, Zsqrtd.im_one,
        Int.natAbs_one, show Int.natAbs 2 = 2 by rfl]; omega

/-- An explicit upper bound for the precision of `9 Bₖ ≡ a` at the prime two. -/
private lemma not_dvd_large (l H k : ℕ) (a : ℤ) (hl : 2 ≤ l) (hH : 8 ≤ H) (ha : a.natAbs ≤ 2 ^ H)
    (hk : k < 2 ^ l) (hi : 6442450944 * l ^ 2 * H ≤ k) :
    ¬ (2 : ℤ) ^ (6442450944 * l ^ 2 * H) ∣ 9 * balancingNum k - a := by
  let S := 256 * l
  let J := 1024 * S
  let I := H * J
  let T := 768 * I
  let D := l * T
  let m := 32 * D
  have hS : 0 < S := by unfold S; omega
  have hJ : 0 < J := by unfold J; omega
  have hI : J ≤ I := Nat.le_mul_of_pos_left _ (by omega)
  have hI' : 0 < I := by omega
  have hT : 0 < T := by unfold T; omega
  have hD : 0 < D := by unfold D; positivity
  have ht : T ≤ D := Nat.le_mul_of_pos_left _ (by omega)
  have he : 6442450944 * l ^ 2 * H = m := by unfold m D T I J S; ring
  rw [he] at hi ⊢
  intro hd
  let W := 81 + 8 * a.natAbs ^ 2
  obtain ⟨hW, hW', hA⟩ := lift_A (W := W) rfl ha hH hd
  have hdH : 4 * H ≤ D := by
    have : H ≤ I := Nat.le_mul_of_pos_right _ hJ
    unfold T at ht; omega
  have hsmall : (W + 2) * (2 ^ (15 * D)) ^ 2 < 2 ^ m := by
    calc (W + 2) * (2 ^ (15 * D)) ^ 2 ≤ 2 ^ (4 * H) * (2 ^ (15 * D)) ^ 2 :=
          Nat.mul_le_mul_right _ hW'
      _ < 2 ^ m := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by unfold m; omega)
  obtain ⟨w, hw, hr⟩ := small_root _ _ _ _ hW hsmall
  obtain ⟨b, hb0, hb⟩ := hA w hw
  have hji : I ≤ k := by unfold m D T at hi; unfold T at ht; unfold D T at ht; omega
  have hs' : S ≤ I := by unfold J at hI; omega
  refine interpolation (D := D) (T := T) (S := S) hW hw (by unfold W; omega) hb hb0 hr
    hji hI hk hS hT ?_ ?_ ?_ ?_
  · have hsi : 4 * S ≤ I := by unfold J at hI; omega
    rw [Nat.sub_mul, Nat.le_sub_iff_add_le (Nat.mul_le_mul_right J hs')]
    unfold T J; nlinarith [Nat.mul_le_mul_left S hsi]
  · unfold m S D
    have hz : 0 < l * T := by positivity
    nlinarith [Nat.mul_le_mul_left (l * T) (show T ≤ l * T by exact ht),
      show 0 < (l * T) ^ 2 by positivity]
  · have : 2 * T ≤ D := Nat.mul_le_mul_right _ hl
    unfold T at this ⊢; omega
  · have hle : 8 * J ≤ I := Nat.mul_le_mul_right J hH
    unfold D T S I at *
    nlinarith [Nat.mul_le_mul_right (256 * l) hle]

private lemma two_gt_cube {l : ℕ} (hl : 160 ≤ l) : 4 * (51539607552 * l ^ 2) ^ 3 < 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h := Nat.pow_le_pow_left (show 16 * (n + 1) ≤ 17 * n by omega) 6
    linarith only [h, ih, Nat.zero_le (n ^ 6)]

private lemma suffix_bound {l k n r : ℕ} {a : ℤ} (hl : 2 ≤ l) (hk : k < 2 ^ l)
    (hbig : 51539607552 * l ^ 2 * (n + 1) ≤ k) (ha : a.natAbs ≤ 27 * 10 ^ n)
    (hd : (10 : ℤ) ^ r ∣ 9 * balancingNum k - a) : r + 1 ≤ 51539607552 * l ^ 2 * (n + 1) := by
  have hH : a.natAbs ≤ 2 ^ (8 * (n + 1)) := by
    rw [Nat.mul_succ, pow_add, pow_mul, mul_comm]
    exact ha.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) n))
  have h := not_dvd_large l (8 * (n + 1)) k a hl (by omega) hH hk (by linarith)
  by_contra! hr
  apply h
  exact (pow_dvd_pow (2 : ℤ) (show 6442450944 * l ^ 2 * (8 * (n + 1)) ≤ r by linarith)).trans
    ((pow_dvd_pow_of_dvd (by norm_num : (2 : ℤ) ∣ 10) r).trans hd)

/-- Let $k,x,y,z$ be natural numbers with $2^{160} \le k \le 2(x+y+z)+1$.
For integers $a,b,c$ of absolute value at most nine, there is no integer $d$ such that
$9B_k = d 10^{x+y+z} + a 10^{y+z} + b 10^z + c$. -/
public lemma index_of_suffixes {k x y z : ℕ} (hk : 2 ^ 160 ≤ k) (hd : k ≤ 2 * (x + y + z) + 1)
    (a b c : ℤ) (ha : a.natAbs ≤ 9) (hb : b.natAbs ≤ 9) (hc : c.natAbs ≤ 9)
    (he : ∃ d : ℤ, 9 * balancingNum k = d * (10 : ℤ) ^ (x + y + z)
        + a * 10 ^ (y + z) + b * 10 ^ z + c) :
    False := by
  let l := k.log2 + 1
  let M := 51539607552 * l ^ 2
  have hkl : k < 2 ^ l := Nat.lt_log2_self
  have hl : 160 ≤ l := by
    by_contra! hh
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh.le).not_gt (hk.trans_lt hkl)
  have hl' : 2 ≤ l := by omega
  have h3 : 2 * M ^ 3 < k := by
    have h := Nat.log2_self_le (show k ≠ 0 by omega)
    have e : 2 ^ l = 2 ^ k.log2 * 2 := pow_succ _ _
    have := two_gt_cube hl
    change 4 * M ^ 3 < 2 ^ l at this
    omega
  have hM : 1 ≤ M := by unfold M; exact Nat.succ_le_of_lt (by positivity)
  have hm2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by decide)
  have hm1 : M ≤ M ^ 2 := by simpa using (Nat.pow_le_pow_right hM (by decide : 1 ≤ 2))
  obtain ⟨d, he⟩ := he
  have hz : z + 1 ≤ M := by
    refine (suffix_bound (n := 0) (r := z) (a := c) hl' hkl ?_ ?_ ?_).trans
      (by change M * (0 + 1) ≤ M; simp)
    · change M * (0 + 1) ≤ k; omega
    · simpa using (show c.natAbs ≤ 27 by omega)
    · exact ⟨d * 10 ^ (x + y) + a * 10 ^ y + b, by rw [he, pow_add, pow_add 10 y z]; ring⟩
  have h10 : 1 ≤ 10 ^ z := Nat.one_le_pow _ _ (by decide)
  have hc' : c.natAbs ≤ 9 * 10 ^ z := by omega
  have hb' : (b * 10 ^ z + c).natAbs ≤ 18 * 10 ^ z := by
    apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 10 = 10 by rfl]
    have := Nat.mul_le_mul_right (10 ^ z) hb; omega
  have hy : y + z + 1 ≤ M ^ 2 := by
    have hs : M * (z + 1) ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hz
    apply le_trans _ hs
    apply suffix_bound (n := z) (r := y + z) (a := b * 10 ^ z + c)
      hl' hkl (hs.trans (by omega)) (by omega)
    exact ⟨d * 10 ^ x + a, by rw [he, add_assoc x, pow_add 10 x]; ring⟩
  have hx : x + y + z + 1 ≤ M ^ 3 := by
    have hs : M * (y + z + 1) ≤ M ^ 3 := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hy
    apply le_trans _ hs
    apply suffix_bound (n := y + z) (r := x + y + z) (a := a * 10 ^ (y + z) + (b * 10 ^ z + c))
      hl' hkl (hs.trans (by omega))
    · apply (Int.natAbs_add_le _ _).trans
      simp only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 10 = 10 by rfl]
      have := Nat.mul_le_mul_right (10 ^ (y + z)) ha
      have := Nat.pow_le_pow_right (by decide : 0 < 10) (show z ≤ y + z by omega)
      omega
    · exact ⟨d, by rw [he]; ring⟩
  omega

end

private theorem coarse_bound {k : ℕ} (h : IsConcatThreeRepdigits (balancingNum k).toNat) :
    k ≤ M0 := by
  by_contra! hk
  have hbig : 2 ^ 160 ≤ k := (show 2 ^ 160 ≤ M0 by unfold M0; norm_num).trans hk.le
  obtain ⟨x, y, z, i, j, r, hx, hx', hy, hz, hi, hj, hr, _, _, he⟩ := h
  have hg := (gamma_bounds (k := k) (by omega) hx hx' hy hz hi hj hr (real_eq_of_concat he)).2.2
  have hd : k ≤ 2 * (i + j + r) + 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    obtain ⟨_, l₂, _, _, _, l₅, la, _⟩ := num_bounds
    have ht : Real.log 10 ≤ 3 := by rw [log_ten_eq']; linarith
    have hl : (k : ℝ) - 1 ≤ 2 * ((i + j + r : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left la (sub_nonneg.mpr hk')
      have := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (i + j + r))
      linarith
    have hl' : (k : ℝ) ≤ 2 * ((i + j + r : ℕ) : ℝ) + 1 := by linarith
    exact_mod_cast hl'
  apply index_of_suffixes hbig hd ((y : ℤ) - x) ((z : ℤ) - y) (-(z : ℤ))
    (by omega) (by omega) (by omega)
  refine ⟨x, ?_⟩
  have hc := congrArg (Nat.cast : ℕ → ℤ) he
  have hp (n : ℕ) : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide)
  push_cast [Nat.cast_sub (hp i), Nat.cast_sub (hp j), Nat.cast_sub (hp r)] at hc
  rw [Int.toNat_of_nonneg (balancingNum_nonneg k)] at hc
  rw [hc]; ring

/-- The index of a balancing number that is a concatenation of three repdigits is below `1000`. -/
private theorem index_lt {k : ℕ} (h : IsConcatThreeRepdigits (balancingNum k).toNat) :
    k < 1000 :=
  index_lt_of_bound (coarse_bound h) h

end balancingNum_concatThreeRepdigits

open balancingNum_concatThreeRepdigits in
/-- **Balancing numbers that are concatenations of three repdigits.** For every natural number
$k$, if the balancing number $B_k$ is a concatenation of three repdigits, then $B_k = 204$ or
$B_k = 1189$.

Source: Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
Repdigits*, INTEGERS 25 (2025), Article A15, Lemma 4 (`integers-2025-A15-lem-4`). -/
public theorem balancingNum_concatThreeRepdigits (k : ℕ)
    (h : IsConcatThreeRepdigits (balancingNum k).toNat) :
    balancingNum k = 204 ∨ balancingNum k = 1189 := by
  rcases of_check 1000 0 check_eq k (Nat.zero_le k) (by simpa using index_lt h)
      (runs_eq_three h) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end MetaMathlibExt
