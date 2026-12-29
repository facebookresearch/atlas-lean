/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Halving
public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CSLibExt.MachineLearning.RandomizedHalving
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The value of prediction with a perfect expert

Each of $n$ experts predicts a binary outcome in every round, and one of them is always right. A
forecaster that sees their predictions predicts each outcome at random, and pays its expected
number of mistakes. What is the least number of expected mistakes that a forecaster can guarantee?

**Setting.** A finite class $C$ of concepts $c : X \to \{0, 1\}$ labels the examples, and some
concept of $C$ is right on every example. In round $t$ the forecaster sees $x_t$, outputs
$p_t \in [0, 1]$ from $x_t$ and the earlier examples, predicts $1$ with probability $p_t$, and then
sees the label $y_t$; its expected number of mistakes is $\sum_t |p_t - y_t|$. The version space
after some examples is the set of the concepts of $C$ that agree with all of them. With $n$ experts
the inputs are the vectors $x \in \{0, 1\}^n$ of their predictions and the concepts are the $n$
coordinates. Write $L(m) = d + m / 2^d - 1$ with $d = \lfloor \log_2 m \rfloor$, for $m \ge 1$ the
chord of $\log_2$ between $2^d$ and $2^{d + 1}$ at $m$.

* `chordLog`: the function $L$.
* `balancedPredict`: with $m$ concepts in the version space, $k$ of them predicting $1$, the
  forecaster predicts $1$ with probability $0$ if $k = 0$, $1$ if $k = m \ge 1$, and otherwise
  $1/2 + (L(k) - L(m - k))/4$ clipped to $[0, 1]$.
* `expectedMistakes_balancedPredict_le`: on every sequence on which some concept of $C$ is right,
  this forecaster makes at most $L(|C|)/2$ expected mistakes.
* `exists_expectedMistakes_ge`: for $n \ge 1$ experts, against every forecaster there is a
  sequence of at most $\lceil \log_2 n \rceil$ rounds on which one expert is always right and the
  forecaster makes at least $L(n)/2$ expected mistakes.
* `isLeast_perfectExpert`: for $n \ge 1$ experts, $L(n)/2$ is the least number of expected
  mistakes that a forecaster can guarantee on all sequences on which one expert is always right.
* `chordLog_spec`: $L$ is the least of the numbers $d - 1 + m/2^d$ over $d \in \mathbb{N}$;
  $L(2^d) = d$, $L(2m) = L(m) + 1$ and $\lfloor \log_2 m \rfloor \le L(m) \le \log_2 m$ for
  $m \ge 1$.

**Reading.** For $n \ge 1$ the value $L(n)/2$ lies between $\lfloor \log_2 n \rfloor / 2$ and
$(\log_2 n)/2$, and equals $(\log_2 n)/2$ when $n$ is a power of two; for $n = 3$ it is $3/4$.
Randomized halving, which predicts $1$ with the share of the version space predicting $1$, can make
more: on a sequence of two rounds with three experts it makes $5/6$ expected mistakes, and the
balanced forecaster $3/4$ (tests).

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988).
* N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P. Helmbold, R. E. Schapire and M. K. Warmuth,
  *How to Use Expert Advice*, Journal of the ACM 44(3) (1997), on prediction with expert advice
  under the absolute loss.
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, authors' version of December 13, 2016.
-/

@[expose] public section

open Finset unitInterval Cslib.MachineLearning.OnlineClassification

namespace Cslib.MachineLearning.Halving

variable {X : Type*}

/-- **The chord of the binary logarithm through the powers of two.** For a natural number $m$,
with $d = \lfloor \log_2 m \rfloor$ ($d = 0$ for $m = 0$), the number
$$L(m) = d + \frac{m}{2^d} - 1.$$
For $m \ge 1$ it is the value at $m$ of the chord of $\log_2$ between $2^d$ and $2^{d + 1}$; for
$m = 0$ it is $-1$.

Source: introduced here as notation. -/
noncomputable def chordLog (m : ℕ) : ℝ :=
  Nat.log 2 m + m / 2 ^ Nat.log 2 m - 1

/-! ### The chord of the binary logarithm -/

-- The definition at `d = ⌊log₂ m⌋`.
private theorem chordLog_def (m : ℕ) :
    chordLog m = ((Nat.log 2 m : ℕ) : ℝ) - 1 + m / 2 ^ Nat.log 2 m := by
  unfold chordLog
  ring

-- One step of the terms: `f (d + 1) = f d + (1 - m / 2 ^ (d + 1))`.
private theorem term_succ (m d : ℕ) :
    ((d + 1 : ℕ) : ℝ) - 1 + m / 2 ^ (d + 1) =
      ((d : ℝ) - 1 + m / 2 ^ d) + (1 - m / 2 ^ (d + 1)) := by
  push_cast
  rw [pow_succ]
  field_simp
  ring

-- `L(m)` is at most every term `d - 1 + m / 2 ^ d`.
private theorem chordLog_le (m d : ℕ) : chordLog m ≤ (d : ℝ) - 1 + m / 2 ^ d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [chordLog]
  rw [chordLog_def]
  set D := Nat.log 2 m with hD
  have hlo : (2 : ℝ) ^ D ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have hhi : (m : ℝ) < 2 ^ (D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  rcases le_total D d with h | h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ d hd ih =>
        rw [term_succ]
        have h2 : (2 : ℝ) ^ (D + 1) ≤ 2 ^ (d + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : (m : ℝ) / 2 ^ (d + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hpow : (2 : ℝ) ^ D = 2 ^ d * 2 ^ j := by rw [hj, pow_add]
    have ha : 1 ≤ (m : ℝ) / 2 ^ D := by rw [le_div_iff₀ (by positivity)]; linarith
    have hj2 : (j : ℝ) + 1 ≤ 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j)
      exact_mod_cast this
    have hmd : (m : ℝ) / 2 ^ d = m / 2 ^ D * 2 ^ j := by
      rw [hpow]
      field_simp
    have hDj : (D : ℝ) = d + j := by exact_mod_cast hj
    rw [hmd, hDj]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (by linarith : (0 : ℝ) ≤ 2 ^ j - 1)]

-- On `[2 ^ d, 2 ^ (d + 1)]`, `L(m) = d - 1 + m / 2 ^ d`.
private theorem chordLog_eq {m d : ℕ} (h₁ : 2 ^ d ≤ m) (h₂ : m ≤ 2 ^ (d + 1)) :
    chordLog m = (d : ℝ) - 1 + m / 2 ^ d := by
  rcases h₂.lt_or_eq with h₂ | h₂
  · rw [chordLog_def, Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]
  · rw [chordLog_def, h₂, Nat.log_pow (by norm_num)]
    push_cast
    rw [pow_succ]
    field_simp
    ring

-- `L(2 ^ d) = d`.
private theorem chordLog_two_pow (d : ℕ) : chordLog (2 ^ d) = d := by
  rw [chordLog_eq le_rfl (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d))]
  push_cast
  rw [div_self (by positivity)]
  ring

-- `⌊log₂ m⌋ ≤ L(m)` for `m ≥ 1`.
private theorem log_le_chordLog {m : ℕ} (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ chordLog m := by
  rw [chordLog_def]
  have hlo : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have : 1 ≤ (m : ℝ) / 2 ^ Nat.log 2 m := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

-- `0 ≤ L(m)` for `m ≥ 1`.
private theorem chordLog_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ chordLog m :=
  (Nat.cast_nonneg _).trans (log_le_chordLog hm)

-- `L` does not decrease.
private theorem chordLog_mono {k m : ℕ} (h : k ≤ m) : chordLog k ≤ chordLog m := by
  refine (chordLog_le k (Nat.log 2 m)).trans ?_
  rw [chordLog_def]
  have : (k : ℝ) ≤ m := by exact_mod_cast h
  gcongr

-- `L(k) + L(j) + 2 ≤ 2 L(k + j)` for `k, j ≥ 1`.
private theorem chordLog_add_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    chordLog k + chordLog j + 2 ≤ 2 * chordLog (k + j) := by
  have hD : 1 ≤ Nat.log 2 (k + j) := Nat.log_pos (by norm_num) (by omega)
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hD
  have h1 := chordLog_le k E
  have h2 := chordLog_le j E
  rw [chordLog_def (k + j), hE, add_comm 1 E, pow_succ]
  push_cast at h1 h2 ⊢
  have : ((k : ℝ) + j) / (2 ^ E * 2) = (k / 2 ^ E + j / 2 ^ E) / 2 := by
    field_simp
  rw [this]
  linarith

-- `L(⌊m / 2⌋) + L(⌈m / 2⌉) + 2 = 2 L(m)` for `m ≥ 2`.
private theorem chordLog_half {m : ℕ} (hm : 2 ≤ m) :
    chordLog (m / 2) + chordLog (m - m / 2) + 2 = 2 * chordLog m := by
  have hD : 1 ≤ Nat.log 2 m := Nat.log_pos (by norm_num) hm
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hD
  have hlo := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  rw [hE, add_comm 1 E] at hlo hhi
  rw [pow_succ] at hlo
  rw [Nat.succ_eq_add_one, pow_succ, pow_succ] at hhi
  have h1 : chordLog (m / 2) = (E : ℝ) - 1 + ((m / 2 : ℕ) : ℝ) / 2 ^ E :=
    chordLog_eq (by omega) (by rw [pow_succ]; omega)
  have h2 : chordLog (m - m / 2) = (E : ℝ) - 1 + ((m - m / 2 : ℕ) : ℝ) / 2 ^ E :=
    chordLog_eq (by omega) (by rw [pow_succ]; omega)
  have hsum : ((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ) = m := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [h1, h2, chordLog_def m, hE, add_comm 1 E, pow_succ]
  push_cast
  have : (m : ℝ) / (2 ^ E * 2) = (((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ)) / 2 ^ E / 2 := by
    rw [hsum]
    field_simp
  rw [this]
  field_simp
  ring

-- `L(2 m) = L(m) + 1` for `m ≥ 1`.
private theorem chordLog_two_mul {m : ℕ} (hm : 1 ≤ m) : chordLog (2 * m) = chordLog m + 1 := by
  rw [chordLog_def, chordLog_def m, mul_comm 2 m, Nat.log_mul_base (by norm_num) (by omega)]
  push_cast
  rw [pow_succ]
  field_simp
  ring

-- `L(m) ≤ log₂ m` for `m ≥ 1`, by concavity of the logarithm on `[1, 2]`.
private theorem chordLog_le_logb {m : ℕ} (hm : 1 ≤ m) : chordLog m ≤ Real.logb 2 m := by
  rw [chordLog_def]
  set D := Nat.log 2 m
  set a : ℝ := m / 2 ^ D with ha
  have hlo : (2 : ℝ) ^ D ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hhi : (m : ℝ) < 2 ^ (D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ (by positivity)]; linarith
  have ha2 : a ≤ 2 := by
    rw [ha, div_le_iff₀ (by positivity)]
    rw [pow_succ] at hhi
    linarith
  have hm' : (m : ℝ) = a * 2 ^ D := by rw [ha]; field_simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `(a - 1) log 2 ≤ log a` on `[1, 2]`.
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 two_pos) (by linarith : (0 : ℝ) ≤ 2 - a) (by linarith : (0 : ℝ) ≤ a - 1)
    (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have hx : (2 - a) * 1 + (a - 1) * 2 = a := by ring
  rw [hx] at hconc
  rw [Real.logb, hm', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    le_div_iff₀ hlog2]
  nlinarith

/-- **The balanced forecaster with a finite class of concepts.** Let $C$ be a finite class of
concepts $c : X \to \{0, 1\}$, $S$ a sequence of labelled examples and $x \in X$. Let $m$ be the
number of concepts of $C$ that agree with every example of $S$ and $k$ the number of them with
$c(x) = 1$, and $L$ the chord of the binary logarithm through the powers of two,
$L(j) = d + j/2^d - 1$ with $d = \lfloor \log_2 j \rfloor$. The output is $0$ if $k = 0$, which
includes the case $m = 0$ where no concept of $C$ agrees with $S$; $1$ if $k = m \ge 1$; and
otherwise the number $1/2 + (L(k) - L(m - k))/4$ clipped to $[0, 1]$, that is,
$\max(0, \min(1, 1/2 + (L(k) - L(m - k))/4))$. The forecaster predicts $1$ with this
probability.

Source: introduced here. -/
noncomputable def balancedPredict (C : Finset (X → Bool)) (S : List (X × Bool)) (x : X) : I :=
  if countTrue C S x = 0 then 0
  else if countTrue C S x = (versionSpace C S).card then 1
  else Set.projIcc 0 1 zero_le_one (1 / 2 + (chordLog (countTrue C S x) -
    chordLog ((versionSpace C S).card - countTrue C S x)) / 4)

/-! ### The upper bound -/

-- One round costs at most `L(|V|) / 2 - L(|V'|) / 2` when the next version space `V'` is
-- nonempty.
private theorem abs_sub_le_chordLog_sub (C : Finset (X → Bool)) (s : List (X × Bool)) (x : X)
    (y : Bool) (hne : (versionSpace C (s ++ [(x, y)])).Nonempty) :
    |(balancedPredict C s x : ℝ) - y.toNat| ≤ chordLog (versionSpace C s).card / 2 -
      chordLog (versionSpace C (s ++ [(x, y)])).card / 2 := by
  set V := versionSpace C s with hV
  set k := countTrue C s x with hk
  have hsplit : k + (V.filter fun c => c x = false).card = V.card := by
    have h := Finset.card_filter_add_card_filter_not (s := V) (fun c => c x = true)
    have hf : V.filter (fun c => ¬c x = true) = V.filter (fun c => c x = false) := by
      congr 1
      funext c
      simp
    rw [hf] at h
    exact h
  have hkV : k ≤ V.card := by omega
  rw [versionSpace_append_singleton, ← hV] at hne ⊢
  set u : ℝ := 1 / 2 + (chordLog k - chordLog (V.card - k)) / 4 with hu
  -- The clipped number and its two ends.
  have hclip : ∀ hk0 : k ≠ 0, ∀ hkm : k ≠ V.card,
      (balancedPredict C s x : ℝ) = max 0 (min 1 u) := fun hk0 hkm => by
    simp only [balancedPredict, ← hk, ← hV, eq_false hk0, eq_false hkm, ↓reduceIte]
    rfl
  cases y with
  | true =>
      have hcard : (V.filter fun c => c x = true).card = k := rfl
      rw [hcard]
      have hk1 : 1 ≤ k := by
        have := hne.card_pos
        rw [hcard] at this
        exact this
      simp only [Bool.toNat_true, Nat.cast_one]
      by_cases hkm : k = V.card
      · have hp : (balancedPredict C s x : ℝ) = 1 := by
          simp only [balancedPredict, ← hk, ← hV, eq_false (show k ≠ 0 by omega), eq_true hkm,
            ↓reduceIte]
          rfl
        rw [hp, hkm]
        simp
      · have hp := hclip (by omega) hkm
        have hadd := chordLog_add_le hk1 (show 1 ≤ V.card - k by omega)
        rw [Nat.add_sub_cancel' hkV] at hadd
        have hmono := chordLog_mono hkV
        have hmono' := chordLog_mono (show V.card - k ≤ V.card by omega)
        rw [hp]
        rcases le_total u 0 with h0 | h0
        · rw [min_eq_right (by linarith), max_eq_left h0]
          simp only [zero_sub, abs_neg, abs_one]
          linarith
        · rcases le_total u 1 with h1 | h1
          · rw [min_eq_right h1, max_eq_right h0, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          · rw [min_eq_left h1, max_eq_right zero_le_one]
            simp only [sub_self, abs_zero]
            linarith
  | false =>
      have hcard : (V.filter fun c => c x = false).card = V.card - k := by omega
      rw [hcard]
      have hk1 : 1 ≤ V.card - k := by
        have := hne.card_pos
        rw [hcard] at this
        exact this
      simp only [Bool.toNat_false, Nat.cast_zero, sub_zero]
      by_cases hk0 : k = 0
      · have hp : (balancedPredict C s x : ℝ) = 0 := by
          simp only [balancedPredict, ← hk, eq_true hk0, ↓reduceIte]
          rfl
        rw [hp, hk0, Nat.sub_zero]
        simp
      · have hp := hclip hk0 (by omega)
        have hadd := chordLog_add_le (show 1 ≤ k by omega) hk1
        rw [Nat.add_sub_cancel' hkV] at hadd
        have hmono := chordLog_mono hkV
        have hmono' := chordLog_mono (show V.card - k ≤ V.card by omega)
        rw [hp]
        rcases le_total u 0 with h0 | h0
        · rw [min_eq_right (by linarith), max_eq_left h0]
          simp only [abs_zero]
          linarith
        · rcases le_total u 1 with h1 | h1
          · rw [min_eq_right h1, max_eq_right h0, abs_of_nonneg h0]
            linarith
          · rw [min_eq_left h1, max_eq_right zero_le_one, abs_one]
            linarith

-- Over the remaining examples, the expected mistakes are at most `L(|V|) / 2 - L(|V_end|) / 2`, by
-- a telescoping sum.
private theorem expectedMistakes_le_chordLog_sub (C : Finset (X → Bool)) {c₀ : X → Bool}
    (seen rest : List (X × Bool)) (hc₀ : c₀ ∈ versionSpace C seen)
    (hcon : ∀ e ∈ rest, c₀ e.1 = e.2) :
    expectedMistakes (fun s => balancedPredict C (seen ++ s)) rest ≤
      chordLog (versionSpace C seen).card / 2 -
        chordLog (versionSpace C (seen ++ rest)).card / 2 := by
  induction rest generalizing seen with
  | nil => simp [expectedMistakes]
  | cons e rest ih =>
      obtain ⟨x, y⟩ := e
      have hc₀' : c₀ ∈ versionSpace C (seen ++ [(x, y)]) := by
        rw [versionSpace_append_singleton, Finset.mem_filter]
        exact ⟨hc₀, hcon (x, y) List.mem_cons_self⟩
      have ih' := ih (seen ++ [(x, y)]) hc₀' fun e he => hcon e (List.mem_cons_of_mem _ he)
      rw [expectedMistakes_cons]
      have hround := abs_sub_le_chordLog_sub C seen x y ⟨c₀, hc₀'⟩
      have heq : (fun s => balancedPredict C (seen ++ (x, y) :: s)) =
          fun s => balancedPredict C (seen ++ [(x, y)] ++ s) := by
        funext s
        simp
      rw [heq]
      have happ : seen ++ (x, y) :: rest = seen ++ [(x, y)] ++ rest := by simp
      rw [happ]
      simp only [List.append_nil]
      linarith

/-- **The balanced forecaster makes at most $L(|C|)/2$ expected mistakes on every sequence on
which some concept of the finite class $C$ is right.** Let $C$ be a finite class of concepts
$c : X \to \{0, 1\}$ and $S = ((x_1, y_1), \dots, (x_T, y_T))$ a sequence of labelled examples such
that some $c^\ast \in C$ has $c^\ast(x_t) = y_t$ for every $t$. In round $t$ let $m_t$ be the
number of concepts of $C$ that agree with the examples before round $t$, $k_t$ the number of them
with $c(x_t) = 1$, and $p_t$ equal to $0$ if $k_t = 0$, to $1$ if $k_t = m_t$, and otherwise to
$1/2 + (L(k_t) - L(m_t - k_t))/4$ clipped to $[0, 1]$, where $L(j) = d + j/2^d - 1$ with
$d = \lfloor \log_2 j \rfloor$. Then
$$\sum_{t=1}^{T} |p_t - y_t| \le \frac{L(|C|)}{2}.$$

Source: derived here. -/
theorem expectedMistakes_balancedPredict_le (C : Finset (X → Bool)) (S : List (X × Bool))
    {c₀ : X → Bool} (hc₀ : c₀ ∈ C) (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    expectedMistakes (balancedPredict C) S ≤ chordLog C.card / 2 := by
  have hnil : versionSpace C [] = C := by
    ext c
    simp [versionSpace]
  have h := expectedMistakes_le_chordLog_sub C [] S (c₀ := c₀) (by rwa [hnil]) hcon
  simp only [List.nil_append, hnil] at h
  have hend : c₀ ∈ versionSpace C S := by
    simp only [versionSpace, Finset.mem_filter, List.all_eq_true]
    exact ⟨hc₀, fun e he => by simp [hcon e he]⟩
  have := chordLog_nonneg (Finset.card_pos.2 ⟨c₀, hend⟩)
  linarith

/-! ### The lower bound -/

-- The adversary that splits the consistent experts into two halves: against every learner, from
-- `m ≥ 1` consistent experts `E`, some sequence of at most `⌈log₂ m⌉` rounds on which an expert of
-- `E` is always right costs at least `L(m) / 2`.
private theorem exists_expectedMistakes_ge_aux {n : ℕ} (m : ℕ) :
    ∀ (E : Finset (Fin n)) (A : List ((Fin n → Bool) × Bool) → (Fin n → Bool) → I),
      E.card = m → 1 ≤ m → ∃ S : List ((Fin n → Bool) × Bool), S.length ≤ Nat.clog 2 m ∧
        (∃ j ∈ E, ∀ e ∈ S, e.1 j = e.2) ∧ chordLog m / 2 ≤ expectedMistakes A S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro E A hE hm
    rcases hm.eq_or_lt with rfl | hm2
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < E.card)
      refine ⟨[], by simp, ⟨j, hj, by simp⟩, ?_⟩
      have : chordLog 1 = 0 := by simpa using chordLog_two_pow 0
      simp [this, expectedMistakes]
    · obtain ⟨K, hKE, hK⟩ := Finset.exists_subset_card_eq (show m / 2 ≤ E.card by omega)
      set x : Fin n → Bool := fun l => decide (l ∈ K) with hx
      have hKc : (E \ K).card = m - m / 2 := by rw [Finset.card_sdiff_of_subset hKE, hE, hK]
      obtain ⟨S₁, hl₁, ⟨i₁, hi₁, hc₁⟩, hv₁⟩ := ih (m / 2) (by omega) K
        (fun h => A ((x, true) :: h)) hK (by omega)
      obtain ⟨S₀, hl₀, ⟨i₀, hi₀, hc₀⟩, hv₀⟩ := ih (m - m / 2) (by omega) (E \ K)
        (fun h => A ((x, false) :: h)) hKc (by omega)
      have hhalf := chordLog_half (by omega : 2 ≤ m)
      have hclog : Nat.clog 2 m = Nat.clog 2 (m - m / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        congr 2
        omega
      have hmono : Nat.clog 2 (m / 2) ≤ Nat.clog 2 (m - m / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hp0 : (0 : ℝ) ≤ A [] x := (A [] x).2.1
      have hp1 : (A [] x : ℝ) ≤ 1 := (A [] x).2.2
      by_cases hbr : chordLog m / 2 ≤ (1 - A [] x) + chordLog (m / 2) / 2
      · refine ⟨(x, true) :: S₁, ?_, ⟨i₁, hKE hi₁, ?_⟩, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · simp [hx, hi₁]
          · exact hc₁ e he
        · rw [expectedMistakes_cons]
          simp only [Bool.toNat_true, Nat.cast_one]
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
      · refine ⟨(x, false) :: S₀, ?_, ⟨i₀, (Finset.mem_sdiff.1 hi₀).1, ?_⟩, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · simp [hx, (Finset.mem_sdiff.1 hi₀).2]
          · exact hc₀ e he
        · rw [expectedMistakes_cons]
          simp only [Bool.toNat_false, Nat.cast_zero, sub_zero]
          rw [abs_of_nonneg hp0]
          linarith

/-- **Against every forecaster with $n \ge 1$ experts there is a sequence of at most
$\lceil \log_2 n \rceil$ rounds on which one expert is always right and the forecaster makes at
least $L(n)/2$ expected mistakes.** Let $n \ge 1$, and let a forecaster output in every round a
probability $p \in [0, 1]$ of predicting $1$ from the earlier rounds and the current vector
$x \in \{0, 1\}^n$ of the predictions of the $n$ experts. Then there is a sequence
$((x_1, y_1), \dots, (x_T, y_T))$ with $T \le \lceil \log_2 n \rceil$ and an expert $i$ with
$x_t(i) = y_t$ for every $t$, on which $\sum_t |p_t - y_t| \ge L(n)/2$, where
$L(n) = d + n/2^d - 1$ with $d = \lfloor \log_2 n \rfloor$.

Source: derived here; for $n$ a power of two the bound $(\log_2 n)/2$ is, in substance,
Proposition 18.1.3 of A. R. Karlin and Y. Peres, *Game Theory, Alive*, authors' version of
December 13, 2016. -/
theorem exists_expectedMistakes_ge {n : ℕ} (hn : 1 ≤ n)
    (A : List ((Fin n → Bool) × Bool) → (Fin n → Bool) → I) :
    ∃ S, S.length ≤ Nat.clog 2 n ∧ (∃ j, ∀ e ∈ S, e.1 j = e.2) ∧
      chordLog n / 2 ≤ expectedMistakes A S := by
  obtain ⟨S, hl, ⟨j, -, hj⟩, hv⟩ :=
    exists_expectedMistakes_ge_aux n Finset.univ A (by simp) hn
  exact ⟨S, hl, ⟨j, hj⟩, hv⟩

/-- **With $n \ge 1$ experts, one of them always right, the least number of expected mistakes
that a forecaster can guarantee is $L(n)/2$.** Let $n \ge 1$, and let forecasters output in every
round a probability $p \in [0, 1]$ of predicting $1$ from the earlier rounds and the current vector
$x \in \{0, 1\}^n$ of the predictions of the $n$ experts. The least number $v$ such that some
forecaster makes at most $v$ expected mistakes on every finite sequence on which one expert is
always right is $L(n)/2$, where $L(n) = d + n/2^d - 1$ with $d = \lfloor \log_2 n \rfloor$.

Source: in substance N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P. Helmbold, R. E. Schapire and M.
K. Warmuth, *How to Use Expert Advice*, Journal of the ACM 44(3) (1997), for the least worst-case
loss of prediction with expert advice under the absolute loss; for $n$ a power of two, that no
forecaster can guarantee less than $(\log_2 n)/2$ is, in substance, Proposition 18.1.3 of A. R.
Karlin and Y. Peres, *Game Theory, Alive*, authors' version of December 13, 2016. Derived here: this
proof, with the balanced forecaster and an adaptive adversary. -/
theorem isLeast_perfectExpert {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {v : ℝ | ∃ A : List ((Fin n → Bool) × Bool) → (Fin n → Bool) → I,
      ∀ S, (∃ j, ∀ e ∈ S, e.1 j = e.2) → expectedMistakes A S ≤ v} (chordLog n / 2) := by
  set C : Finset ((Fin n → Bool) → Bool) := univ.image fun j (x : Fin n → Bool) => x j with hC
  have hinj : Function.Injective fun j (x : Fin n → Bool) => x j := fun a b h =>
    (by simpa using congrFun h (fun l => decide (l = a)) : b = a).symm
  have hcard : C.card = n := by
    rw [hC, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  refine ⟨⟨balancedPredict C, fun S ⟨j, hj⟩ => ?_⟩, fun v ⟨A, hA⟩ => ?_⟩
  · have h := expectedMistakes_balancedPredict_le C S (c₀ := fun x => x j) (by simp [hC]) hj
    rwa [hcard] at h
  · obtain ⟨S, -, hS, hv⟩ := exists_expectedMistakes_ge hn A
    exact hv.trans (hA S hS)

/-- **The chord of the binary logarithm through the powers of two is the least of the numbers
$d - 1 + m/2^d$, equals $d$ at $2^d$, grows by $1$ when $m$ doubles, and lies between
$\lfloor \log_2 m \rfloor$ and $\log_2 m$ for $m \ge 1$.** For a natural number $m$ let
$L(m) = e + m/2^e - 1$ with $e = \lfloor \log_2 m \rfloor$ ($e = 0$ for $m = 0$). Then:

1. for every $m$, $L(m)$ is the least of the numbers $d - 1 + m/2^d$ over $d \in \mathbb{N}$;
2. $L(2^d) = d$ for every $d \in \mathbb{N}$;
3. for every $m \ge 1$, $L(2m) = L(m) + 1$ and
   $\lfloor \log_2 m \rfloor \le L(m) \le \log_2 m$.

Source: derived here. -/
theorem chordLog_spec :
    (∀ m : ℕ, IsLeast (Set.range fun d : ℕ => (d : ℝ) - 1 + m / 2 ^ d) (chordLog m)) ∧
    (∀ d : ℕ, chordLog (2 ^ d) = d) ∧
    ∀ m : ℕ, 1 ≤ m → chordLog (2 * m) = chordLog m + 1 ∧
      (Nat.log 2 m : ℝ) ≤ chordLog m ∧ chordLog m ≤ Real.logb 2 m :=
  ⟨fun m => ⟨⟨Nat.log 2 m, (chordLog_def m).symm⟩, by
      rintro _ ⟨d, rfl⟩
      exact chordLog_le m d⟩,
    chordLog_two_pow,
    fun _ hm => ⟨chordLog_two_mul hm, log_le_chordLog hm, chordLog_le_logb hm⟩⟩

end Cslib.MachineLearning.Halving
