/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The q-ary Johnson bound

For a q-ary code of length `n` and minimum distance `d`, every Hamming ball
of radius `e` below the Johnson radius `J_q(d / n)` contains at most
`q * d * n` codewords (Guruswami, Rudra and Sudan, *Essential Coding Theory*,
draft of August 26, 2025, Theorem 7.3.1; the general-alphabet form follows
Guruswami and Sudan, "Extensions to the Johnson bound", 2001, Theorem 1).
The Lean definition is the displayed total formula, which on its classical
domain `2 ≤ q`, `0 ≤ δ`, and `q * δ ≤ q - 1` is the usual Johnson radius.
For `2 ≤ q` and `(q - 1) / q ≤ δ`, the clipped radicand is `0`, so this total
form saturates at `1 - 1 / q`. For every other input, including `q < 2` or
`δ < 0`, the displayed total formula still defines the value, with totalized
division and an unclipped positive radicand when `1 - q * δ / (q - 1)` is
positive, but it carries no Johnson-radius interpretation there. The radius
theorems below are therefore statements about this total function, and on the
classical domain they are the usual Johnson-radius statements.
The integer form `qary_johnson_bound` is the double-counting core; the
remaining declarations turn it into list-decodability statements, the real
Johnson-radius form, and a statement-level nonvacuity family above the radius.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.JohnsonBound

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

/-- This is the total form of the q-ary Johnson radius:
`J_q(δ) = (1 - 1/q)(1 - √(max 0 (1 - qδ/(q - 1))))`.
On the classical domain `2 ≤ q`, `0 ≤ δ`, and `q * δ ≤ q - 1` this is the usual
Johnson radius. For `2 ≤ q` and `(q - 1) / q ≤ δ`, the clipped radicand is `0`,
so this total form saturates at `1 - 1 / q`. For every other input, including
`q < 2` or `δ < 0`, this same total formula still defines the value, with
totalized division and an unclipped positive radicand when `1 - qδ/(q - 1)` is
positive, but it carries no Johnson-radius interpretation there. The radius
theorems below are statements about this total function, and on the classical
domain they are the usual statements. -/
noncomputable def johnsonRadius (q : ℕ) (δ : ℝ) : ℝ :=
  (1 - 1 / (q : ℝ)) * (1 - Real.sqrt (max 0 (1 - q * δ / (q - 1))))

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- **Integer q-ary Johnson bound.** Let `S` be a set of words of length `n` over an
alphabet of size at least `2`, with pairwise Hamming distance at least `d`, all lying in the
radius-`e` Hamming ball around `y`, and satisfying `q * e ≤ (q - 1) * n`. Then the Johnson
gap factor times `S.card` is at most `(q - 1) * n * d`. This is the integer double-counting
core (Guruswami, Rudra and Sudan, *Essential Coding Theory*, draft of August 26, 2025,
Theorem 7.3.1; Guruswami and Sudan, "Extensions to the Johnson bound", 2001, Theorem 1). -/
theorem qary_johnson_bound (S : Finset (Fin n → α)) (y : Fin n → α) {d e : ℕ}
    (hq : 2 ≤ Fintype.card α)
    (hqe : Fintype.card α * e ≤ (Fintype.card α - 1) * n)
    (hdist : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hball : ∀ c ∈ S, hammingDist y c ≤ e) :
    (S.card : ℤ) * (((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2 -
      ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d)) ≤
      ((Fintype.card α : ℤ) - 1) * n * d := by
  have hq1 : (0 : ℤ) ≤ (Fintype.card α : ℤ) - 1 := by
    have : (2 : ℤ) ≤ Fintype.card α := mod_cast hq
    linarith
  have hqeZ : (Fintype.card α : ℤ) * e ≤ ((Fintype.card α : ℤ) - 1) * n := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact_mod_cast hqe
  -- `A j a` counts the codewords with symbol `a` at coordinate `j`; `T` counts the agreements
  -- with the center `y`.
  let A (j : Fin n) (a : α) : ℤ := (S.filter fun c => c j = a).card
  let T : ℤ := ∑ j, A j (y j)
  -- Agreements with a word `z`, counted per coordinate, add up over codewords.
  have hagree (z : Fin n → α) : ∑ j, A j (z j) = ∑ c ∈ S, ((n : ℤ) - hammingDist z c) := by
    simp_rw [A, natCast_card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← natCast_card_filter, card_filter_eq, hammingDist_comm,
      Nat.cast_sub (by simpa using hammingDist_le_card_fintype (x := z) (y := c))]
  -- Pair-count identity.
  have hpair : ∑ j, ∑ a, A j a ^ 2 = ∑ c₁ ∈ S, ∑ c₂ ∈ S, ((n : ℤ) - hammingDist c₁ c₂) := by
    simp_rw [← hagree]
    refine .trans (sum_congr rfl fun j _ => ?_) sum_comm
    rw [← sum_fiberwise' S (fun c => c j) (A j)]
    simp [A, pow_two]
  -- Total agreements are at least `M * (n - e)`.
  have hT : (S.card : ℤ) * ((n : ℤ) - e) ≤ T := by
    rw [← nsmul_eq_mul, show T = _ from hagree y]
    refine card_nsmul_le_sum _ _ _ fun c hc => ?_
    have := hball c hc
    omega
  -- Per-coordinate Cauchy-Schwarz over the off-center symbols.
  have hCSj (j : Fin n) : ((Fintype.card α : ℤ) - 1) * A j (y j) ^ 2 +
      ((S.card : ℤ) - A j (y j)) ^ 2 ≤ ((Fintype.card α : ℤ) - 1) * ∑ a, A j a ^ 2 := by
    have htot : ∑ a, A j a = S.card := by
      simpa [A] using sum_fiberwise' S (fun c => c j) fun _ => (1 : ℤ)
    have h := sq_sum_le_card_mul_sum_sq (s := univ.erase (y j)) (f := A j)
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one,
      sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), htot] at h
    linarith
  -- Cauchy-Schwarz over coordinates, twice.
  have hCS1 : T ^ 2 ≤ n * ∑ j, A j (y j) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => A j (y j))
  have hCS2 : ((n : ℤ) * S.card - T) ^ 2 ≤ n * ∑ j, ((S.card : ℤ) - A j (y j)) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => (S.card : ℤ) - A j (y j))
  -- Monotonicity of the quadratic in the total agreements.
  have hmono : (S.card : ℤ) ^ 2 * (((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2) ≤
      ((Fintype.card α : ℤ) - 1) * T ^ 2 + ((n : ℤ) * S.card - T) ^ 2 := by
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℤ) S.card) (sub_nonneg.2 hqeZ)
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℤ) (Fintype.card α)) (sub_nonneg.2 hT)
    have h3 := mul_nonneg (sub_nonneg.2 hT) (add_nonneg h2 (mul_nonneg zero_le_two h1))
    linarith
  -- Pair count bounded through the distance hypothesis.
  have hP : ∑ j, ∑ a, A j a ^ 2 ≤ (S.card : ℤ) ^ 2 * ((n : ℤ) - d) + S.card * d := by
    calc _ ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S, (((n : ℤ) - d) + if c₁ = c₂ then (d : ℤ) else 0) := by
          rw [hpair]
          refine sum_le_sum fun c₁ hc₁ => sum_le_sum fun c₂ hc₂ => ?_
          split_ifs with h
          · simp [h]
          · have := hdist c₁ hc₁ c₂ hc₂ h
            omega
      _ = _ := by
          simp [sum_add_distrib]
          ring
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hCSj j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hmain : (S.card : ℤ) * (S.card *
      (((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2)) ≤
      S.card * (n * ((Fintype.card α : ℤ) - 1) * (S.card * ((n : ℤ) - d) + d)) := by
    have h1 := mul_le_mul_of_nonneg_left hCS1 hq1
    have h2 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℤ) n)
    have h3 := mul_le_mul_of_nonneg_left hP (mul_nonneg (Nat.cast_nonneg (α := ℤ) n) hq1)
    linarith
  obtain hM | hM := S.card.eq_zero_or_pos
  · rw [hM, Nat.cast_zero, zero_mul]
    positivity
  · linarith [le_of_mul_le_mul_left hmain (Nat.cast_pos.2 hM)]
/-- **Cardinality form of the q-ary Johnson bound.** Under the hypotheses of
`qary_johnson_bound`, together with the strict integer Johnson inequality `hJ`, conclude
`S.card ≤ (q - 1) * n * d`, where `q` is the alphabet size. -/
theorem card_le_of_qary_johnson (S : Finset (Fin n → α)) (y : Fin n → α) {d e : ℕ}
    (hq : 2 ≤ Fintype.card α)
    (hqe : Fintype.card α * e ≤ (Fintype.card α - 1) * n)
    (hdist : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hball : ∀ c ∈ S, hammingDist y c ≤ e)
    (hJ : ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d) <
      ((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2) :
    S.card ≤ (Fintype.card α - 1) * n * d := by
  by_contra hcon
  push Not at hcon
  have hcore := qary_johnson_bound S y hq hqe hdist hball
  have hq1 : (1 : ℤ) ≤ (Fintype.card α : ℤ) := by
    have h1 : 1 ≤ Fintype.card α := by omega
    exact_mod_cast h1
  have hCnonneg : (0 : ℤ) ≤ ((Fintype.card α : ℤ) - 1) * n * d := by
    apply mul_nonneg
    · apply mul_nonneg
      · linarith
      · exact Nat.cast_nonneg _
    · exact Nat.cast_nonneg _
  have hcast : ((((Fintype.card α - 1) * n * d : ℕ)) : ℤ) =
      ((Fintype.card α : ℤ) - 1) * n * d := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
  have hlt : ((Fintype.card α : ℤ) - 1) * n * d < (S.card : ℤ) := by
    rw [← hcast]
    exact Nat.cast_lt.mpr hcon
  have hMpos : (0 : ℤ) < (S.card : ℤ) := lt_of_le_of_lt hCnonneg hlt
  have hstep : (S.card : ℤ) * (((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 +
      (e : ℤ) ^ 2 - ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d)) <
      (S.card : ℤ) * 1 := by
    calc (S.card : ℤ) * (((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 +
          (e : ℤ) ^ 2 - ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d))
        ≤ ((Fintype.card α : ℤ) - 1) * n * d := hcore
      _ < (S.card : ℤ) := hlt
      _ = (S.card : ℤ) * 1 := by ring
  have hK : ((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2 -
      ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d) < 1 :=
    (mul_lt_mul_iff_of_pos_left hMpos).mp hstep
  have hKpos : (0 : ℤ) < ((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2 -
      ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d) := by omega
  omega

/-- **List decodability from the integer Johnson conditions.** A code of length `n` and
minimum distance at least `d` over an alphabet of size `q ≥ 2` is list decodable at radius
`e` with list bound `q * d * n`, provided `q * e ≤ (q - 1) * n` and the strict integer
Johnson inequality `hJ` holds. -/
theorem isListDecodable_of_qary_johnson (C : Finset (Fin n → α)) {d e : ℕ}
    (hq : 2 ≤ Fintype.card α)
    (hqe : Fintype.card α * e ≤ (Fintype.card α - 1) * n)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hJ : ((Fintype.card α : ℤ) - 1) * n * ((n : ℤ) - d) <
      ((Fintype.card α : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2) :
    IsListDecodable C e (Fintype.card α * d * n) := by
  intro y
  have hle := card_le_of_qary_johnson (C ∩ Hamming.ball y e) y hq hqe
    (fun c₁ hc₁ c₂ hc₂ hne =>
      hdist c₁ (Finset.mem_inter.mp hc₁).1 c₂ (Finset.mem_inter.mp hc₂).1 hne)
    (fun c hc => Hamming.mem_ball.mp (Finset.mem_inter.mp hc).2)
    hJ
  have h1 : Fintype.card α - 1 ≤ Fintype.card α := Nat.sub_le _ _
  have h2 : (Fintype.card α - 1) * (n * d) ≤ Fintype.card α * (n * d) :=
    mul_le_mul_left h1 (n * d)
  have hcap : (C ∩ Hamming.ball y e).card ≤ Fintype.card α * d * n :=
    calc (C ∩ Hamming.ball y e).card ≤ (Fintype.card α - 1) * n * d := hle
      _ ≤ Fintype.card α * d * n := by linear_combination h2
  rwa [Hamming.ball, Finset.inter_filter, Finset.inter_univ] at hcap

/-- **Real-radius to integer-conditions bridge.** If `e` is strictly below the unnormalized
Johnson radius `J_q(d / n) * n`, then both `q * e < (q - 1) * n` and the strict integer
Johnson inequality used by the q-ary bound hold. -/
theorem qary_johnson_conditions_of_lt_johnsonRadius {q n d e : ℕ} (hq : 2 ≤ q)
    (he : (e : ℝ) < johnsonRadius q ((d : ℝ) / n) * n) :
    q * e < (q - 1) * n ∧
      ((q : ℤ) - 1) * n * ((n : ℤ) - d) < ((q : ℤ) - 1) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact absurd he (by simp)
  have hn0 : (0 : ℝ) < n := mod_cast hn
  have hq2 : (2 : ℝ) ≤ q := mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hW : 0 < ((q : ℝ) - 1) * n := mul_pos hq1 hn0
  unfold johnsonRadius at he
  set X : ℝ := 1 - q * ((d : ℝ) / n) / (q - 1) with hX
  set s : ℝ := Real.sqrt (max 0 X)
  have hWs : 0 ≤ ((q : ℝ) - 1) * n * s := mul_nonneg hW.le (Real.sqrt_nonneg _)
  -- `he` cleared of denominators.
  have hV : ((q : ℝ) - 1) * n * s < (q - 1) * n - q * e := by
    have h := mul_lt_mul_of_pos_left he hq0
    have h' : (q : ℝ) * ((1 - 1 / q) * (1 - s) * n) = (q - 1) * n - (q - 1) * n * s := by
      field_simp
    linarith
  constructor
  · have h : (q : ℝ) * e < ((q : ℝ) - 1) * n := by linarith
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)] at h
    exact_mod_cast h
  · have hXs : X ≤ s ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hXs (sq_nonneg (((q : ℝ) - 1) * n))
    have h2 : (((q : ℝ) - 1) * n) ^ 2 * X = ((q - 1) * n) ^ 2 - q * d * (q - 1) * n := by
      rw [hX]
      field_simp
    have h3 := pow_lt_pow_left₀ hV hWs two_ne_zero
    have h4 : (q : ℝ) * ((q - 1) * n * (n - d)) < q * ((q - 1) * (n - e) ^ 2 + e ^ 2) := by
      linarith
    exact_mod_cast lt_of_mul_lt_mul_left h4 hq0.le

/-- **List decodability below the Johnson radius.** If `e` is strictly below
`J_q(d / n) * n`, the code is list decodable at radius `e` with list bound `q * d * n`. -/
theorem isListDecodable_of_lt_johnsonRadius (C : Finset (Fin n → α)) {d e : ℕ}
    (hq : 2 ≤ Fintype.card α)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (he : (e : ℝ) < johnsonRadius (Fintype.card α) ((d : ℝ) / n) * n) :
    IsListDecodable C e (Fintype.card α * d * n) := by
  obtain ⟨hlt, hJ⟩ := qary_johnson_conditions_of_lt_johnsonRadius hq he
  exact isListDecodable_of_qary_johnson C hq (le_of_lt hlt) hdist hJ

/-- **Floored real-radius form.** For every nonnegative relative radius `ρ` strictly below
`J_q(d / n)`, the code is list decodable at the integer radius `⌊ρ * n⌋₊` with list bound
`q * d * n`. -/
theorem isListDecodable_floor_of_lt_johnsonRadius (C : Finset (Fin n → α)) {d : ℕ} {ρ : ℝ}
    (hq : 2 ≤ Fintype.card α)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < johnsonRadius (Fintype.card α) ((d : ℝ) / n)) :
    IsListDecodable C ⌊ρ * n⌋₊ (Fintype.card α * d * n) := by
  by_cases hn : n = 0
  · have hJ0 : johnsonRadius (Fintype.card α) ((d : ℝ) / (n : ℝ)) = 0 := by
      rw [hn]
      unfold johnsonRadius
      norm_num [Real.sqrt_one]
    rw [hJ0] at hρ
    exact absurd hρ (not_lt_of_ge hρ0)
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hfle : ((⌊ρ * n⌋₊ : ℕ) : ℝ) ≤ ρ * n :=
      Nat.floor_le (mul_nonneg hρ0 (Nat.cast_nonneg _))
    have hlt : ρ * (n : ℝ) < johnsonRadius (Fintype.card α) ((d : ℝ) / n) * n :=
      mul_lt_mul_of_pos_right hρ hn0
    have he : ((⌊ρ * n⌋₊ : ℕ) : ℝ) <
        johnsonRadius (Fintype.card α) ((d : ℝ) / n) * n :=
      lt_of_le_of_lt hfle hlt
    exact isListDecodable_of_lt_johnsonRadius C hq hdist he

/-- **Ball-intersection cardinality below the Johnson radius.** If `e` is strictly below
`J_q(d / n) * n`, every radius-`e` Hamming ball contains at most `q * d * n` codewords. -/
theorem card_inter_ball_le_of_lt_johnsonRadius (C : Finset (Fin n → α)) (y : Fin n → α)
    {d e : ℕ} (hq : 2 ≤ Fintype.card α)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (he : (e : ℝ) < johnsonRadius (Fintype.card α) ((d : ℝ) / n) * n) :
    (C ∩ Hamming.ball y e).card ≤ Fintype.card α * d * n := by
  have h := isListDecodable_of_lt_johnsonRadius C hq hdist he y
  rwa [Hamming.ball, Finset.inter_filter, Finset.inter_univ]

/-- All binary words of length `n` and Hamming weight `w`. -/
def weightCode (n w : ℕ) : Finset (Fin n → ZMod 2) :=
  univ.filter fun c => hammingNorm c = w

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem zmod2_ind_eq : ∀ x : ZMod 2, (if x ≠ 0 then (1 : ZMod 2) else 0) = x := by
  decide

private theorem support_indicator (s : Finset (Fin n)) :
    Finset.univ.filter (fun j => (if j ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j ∈ s <;> simp [hj, zmod2_one_ne_zero]

private def weightSuppEquiv (n : ℕ) :
    { c : Fin n → ZMod 2 // hammingNorm c = 3 } ≃ { s : Finset (Fin n) // s.card = 3 } where
  toFun c := ⟨Finset.univ.filter (fun j => c.val j ≠ 0), c.property⟩
  invFun s :=
    ⟨fun j => if j ∈ s.val then 1 else 0, by
      have h1 : hammingNorm (fun j => if j ∈ s.val then (1 : ZMod 2) else 0) = s.val.card := by
        have hrfl : hammingNorm (fun j => if j ∈ s.val then (1 : ZMod 2) else 0) =
            (Finset.univ.filter (fun j => (if j ∈ s.val then (1 : ZMod 2) else 0) ≠ 0)).card :=
          rfl
        rw [hrfl, support_indicator]
      exact h1.trans s.property⟩
  left_inv c := by
    refine Subtype.ext ?_
    show (fun j => if j ∈ Finset.univ.filter (fun j => c.val j ≠ 0) then (1 : ZMod 2) else 0) =
      c.val
    funext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod2_ind_eq (c.val j)
  right_inv s := by
    refine Subtype.ext ?_
    show Finset.univ.filter (fun j => (if j ∈ s.val then (1 : ZMod 2) else 0) ≠ 0) = s.val
    exact support_indicator s.val

private theorem card_weightCode (n : ℕ) : (weightCode n 3).card = n.choose 3 := by
  have e1 : { c : Fin n → ZMod 2 // hammingNorm c = 3 } ≃ ↥(weightCode n 3) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun c => by simp [weightCode])
  have e2 : { s : Finset (Fin n) // s.card = 3 } ≃ ↥(Finset.powersetCard 3 Finset.univ) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun s => by simp [Finset.mem_powersetCard])
  have hcard := Fintype.card_congr (e1.symm.trans ((weightSuppEquiv n).trans e2))
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem choose_three_gt (n : ℕ) (hn : 7 ≤ n) : 4 * n < n.choose 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 : 4 ≤ n.choose 2 := by
      calc 4 ≤ (7).choose 2 := by decide
        _ ≤ n.choose 2 := Nat.choose_le_choose 2 hn
    have hcc : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    omega

/-- **Minimum distance of a constant-weight binary code.** Any two distinct binary words of
the same Hamming weight have even, positive Hamming distance, hence distance at least `2`. -/
theorem two_le_hammingDist_weightCode {n w : ℕ} :
    ∀ c₁ ∈ weightCode n w, ∀ c₂ ∈ weightCode n w, c₁ ≠ c₂ → 2 ≤ hammingDist c₁ c₂ := by
  intro c₁ hc₁ c₂ hc₂ hne
  simp only [weightCode, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  have hpos : 0 < hammingDist c₁ c₂ := hammingDist_pos.mpr hne
  have hcoord : ∀ a b : ZMod 2,
      ((if a ≠ b then (1 : ℕ) else 0) + (if a ≠ 0 then (1 : ℕ) else 0) +
        (if b ≠ 0 then (1 : ℕ) else 0)) % 2 = 0 := by
    decide
  have hA : (∑ j ∈ (Finset.univ : Finset (Fin n)), (if c₁ j ≠ c₂ j then (1 : ℕ) else 0)) =
      hammingDist c₁ c₂ := by
    have hrfl : hammingDist c₁ c₂ = (Finset.univ.filter (fun j => c₁ j ≠ c₂ j)).card := rfl
    rw [hrfl]
    exact (Finset.card_filter _ _).symm
  have hB : (∑ j ∈ (Finset.univ : Finset (Fin n)), (if c₁ j ≠ 0 then (1 : ℕ) else 0)) =
      hammingNorm c₁ := by
    have hrfl : hammingNorm c₁ = (Finset.univ.filter (fun j => c₁ j ≠ 0)).card := rfl
    rw [hrfl]
    exact (Finset.card_filter _ _).symm
  have hC : (∑ j ∈ (Finset.univ : Finset (Fin n)), (if c₂ j ≠ 0 then (1 : ℕ) else 0)) =
      hammingNorm c₂ := by
    have hrfl : hammingNorm c₂ = (Finset.univ.filter (fun j => c₂ j ≠ 0)).card := rfl
    rw [hrfl]
    exact (Finset.card_filter _ _).symm
  have hdecomp : (∑ j ∈ (Finset.univ : Finset (Fin n)),
        ((if c₁ j ≠ c₂ j then (1 : ℕ) else 0) + (if c₁ j ≠ 0 then (1 : ℕ) else 0) +
          (if c₂ j ≠ 0 then (1 : ℕ) else 0))) =
      hammingDist c₁ c₂ + (hammingNorm c₁ + hammingNorm c₂) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC, add_assoc]
  have hmod : (hammingDist c₁ c₂) % 2 = 0 := by
    have hsum : ((∑ j ∈ (Finset.univ : Finset (Fin n)),
        ((if c₁ j ≠ c₂ j then (1 : ℕ) else 0) + (if c₁ j ≠ 0 then (1 : ℕ) else 0) +
          (if c₂ j ≠ 0 then (1 : ℕ) else 0)))) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp only [hcoord, Finset.sum_const_zero, Nat.zero_mod]
    rw [hdecomp, hc₁, hc₂] at hsum
    omega
  have heven : Even (hammingDist c₁ c₂) := Nat.even_iff.mpr hmod
  obtain ⟨r, hr⟩ := heven
  omega

/-- **Binary radius bound at relative distance `2 / n`.** The unnormalized Johnson radius
`J_2(2 / n) * n`, the unnormalized clipped Johnson radius, is strictly less than `3`
for every length `n`; this is the nonvacuity input for the weight-three example. -/
theorem johnsonRadius_two_lt_three (n : ℕ) :
    johnsonRadius 2 ((2 : ℝ) / n) * n < 3 := by
  by_cases hn5 : n ≤ 5
  · have hs : (0 : ℝ) ≤
        Real.sqrt (max 0 (1 - ((2 : ℕ) : ℝ) * ((2 : ℝ) / (n : ℝ)) / (((2 : ℕ) : ℝ) - 1))) :=
      Real.sqrt_nonneg _
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hn5' : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
    have hJ : johnsonRadius 2 ((2 : ℝ) / n) * n ≤ (n : ℝ) / 2 := by
      have h2 : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      unfold johnsonRadius
      rw [h2]
      have hprod := mul_nonneg hs hnn
      linarith
    linarith [hJ, hn5']
  · push Not at hn5
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    simp only [johnsonRadius, Nat.cast_ofNat]
    have heq : 2 * (2 / (n : ℝ)) / (2 - 1) = 4 / n := by
      field_simp
      ring
    have hr : (0 : ℝ) ≤ 1 - 2 * (2 / (n : ℝ)) / (2 - 1) := by
      have h4 : (4 : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]
        linarith [hn6]
      rw [heq]
      linarith [h4]
    have heq2 : (1 : ℝ) - 2 * (2 / (n : ℝ)) / (2 - 1) = 1 - 4 / n := by rw [heq]
    have hsq : 1 - 6 / (n : ℝ) < Real.sqrt (max 0 (1 - 2 * (2 / (n : ℝ)) / (2 - 1))) := by
      have hnn : (0 : ℝ) ≤ 1 - 6 / n := by
        have h6 : (6 : ℝ) / n ≤ 1 := by
          rw [div_le_one hn_pos]
          linarith [hn6]
        linarith [h6]
      rw [max_eq_right hr, Real.lt_sqrt hnn, heq2]
      field_simp
      linarith [hn6]
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h2]
    have h1s : 1 - Real.sqrt (max 0 (1 - 2 * (2 / (n : ℝ)) / (2 - 1))) < 6 / (n : ℝ) := by
      linarith [hsq]
    calc (1 / 2 : ℝ) * (1 - Real.sqrt (max 0 (1 - 2 * (2 / (n : ℝ)) / (2 - 1)))) * n
        < (1 / 2) * (6 / (n : ℝ)) * n := by
          apply mul_lt_mul_of_pos_right
          · linarith [h1s]
          · linarith [hn6]
      _ = 3 := by field_simp; ring

/-- **Nonvacuity beyond the binary Johnson radius.** For `7 ≤ n`, all `n.choose 3`
weight-three binary words lie in the radius-`3` ball around zero, and their number exceeds
`2 * 2 * n`; hence this constant-weight code is not list decodable at radius `3` with that
list bound. -/
theorem not_isListDecodable_weightCode_three {n : ℕ} (hn : 7 ≤ n) :
    ¬ IsListDecodable (weightCode n 3) 3 (2 * 2 * n) := by
  intro hcon
  have h0 := hcon 0
  have h0cap : (weightCode n 3 ∩ Hamming.ball 0 3).card ≤ 2 * 2 * n := by
    rwa [Hamming.ball, Finset.inter_filter, Finset.inter_univ]
  have hsub : weightCode n 3 ⊆ Hamming.ball 0 3 := by
    intro c hc
    simp only [weightCode, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Hamming.mem_ball]
    have hdc : hammingDist (0 : Fin n → ZMod 2) c = hammingNorm c := by
      rw [hammingDist_comm]
      exact hammingDist_zero_right c
    omega
  have hinter : weightCode n 3 ∩ Hamming.ball 0 3 = weightCode n 3 :=
    Finset.inter_eq_left.mpr hsub
  rw [hinter, card_weightCode] at h0cap
  have hgt := choose_three_gt n hn
  omega

end MathlibExt.Combinatorics.Coding.JohnsonBound
