/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.BoldPlay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bold play is optimal in a subfair casino: tests

The examples check the statements of `MathlibExt.Probability.OptimalStopping.BoldPlay` on
numbers.

* Stakes of $1/10$ from $1/2$ with $p = 9/20$: at most $1/(1 + (11/9)^5)$ within $n$ plays, for
  every $n$; this is less than $9/20$, which bold play attains within one play. The bound is
  proved by induction on $n$ with the function $k \mapsto (r^k - 1)/(r^{10} - 1)$, $r = 11/9$, on
  the fortunes $k/10$.
* With $p = 9/20$, every strategy reaches $1$ from $1/2$ within $n$ plays with probability at most
  $9/20$, for every $n$.
* With $p = 3/5$, staking $1/4$ at $1/2$ and then playing boldly reaches $1$ within $3$ plays with
  probability $81/125 > 3/5$.
* Degenerate cases: $p = 1$, where bold play reaches $1$ from $1/2$ within one play; $p = 1/2$ and
  the fortune $1/4$, where bold play reaches $1$ with probability $1/4$; and the fortune $0$, from
  which no strategy reaches $1$.

Every hypothesis of the theorems used is proved.
-/

@[expose] public section

open MathlibExt.Probability.BoldPlay

namespace MathlibExtTest.Probability.BoldPlay

/-! ### Stakes of `1/10` against bold play, for `p = 9/20` -/

-- The gambler's-ruin bound `(r^k - 1)/(r^10 - 1)`, `r = 11/9`, at the fortune `k/10`.
private noncomputable def ruinBound (k : ℕ) : ℝ :=
  ((11 / 9 : ℝ) ^ k - 1) / ((11 / 9 : ℝ) ^ 10 - 1)

private theorem ruinBound_harmonic (j : ℕ) :
    9 / 20 * ruinBound (j + 2) + (1 - 9 / 20) * ruinBound j = ruinBound (j + 1) := by
  unfold ruinBound
  have hD : (11 / 9 : ℝ) ^ 10 - 1 ≠ 0 := by norm_num
  field_simp
  ring

private theorem ruinBound_nonneg (k : ℕ) : 0 ≤ ruinBound k := by
  unfold ruinBound
  apply div_nonneg
  · have : (1 : ℝ) ≤ (11 / 9) ^ k := one_le_pow₀ (by norm_num)
    linarith
  · norm_num

-- Stakes of `1/10` from the fortune `k/10` reach `1` within `n` plays with probability at most
-- the gambler's-ruin bound.
private theorem reach_tenth_le : ∀ (n k : ℕ), k ≤ 10 →
    reach (9 / 20) n (fun _ => 1 / 10) ((k : ℝ) / 10) ≤ ruinBound k
  | 0, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have h : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / 10 := by norm_num
      simp only [reach, h, ↓reduceIte]
      unfold ruinBound
      rw [div_self (by norm_num)]
    · have h : ¬ (1 : ℝ) ≤ (k : ℝ) / 10 := by
        rw [le_div_iff₀ (by norm_num), one_mul]
        exact_mod_cast (by omega : ¬ 10 ≤ k)
      simp only [reach, h, ↓reduceIte]
      exact ruinBound_nonneg k
  | n + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have h : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / 10 := by norm_num
      simp only [reach, h, ↓reduceIte]
      unfold ruinBound
      rw [div_self (by norm_num)]
    have h1 : ¬ (1 : ℝ) ≤ (k : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast (by omega : ¬ 10 ≤ k)
    simp only [reach, h1, ↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hs : stake (fun _ => (1 / 10 : ℝ)) (((0 : ℕ) : ℝ) / 10) = 0 := by
        simp [stake]
      rw [hs, add_zero, sub_zero]
      have := reach_tenth_le n 0 (by norm_num)
      calc _ ≤ 9 / 20 * ruinBound 0 + (1 - 9 / 20) * ruinBound 0 := by nlinarith
        _ = ruinBound 0 := by ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : (j : ℝ) + 1 ≤ 9 := by exact_mod_cast (by omega : j + 1 ≤ 9)
      have hs : stake (fun _ => (1 / 10 : ℝ)) (((j + 1 : ℕ) : ℝ) / 10) = 1 / 10 := by
        apply stake_of_mem _ (by norm_num)
        push_cast
        apply le_min
        · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
        · linarith
      rw [hs]
      have e1 : ((j + 1 : ℕ) : ℝ) / 10 + 1 / 10 = ((j + 2 : ℕ) : ℝ) / 10 := by push_cast; ring
      have e2 : ((j + 1 : ℕ) : ℝ) / 10 - 1 / 10 = ((j : ℕ) : ℝ) / 10 := by push_cast; ring
      rw [e1, e2]
      have a := reach_tenth_le n (j + 2) (by omega)
      have b := reach_tenth_le n j (by omega)
      calc _ ≤ 9 / 20 * ruinBound (j + 2) + (1 - 9 / 20) * ruinBound j := by nlinarith
        _ = ruinBound (j + 1) := ruinBound_harmonic j

/-- With $p = 9/20$ and the fortune $1/2$, stakes of $1/10$ reach $1$ within $n$ plays with
probability at most $1/(1 + (11/9)^5)$, for every $n$; this bound is less than $9/20$, the
probability that bold play reaches $1$ from $1/2$, which bold play already attains within one
play. -/
example (n : ℕ) :
    reach (9 / 20) n (fun _ => 1 / 10) (1 / 2) ≤ 1 / (1 + (11 / 9) ^ 5) ∧
      1 / (1 + (11 / 9 : ℝ) ^ 5) < 9 / 20 ∧ boldValue (9 / 20) (1 / 2) = 9 / 20 ∧
      reach (9 / 20) 1 (fun _ => 1) (1 / 2) = 9 / 20 := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · have h := reach_tenth_le n 5 (by norm_num)
    rw [show ((5 : ℕ) : ℝ) / 10 = 1 / 2 by norm_num] at h
    refine h.trans (le_of_eq ?_)
    unfold ruinBound
    have h5 : (11 / 9 : ℝ) ^ 10 = ((11 / 9 : ℝ) ^ 5) ^ 2 := by ring
    rw [h5]
    have hpos : (0 : ℝ) < (11 / 9) ^ 5 - 1 := by norm_num
    field_simp
    ring
  · obtain ⟨-, -, -, -, h1, hL, -⟩ := boldValue_spec (p := 9 / 20) (by norm_num) (by norm_num)
    rw [hL _ (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1 1 le_rfl, mul_one]
  · rw [(reach_le_boldValue (p := 9 / 20) (by norm_num) (by norm_num) (fun _ => 1) 1
      (1 / 2)).1]
    norm_num [boldWithin]

/-- With $p = 9/20$, every strategy reaches $1$ from the fortune $1/2$ within $n$ plays with
probability at most $9/20$, for every $n$. -/
example (σ : List Bool → ℝ) (n : ℕ) : reach (9 / 20) n σ (1 / 2) ≤ 9 / 20 := by
  obtain ⟨-, h2, h3⟩ := reach_le_boldValue (p := 9 / 20) (by norm_num) (by norm_num) σ n (1 / 2)
  obtain ⟨-, -, -, -, h1, hL, -⟩ := boldValue_spec (p := 9 / 20) (by norm_num) (by norm_num)
  rw [hL _ (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1 1 le_rfl, mul_one] at h3
  linarith

/-! ### A favourable game -/

/-- With $p = 3/5$, staking $1/4$ at the fortune $1/2$ and then playing boldly reaches $1$ within
$3$ plays with probability $81/125$, while bold play reaches $1$ from $1/2$ with probability
$3/5 < 81/125$. -/
example : reach (3 / 5) 3 (fun l => if l = [] then 1 / 4 else 1) (1 / 2) = 81 / 125 ∧
    boldValue (3 / 5) (1 / 2) = 3 / 5 ∧ (3 / 5 : ℝ) < 81 / 125 := by
  obtain ⟨h1, -, h3, -⟩ := bold_not_optimal (p := 3 / 5) (by norm_num) (by norm_num)
  refine ⟨?_, h3, by norm_num⟩
  rw [h1]
  norm_num

/-! ### Degenerate cases -/

/-- With $p = 1$, bold play reaches $1$ from the fortune $1/2$ within one play with probability
$1$. -/
example : reach 1 1 (fun _ => 1) (1 / 2) = 1 := by
  norm_num [reach, stake]

/-- With $p = 1/2$ and the fortune $1/4$, bold play reaches $1$ with probability $1/4$. -/
example : boldValue (1 / 2) (1 / 4) = 1 / 4 := by
  obtain ⟨-, -, -, -, h1, hL, -⟩ := boldValue_spec (p := 1 / 2) (by norm_num) (by norm_num)
  rw [hL _ (by norm_num), hL _ (by norm_num), show (2 : ℝ) * (2 * (1 / 4)) = 1 by norm_num,
    h1 1 le_rfl]
  norm_num

-- From the fortune `0`, every stake is `0`.
private theorem reach_from_zero : ∀ (n : ℕ) (σ : List Bool → ℝ), reach (1 / 3) n σ 0 = 0
  | 0, σ => by simp [reach]
  | n + 1, σ => by
    have hs : stake σ 0 = 0 := by
      rw [stake, sub_zero, min_eq_left zero_le_one]
      exact max_eq_left (min_le_right _ _)
    have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
    simp only [reach, h1, ↓reduceIte, hs, add_zero, sub_zero, reach_from_zero n]
    ring

/-- With $p = 1/3$ and the fortune $0$, every strategy plays the stake $0$ and reaches $1$ within
$n$ plays with probability $0$, for every $n$. -/
example (σ : List Bool → ℝ) (n : ℕ) : reach (1 / 3) n σ 0 = 0 :=
  reach_from_zero n σ

end MathlibExtTest.Probability.BoldPlay
