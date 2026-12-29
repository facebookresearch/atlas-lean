/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# Prescribing the even partial sums of an alternating series

Pair a negative term with the following positive one. Any desired increment tending to zero
can be split between the two magnitudes, adding the same small positive number to both. An
explicit harmonic example then shows why the alternating series test needs more than decay.
-/

public section

open Filter Topology

namespace Real

private abbrev partialSum (a : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * a (k + 1)

private lemma negativeSign (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, pow_mul]; norm_num

private lemma pairStep (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (2 * (n + 1)) = partialSum a (2 * n) - a (2 * n + 1) + a (2 * n + 2) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  unfold partialSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ (-1 : ℝ) (2 * n + 1), negativeSign]
  ring

private lemma oddStep (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (2 * n + 1) = partialSum a (2 * n) - a (2 * n + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ, negativeSign]; ring

/-- **Even partial sums attainable with positive magnitudes tending to zero.**
Write $S_N=\sum_{k=1}^N(-1)^k a_k$. A real sequence $s_n$ can equal $S_{2n}$ for every
$n\ge0$, with all $a_k>0$ and $a_k\to0$, exactly when $s_0=0$ and
$s_{n+1}-s_n\to0$. The term $a_0$ is unused in the sums and may also be chosen positive.

Source: An alternating divergence example with positive magnitudes tending to zero is posed in
Jiří Lebl, *Basic Analysis I*, v6.3, §2.6, Exercise 2.6.12, p. 111, https://www.jirka.org/ra/.
The characterization of all attainable even partial sums is derived here. -/
theorem exists_pos_null_alternating_even_iff (s : ℕ → ℝ) :
    (∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n,
      ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ (k + 1) * a (k + 1) = s n) ↔
    s 0 = 0 ∧ Tendsto (fun n ↦ s (n + 1) - s n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨a, _, ha, he⟩
    change ∀ n, partialSum a (2 * n) = s n at he
    refine ⟨by simpa [partialSum] using (he 0).symm, ?_⟩
    have ht (i : ℕ) : Tendsto (fun n ↦ 2 * n + i) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by omega : ∀ n : ℕ, n ≤ 2 * n + i) tendsto_id
    have h := (ha.comp (ht 2)).sub (ha.comp (ht 1))
    apply (show Tendsto (fun n ↦ a (2 * n + 2) - a (2 * n + 1)) atTop (𝓝 0) by simpa using h).congr
    intro n
    rw [← he (n + 1), ← he n, pairStep]; ring
  · rintro ⟨h₀, hd⟩
    let δ (n : ℕ) := s (n + 1) - s n
    let η (n : ℕ) := 1 / ((n : ℝ) + 1)
    let a : ℕ → ℝ
      | 0 => 1
      | k + 1 => η (k / 2) + max (if k % 2 = 0 then -δ (k / 2) else δ (k / 2)) 0
    have hp (n : ℕ) : 0 < η n := by dsimp [η]; positivity
    have ha (n : ℕ) : 0 < a n := by
      cases n with
      | zero => exact zero_lt_one
      | succ k => exact add_pos_of_pos_of_nonneg (hp _) (le_max_right _ _)
    refine ⟨a, ha, ?_, ?_⟩
    · apply (tendsto_add_atTop_iff_nat 1).mp
      have hb : Tendsto (fun n ↦ η n + |δ n|) atTop (𝓝 0) := by
        simpa [η, δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hd.abs
      have ht := hb.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
      apply squeeze_zero (fun n ↦ (ha (n + 1)).le) _ ht
      intro n
      change η (n / 2) + _ ≤ η (n / 2) + |δ (n / 2)|
      apply add_le_add_right
      apply max_le _ (abs_nonneg _)
      split_ifs
      · exact neg_le_abs _
      · exact le_abs_self _
    · intro n
      change partialSum a (2 * n) = s n
      induction n with
      | zero => simp [partialSum, h₀]
      | succ n ih =>
        rw [pairStep, ih]
        have hodd : a (2 * n + 1) = η n + max (-δ n) 0 := by simp [a]
        have heven : a (2 * n + 2) = η n + max (δ n) 0 := by
          simp [a, Nat.add_mod, show (2 * n + 1) / 2 = n by omega]
        rw [hodd, heven]
        dsimp [δ]
        rcases le_total (s n) (s (n + 1)) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith

/-- **Paired harmonic magnitudes for an alternating counterexample.**
For $n\ge0$, choose $a_{2n+1}=1/(n+1)$ and $a_{2n+2}=2/(n+1)$; put $a_0=1$.
These numbers are the magnitudes of the negative and positive terms, respectively, in a
series whose signs start with $(-1)^1$.

Source: Choosing an example is posed in Jiří Lebl, *Basic Analysis I*, v6.3, §2.6,
Exercise 2.6.12, p. 111, https://www.jirka.org/ra/. This particular choice is made here. -/
@[expose] noncomputable def pairedHarmonicMagnitude : ℕ → ℝ
  | 0 => 1
  | k + 1 => (if k % 2 = 0 then 1 else 2) / (((k / 2 : ℕ) : ℝ) + 1)

/-- **An alternating series with positive null magnitudes and divergent partial sums.**
The paired harmonic magnitudes are strictly positive and tend to zero. With the sign negative
on odd indices and positive on even indices, their ordinary partial sums tend to $+\infty$.

Source: Finding positive magnitudes tending to zero for which the alternating series diverges
is posed in Jiří Lebl, *Basic Analysis I*, v6.3, §2.6, Exercise 2.6.12, p. 111,
https://www.jirka.org/ra/. The explicit magnitudes and divergence to positive infinity are
derived here. -/
theorem pairedHarmonicMagnitude_divergence : (∀ k, 0 < pairedHarmonicMagnitude k) ∧
    Tendsto pairedHarmonicMagnitude atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * pairedHarmonicMagnitude (k + 1))
      atTop atTop := by
  let a := pairedHarmonicMagnitude
  let H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) : 0 < a k := by
    cases k with
    | zero => exact zero_lt_one
    | succ k =>
      change 0 < (if k % 2 = 0 then 1 else 2) / (((k / 2 : ℕ) : ℝ) + 1)
      split_ifs <;> positivity
  have hO (n : ℕ) : a (2 * n + 1) = 1 / ((n : ℝ) + 1) := by simp [a, pairedHarmonicMagnitude]
  have hE (n : ℕ) : a (2 * n + 2) = 2 / ((n : ℝ) + 1) := by
    simp [a, pairedHarmonicMagnitude, Nat.add_mod, show (2 * n + 1) / 2 = n by omega]
  have hh (n : ℕ) : partialSum a (2 * n) = H n := by
    induction n with
    | zero => simp [H, partialSum]
    | succ n ih =>
      rw [pairStep, ih, hO, hE]
      dsimp only [H]; rw [Finset.sum_range_succ]; ring
  have hhalf := Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)
  refine ⟨hp, (tendsto_add_atTop_iff_nat 1).mp ?_, ?_⟩
  · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).comp hhalf
    have h' : Tendsto (fun k : ℕ ↦ 2 / (((k / 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using h
    apply squeeze_zero (fun k ↦ (hp (k + 1)).le) _ h'
    intro k
    change (if k % 2 = 0 then 1 else 2) / _ ≤ 2 / _
    exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
  · have h : Tendsto (fun k ↦ H (k / 2) + (-1 : ℝ)) atTop atTop :=
      (tendsto_sum_range_one_div_nat_succ_atTop.comp hhalf).atTop_add tendsto_const_nhds
    apply tendsto_atTop_mono _ h
    intro k
    let n := k / 2
    change H n + -1 ≤ partialSum a k
    rcases (show k = 2 * n ∨ k = 2 * n + 1 by dsimp [n]; omega) with he | ho
    · conv_rhs => rw [he, hh]
      linarith
    · conv_rhs => rw [ho, oddStep, hh, hO]
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      linarith

end Real
