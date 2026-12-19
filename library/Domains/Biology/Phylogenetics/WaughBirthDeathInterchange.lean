/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition

/-! # Waugh's birth–death interchange symmetry

The transition probabilities of the linear birth–death process are those of
`MathlibExt.Probability.LinearBirthDeath.transitionProb`. For nonnegative rates and time,
this module proves diagonal and weighted interchange symmetry. The proof swaps the
extinction probability and geometric ratio and lifts the weighted identity through
finite convolution. Zero-rate diagonals follow from the support of pure birth and
pure death transitions.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and
transformations in phylodynamic models", Systematic Biology 68(5) (2019)
852–858, https://doi.org/10.1093/sysbio/syz039, PMCID PMC6701459, Theorem 1. -/

@[expose] public section

namespace Domains.Biology.WaughBirthDeathInterchange

open MathlibExt.Probability.LinearBirthDeath


private lemma extinction_swap (b d t : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    extinctionProb b d t = geomRatio d b t := by
  by_cases h : b = d
  · subst d
    simp [extinctionProb, geomRatio]
  · have hD := denom_ne_zero hb ht h
    have hne : d ≠ b := Ne.symm h
    have hD' := denom_ne_zero hd ht hne
    simp only [extinctionProb, geomRatio, h, hne, ↓reduceIte]
    rw [show (d - b) * t = -((b - d) * t) by ring, Real.exp_neg] at hD' ⊢
    have hnD : d - b * Real.exp ((b - d) * t) ≠ 0 := by
      intro he
      apply hD
      linarith
    field_simp [hD, hD', hnD]
    ring

private lemma founder_weighted (b d t : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (m : ℕ) : b * d ^ m * prob b d t m = d * b ^ m * prob d b t m := by
  have ha := extinction_swap b d t hb hd ht
  have hb' := extinction_swap d b t hd hb ht
  have hscale : b * extinctionProb b d t = d * geomRatio b d t := by
    unfold extinctionProb geomRatio
    split_ifs with h
    · rw [h]
    · ring
  cases m with
  | zero => simpa only [prob, pow_zero, mul_one, hb'] using hscale
  | succ m =>
    simp only [prob, pow_succ]
    rw [← ha, hb']
    have hp := congrArg (fun x : ℝ => x ^ m) hscale
    simp only [mul_pow] at hp
    calc
      _ = b * d * ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) *
          (d ^ m * geomRatio b d t ^ m) := by ring
      _ = b * d * ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) *
          (b ^ m * extinctionProb b d t ^ m) := by rw [hp]
      _ = _ := by ring

private lemma transition_weighted (b d t : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (n m : ℕ) : b ^ n * d ^ m * transitionProb b d t n m =
      d ^ n * b ^ m * transitionProb d b t n m := by
  induction n generalizing m with
  | zero => cases m <;> simp [transitionProb]
  | succ n ih =>
    simp only [transitionProb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have hsum : i + j = m := Finset.mem_antidiagonal.mp hij
    rw [← hsum, pow_add, pow_add, pow_succ, pow_succ]
    calc
      _ = (b * d ^ i * prob b d t i) *
          (b ^ n * d ^ j * transitionProb b d t n j) := by ring
      _ = (d * b ^ i * prob d b t i) *
          (d ^ n * b ^ j * transitionProb d b t n j) := by
        rw [founder_weighted b d t hb hd ht i, ih j]
      _ = _ := by ring

private lemma transition_lower_support (b d t : ℝ) (h0 : prob b d t 0 = 0)
    (n m : ℕ) (hm : m < n) : transitionProb b d t n m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [transitionProb]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hsum : i + j = m := Finset.mem_antidiagonal.mp hij
    cases i with
    | zero => simp [h0]
    | succ i => rw [ih j (by omega), mul_zero]

private lemma transition_upper_support (b d t : ℝ) (h2 : ∀ k, prob b d t (k + 2) = 0)
    (n m : ℕ) (hm : n < m) : transitionProb b d t n m = 0 := by
  induction n generalizing m with
  | zero => simp [transitionProb, show m ≠ 0 by omega]
  | succ n ih =>
    rw [transitionProb]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hsum : i + j = m := Finset.mem_antidiagonal.mp hij
    rcases i with _ | (_ | i)
    · rw [ih j (by omega), mul_zero]
    · rw [ih j (by omega), mul_zero]
    · simp [h2]

/-- The diagonal value `transitionProb b d t n n` equals `prob b d t 1 ^ n`,
provided `prob b d t 0 * transitionProb b d t n (n + 1) = 0` for every `n`, and
`prob b d t (k + 2) * transitionProb b d t n j = 0` for every `k` whenever `j < n`. -/
private lemma diagonal_of_offdiag_zero (b d t : ℝ)
    (hz0 : ∀ n, prob b d t 0 * transitionProb b d t n (n + 1) = 0)
    (hz2 : ∀ k n j, j < n → prob b d t (k + 2) * transitionProb b d t n j = 0)
    (n : ℕ) : transitionProb b d t n n = prob b d t 1 ^ n := by
  induction n with
  | zero => simp [transitionProb]
  | succ n ih =>
    rw [transitionProb, Finset.sum_eq_single (1, n)]
    · simp only [ih, pow_succ]
      ring
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = n + 1 := Finset.mem_antidiagonal.mp hij
      rcases i with _ | (_ | i)
      · obtain rfl : j = n + 1 := by omega
        exact hz0 n
      · exfalso
        apply hne
        congr 1; omega
      · exact hz2 i n j (by omega)
    · simp [Nat.add_comm]

private lemma diagonal_lower (b d t : ℝ) (h0 : prob b d t 0 = 0) (n : ℕ) :
    transitionProb b d t n n = prob b d t 1 ^ n :=
  diagonal_of_offdiag_zero b d t (fun n => by simp [h0])
    (fun k n j hj => by rw [transition_lower_support b d t h0 n j hj, mul_zero]) n

private lemma diagonal_upper (b d t : ℝ) (h2 : ∀ k, prob b d t (k + 2) = 0) (n : ℕ) :
    transitionProb b d t n n = prob b d t 1 ^ n :=
  diagonal_of_offdiag_zero b d t
    (fun n => by rw [transition_upper_support b d t h2 n (n + 1) (by omega), mul_zero])
    (fun k n j _ => by simp [h2]) n

private lemma founder_diagonal (b d t : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    prob b d t 1 = prob d b t 1 := by
  simp only [prob, pow_zero, mul_one]
  rw [extinction_swap b d t hb hd ht, extinction_swap d b t hd hb ht]
  ring

private lemma diagonal_zero (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (n : ℕ) :
    transitionProb 0 d t n n = transitionProb d 0 t n n := by
  have ha : extinctionProb d 0 t = 0 := by
    by_cases h : d = 0
    · simp [extinctionProb, h]
    · simp [extinctionProb, h]
  have hb : geomRatio 0 d t = 0 := by
    rw [← extinction_swap d 0 t hd (by norm_num) ht, ha]
  have h0 : prob d 0 t 0 = 0 := ha
  have h2 : ∀ k, prob 0 d t (k + 2) = 0 := by
    intro k
    simp [prob, hb]
  rw [diagonal_upper 0 d t h2, diagonal_lower d 0 t h0,
    founder_diagonal 0 d t (by norm_num) hd ht]

private lemma transition_diagonal (b d t : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (n : ℕ) : transitionProb b d t n n = transitionProb d b t n n := by
  by_cases hb0 : b = 0
  · subst b
    exact diagonal_zero d t hd ht n
  by_cases hd0 : d = 0
  · subst d
    exact (diagonal_zero b t hb ht n).symm
  have hw := transition_weighted b d t hb hd ht n n
  rw [mul_comm (d ^ n) (b ^ n)] at hw
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hb0) (pow_ne_zero n hd0)) hw

/-- **Waugh's birth–death interchange symmetry (Waugh 1958; Stadler–Steel
Theorem 1).** For a linear birth–death process with per-capita birth rate
`lam ≥ 0` and death rate `mu ≥ 0`, write `p_{n,m}(t ∣ lam, mu)` for the probability
that the process started from `n` individuals has `m` individuals after time `t`.
The diagonal transition probabilities are unchanged when the two rates are swapped:
`p_{n,n}(t ∣ lam, mu) = p_{n,n}(t ∣ mu, lam)` for every `n ≥ 1` and `t ≥ 0`. More
generally, `lamⁿ muᵐ p_{n,m}(t ∣ lam, mu) = muⁿ lamᵐ p_{n,m}(t ∣ mu, lam)` for every
`m` and `n ≥ 1`. In particular, the `n = 1` diagonal case says one individual's
chance of having exactly one descendant after time `t` is the same under
`(lam, mu)` as under `(mu, lam)`.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and
transformations in phylodynamic models", Systematic Biology 68(5) (2019)
852–858, https://doi.org/10.1093/sysbio/syz039, PMCID PMC6701459, Theorem 1. -/
public theorem waugh_birth_death_interchange (lam mu t : ℝ) (n m : ℕ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) (hn : 1 ≤ n) :
    transitionProb lam mu t n n = transitionProb mu lam t n n ∧
    lam ^ n * mu ^ m * transitionProb lam mu t n m =
      mu ^ n * lam ^ m * transitionProb mu lam t n m
    := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
  exact ⟨transition_diagonal lam mu t hlam hmu ht (k + 1),
    transition_weighted lam mu t hlam hmu ht (k + 1) m⟩

end Domains.Biology.WaughBirthDeathInterchange
