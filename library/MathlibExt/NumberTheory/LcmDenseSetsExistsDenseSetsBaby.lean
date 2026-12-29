/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.LcmDenseSets
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Baby version of the dense-set construction

This module proves `MetaMathlibExt.exists_dense_sets_baby`, Tao's Proposition 1.

For each `k` we split the primes into `k` consecutive blocks, each with reciprocal sum close to
`k / (7 C₀²)`, and take the products of one prime from each block. The harmonic sum and the gcd
moment of this set both factor over the blocks, which gives the gcd defect bound. Every product is
at most `x`; this uses a Chebyshev-type lower bound for the sums of reciprocal primes.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers


private lemma log_scale_pos (x : ℝ) :
    0 < truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x := by
  have h₂ : 0 < truncLog2 x := lt_of_lt_of_le zero_lt_one (one_le_truncLog _)
  have h₃ : 0 < truncLog3 x := lt_of_lt_of_le zero_lt_one (one_le_truncLog _)
  exact mul_pos (Real.rpow_pos_of_pos h₂ _) h₃

private lemma recip_sum_pos_of_nonempty (A : Set ℕ) (x : ℝ)
    (h : (naturalsInSetUpTo A x).Nonempty) : 0 < recipSumUpTo A x := by
  classical
  apply Finset.sum_pos _ h
  intro n hn
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  exact one_div_pos.mpr (by exact_mod_cast hn₁ : (0 : ℝ) < n)

private lemma defect_le_iff_moment_le (A : Set ℕ) (x B : ℝ)
    (hS : 0 < recipSumUpTo A x) :
    lcmDefect A x ≤ B ↔
      gcdLogarithmicMoment A x ≤ (B + 1) * recipSumUpTo A x ^ 2 := by
  rw [lcmDefect, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hS)]

private lemma exp_error_iff_log_error (S a L ε : ℝ) (hS : 0 < S) (hL : 0 < L) :
    (∃ e : ℝ, |e| ≤ ε ∧ S = Real.exp ((a + e) * L)) ↔
      |Real.log S / L - a| ≤ ε := by
  constructor
  · rintro ⟨e, he, h⟩
    rw [h, Real.log_exp, mul_div_cancel_right₀ _ hL.ne', add_sub_cancel_left]
    exact he
  · intro h
    refine ⟨Real.log S / L - a, h, ?_⟩
    rw [add_sub_cancel, div_mul_cancel₀ _ hL.ne', Real.exp_log hS]

private lemma dense_sets_of_log_estimates (C : ℝ)
    (h : ∀ C₀ : ℝ, 0 < C₀ → ∃ A : ℕ → Set ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
          |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
            (naturalsInSetUpTo (A k) x).Nonempty ∧
            |Real.log (recipSumUpTo (A k) x) /
              (truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) - C₀ / 2| ≤ ε ∧
            gcdLogarithmicMoment (A k) x ≤
              (C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1) *
                recipSumUpTo (A k) x ^ 2) :
    ∀ C₀ : ℝ, 0 < C₀ → ∃ A : ℕ → Set ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
          |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
            (∃ e : ℝ, |e| ≤ ε ∧ recipSumUpTo (A k) x =
              Real.exp ((C₀ / 2 + e) * truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x)) ∧
            lcmDefect (A k) x ≤ C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) := by
  intro C₀ hC₀
  obtain ⟨A, hA⟩ := h C₀ hC₀
  refine ⟨A, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, k₀, hk₀⟩ := hA ε hε
  refine ⟨δ, hδ, k₀, fun k hk x hx hw => ?_⟩
  obtain ⟨hne, hlog, hmoment⟩ := hk₀ k hk x hx hw
  have hS := recip_sum_pos_of_nonempty (A k) x hne
  refine ⟨?_, (defect_le_iff_moment_le _ _ _ hS).mpr hmoment⟩
  simpa only [mul_assoc] using
    (exp_error_iff_log_error _ _ _ _ hS (log_scale_pos x)).mpr hlog

private lemma finite_cutoff_eq (s : Finset ℕ) (x : ℝ)
    (h : ∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ x) :
    naturalsInSetUpTo (s : Set ℕ) x = s := by
  classical
  ext n
  simp only [naturalsInSetUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_coe]
  constructor
  · exact fun hn => hn.2
  · intro hn
    exact ⟨⟨(h n hn).1, Nat.le_floor (h n hn).2⟩, hn⟩

private lemma dense_sets_of_finite_log_estimates (C : ℝ)
    (h : ∀ C₀ : ℝ, 0 < C₀ → ∃ s : ℕ → Finset ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
          |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
            (∀ n ∈ s k, 1 ≤ n ∧ (n : ℝ) ≤ x) ∧ (s k).Nonempty ∧
            |Real.log (∑ n ∈ s k, 1 / (n : ℝ)) /
              (truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) - C₀ / 2| ≤ ε ∧
            (∑ n ∈ s k, ∑ m ∈ s k, (Nat.gcd n m : ℝ) / ((n : ℝ) * (m : ℝ))) ≤
              (C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1) *
                (∑ n ∈ s k, 1 / (n : ℝ)) ^ 2) :
    ∀ C₀ : ℝ, 0 < C₀ → ∃ A : ℕ → Set ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
          |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
            (∃ e : ℝ, |e| ≤ ε ∧ recipSumUpTo (A k) x =
              Real.exp ((C₀ / 2 + e) * truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x)) ∧
            lcmDefect (A k) x ≤ C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) := by
  apply dense_sets_of_log_estimates C
  intro C₀ hC₀
  obtain ⟨s, hs⟩ := h C₀ hC₀
  refine ⟨fun k => (s k : Set ℕ), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, k₀, hk₀⟩ := hs ε hε
  refine ⟨δ, hδ, k₀, fun k hk x hx hw => ?_⟩
  obtain ⟨hbound, hne, hlog, hmoment⟩ := hk₀ k hk x hx hw
  have hcutoff := finite_cutoff_eq (s k) x hbound
  simpa only [recipSumUpTo, gcdLogarithmicMoment, hcutoff] using ⟨hne, hlog, hmoment⟩


/-! ### A Chebyshev-type lower bound for prime reciprocal sums -/

private noncomputable def primeRecip (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p

private lemma primeRecip_nonneg (N : ℕ) : 0 ≤ primeRecip N :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma primesLE_mono {m n : ℕ} (h : m ≤ n) : Nat.primesLE m ⊆ Nat.primesLE n := by
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans h, hp.2⟩

private lemma primeRecip_sub {m n : ℕ} (h : m ≤ n) :
    primeRecip n - primeRecip m =
      ∑ p ∈ Nat.primesLE n \ Nat.primesLE m, (1 : ℝ) / p := by
  rw [primeRecip, primeRecip, ← Finset.sum_sdiff (primesLE_mono h)]
  ring

private lemma primeRecip_succ_le (n : ℕ) : primeRecip (n + 1) ≤ primeRecip n + 1 / 2 := by
  have hsub : Nat.primesLE (n + 1) \ Nat.primesLE n ⊆ {n + 1} := by
    intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, not_and] at hp
    rw [Finset.mem_singleton]
    by_contra hne
    exact hp.2 (by omega) hp.1.2
  have key : ∑ p ∈ Nat.primesLE (n + 1) \ Nat.primesLE n, (1 : ℝ) / p ≤ 1 / 2 := by
    calc ∑ p ∈ Nat.primesLE (n + 1) \ Nat.primesLE n, (1 : ℝ) / p
        ≤ ∑ _p ∈ Nat.primesLE (n + 1) \ Nat.primesLE n, (1 : ℝ) / 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have h2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le
          exact one_div_le_one_div_of_le (by norm_num) h2
      _ = ((Nat.primesLE (n + 1) \ Nat.primesLE n).card : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / 2) := by
          gcongr
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      _ = 1 / 2 := by ring
  linarith [primeRecip_sub (Nat.le_succ n)]

private lemma two_pow_ge (j : ℕ) (hj : 8 ≤ j) : 25 * (j + 1) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

private lemma exp_two_ge : (7.3 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [he]
  nlinarith

private lemma block_ge (j : ℕ) (hj : 8 ≤ j) :
    1 / (5 * ((j : ℝ) + 1)) ≤ primeRecip (4 ^ (j + 1)) - primeRecip (4 ^ j) := by
  have hle : 4 ^ j ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
  rw [primeRecip_sub hle]
  set D := Nat.primesLE (4 ^ (j + 1)) \ Nat.primesLE (4 ^ j) with hD
  set m : ℝ := (2 : ℝ) ^ j with hm
  have hm25 : 25 * ((j : ℝ) + 1) ≤ m := by
    have := two_pow_ge j hj
    rw [hm]
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hm0 : 0 < m := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4j : ((4 ^ j : ℕ) : ℝ) = m ^ 2 := by
    rw [hm, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4j1 : ((4 ^ (j + 1) : ℕ) : ℝ) = 4 * m ^ 2 := by
    rw [← h4j]
    push_cast
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hL : Real.log (4 * m ^ 2) = 2 * ((j : ℝ) + 1) * Real.log 2 := by
    rw [← h4j1]
    push_cast
    rw [Real.log_pow, hlog4]
    push_cast
    ring
  have hLpos : 0 < 2 * ((j : ℝ) + 1) * Real.log 2 := by positivity
  -- each prime of the block contributes at least `log p / (X L)`
  have hterm : ∀ p ∈ D, Real.log p / (4 * m ^ 2 * (2 * ((j : ℝ) + 1) * Real.log 2)) ≤
      (1 : ℝ) / p := by
    intro p hp
    have hp' := (Finset.mem_sdiff.mp hp).1
    have hpp := Nat.prime_of_mem_primesLE hp'
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hpX : (p : ℝ) ≤ 4 * m ^ 2 := by
      rw [← h4j1]
      exact_mod_cast Nat.le_of_mem_primesLE hp'
    have hlogp : Real.log p ≤ 2 * ((j : ℝ) + 1) * Real.log 2 := by
      rw [← hL]
      exact Real.log_le_log (by linarith) hpX
    have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    calc Real.log p * p ≤ (2 * ((j : ℝ) + 1) * Real.log 2) * (4 * m ^ 2) :=
          mul_le_mul hlogp hpX (by linarith) hLpos.le
      _ = 1 * (4 * m ^ 2 * (2 * ((j : ℝ) + 1) * Real.log 2)) := by ring
  have hsumlog : ∑ p ∈ D, Real.log p =
      Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((4 ^ j : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, hD,
      ← Finset.sum_sdiff (primesLE_mono hle)]
    ring
  have hθ1 := Chebyshev.theta_ge (4 ^ (j + 1))
  have hθ2 := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ j : ℕ) : ℝ)) (by positivity)
  rw [h4j1] at hθ1
  rw [h4j] at hθ2
  have hsqrt : Real.sqrt (4 * m ^ 2) = 2 * m := by
    rw [show 4 * m ^ 2 = (2 * m) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlog1 : Real.log (4 * m ^ 2 + 1) ≤ 2 * ((j : ℝ) + 1) * Real.log 2 + Real.log 2 := by
    have h1 : Real.log (4 * m ^ 2 + 1) ≤ Real.log (2 * (4 * m ^ 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (by positivity), hL] at h1
    linarith
  rw [hsqrt, hL] at hθ1
  have hθ2' : Chebyshev.theta (m ^ 2) ≤ 2 * Real.log 2 * m ^ 2 := by
    rw [hlog4] at hθ2
    exact hθ2
  have hdiff : Real.log 2 * (8 / 5 * m ^ 2) ≤ ∑ p ∈ D, Real.log p := by
    rw [hsumlog, h4j1, h4j]
    have hpoly : 8 / 5 * m ^ 2 ≤
        4 * m ^ 2 - (2 * ((j : ℝ) + 1) + 1) - 2 * (2 * m) * (2 * ((j : ℝ) + 1)) -
          2 * m ^ 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hpoly hlog2.le
    nlinarith
  calc 1 / (5 * ((j : ℝ) + 1))
      = (Real.log 2 * (8 / 5 * m ^ 2)) /
          (4 * m ^ 2 * (2 * ((j : ℝ) + 1) * Real.log 2)) := by
        field_simp
        ring
    _ ≤ (∑ p ∈ D, Real.log p) / (4 * m ^ 2 * (2 * ((j : ℝ) + 1) * Real.log 2)) := by
        gcongr
    _ = ∑ p ∈ D, Real.log p / (4 * m ^ 2 * (2 * ((j : ℝ) + 1) * Real.log 2)) := by
        rw [Finset.sum_div]
    _ ≤ ∑ p ∈ D, (1 : ℝ) / p := Finset.sum_le_sum hterm

private lemma primeRecip_four_pow_ge (J : ℕ) (hJ : 8 ≤ J) :
    (Real.log ((J : ℝ) + 1) - Real.log 9) / 5 ≤ primeRecip (4 ^ J) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    have h9 : ((8 : ℕ) : ℝ) + 1 = 9 := by norm_num
    rw [h9, sub_self, zero_div]
    exact primeRecip_nonneg _
  | succ J hJ ih =>
    have hb := block_ge J hJ
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hlog : Real.log ((J : ℝ) + 1 + 1) - Real.log ((J : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < ((J : ℝ) + 1 + 1) / ((J : ℝ) + 1) by positivity)
      have h2 : ((J : ℝ) + 1 + 1) / ((J : ℝ) + 1) - 1 = 1 / ((J : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have h5 : 1 / (5 * ((J : ℝ) + 1)) = (1 / ((J : ℝ) + 1)) / 5 := by
      field_simp
    push_cast
    linarith

private lemma exists_good_N (t : ℝ) (ht : 0 ≤ t) :
    ∃ N : ℕ, 1 ≤ N ∧ t ≤ primeRecip N ∧ Real.log N ≤ Real.exp (5 * t + 6) := by
  set J := max 8 ⌈9 * Real.exp (5 * t)⌉₊ with hJ
  have hE : 1 ≤ Real.exp (5 * t) := Real.one_le_exp (by linarith)
  have hJ8 : 8 ≤ J := le_max_left _ _
  have hJc : 9 * Real.exp (5 * t) ≤ J :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hJu : (J : ℝ) ≤ 18 * Real.exp (5 * t) := by
    rcases max_cases 8 ⌈9 * Real.exp (5 * t)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hJ, h]
      push_cast
      linarith
    · rw [hJ, h]
      have := Nat.ceil_lt_add_one (show 0 ≤ 9 * Real.exp (5 * t) by positivity)
      linarith
  refine ⟨4 ^ J, Nat.one_le_pow _ _ (by norm_num), ?_, ?_⟩
  · have h1 := primeRecip_four_pow_ge J hJ8
    have h2 : Real.log 9 + 5 * t ≤ Real.log ((J : ℝ) + 1) := by
      rw [← Real.log_exp (5 * t), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  · push_cast
    rw [Real.log_pow]
    have hl4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he6 : 54 ≤ Real.exp 6 := by
      have h2 := exp_two_ge
      have he : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [he]
      nlinarith
    rw [Real.exp_add]
    calc (J : ℝ) * Real.log 4 ≤ (18 * Real.exp (5 * t)) * 3 :=
          mul_le_mul hJu hl4 hl40 (by positivity)
      _ = Real.exp (5 * t) * 54 := by ring
      _ ≤ Real.exp (5 * t) * Real.exp 6 := by gcongr

/-! ### Cut points and prime blocks -/

private lemma exists_primeRecip_ge (t : ℝ) : ∃ N, t ≤ primeRecip N := by
  rcases le_or_gt t 0 with h | h
  · exact ⟨0, h.trans (primeRecip_nonneg 0)⟩
  · obtain ⟨N, -, hN, -⟩ := exists_good_N t h.le
    exact ⟨N, hN⟩

private noncomputable def cut (t : ℝ) : ℕ := Nat.find (exists_primeRecip_ge t)

private lemma le_primeRecip_cut (t : ℝ) : t ≤ primeRecip (cut t) :=
  Nat.find_spec (exists_primeRecip_ge t)

private lemma cut_le {t : ℝ} {N : ℕ} (h : t ≤ primeRecip N) : cut t ≤ N :=
  Nat.find_min' _ h

private lemma cut_mono {t t' : ℝ} (h : t ≤ t') : cut t ≤ cut t' :=
  cut_le (h.trans (le_primeRecip_cut t'))

private lemma primeRecip_cut_le {t : ℝ} (ht : 0 ≤ t) : primeRecip (cut t) ≤ t + 1 / 2 := by
  have hc : cut t = Nat.find (exists_primeRecip_ge t) := rfl
  rcases Nat.eq_zero_or_pos (cut t) with h | h
  · rw [h, primeRecip, Nat.primesLE_zero, Finset.sum_empty]
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, cut t = n + 1 := ⟨cut t - 1, by omega⟩
    have hlt : n < Nat.find (exists_primeRecip_ge t) := by omega
    have hmin := Nat.find_min (exists_primeRecip_ge t) hlt
    rw [not_le] at hmin
    rw [hn]
    linarith [primeRecip_succ_le n]

private noncomputable def bnd (T : ℝ) (i : ℕ) : ℕ := cut ((i : ℝ) * T)

private noncomputable def blk (T : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE (bnd T (i + 1)) \ Nat.primesLE (bnd T i)

private lemma bnd_mono {T : ℝ} (hT : 0 ≤ T) : Monotone (bnd T) := fun i j hij =>
  cut_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hT)

private lemma blk_mem (T : ℝ) :
    ∀ i p, p ∈ blk T i → p.Prime ∧ bnd T i < p ∧ p ≤ bnd T (i + 1) := by
  intro i p hp
  simp only [blk, Finset.mem_sdiff, Nat.mem_primesLE, not_and] at hp
  exact ⟨hp.1.2, not_le.mp fun h => hp.2 h hp.1.2, hp.1.1⟩

private lemma blk_sum {T : ℝ} (hT : 0 ≤ T) (i : ℕ) :
    T - 1 / 2 ≤ ∑ p ∈ blk T i, (1 : ℝ) / p ∧ ∑ p ∈ blk T i, (1 : ℝ) / p ≤ T + 1 / 2 := by
  have hle : bnd T i ≤ bnd T (i + 1) := bnd_mono hT (Nat.le_succ i)
  have hsum : ∑ p ∈ blk T i, (1 : ℝ) / p = primeRecip (bnd T (i + 1)) - primeRecip (bnd T i) :=
    (primeRecip_sub hle).symm
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : ((i + 1 : ℕ) : ℝ) * T ≤ primeRecip (bnd T (i + 1)) := le_primeRecip_cut _
  have h2 : primeRecip (bnd T (i + 1)) ≤ ((i + 1 : ℕ) : ℝ) * T + 1 / 2 :=
    primeRecip_cut_le (by positivity)
  have h3 : (i : ℝ) * T ≤ primeRecip (bnd T i) := le_primeRecip_cut _
  have h4 : primeRecip (bnd T i) ≤ (i : ℝ) * T + 1 / 2 := primeRecip_cut_le (by positivity)
  rw [Nat.cast_succ] at h1 h2
  rw [hsum]
  constructor <;> nlinarith

/-! ### Products of one prime from each block -/

private def prodSet (B : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | i + 1 => (prodSet B i ×ˢ B i).image (fun q => q.1 * q.2)

private lemma prodSet_spec (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) (i : ℕ) :
    ∀ n ∈ prodSet B i, 1 ≤ n ∧ n ≤ b i ^ i ∧ ∀ q, q.Prime → q ∣ n → q ≤ b i := by
  induction i with
  | zero =>
    intro n hn
    simp only [prodSet, Finset.mem_singleton] at hn
    subst hn
    exact ⟨le_rfl, by simp, fun q hq hd => absurd (Nat.dvd_one.mp hd) hq.ne_one⟩
  | succ i ih =>
    intro n hn
    simp only [prodSet, Finset.mem_image, Finset.mem_product] at hn
    obtain ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩ := hn
    obtain ⟨ha1, ha2, ha3⟩ := ih a ha
    obtain ⟨hpp, -, hp2⟩ := hB i p hp
    have hbi : b i ≤ b (i + 1) := hb (Nat.le_succ i)
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hpp.ne_zero), ?_, ?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul (ha2.trans (Nat.pow_le_pow_left hbi i)) hp2
    · intro q hq hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · exact (ha3 q hq h).trans hbi
      · exact (Nat.le_of_dvd hpp.pos h).trans hp2

private lemma prodSet_not_dvd (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) {i n p : ℕ}
    (hn : n ∈ prodSet B i) (hp : p ∈ B i) : ¬ p ∣ n := by
  intro hd
  obtain ⟨hpp, hp1, -⟩ := hB i p hp
  have := (prodSet_spec B b hb hB i n hn).2.2 p hpp hd
  omega

private lemma prodSet_injOn (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) (i : ℕ) :
    Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(prodSet B i ×ˢ B i) := by
  rintro ⟨a, p⟩ hap ⟨a', p'⟩ hap' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hap hap'
  simp only at h
  have hpp := (hB i p hap.2).1
  have hpp' := (hB i p' hap'.2).1
  have hdvd : p ∣ a' * p' := h ▸ dvd_mul_left p a
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with hd | hd
  · exact absurd hd (prodSet_not_dvd B b hb hB hap'.1 hap.2)
  · have hpe : p = p' := (Nat.prime_dvd_prime_iff_eq hpp hpp').mp hd
    subst hpe
    have : a = a' := Nat.eq_of_mul_eq_mul_right hpp.pos h
    rw [this]

private lemma prodSet_recip (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) (i : ℕ) :
    ∑ n ∈ prodSet B (i + 1), (1 : ℝ) / n =
      (∑ n ∈ prodSet B i, (1 : ℝ) / n) * ∑ p ∈ B i, (1 : ℝ) / p := by
  rw [show prodSet B (i + 1) = (prodSet B i ×ˢ B i).image (fun q => q.1 * q.2) from rfl,
    Finset.sum_image (prodSet_injOn B b hb hB i), Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_mul, one_div_mul_one_div]

private lemma prodSet_gcd (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) {i a a' p p' : ℕ}
    (ha : a ∈ prodSet B i) (ha' : a' ∈ prodSet B i) (hp : p ∈ B i) (hp' : p' ∈ B i) :
    (a * p).gcd (a' * p') = a.gcd a' * p.gcd p' := by
  have hpp := (hB i p hp).1
  have hpp' := (hB i p' hp').1
  have c1 : Nat.Coprime p a' :=
    (Nat.Prime.coprime_iff_not_dvd hpp).mpr (prodSet_not_dvd B b hb hB ha' hp)
  have c2 : Nat.Coprime a p' :=
    ((Nat.Prime.coprime_iff_not_dvd hpp').mpr (prodSet_not_dvd B b hb hB ha hp')).symm
  have c3 : Nat.Coprime a' p' :=
    ((Nat.Prime.coprime_iff_not_dvd hpp').mpr (prodSet_not_dvd B b hb hB ha' hp')).symm
  rw [Nat.Coprime.gcd_mul _ c3, Nat.Coprime.gcd_mul_right_cancel a c1,
    Nat.Coprime.gcd_mul_left_cancel p c2]

private lemma prodSet_moment (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) (i : ℕ) :
    ∑ n ∈ prodSet B (i + 1), ∑ m ∈ prodSet B (i + 1), (n.gcd m : ℝ) / ((n : ℝ) * m) =
      (∑ n ∈ prodSet B i, ∑ m ∈ prodSet B i, (n.gcd m : ℝ) / ((n : ℝ) * m)) *
        ∑ p ∈ B i, ∑ q ∈ B i, (p.gcd q : ℝ) / ((p : ℝ) * q) := by
  have hinj := prodSet_injOn B b hb hB i
  rw [show prodSet B (i + 1) = (prodSet B i ×ˢ B i).image (fun q => q.1 * q.2) from rfl,
    Finset.sum_image hinj]
  simp_rw [Finset.sum_image hinj]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun p' hp' => ?_
  rw [prodSet_gcd B b hb hB ha ha' hp hp']
  push_cast
  rw [div_mul_div_comm]
  ring_nf

private lemma block_moment_le (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∑ p ∈ B, ∑ q ∈ B, (p.gcd q : ℝ) / ((p : ℝ) * q) ≤
      (∑ p ∈ B, (1 : ℝ) / p) ^ 2 + ∑ p ∈ B, (1 : ℝ) / p := by
  have key : ∀ p ∈ B, ∀ q ∈ B, (p.gcd q : ℝ) / ((p : ℝ) * q) ≤
      (1 : ℝ) / p * (1 / q) + if p = q then (1 : ℝ) / p else 0 := by
    intro p hp q hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hB p hp).pos
    split_ifs with h
    · subst h
      rw [Nat.gcd_self]
      have e : (p : ℝ) / (p * p) = 1 / p := by field_simp
      rw [e]
      have : 0 ≤ (1 : ℝ) / p * (1 / p) := by positivity
      linarith
    · rw [Nat.Coprime.gcd_eq_one ((Nat.coprime_primes (hB p hp) (hB q hq)).mpr h)]
      rw [Nat.cast_one, one_div_mul_one_div, add_zero]
  calc _ ≤ ∑ p ∈ B, ∑ q ∈ B,
        ((1 : ℝ) / p * (1 / q) + if p = q then (1 : ℝ) / p else 0) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => key p hp q hq
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, sq, Finset.sum_mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

private lemma prodSet_bounds (B : ℕ → Finset ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hB : ∀ i p, p ∈ B i → p.Prime ∧ b i < p ∧ p ≤ b (i + 1)) (T : ℝ) (hT : 1 / 2 < T)
    (hS : ∀ i, T - 1 / 2 ≤ ∑ p ∈ B i, (1 : ℝ) / p ∧ ∑ p ∈ B i, (1 : ℝ) / p ≤ T + 1 / 2)
    (i : ℕ) :
    (T - 1 / 2) ^ i ≤ ∑ n ∈ prodSet B i, (1 : ℝ) / n ∧
    ∑ n ∈ prodSet B i, (1 : ℝ) / n ≤ (T + 1 / 2) ^ i ∧
    ∑ n ∈ prodSet B i, ∑ m ∈ prodSet B i, (n.gcd m : ℝ) / ((n : ℝ) * m) ≤
      (1 + 1 / (T - 1 / 2)) ^ i * (∑ n ∈ prodSet B i, (1 : ℝ) / n) ^ 2 := by
  have hT' : 0 < T - 1 / 2 := by linarith
  have hc0 : 0 ≤ 1 + 1 / (T - 1 / 2) := by
    have := one_div_pos.mpr hT'
    linarith
  induction i with
  | zero => simp [prodSet]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [prodSet_recip B b hb hB i, prodSet_moment B b hb hB i]
    obtain ⟨hS1, hS2⟩ := hS i
    have hR0 : 0 ≤ ∑ n ∈ prodSet B i, (1 : ℝ) / n := (pow_pos hT' i).le.trans h1
    have hSpos : 0 < ∑ p ∈ B i, (1 : ℝ) / p := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul h1 hS1 hT'.le hR0
    · rw [pow_succ]
      exact mul_le_mul h2 hS2 hSpos.le (pow_nonneg (by linarith) i)
    · have hMB := block_moment_le (B i) (fun p hp => (hB i p hp).1)
      have hMB0 : 0 ≤ ∑ p ∈ B i, ∑ q ∈ B i, (p.gcd q : ℝ) / ((p : ℝ) * q) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      set S := ∑ p ∈ B i, (1 : ℝ) / p
      set R := ∑ n ∈ prodSet B i, (1 : ℝ) / n
      have hc : S ^ 2 + S ≤ (1 + 1 / (T - 1 / 2)) * S ^ 2 := by
        have h' : S ≤ S ^ 2 / (T - 1 / 2) := by
          rw [le_div_iff₀ hT']
          nlinarith
        calc S ^ 2 + S ≤ S ^ 2 + S ^ 2 / (T - 1 / 2) := by linarith
          _ = (1 + 1 / (T - 1 / 2)) * S ^ 2 := by ring
      calc _ ≤ ((1 + 1 / (T - 1 / 2)) ^ i * R ^ 2) *
            ∑ p ∈ B i, ∑ q ∈ B i, (p.gcd q : ℝ) / ((p : ℝ) * q) :=
            mul_le_mul_of_nonneg_right h3 hMB0
        _ ≤ ((1 + 1 / (T - 1 / 2)) ^ i * R ^ 2) * ((1 + 1 / (T - 1 / 2)) * S ^ 2) :=
            mul_le_mul_of_nonneg_left (hMB.trans hc) (mul_nonneg (pow_nonneg hc0 i) (sq_nonneg R))
        _ = (1 + 1 / (T - 1 / 2)) ^ (i + 1) * (R * S) ^ 2 := by ring

/-! ### The analytic estimates -/

private lemma truncLog_facts {x s : ℝ} (hs_def : truncLog2 x ^ (1 / 2 : ℝ) = s) (hs : 2 ≤ s) :
    truncLog2 x = s ^ 2 ∧ truncLog3 x = 2 * Real.log s ∧
    Real.log x = Real.exp (truncLog2 x) := by
  have hL1 : 1 ≤ truncLog2 x := one_le_truncLog _
  have hsq : truncLog2 x = s ^ 2 := by
    rw [← hs_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
  refine ⟨hsq, ?_, ?_⟩
  · have hlog2 := Real.log_two_gt_d9
    have hlogs : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs
    have hlogL : Real.log (truncLog2 x) = 2 * Real.log s := by
      rw [hsq, Real.log_pow]
      push_cast
      ring
    rw [truncLog3, truncLog, hlogL, max_eq_left (by linarith)]
  · have hL4 : 4 ≤ truncLog2 x := by rw [hsq]; nlinarith
    have h1 : Real.log (truncLog x) = truncLog2 x := by
      have e : truncLog2 x = max (Real.log (truncLog x)) 1 := rfl
      rcases le_total (Real.log (truncLog x)) 1 with h | h
      · rw [max_eq_right h] at e
        linarith
      · rw [max_eq_left h] at e
        exact e.symm
    have h2 : truncLog x = Real.exp (truncLog2 x) := by
      rw [← h1, Real.exp_log (lt_of_lt_of_le one_pos (one_le_truncLog x))]
    have e : truncLog x = max (Real.log x) 1 := rfl
    rcases le_total (Real.log x) 1 with h | h
    · rw [max_eq_right h] at e
      have := Real.add_one_le_exp (truncLog2 x)
      linarith
    · rw [max_eq_left h] at e
      rw [← e, h2]

private lemma log_ratio_bound {C₀ ε δ k s R K₁ K₃ : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hδ : δ ≤ ε / C₀ / 4) (hδ' : δ ≤ 1 / 10) (hδ0 : 0 ≤ δ) (hk : 0 < k)
    (hs1 : k * (1 - δ) ≤ C₀ * s) (hs2 : C₀ * s ≤ k * (1 + δ))
    (hℓ0 : 0 < Real.log s) (hℓ1 : Real.log k - K₃ ≤ Real.log s)
    (hℓ2 : Real.log s ≤ Real.log k + K₃) (hK₃ : 0 ≤ K₃)
    (hR1 : k * (Real.log k - K₁) ≤ Real.log R) (hR2 : Real.log R ≤ k * (Real.log k + K₁))
    (hR0 : 0 ≤ Real.log R) (hlog : K₁ + (1 + ε / C₀) * K₃ ≤ ε / C₀ * Real.log k) :
    |Real.log R / (s * (2 * Real.log s)) - C₀ / 2| ≤ ε := by
  set a := ε / C₀ with ha_def
  set ℓ := Real.log s with hℓ
  have ha : 0 < a := div_pos hε hC₀
  have hεa : ε = a * C₀ := by rw [ha_def]; field_simp
  have hs : 0 < s := by
    have : 0 < C₀ * s := by nlinarith
    exact pos_of_mul_pos_right this hC₀.le
  have hpos : 0 < s * (2 * ℓ) := by positivity
  have hδa : a * δ ≤ a * (1 / 10) := mul_le_mul_of_nonneg_left hδ' ha.le
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have h1 : (1 + a) * k ≤ (C₀ + 2 * ε) * s := by
      rw [hεa]
      have e : (C₀ + 2 * (a * C₀)) * s = (1 + 2 * a) * (C₀ * s) := by ring
      rw [e]
      have h2 : (1 + a) * k ≤ (1 + 2 * a) * (k * (1 - δ)) := by
        have e2 : (1 + 2 * a) * (k * (1 - δ)) - (1 + a) * k = k * (a - δ - 2 * a * δ) := by
          ring
        have : 0 ≤ k * (a - δ - 2 * a * δ) := mul_nonneg hk.le (by linarith)
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hs1 (by linarith))
    have h3 : (1 + a) * k * (Real.log k - K₃) ≤ (1 + a) * k * ℓ :=
      mul_le_mul_of_nonneg_left hℓ1 (by positivity)
    have h4 : (1 + a) * k * ℓ ≤ (C₀ + 2 * ε) * s * ℓ := mul_le_mul_of_nonneg_right h1 hℓ0.le
    have h5 : k * (Real.log k + K₁) ≤ (1 + a) * k * (Real.log k - K₃) := by
      have e5 : (1 + a) * k * (Real.log k - K₃) - k * (Real.log k + K₁) =
          k * (a * Real.log k - K₁ - (1 + a) * K₃) := by ring
      have : 0 ≤ k * (a * Real.log k - K₁ - (1 + a) * K₃) := mul_nonneg hk.le (by linarith)
      linarith
    have e6 : (ε + C₀ / 2) * (s * (2 * ℓ)) = (C₀ + 2 * ε) * s * ℓ := by ring
    rw [e6]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hpos]
    by_cases hneg : C₀ / 2 - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg hpos.le).trans hR0
    · have ha2 : 0 < 1 - 2 * a := by
        rw [not_le, hεa] at hneg
        have : 0 < C₀ * (1 - 2 * a) := by linarith
        exact pos_of_mul_pos_right this hC₀.le
      have h1 : (C₀ - 2 * ε) * s ≤ (1 - a) * k := by
        rw [hεa]
        have e : (C₀ - 2 * (a * C₀)) * s = (1 - 2 * a) * (C₀ * s) := by ring
        rw [e]
        have h2 : (1 - 2 * a) * (k * (1 + δ)) ≤ (1 - a) * k := by
          have e2 : (1 - a) * k - (1 - 2 * a) * (k * (1 + δ)) = k * (a - δ + 2 * a * δ) := by
            ring
          have : 0 ≤ k * (a - δ + 2 * a * δ) := mul_nonneg hk.le (by nlinarith)
          linarith
        exact (mul_le_mul_of_nonneg_left hs2 ha2.le).trans h2
      have h3 : (C₀ - 2 * ε) * s * ℓ ≤ (1 - a) * k * ℓ := mul_le_mul_of_nonneg_right h1 hℓ0.le
      have h4 : (1 - a) * k * ℓ ≤ (1 - a) * k * (Real.log k + K₃) :=
        mul_le_mul_of_nonneg_left hℓ2 (mul_nonneg (by linarith) hk.le)
      have h5 : (1 - a) * k * (Real.log k + K₃) ≤ k * (Real.log k - K₁) := by
        have e5 : k * (Real.log k - K₁) - (1 - a) * k * (Real.log k + K₃) =
            k * (a * Real.log k - K₁ - (1 - a) * K₃) := by ring
        have haK : 0 ≤ a * K₃ := mul_nonneg ha.le hK₃
        have : 0 ≤ k * (a * Real.log k - K₁ - (1 - a) * K₃) := mul_nonneg hk.le (by linarith)
        linarith
      have e6 : (C₀ / 2 - ε) * (s * (2 * ℓ)) = (C₀ - 2 * ε) * s * ℓ := by ring
      rw [e6]
      linarith

private lemma pow_le_of_window {C₀ s L x : ℝ} {k N : ℕ} (hC₀ : 0 < C₀)
    (hk : 100 * C₀ ^ 2 + 3 * C₀ + 2 ≤ (k : ℝ)) (hw3 : 9 / 10 * (k : ℝ) ≤ C₀ * s)
    (hsq : L = s ^ 2) (hxe : Real.log x = Real.exp L) (hx : 0 < x) (hN1 : 1 ≤ N)
    (hNlog : Real.log N ≤ Real.exp (5 * ((k : ℝ) * ((k : ℝ) / (7 * C₀ ^ 2))) + 6)) :
    (N : ℝ) ^ k ≤ x := by
  have hC0sq : 0 < C₀ ^ 2 := by positivity
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [← Real.exp_log (pow_pos hN0 k), Real.log_pow, ← Real.exp_log hx, hxe]
  apply Real.exp_le_exp.mpr
  have hkT : (k : ℝ) * ((k : ℝ) / (7 * C₀ ^ 2)) = (k : ℝ) ^ 2 / C₀ ^ 2 / 7 := by
    field_simp
  have hq : 100 * (k : ℝ) ≤ (k : ℝ) ^ 2 / C₀ ^ 2 := by
    rw [le_div_iff₀ hC0sq]
    have := mul_le_mul_of_nonneg_left (show 100 * C₀ ^ 2 ≤ (k : ℝ) by nlinarith) hkpos.le
    linarith
  have hss : 81 / 100 * ((k : ℝ) ^ 2 / C₀ ^ 2) ≤ s ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hC0sq]
    have h0 : 0 ≤ 9 / 10 * (k : ℝ) := by positivity
    have := mul_self_le_mul_self h0 hw3
    nlinarith
  have hlk : Real.log k ≤ k := by
    linarith [Real.log_le_sub_one_of_pos hkpos]
  calc (k : ℝ) * Real.log N ≤ k * Real.exp (5 * ((k : ℝ) * ((k : ℝ) / (7 * C₀ ^ 2))) + 6) :=
        mul_le_mul_of_nonneg_left hNlog hkpos.le
    _ = Real.exp (Real.log k + (5 * ((k : ℝ) * ((k : ℝ) / (7 * C₀ ^ 2))) + 6)) := by
        rw [Real.exp_add (Real.log _), Real.exp_log hkpos]
    _ ≤ Real.exp L := by
        apply Real.exp_le_exp.mpr
        rw [hsq, hkT]
        linarith

private lemma log_R_bounds {C₀ T R k : ℝ} (hC₀ : 0 < C₀) (hk : 0 < k)
    (hT : T = k / (7 * C₀ ^ 2)) (hT14 : 14 ≤ T) {n : ℕ} (hn : (n : ℝ) = k)
    (hR1 : (T - 1 / 2) ^ n ≤ R) (hR2 : R ≤ (T + 1 / 2) ^ n) :
    k * (Real.log k - (|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|)) ≤
      Real.log R ∧
    Real.log R ≤
      k * (Real.log k + (|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|)) := by
  have hRpos : 0 < R := lt_of_lt_of_le (pow_pos (by linarith) n) hR1
  constructor
  · have h1 : Real.log ((T - 1 / 2) ^ n) ≤ Real.log R :=
      Real.log_le_log (pow_pos (by linarith) n) hR1
    rw [Real.log_pow, hn] at h1
    have h2 : Real.log (T / 2) ≤ Real.log (T - 1 / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (T / 2) = Real.log k + Real.log (1 / (14 * C₀ ^ 2)) := by
      rw [← Real.log_mul hk.ne' (by positivity), hT]
      congr 1
      field_simp
      ring
    have h4 : -(|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|) ≤
        Real.log (1 / (14 * C₀ ^ 2)) := by
      have := neg_abs_le (Real.log (1 / (14 * C₀ ^ 2)))
      have := abs_nonneg (Real.log (2 / (7 * C₀ ^ 2)))
      linarith
    have h5 := mul_le_mul_of_nonneg_left (show Real.log k -
        (|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|) ≤
        Real.log (T - 1 / 2) by linarith) hk.le
    linarith
  · have h1 : Real.log R ≤ Real.log ((T + 1 / 2) ^ n) := Real.log_le_log hRpos hR2
    rw [Real.log_pow, hn] at h1
    have h2 : Real.log (T + 1 / 2) ≤ Real.log (2 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (2 * T) = Real.log k + Real.log (2 / (7 * C₀ ^ 2)) := by
      rw [← Real.log_mul hk.ne' (by positivity), hT]
      congr 1
      field_simp
    have h4 : Real.log (2 / (7 * C₀ ^ 2)) ≤
        |Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))| := by
      have := le_abs_self (Real.log (2 / (7 * C₀ ^ 2)))
      have := abs_nonneg (Real.log (1 / (14 * C₀ ^ 2)))
      linarith
    have h5 := mul_le_mul_of_nonneg_left (show Real.log (T + 1 / 2) ≤ Real.log k +
        (|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|) by linarith) hk.le
    linarith

private lemma log_s_bounds {C₀ s δ k : ℝ} (hC₀ : 0 < C₀) (hk : 0 < k) (hs : 0 < s)
    (hw1 : k * (1 - δ) ≤ C₀ * s) (hw2 : C₀ * s ≤ k * (1 + δ)) (hδ : δ ≤ 1 / 10) :
    Real.log k - (Real.log 2 + |Real.log C₀|) ≤ Real.log s ∧
    Real.log s ≤ Real.log k + (Real.log 2 + |Real.log C₀|) := by
  constructor
  · have h1 : k * (1 / (2 * C₀)) ≤ s := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hk.ne' (by positivity), one_div, Real.log_inv,
      Real.log_mul (by norm_num) hC₀.ne'] at h2
    have := le_abs_self (Real.log C₀)
    linarith
  · have h1 : s ≤ k * (2 / C₀) := by
      rw [← mul_div_assoc, le_div_iff₀ hC₀]
      nlinarith
    have h2 := Real.log_le_log hs h1
    rw [Real.log_mul hk.ne' (by positivity), Real.log_div (by norm_num) hC₀.ne'] at h2
    have := neg_abs_le (Real.log C₀)
    linarith

private lemma moment_factor_le {C₀ T ε : ℝ} {k : ℕ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hk : 100 * C₀ ^ 2 + 3 * C₀ + 2 ≤ (k : ℝ)) (hT : T = k / (7 * C₀ ^ 2))
    (hT14 : 14 ≤ T) :
    (1 + 1 / (T - 1 / 2)) ^ k ≤ 1 * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1 := by
  have hT' : 0 < T - 1 / 2 := by linarith
  have hC0sq : 0 < C₀ ^ 2 := by positivity
  have hkT : (k : ℝ) * (1 / (T - 1 / 2)) ≤ Real.exp 2 * C₀ ^ 2 := by
    have hE := exp_two_ge
    rw [← div_eq_mul_one_div, div_le_iff₀ hT']
    have e : Real.exp 2 * C₀ ^ 2 * (T - 1 / 2) =
        Real.exp 2 * ((k : ℝ) / 7 - C₀ ^ 2 / 2) := by
      rw [hT]
      field_simp
    rw [e]
    have hpos : 0 ≤ (k : ℝ) / 7 - C₀ ^ 2 / 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hE hpos
    nlinarith
  calc (1 + 1 / (T - 1 / 2)) ^ k ≤ Real.exp (1 / (T - 1 / 2)) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp (1 / (T - 1 / 2))]
    _ = Real.exp (k * (1 / (T - 1 / 2))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.exp 2 * C₀ ^ 2) := Real.exp_le_exp.mpr hkT
    _ ≤ 1 * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1 := by linarith

private lemma main_estimates (C₀ : ℝ) (hC₀ : 0 < C₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
      |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
        (∀ n ∈ prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k, 1 ≤ n ∧ (n : ℝ) ≤ x) ∧
        (prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k).Nonempty ∧
        |Real.log (∑ n ∈ prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k, 1 / (n : ℝ)) /
          (truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) - C₀ / 2| ≤ ε ∧
        (∑ n ∈ prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k,
          ∑ m ∈ prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k,
            (Nat.gcd n m : ℝ) / ((n : ℝ) * (m : ℝ))) ≤
          (1 * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1) *
            (∑ n ∈ prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k, 1 / (n : ℝ)) ^ 2 := by
  have ha : 0 < ε / C₀ := div_pos hε hC₀
  have hK₃0 : 0 ≤ Real.log 2 + |Real.log C₀| :=
    add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)
  refine ⟨min (1 / 10) (ε / C₀ / 4), lt_min (by norm_num) (by linarith),
    ⌈100 * C₀ ^ 2 + 3 * C₀ + 2⌉₊ + ⌈Real.exp (((|Real.log (1 / (14 * C₀ ^ 2))| +
      |Real.log (2 / (7 * C₀ ^ 2))|) + (1 + ε / C₀) * (Real.log 2 + |Real.log C₀|)) /
        (ε / C₀))⌉₊, ?_⟩
  intro k hk x hx hwin
  have hδ1 : min (1 / 10) (ε / C₀ / 4) ≤ 1 / 10 := min_le_left _ _
  have hδ2 : min (1 / 10) (ε / C₀ / 4) ≤ ε / C₀ / 4 := min_le_right _ _
  have hδ0 : 0 < min (1 / 10) (ε / C₀ / 4) := lt_min (by norm_num) (by linarith)
  generalize min (1 / 10) (ε / C₀ / 4) = δ at hδ1 hδ2 hδ0 hwin
  have hk1 : 100 * C₀ ^ 2 + 3 * C₀ + 2 ≤ (k : ℝ) := by
    have : ⌈100 * C₀ ^ 2 + 3 * C₀ + 2⌉₊ ≤ k := le_trans (Nat.le_add_right _ _) hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlogk : (|Real.log (1 / (14 * C₀ ^ 2))| + |Real.log (2 / (7 * C₀ ^ 2))|) +
      (1 + ε / C₀) * (Real.log 2 + |Real.log C₀|) ≤ ε / C₀ * Real.log k := by
    have hk2 : ⌈Real.exp (((|Real.log (1 / (14 * C₀ ^ 2))| +
        |Real.log (2 / (7 * C₀ ^ 2))|) + (1 + ε / C₀) * (Real.log 2 + |Real.log C₀|)) /
          (ε / C₀))⌉₊ ≤ k := le_trans (Nat.le_add_left _ _) hk
    have hk3 := (Nat.le_ceil _).trans (show (_ : ℝ) ≤ k by exact_mod_cast hk2)
    have := Real.log_le_log (Real.exp_pos _) hk3
    rw [Real.log_exp, div_le_iff₀ ha] at this
    linarith
  have hkpos : (0 : ℝ) < k := by nlinarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (k : ℝ) / (7 * C₀ ^ 2) := ⟨_, rfl⟩
  rw [← hT]
  have h7 : 0 < 7 * C₀ ^ 2 := by positivity
  have hT14 : 14 ≤ T := by
    rw [hT, le_div_iff₀ h7]
    nlinarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  obtain ⟨hR1, hR2, hM⟩ :=
    prodSet_bounds (blk T) (bnd T) (bnd_mono hT0) (blk_mem T) T (by linarith) (blk_sum hT0) k
  have hspec := prodSet_spec (blk T) (bnd T) (bnd_mono hT0) (blk_mem T) k
  have hne : (prodSet (blk T) k).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (pow_pos (by linarith) k) hR1).ne'
  generalize ∑ n ∈ prodSet (blk T) k, (1 : ℝ) / n = R at hR1 hR2 hM ⊢
  have hR1' : 1 ≤ R := le_trans (one_le_pow₀ (by linarith)) hR1
  have hRpos : 0 < R := by linarith
  generalize hs_def : truncLog2 x ^ (1 / 2 : ℝ) = s at hwin ⊢
  have hw1 : (k : ℝ) * (1 - δ) ≤ C₀ * s := by
    have := (abs_le.mp hwin).1
    linarith
  have hw2 : C₀ * s ≤ k * (1 + δ) := by
    have := (abs_le.mp hwin).2
    linarith
  have hw3 : 9 / 10 * (k : ℝ) ≤ C₀ * s := by
    have := mul_le_mul_of_nonneg_left hδ1 hkpos.le
    linarith
  have hs2 : 2 ≤ s := by
    have : C₀ * 2 ≤ C₀ * s := by nlinarith
    exact le_of_mul_le_mul_left this hC₀
  obtain ⟨hsq, hL3, hxe⟩ := truncLog_facts hs_def hs2
  refine ⟨?_, hne, ?_, ?_⟩
  · -- every element is at most `x`
    obtain ⟨N, hN1, hNt, hNlog⟩ := exists_good_N (k * T) (by positivity)
    have hcutN : bnd T k ≤ N := cut_le hNt
    rw [hT] at hNlog
    have hxbig := pow_le_of_window hC₀ hk1 hw3 hsq hxe hx hN1 hNlog
    intro n hn
    obtain ⟨hn1, hn2, -⟩ := hspec n hn
    refine ⟨hn1, ?_⟩
    have : n ≤ N ^ k := hn2.trans (Nat.pow_le_pow_left hcutN k)
    calc (n : ℝ) ≤ ((N ^ k : ℕ) : ℝ) := by exact_mod_cast this
      _ = (N : ℝ) ^ k := by push_cast; ring
      _ ≤ x := hxbig
  · -- the logarithmic size
    rw [hL3]
    obtain ⟨hlogR1, hlogR2⟩ := log_R_bounds hC₀ hkpos hT hT14 rfl hR1 hR2
    have hspos : 0 < s := by linarith
    obtain ⟨hℓ1, hℓ2⟩ := log_s_bounds hC₀ hkpos hspos hw1 hw2 hδ1
    exact log_ratio_bound hC₀ hε hδ2 hδ1 hδ0.le hkpos hw1 hw2 (Real.log_pos (by linarith))
      hℓ1 hℓ2 hK₃0 hlogR1 hlogR2 (Real.log_nonneg hR1') hlogk
  · -- the gcd moment
    calc _ ≤ (1 + 1 / (T - 1 / 2)) ^ k * R ^ 2 := hM
      _ ≤ (1 * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε) + 1) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (moment_factor_le hC₀ hε hk1 hT hT14) (sq_nonneg R)
end Helpers

/-- **Baby version of the dense-set construction.** Let $e$ be Euler's number, let
$\operatorname{Log}_2$ and $\operatorname{Log}_3$ be the second and third iterated truncated
logarithms, and for a set $B$ of natural numbers and real $x$ write
$S_B(x) = \sum_{n \in B,\ 1 \le n \le x} 1/n$ and $\mathcal{E}_B(x)$ for the gcd defect of $B$ up
to $x$. There is an absolute constant $C > 0$ such that for every real $C_0 > 0$ there are sets
$A_0, A_1, A_2, \dots$ of natural numbers with the following property: for every $\varepsilon > 0$
there are a real $\delta > 0$ and a natural number $k_0$ such that for every natural number
$k \ge k_0$ and every positive real $x$ with
$|C_0 (\operatorname{Log}_2 x)^{1/2} - k| \le \delta k$, there is a real $\eta$ with
$|\eta| \le \varepsilon$ and
$S_{A_k}(x) = \exp((C_0/2 + \eta)(\operatorname{Log}_2 x)^{1/2} \operatorname{Log}_3 x)$, and
moreover $\mathcal{E}_{A_k}(x) \le C(\exp(e^2 C_0^2) - 1 + \varepsilon)$.

In the source this is Proposition 1, a simplified version of the construction for Theorem 2(i)
(its lead-in sentence refers to Theorem 2(ii)): the sets $A_k$ satisfy (31) and the bound (21)
in the range (32), with all $o(1)$ terms taken as $k \to \infty$. Above, these $o(1)$ terms are
written with $\varepsilon$, $\delta$ and $k_0$. The source defines its truncated logarithms for
$x > 0$.

Source: Terence Tao, *Dense Sets of Natural Numbers with Unusually Large Least Common Multiples*,
INTEGERS 24 (2024), Article A100, Proposition 1, (31) and (32), with (21)
(`integers-2024-A100-prop-1`).
-/
public theorem exists_dense_sets_baby :
    ∃ C : ℝ, 0 < C ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ A : ℕ → Set ℕ,
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ x : ℝ, 0 < x →
            |C₀ * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k →
              (∃ e : ℝ, |e| ≤ ε ∧
                recipSumUpTo (A k) x =
                  Real.exp ((C₀ / 2 + e) * truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x)) ∧
              lcmDefect (A k) x ≤ C * (Real.exp (Real.exp 2 * C₀ ^ 2) - 1 + ε)
    := by
  refine ⟨1, one_pos, dense_sets_of_finite_log_estimates 1 ?_⟩
  intro C₀ hC₀
  exact ⟨fun k => prodSet (blk ((k : ℝ) / (7 * C₀ ^ 2))) k,
    fun ε hε => main_estimates C₀ hC₀ ε hε⟩

end

end MetaMathlibExt
