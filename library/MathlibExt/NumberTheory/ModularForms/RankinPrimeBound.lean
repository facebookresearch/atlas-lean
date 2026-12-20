/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinLocalFactor
public import MathlibExt.NumberTheory.ModularForms.RankinEulerProduct
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.ComputeDegree

/-!
# Rankin's bound for the mean square of Hecke eigenvalues, from the Rankin–Selberg bound

* `MetaMathlibExt.RankinPrimeBound.prime_sum_bound`: if the coefficients `c_n` satisfy the
  recurrence of the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a_p` and `|b_p| = p^{k-1}`,
  and `∑ |c_n|² n^{-σ} ≤ C/(σ - k)` near `σ = k`, then
  `∑_{p ∤ N} |a_p|² p^{-σ} ≤ -log (σ - k) + O(1)`.
-/

@[expose] public section
open MetaMathlibExt.HeckeMultiplicative MetaMathlibExt.RankinEulerProduct

namespace MetaMathlibExt.RankinPrimeBound

variable {a b : ℕ → ℂ} {N : ℕ}

-- `heckeSeq (λ + μ) (λμ) e = h_e(λ, μ)`.
theorem heckeSeq_eq_completeHomogeneousTwo (l m : ℂ) (e : ℕ) :
    heckeSeq (l + m) (l * m) e = PowerSeries.completeHomogeneousTwo e l m := by
  rw [heckeSeq_add_mul, PowerSeries.completeHomogeneousTwo,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

-- The roots `λ, μ` of `T² - a T + b`.
theorem exists_add_mul (x y : ℂ) : ∃ l m : ℂ, l + m = x ∧ l * m = y := by
  obtain ⟨l, hl⟩ := Complex.exists_root (f := Polynomial.X ^ 2 - Polynomial.C x * Polynomial.X +
    Polynomial.C y) (by
      have : (Polynomial.X ^ 2 - Polynomial.C x * Polynomial.X + Polynomial.C y :
          Polynomial ℂ).degree = 2 := by compute_degree!
      rw [this]; norm_num)
  refine ⟨l, x - l, by ring, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hl
  linear_combination -hl

-- `F(p ^ e) = |h_e(λ, μ)|² (p^{-σ}) ^ e` for a prime `p ∤ N` and `λ + μ = a p`, `λμ = b p`.
theorem eulerTerm_prime_pow (σ : ℝ) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) {l m : ℂ}
    (hlm : l + m = a p) (hlm' : l * m = b p) (e : ℕ) :
    eulerTerm a b N σ (p ^ e) =
      ‖PowerSeries.completeHomogeneousTwo e l m‖ ^ 2 * ((p : ℝ) ^ (-σ)) ^ e := by
  have hcop : (p ^ e).Coprime N :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have hpow : ((p ^ e : ℕ) : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ e := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  rw [eulerTerm, ite_eq_left_of_eq_true _ _ (eq_true hcop), heckeMult_prime_pow a b hp, ← hlm,
    ← hlm', heckeSeq_eq_completeHomogeneousTwo, hpow]

-- `-log (1 - x) ≤ 2x` for `0 ≤ x ≤ 1/2`.
theorem neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  have := Real.one_sub_inv_le_log_of_pos h1
  have h2 : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  rw [h2] at this
  have h3 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1]; nlinarith
  linarith

variable {k : ℕ}

-- `|b_p|² p^{-2σ} ≤ p^{-2}` when `|b_p| = p^{k-1}` and `σ ≥ k`.
theorem norm_sq_mul_le {p : ℕ} (hp : p.Prime) {β : ℂ} (hk : 1 ≤ k)
    (hβ : ‖β‖ = (p : ℝ) ^ (k - 1)) {σ : ℝ} (hσ : (k : ℝ) ≤ σ) :
    ‖β‖ ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) ∧ ‖β‖ * (p : ℝ) ^ (-σ) < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hβ' : ‖β‖ = (p : ℝ) ^ ((k : ℝ) - 1) := by
    rw [hβ, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
  rw [hβ']
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0,
      ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
  · rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

-- **The local bound.** For a prime `p ∤ N` with `|b_p| = p^{k-1}` and `σ ≥ k`:
-- `|a_p|² p^{-σ} ≤ log ∑_e F(p ^ e) + 2 p^{-2}`.
theorem norm_sq_le_log {σ : ℝ} (hk : 1 ≤ k) (hσ : (k : ℝ) ≤ σ)
    (hF : Summable (eulerTerm a b N σ)) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N)
    (hb : ‖b p‖ = (p : ℝ) ^ (k - 1)) :
    ‖a p‖ ^ 2 * (p : ℝ) ^ (-σ) ≤
      Real.log (∑' e, eulerTerm a b N σ (p ^ e)) + 2 * (p : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨l, m, hlm, hlm'⟩ := exists_add_mul (a p) (b p)
  have ht : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
  have hterm := eulerTerm_prime_pow (N := N) σ hp hpN hlm hlm'
  have hs : Summable fun e ↦ ‖PowerSeries.completeHomogeneousTwo e l m‖ ^ 2 *
      ((p : ℝ) ^ (-σ)) ^ e :=
    (show Summable fun e ↦ eulerTerm a b N σ (p ^ e) from
      hF.comp_injective (Nat.pow_right_injective hp.two_le)).congr hterm
  obtain ⟨hx, hlt⟩ := norm_sq_mul_le hp hk (hlm' ▸ hb) hσ
  have hloc := RankinLocalFactor.le_log_tsum l m ht hlt hs
  rw [← tsum_congr hterm, hlm, hlm'] at hloc
  have hx0 : 0 ≤ ‖b p‖ ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2 := by positivity
  have hp2 : (p : ℝ) ^ (-2 : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hlog := neg_log_one_sub_le hx0 ((hlm' ▸ hx).trans hp2)
  have hx' : ‖b p‖ ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := hlm' ▸ hx
  linarith

-- **Finite sums.** `∑_{p ∈ T} |a_p|² p^{-σ} ≤ log ∑_n F(n) + 2 ∑_n n^{-2}` for every finite set
-- `T` of primes not dividing `N`.
theorem sum_le_log {σ : ℝ} (hk : 1 ≤ k) (hσ : (k : ℝ) ≤ σ) (hF : Summable (eulerTerm a b N σ))
    (hb : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖b p‖ = (p : ℝ) ^ (k - 1))
    (T : Finset {p : ℕ // p.Prime ∧ ¬p ∣ N}) :
    ∑ p ∈ T, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
      Real.log (∑' n, eulerTerm a b N σ n) + 2 * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) := by
  classical
  set T' : Finset ℕ := T.map (Function.Embedding.subtype _)
  have hT' : ∀ p ∈ T', p.Prime ∧ ¬p ∣ N := fun p hp ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hp; exact q.2
  have hsub : T' ⊆ (T'.sup id + 1).primesBelow := fun p hp ↦
    Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hp), (hT' p hp).1⟩
  have hZ : Summable fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  calc ∑ p ∈ T, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)
      = ∑ p ∈ T', ‖a p‖ ^ 2 * (p : ℝ) ^ (-σ) := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ p ∈ T', (Real.log (∑' e, eulerTerm a b N σ (p ^ e)) + 2 * (p : ℝ) ^ (-2 : ℝ)) :=
        Finset.sum_le_sum fun p hp ↦
          norm_sq_le_log hk hσ hF (hT' p hp).1 (hT' p hp).2 (hb p (hT' p hp).1 (hT' p hp).2)
    _ = ∑ p ∈ T', Real.log (∑' e, eulerTerm a b N σ (p ^ e)) +
          2 * ∑ p ∈ T', (p : ℝ) ^ (-2 : ℝ) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Real.log (∑' n, eulerTerm a b N σ n) + 2 * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) := by
        gcongr
        · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_).trans
            (sum_log_le hF _)
          exact Real.log_nonneg (one_le_tsum_pow hF (Nat.prime_of_mem_primesBelow hp))
        · exact hZ.sum_le_tsum _ fun n _ ↦ by positivity

/-- **Rankin's bound for the mean square of Hecke eigenvalues, from the Rankin–Selberg bound.**
Let `N : ℕ`, `k ≥ 1`, and let `c : ℕ → ℂ`, not identically zero on `n ≥ 1`, satisfy the recurrence
`c (p n) + b_p c (n / p) = a_p c n` of the Hecke operators `T_p` for every prime `p ∤ N` and every
`n`, with `c (n / p)` read as `0` when `p ∤ n`
(`IsHeckeRec a b N c`), with `|b_p| = p^{k-1}` (for an eigenform of type `(k, ε)`,
`b_p = ε(p) p^{k-1}`). Suppose that `∑_n |c_n|² n^{-σ}` converges for `σ > k` and is at most
`C/(σ - k)` for `k < σ ≤ k + 1`. Then `∑_{p ∤ N} |a_p|² p^{-σ}` converges for `σ > k`, and there
is `C'` with `∑_{p ∤ N} |a_p|² p^{-σ} ≤ -log (σ - k) + C'` for `k < σ ≤ k + 1`.

The proof is the argument of the remark on Deligne–Serre's Proposition 5.1 that does not pass
through primitive forms: `c (m n) = c m Λ(n)` with `Λ` multiplicative
(`HeckeMultiplicative.exists_mul_eq_mul_heckeMult`), the Euler product of `∑ |Λ(n)|² n^{-σ}`
(`RankinEulerProduct.sum_log_le`), and Rankin's local inequality at each `p ∤ N`
(`RankinLocalFactor.le_log_tsum`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.1 and (5.1.1), p. 518, and Démonstration 5.2, pp. 518–519. -/
theorem prime_sum_bound (hk : 1 ≤ k) {c : ℕ → ℂ} (hc : IsHeckeRec a b N c)
    (hb : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖b p‖ = (p : ℝ) ^ (k - 1)) {n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (hc₀ : c n₀ ≠ 0) (hg : ∀ σ : ℝ, (k : ℝ) < σ → Summable fun n : ℕ ↦ ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ))
    (hRS : ∃ C : ℝ, ∀ σ : ℝ, (k : ℝ) < σ → σ ≤ k + 1 →
      ∑' n : ℕ, ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ C / (σ - k)) :
    (∀ σ : ℝ, (k : ℝ) < σ →
      Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) ∧
    ∃ C' : ℝ, ∀ σ : ℝ, (k : ℝ) < σ → σ ≤ k + 1 →
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
        -Real.log (σ - k) + C' := by
  obtain ⟨m, hm0, hcm, -, hmul⟩ := exists_mul_eq_mul_heckeMult hc hn₀ hc₀
  obtain ⟨C, hC⟩ := hRS
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hσ0 : ∀ σ : ℝ, (k : ℝ) < σ → 0 < σ := fun σ hσ ↦ by linarith
  have hFs := fun σ (hσ : (k : ℝ) < σ) ↦
    RankinEulerProduct.summable_and_tsum_le (a := a) (b := b) (N := N) (hσ0 σ hσ) hm0 hcm hmul
      (hg σ hσ)
  set Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)
  have hpos : ∀ σ : ℝ, (k : ℝ) < σ → 0 ≤ fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦
      ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) := fun σ _ p ↦ by positivity
  have hsum : ∀ σ : ℝ, (k : ℝ) < σ →
      Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    fun σ hσ ↦ summable_of_sum_le (hpos σ hσ) (sum_le_log hk hσ.le (hFs σ hσ).1 hb)
  refine ⟨hsum, ?_⟩
  -- the constant
  set κ : ℝ := (‖c m‖ ^ 2)⁻¹
  have hκ : 0 < κ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  refine ⟨Real.log κ + (k + 1) * Real.log m + Real.log (max C 1) + 2 * Z, fun σ hσ hσ' ↦ ?_⟩
  obtain ⟨hF, hFle⟩ := hFs σ hσ
  have hF1 : 1 ≤ ∑' n, eulerTerm a b N σ n := by
    have := hF.le_tsum 1 fun n _ ↦ eulerTerm_nonneg σ n
    rwa [eulerTerm_one] at this
  have hσk : 0 < σ - k := by linarith
  have hgC : ∑' n : ℕ, ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ max C 1 / (σ - k) :=
    (hC σ hσ hσ').trans (div_le_div_of_nonneg_right (le_max_left _ _) hσk.le)
  have hmσ : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
  have hlogF : Real.log (∑' n, eulerTerm a b N σ n) ≤
      Real.log κ + (k + 1) * Real.log m + Real.log (max C 1) - Real.log (σ - k) := by
    have h1 : ∑' n, eulerTerm a b N σ n ≤ κ * (m : ℝ) ^ σ * (max C 1 / (σ - k)) :=
      hFle.trans (mul_le_mul_of_nonneg_left hgC (by positivity))
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hκ.ne' hmσ.ne',
      Real.log_div (by positivity) hσk.ne', Real.log_rpow (by linarith)] at h2
    have h3 : σ * Real.log m ≤ (k + 1) * Real.log m :=
      mul_le_mul_of_nonneg_right hσ' (Real.log_nonneg hm1)
    linarith
  have := (hsum σ hσ).tsum_le_of_sum_le (sum_le_log hk hσ.le hF hb)
  linarith

end MetaMathlibExt.RankinPrimeBound
