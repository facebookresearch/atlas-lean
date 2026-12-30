/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.SuffixHost

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Tactic

/-!
# Uniform suffix estimate for a polylogarithmic host degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset Filter MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- For fixed `η > 0` and large `n`, with `l = log n`, `A ≥ η l`, `M ≤ l ^ 45` and
`l ^ 390 ≤ D ≤ l ^ 401`, the probability that a board subset of density `D / n` fails readiness at
degree bound `l ^ 402` is at most `30 / n³ + exp (-n) + (n + 1) (1 / n³ + 1 / n⁴ + exp (-n))`. -/
theorem pr_not_ready {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ (A M : ℕ) (D : ℝ),
    η * Real.log n ≤ A → (M : ℝ) ≤ (Real.log n) ^ 45 →
    Real.log n ^ 390 ≤ D → D ≤ Real.log n ^ 401 →
    pr (completeBoard n) (D / n) (fun J => ¬ Ready J A M (Real.log n ^ 402)) ≤
      30 / (n : ℝ) ^ 3 + Real.exp (-(n : ℝ)) +
        (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))) := by
  obtain ⟨θ, hθ, hθ1, hlp⟩ := exists_late_parameters hη
  obtain ⟨ξ, ρ, u, K, K', δ, ε, h⟩ := exists_suffix_params hη hθ
  have hu : 0 < u := by linarith [h.ξ0, h.ξu]
  have hK : 0 < K' := by linarith [h.K'1]
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp h.stockSize
  filter_upwards [eventually_ge_atTop (10 ^ 10), h.stockLaw,
    hlp ρ ξ h.ρ0 h.ρ1 h.ξ0, hL.eventually h.supplySize,
    hL.eventually_ge_atTop (10 ^ 22), hL.eventually_ge_atTop (2 * K'),
    (hL.const_mul_atTop hu).eventually_ge_atTop (10 ^ 6),
    (hL.const_mul_atTop hη).eventually_ge_atTop 1000,
    (hL.const_mul_atTop hη).eventually_ge_atTop M₀,
    hL.eventually (eventually_pow_le_exp 1 402 (by norm_num : (0 : ℝ) < 1))]
    with n hn hstock hlate hsupply hl hk hu1 ha1 ha2 hpow A M D hA hM hd hd'
  let l := Real.log n
  change 10 ^ 22 ≤ l at hl
  change 2 * K' ≤ l at hk
  change 10 ^ 6 ≤ u * l at hu1
  change 1000 ≤ η * l at ha1
  change M₀ ≤ η * l at ha2
  change 1 * l ^ 402 ≤ Real.exp (1 * Real.log n) at hpow
  change η * l ≤ A at hA
  change (M : ℝ) ≤ l ^ 45 at hM
  change l ^ 390 ≤ D at hd
  change D ≤ l ^ 401 at hd'
  have hn' : (10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [one_mul, one_mul, Real.exp_log hn0] at hpow
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hstep {i j : ℕ} (hij : i + 1 ≤ j) : l * l ^ i ≤ l ^ j := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hl1 hij
  have hd1 : D ≤ n := hd'.trans ((pow_le_pow_right₀ hl1 (by omega : 401 ≤ 402)).trans hpow)
  have hd2 : 3 * D ≤ l ^ 402 := by
    refine le_trans (mul_le_mul (by linarith : 3 ≤ l) hd' (by linarith [pow_nonneg hl0.le 390])
      hl0.le) (hstep le_rfl)
  have hd3 : 10 ^ 22 * l ≤ D := by
    calc 10 ^ 22 * l ≤ l * l ^ 1 := by rw [pow_one]; gcongr
      _ ≤ _ := (hstep (by norm_num : 1 + 1 ≤ 390)).trans hd
  have hd4 : 10 ^ 22 * (M : ℝ) ≤ D :=
    (mul_le_mul hl hM (Nat.cast_nonneg _) hl0.le).trans
      ((hstep (by norm_num : 45 + 1 ≤ 390)).trans hd)
  have hd5 : 10 ^ 6 * l ^ 45 ≤ u * D := by
    calc 10 ^ 6 * l ^ 45 ≤ u * l * l ^ 45 := by gcongr
      _ = u * (l * l ^ 45) := by ring
      _ ≤ u * D := mul_le_mul_of_nonneg_left ((hstep (by norm_num : 45 + 1 ≤ 390)).trans hd) hu.le
  have hmn : M ≤ n := Nat.cast_le (α := ℝ) |>.mp
    (hM.trans ((pow_le_pow_right₀ hl1 (by norm_num : 45 ≤ 402)).trans hpow))
  have hA0 : 1000 ≤ A := by exact_mod_cast ha1.trans hA
  have hdu : 2 * l + 5 ≤ u * D / 1000 := by
    have h1 : l ≤ l ^ 45 := le_self_pow₀ hl1 (by norm_num)
    linarith
  have size (a : ℕ) (ha : A ≤ a) (hm : a ≤ M) : η * l ≤ lateRate a ∧
      K' * lateRate a ≤ D ∧ lateRate a ≤ D ∧ 110 * lateRate a ≤ u * D := by
    have h1 : (A : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (a : ℝ) ≤ M := by exact_mod_cast hm
    have h3 : lateRate a ≤ 2 * l ^ 45 := by unfold lateRate; linarith
    have h4 : K' * lateRate a ≤ D := by
      calc K' * lateRate a ≤ K' * (2 * l ^ 45) := by gcongr
        _ = 2 * K' * l ^ 45 := by ring
        _ ≤ l * l ^ 45 := by gcongr
        _ ≤ D := (hstep (by norm_num : 45 + 1 ≤ 390)).trans hd
    refine ⟨by unfold lateRate; linarith, h4, by unfold lateRate; linarith,
      by linarith [pow_pos hl0 45]⟩
  apply SuffixSize.prob (η := η) (θ := θ) (ξ := ξ) (ρ := ρ) (u := u) (K := K) (K' := K')
    (δ := δ) (ε := ε)
  refine ⟨h, by omega, hn', rfl, hl1, hd1, hd2, hd3, hd4, hmn, hA0, hdu,
    fun a ha hm => ?_, fun a ha hm => ?_⟩
  · obtain ⟨h1, h2, -⟩ := size a ha hm
    exact ⟨h2, hstock _ h1 (h2.trans hd1)⟩
  · obtain ⟨h1, -, h2, h3⟩ := size a ha hm
    have hd0 : 0 < D := by linarith
    have hdceil : (⌈2 * D⌉₊ : ℝ) ≤ 3 * D := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * D by positivity)]
    have ha' : (a : ℝ) ≤ 55 / 100 * lateRate a := by
        unfold lateRate; linarith [Nat.cast_nonneg (α := ℝ) a]
    refine ⟨hM₀ _ (ha2.trans h1) n (by omega),
      hsupply n _ D _ _ (by omega) h1 h2 hdceil (by change D ≤ l ^ 402; linarith)
        (one_le_pow₀ hl1) le_rfl, h3,
      fun G Ea E X => hlate (lateRate a) a G Ea E X h1 (h2.trans hd1) ha'⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
