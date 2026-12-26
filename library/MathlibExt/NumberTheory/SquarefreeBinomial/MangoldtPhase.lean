/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.TypeI
public import MathlibExt.NumberTheory.SquarefreeBinomial.TypeII
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform exponential sums with von Mangoldt weights

The logarithmic losses in the short and long sums fit within the saving
for reciprocal phases. This leaves a bound uniform in the numerator.
-/

public section

open Finset Filter Real
open scoped FourierTransform ArithmeticFunction

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma weighted_bound {P M U : ℕ} {Q L : ℝ} {z : ℕ → ℂ} (hp : 1 ≤ P)
    (he : P = M ^ 2) (hu : U ≤ P) (hu' : U ≤ 2 * M) (hs : U ^ 2 ≤ 2 * M)
    (hL : 1 ≤ L) (hl : 1 + log (2 * P + 1) ≤ L) (hq : 1 ≤ Q) (hU : 2 * Q ^ 2 ≤ U)
    (hz : FactorCancellation P (2 * M) Q z) (hn : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Ioc P (2 * P), (Λ n : ℂ) * z n‖ ≤ 18 * L ^ 3 * P / Q := by
  have hp' : 1 ≤ (P : ℝ) := by exact_mod_cast hp
  have hl₀ : 0 ≤ L := zero_le_one.trans hL
  have hl' : 1 + log (2 * P) ≤ L := le_trans (by gcongr; linarith) hl
  have hlog (n : ℕ) (hn : n ∈ Icc 1 (2 * P + 1)) :
      0 ≤ log n ∧ log n ≤ L := by
    obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨log_nonneg hn₁, (log_le_log (by linarith)
      (by exact_mod_cast hn' : (n : ℝ) ≤ 2 * P + 1)).trans (by linarith)⟩
  have hlog' (n : ℕ) (hn : n ∈ Icc 1 (2 * P)) : log n ≤ L :=
    (hlog n (Icc_subset_Icc le_rfl (Nat.le_succ _) hn)).2
  obtain ⟨A, B, C, D, hw, ha, hb, hc, hd⟩ := vaughan_weights U
  have h₁ := typeI_bound (A := A) (B := fun i => log i) hp hl' hz
    (fun i _ => (hw i).1.trans hL) (fun i hi => ha _ (hu'.trans_lt hi)) hlog
    (fun i => log_le_log (by positivity) (by gcongr; omega))
  have h₂ := typeI_bound (A := B) (B := fun _ => 1) hp hl' hz
    (fun i hi => (hw i).2.1.trans (hlog' i hi)) (fun i hi => hb _ (hs.trans_lt hi))
    (fun _ _ => ⟨zero_le_one, hL⟩) (fun _ => le_rfl)
  have h₃ := typeII_bound he hz hn hl₀ hl' (zero_lt_one.trans_le hq) hU
    (fun i _ => (hw i).2.2.1.trans hL) (fun i hi => (hw i).2.2.2.trans (hlog' i hi)) hc
  have hdv : L ^ 3 * P / Q ^ 2 ≤ L ^ 3 * P / Q :=
    div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hq)
      (le_self_pow₀ hq (by decide))
  rw [vaughan_split hu z hd]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h₁.trans hdv) (h₂.trans hdv))) h₃).trans ?_)
  exact le_of_eq (by ring)

private lemma log_scale {R : ℕ} (hr : 2 ≤ R) (hl : 100 ≤ log R) :
    1 + log (2 * (↑(R ^ 64) : ℝ) + 1) ≤ log R ^ 2 := by
  have h : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  push_cast
  have he := log_le_log (by positivity : 0 < 2 * (R : ℝ) ^ 64 + 1)
    (by linarith [one_le_pow₀ h (n := 64)] : 2 * (R : ℝ) ^ 64 + 1 ≤ 4 * (R : ℝ) ^ 64)
  rw [log_mul (by norm_num) (by positivity), log_pow] at he
  norm_num at he
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- For each fixed nonzero integer frequency `a` and `1 ≤ d ≤ 3`, let
`P = R^64`. For all sufficiently large natural `R` and all natural
`P^4 ≤ v ≤ P^70`, the von Mangoldt weighted sum of `e(a v / n^d)`
over `P < n ≤ 2P` has norm at most `P / log R`. -/
theorem mangoldt_phase {a : ℤ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ‖∑ n ∈ Ioc (R ^ 64) (2 * R ^ 64), (Λ n : ℂ) * 𝐞 (a * (v : ℝ) / (n : ℝ) ^ d)‖ ≤
        (↑(R ^ 64) : ℝ) / log R := by
  filter_upwards [phase_cancellation ha hd hd', log_pow_le_eventually 20,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100),
    eventually_ge_atTop 2] with R h hq hl hr
  intro v hv hv'
  change 100 ≤ log R at hl
  have hl' : 1 ≤ log R := by linarith
  have hr' : 1 ≤ R := by omega
  have hU : 2 * (log R ^ 10) ^ 2 ≤ (↑(R ^ 8) : ℝ) := by
    rw [← pow_mul, Nat.cast_pow]
    have hr₂ : 2 ≤ (R : ℝ) := by exact_mod_cast hr
    refine (mul_le_mul hr₂ hq (by positivity) (by positivity)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have hu : R ^ 8 ≤ 2 * R ^ 32 :=
    (Nat.pow_le_pow_right hr' (by decide : 8 ≤ 32)).trans (by omega)
  have hs : (R ^ 8) ^ 2 ≤ 2 * R ^ 32 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hr' (by decide : 8 * 2 ≤ 32)).trans (by omega)
  have e := weighted_bound (P := R ^ 64) (M := R ^ 32) (one_le_pow₀ hr')
    (by rw [← pow_mul]) (Nat.pow_le_pow_right hr' (by decide)) hu hs
    (one_le_pow₀ hl') (log_scale hr hl) (one_le_pow₀ hl') hU (h v hv hv') (by simp)
  refine e.trans ?_
  have hl₀ : 0 < log R := by linarith
  field_simp
  nlinarith [le_self_pow₀ hl' (by decide : (3 : ℕ) ≠ 0)]

end MathlibExt.NumberTheory.SquarefreeBinomial
