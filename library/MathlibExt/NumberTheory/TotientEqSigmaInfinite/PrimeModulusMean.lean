/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PsiCharMean
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ResidueClassCharacterSums
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ThetaBounds

/-!
# Prime moduli with few primes `p ≡ -1`

Call a prime `r` scarce for a natural number `W ≥ 2` if fewer than `3 W / (4 log (r W))` primes
`p ≤ r W` satisfy `p ≡ -1 (mod r)`. For natural numbers `R ≥ 1` and `W ≥ 2` with
`θ(R W) ≥ (15 / 16) R W`, `block_scarce_mass` bounds the sum of `1 / r` over scarce primes
in `(R, 9 R / 8]`. For natural `d ≥ 1`, real `δ > 0` and sufficiently large natural `H`,
`scarce_mass_bound` bounds this sum over `(H^δ, H^d]` with `W = H^d H`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset Real Filter

/-- For `k : ℕ`, `c > 0` and real `D`, `D (log H) ^ k ≤ H ^ c` for all large natural `H`. -/
private theorem eventually_mul_log_pow_le (k : ℕ) {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, D * log H ^ k ≤ (H : ℝ) ^ c := by
  have ht := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hc).def
    (show (0 : ℝ) < (|D| + 1)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually ht] with n hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log n := log_nonneg hn'
  have hp : 0 < (n : ℝ) ^ c := rpow_pos_of_pos (by linarith) c
  rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl k), Real.norm_of_nonneg hp.le] at h
  have h1 : D * log n ^ k ≤ |D| * log n ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg hl k)
  have h2 : |D| * log n ^ k ≤ |D| * ((|D| + 1)⁻¹ * (n : ℝ) ^ c) :=
    mul_le_mul_of_nonneg_left h (abs_nonneg D)
  have h3 : |D| * ((|D| + 1)⁻¹ * (n : ℝ) ^ c) ≤ (n : ℝ) ^ c := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_left hp.le
      ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg D]))
  linarith

private lemma blk_a2 {R W : ℕ} (hR0 : (0 : ℝ) < R) (hW0 : (0 : ℝ) < W) :
    ((2 * R : ℕ) : ℝ) ^ (9 / 8 : ℝ) * ((R * W : ℕ) : ℝ) ^ (7 / 8 : ℝ) /
      (((R * W : ℕ) : ℝ) * R) ≤ 4 * (W : ℝ) ^ (-(1 / 8) : ℝ) := by
  have hQe : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  rw [hQe, Nat.cast_mul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le, mul_rpow hR0.le hW0.le]
  have e1 : (R : ℝ) ^ (9 / 8 : ℝ) * (R : ℝ) ^ (7 / 8 : ℝ) = R * R := by
    rw [← rpow_add hR0]; norm_num; ring
  have e2 : (W : ℝ) ^ (7 / 8 : ℝ) = W * (W : ℝ) ^ (-(1 / 8) : ℝ) := by
    rw [show (7 / 8 : ℝ) = 1 + (-(1 / 8)) by norm_num, rpow_add hW0, rpow_one]
  have e3 : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 4 := by
    have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (9 / 8 : ℝ) ≤ 2 by norm_num)
    rw [rpow_two] at this; norm_num at this; exact this
  have e4 : (2 : ℝ) ^ (9 / 8 : ℝ) * (R : ℝ) ^ (9 / 8 : ℝ) *
      ((R : ℝ) ^ (7 / 8 : ℝ) * (W : ℝ) ^ (7 / 8 : ℝ)) / ((R : ℝ) * W * R) =
      (2 : ℝ) ^ (9 / 8 : ℝ) * (W : ℝ) ^ (-(1 / 8) : ℝ) := by
    rw [show (2 : ℝ) ^ (9 / 8 : ℝ) * (R : ℝ) ^ (9 / 8 : ℝ) *
      ((R : ℝ) ^ (7 / 8 : ℝ) * (W : ℝ) ^ (7 / 8 : ℝ)) = (2 : ℝ) ^ (9 / 8 : ℝ) *
      ((R : ℝ) ^ (9 / 8 : ℝ) * (R : ℝ) ^ (7 / 8 : ℝ)) * (W : ℝ) ^ (7 / 8 : ℝ) by ring, e1, e2]
    field_simp
  rw [e4]
  exact mul_le_mul_of_nonneg_right e3 (by positivity)

private lemma blk_a3 {R W : ℕ} (hR0 : (0 : ℝ) < R) (hW0 : (0 : ℝ) < W) :
    ((2 * R : ℕ) : ℝ) ^ 2 * Real.sqrt ((R * W : ℕ) : ℝ) / (((R * W : ℕ) : ℝ) * R) =
      4 * ((R : ℝ) / W) ^ (1 / 2 : ℝ) := by
  have hQe : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  rw [hQe, Nat.cast_mul, Real.sqrt_mul hR0.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hR0.le]
  have hsW := Real.mul_self_sqrt hW0.le
  have hsWp : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW0
  generalize Real.sqrt (W : ℝ) = t at hsW hsWp ⊢
  rw [← hsW]
  field_simp
  ring

private lemma blk_a4 {R W : ℕ} (hR : 1 ≤ R) (hW : 1 ≤ W) :
    (2 * (R : ℝ) + 1) / (((R * W : ℕ) : ℝ) * R) ≤ 3 * ((R : ℝ) / W) ^ (1 / 2 : ℝ) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hW0 : (0 : ℝ) < W := by linarith
  have h1 : (2 * (R : ℝ) + 1) / (((R * W : ℕ) : ℝ) * R) ≤ 3 / W := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hW0]
    have h0 : 2 * (R : ℝ) + 1 ≤ 3 * (R * R) := by nlinarith
    calc (2 * (R : ℝ) + 1) * W ≤ 3 * (R * R) * W := mul_le_mul_of_nonneg_right h0 hW0.le
      _ = 3 * (R * W * R) := by ring
  have h2 : (W : ℝ)⁻¹ ≤ ((R : ℝ) / W) ^ (1 / 2 : ℝ) := by
    have hw1 : (W : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW1
    have hw0 : 0 < (W : ℝ)⁻¹ := by positivity
    calc (W : ℝ)⁻¹ = (W : ℝ)⁻¹ ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (W : ℝ)⁻¹ ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num)
      _ ≤ ((R : ℝ) / W) ^ (1 / 2 : ℝ) := by
        apply rpow_le_rpow hw0.le _ (by norm_num)
        rw [div_eq_mul_inv]; nlinarith
  calc _ ≤ 3 / (W : ℝ) := h1
    _ = 3 * (W : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ 3 * ((R : ℝ) / W) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)

private lemma blk_log {L : ℝ} (hL : 1 / 2 ≤ L) (k : ℕ) :
    L ^ k ≤ 2 ^ (k + 1) * L ^ (k + 1) ∧ L ≤ 2 ^ (k + 1) * L ^ (k + 1) := by
  have hL0 : 0 ≤ L := by linarith
  have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have h1 : L ^ k ≤ 2 * L ^ (k + 1) := by
      rw [pow_succ]
      have := pow_nonneg hL0 k
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hL0 _))
  · have h1 : ((1 : ℝ) / 2) ^ k ≤ L ^ k := pow_le_pow_left₀ (by norm_num) hL k
    have h2k : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc L ≤ 2 * L * ((2 : ℝ) ^ k * (1 / 2) ^ k) := by rw [h2k]; linarith
      _ ≤ 2 * L * ((2 : ℝ) ^ k * L ^ k) := by gcongr
      _ = 2 ^ (k + 1) * L ^ (k + 1) := by ring

/-- Mass of the scarce primes of one block `(R, 9 R / 8]`: there are `C > 0` and a natural `k`
such that, for natural numbers `R ≥ 1` and `W ≥ 2` with `θ(R W) ≥ (15 / 16) R W`, every finite
set `E` of primes `r ∈ (R, 9 R / 8]` with fewer than `(3 / 4) (r W) / (r log (r W))` primes
`p ≤ r W`, `p ≡ -1 (mod r)`, has
`∑_{r ∈ E} 1 / r ≤ C (R⁻¹ + W^{-1/8} + (R / W)^{1/2}) (log (R W))^k`. -/
private theorem block_scarce_mass : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ R W : ℕ, 1 ≤ R → 2 ≤ W →
    (15 / 16 : ℝ) * (R * W : ℕ) ≤ ∑ p ∈ (range (R * W + 1)).filter Nat.Prime, log p →
    ∀ E : Finset ℕ, (∀ r ∈ E, r.Prime ∧ R < r ∧ 8 * r ≤ 9 * R ∧
      (((range (r * W + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card : ℝ) *
        log ((r * W : ℕ) : ℝ) / ((r * W : ℕ) : ℝ) < (3 / 4 : ℝ) / r) →
    ∑ r ∈ E, (r : ℝ)⁻¹ ≤
      C * ((R : ℝ)⁻¹ + (W : ℝ) ^ (-(1 / 8) : ℝ) + ((R : ℝ) / W) ^ (1 / 2 : ℝ)) *
        log ((R * W : ℕ) : ℝ) ^ k := by
  obtain ⟨C, hC, k, hmv⟩ := thetaChar_mean_value
  refine ⟨32 / 3 * (9 * C + 3) * 2 ^ (k + 1), by positivity, k + 1, ?_⟩
  intro R W hR hW hθ E hE
  classical
  have hX2 : 2 ≤ R * W := by nlinarith
  have hQX : 2 * R ≤ R * W := by nlinarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hX0 : (0 : ℝ) < ((R * W : ℕ) : ℝ) := by exact_mod_cast (show 0 < R * W by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlogX : log 2 ≤ log ((R * W : ℕ) : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hS0 : ∀ r : ℕ, 0 ≤
      ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
      ‖∑ p ∈ (range (R * W + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖ :=
    fun r => sum_nonneg fun _ _ => norm_nonneg _
  have hper : ∀ r ∈ E, (r : ℝ)⁻¹ ≤ 32 / 3 / (((R * W : ℕ) : ℝ) * R) *
      ((∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
        ‖∑ p ∈ (range (R * W + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖) +
          log r) := by
    intro r hr
    obtain ⟨hp, hRr, h9, hs⟩ := hE r hr
    have hgap := scarce_theta_gap hp hRr h9 hθ hs
    have hcl := thetaClass_sub_le r (R * W) hp
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hp.pos
    have hRr' : (R : ℝ) ≤ (r : ℝ) - 1 := by
      have : (R : ℝ) + 1 ≤ r := by exact_mod_cast hRr
      linarith
    have hlr : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
    have h3 := (hgap.trans hcl).trans (mul_le_mul_of_nonneg_right (inv_anti₀ hR0 hRr')
      (add_nonneg (hS0 r) hlr))
    have he : (r : ℝ)⁻¹ = (3 / 32 * ((R * W : ℕ) : ℝ) / r) * (32 / 3 / ((R * W : ℕ) : ℝ)) := by
      field_simp
    rw [he]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hEsub : E ⊆ (range (2 * R + 1)).filter Nat.Prime := by
    intro r hr
    obtain ⟨hp, hRr, h9, -⟩ := hE r hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  have hlogE : ∑ r ∈ E, log (r : ℝ) ≤ (2 * R + 1) * log ((R * W : ℕ) : ℝ) := by
    calc ∑ r ∈ E, log (r : ℝ) ≤ ∑ r ∈ E, log ((R * W : ℕ) : ℝ) := by
          apply sum_le_sum
          intro r hr
          obtain ⟨hp, hRr, h9, -⟩ := hE r hr
          exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (show r ≤ R * W by omega))
      _ = (E.card : ℝ) * log ((R * W : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * R + 1) * log ((R * W : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
          have := card_le_card hEsub
          have h2 := card_filter_le (range (2 * R + 1)) Nat.Prime
          rw [card_range] at h2
          exact_mod_cast this.trans h2
  have hmv' := hmv (2 * R) (R * W) hX2 hQX
  have hsumE := sum_le_sum_of_subset_of_nonneg hEsub (fun r _ _ => hS0 r)
  set L := log ((R * W : ℕ) : ℝ) with hLdef
  have hL : (1 / 2 : ℝ) ≤ L := hlog2.trans hlogX
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set A := (R : ℝ)⁻¹ + (W : ℝ) ^ (-(1 / 8) : ℝ) + ((R : ℝ) / W) ^ (1 / 2 : ℝ) with hAdef
  have hA1n : 0 ≤ (R : ℝ)⁻¹ := by positivity
  have hA2n : 0 ≤ (W : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
  have hA3n : 0 ≤ ((R : ℝ) / W) ^ (1 / 2 : ℝ) := by positivity
  have hXe : ((R * W : ℕ) : ℝ) = (R : ℝ) * W := Nat.cast_mul R W
  have hQe : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  have a1 : ((R * W : ℕ) : ℝ) / (((R * W : ℕ) : ℝ) * R) ≤ A := by
    rw [div_mul_cancel_left₀ hX0.ne']; linarith
  have a2 := (blk_a2 (R := R) hR0 hW0).trans (by linarith : 4 * (W : ℝ) ^ (-(1 / 8) : ℝ) ≤ 4 * A)
  have a3 : ((2 * R : ℕ) : ℝ) ^ 2 * Real.sqrt ((R * W : ℕ) : ℝ) / (((R * W : ℕ) : ℝ) * R) ≤
      4 * A := by rw [blk_a3 hR0 hW0]; linarith
  have a4 := (blk_a4 (R := R) (W := W) hR (by omega)).trans
    (by linarith : 3 * ((R : ℝ) / W) ^ (1 / 2 : ℝ) ≤ 3 * A)
  obtain ⟨hLk, hL1⟩ := blk_log hL k
  have hAn : 0 ≤ A := by linarith
  calc ∑ r ∈ E, (r : ℝ)⁻¹
      ≤ ∑ r ∈ E, 32 / 3 / (((R * W : ℕ) : ℝ) * R) *
        ((∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (range (R * W + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖) +
            log r) := sum_le_sum hper
    _ = 32 / 3 / (((R * W : ℕ) : ℝ) * R) *
        ((∑ r ∈ E, ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (range (R * W + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖) +
            ∑ r ∈ E, log (r : ℝ)) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 32 / 3 / (((R * W : ℕ) : ℝ) * R) *
        (C * (((R * W : ℕ) : ℝ) +
          ((2 * R : ℕ) : ℝ) ^ (9 / 8 : ℝ) * ((R * W : ℕ) : ℝ) ^ (7 / 8 : ℝ) +
          ((2 * R : ℕ) : ℝ) ^ 2 * Real.sqrt ((R * W : ℕ) : ℝ)) * L ^ k +
          (2 * R + 1) * L) := by
        gcongr
        exact hsumE.trans hmv'
    _ = 32 / 3 * (C * (((R * W : ℕ) : ℝ) / (((R * W : ℕ) : ℝ) * R) +
          ((2 * R : ℕ) : ℝ) ^ (9 / 8 : ℝ) * ((R * W : ℕ) : ℝ) ^ (7 / 8 : ℝ) /
            (((R * W : ℕ) : ℝ) * R) +
          ((2 * R : ℕ) : ℝ) ^ 2 * Real.sqrt ((R * W : ℕ) : ℝ) / (((R * W : ℕ) : ℝ) * R)) * L ^ k +
          (2 * (R : ℝ) + 1) / (((R * W : ℕ) : ℝ) * R) * L) := by ring
    _ ≤ 32 / 3 * (C * (A + 4 * A + 4 * A) * (2 ^ (k + 1) * L ^ (k + 1)) +
          3 * A * (2 ^ (k + 1) * L ^ (k + 1))) := by
        have b1 := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a1 a2) a3) hC.le)
          hLk (pow_nonneg hL0 k) (by positivity)
        have b2 := mul_le_mul a4 hL1 hL0 (by positivity)
        linarith
    _ = 32 / 3 * (9 * C + 3) * 2 ^ (k + 1) * A * L ^ (k + 1) := by ring

/-- Blocks `(R, 9 R / 8]` covering `(R₀, Y]`: for natural numbers `R₀`, `Y` with `16 ≤ R₀` there
is a set `T` of at most `17 log Y + 2` naturals `R` with `R₀ ≤ R < Y` such that every natural `r`
with `R₀ < r ≤ Y` has some `R ∈ T` with `R < r` and `8 r ≤ 9 R`. -/
private theorem exists_blocks (R₀ Y : ℕ) (h16 : 16 ≤ R₀) :
    ∃ T : Finset ℕ, (T.card : ℝ) ≤ 17 * log Y + 2 ∧ (∀ R ∈ T, R₀ ≤ R ∧ R < Y) ∧
      ∀ r : ℕ, R₀ < r → r ≤ Y → ∃ R ∈ T, R < r ∧ 8 * r ≤ 9 * R := by
  classical
  set f : ℕ → ℕ := fun j => (fun a => 9 * a / 8)^[j] R₀ with hfdef
  have hf0 : f 0 = R₀ := rfl
  have hfs : ∀ j, f (j + 1) = 9 * f j / 8 := fun j => by
    simp only [hfdef]; rw [Function.iterate_succ_apply']
  have hge : ∀ j, R₀ ≤ f j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [hfs]; omega
  have hgrow : ∀ j, R₀ + j ≤ f j := by
    intro j
    induction j with
    | zero => rw [hf0]; omega
    | succ j ih => rw [hfs]; have := hge j; omega
  have hgeom : ∀ j, ((17 : ℝ) / 16) ^ j ≤ f j := by
    intro j
    induction j with
    | zero => rw [hf0, pow_zero]; exact_mod_cast (show 1 ≤ R₀ by omega)
    | succ j ih =>
      have h1 : 17 * f j ≤ 16 * f (j + 1) := by rw [hfs]; have := hge j; omega
      have h1' : (17 : ℝ) * f j ≤ 16 * f (j + 1) := by exact_mod_cast h1
      rw [pow_succ]; nlinarith
  have hlogY : 0 ≤ log (Y : ℝ) := log_natCast_nonneg Y
  refine ⟨((range (⌊17 * log (Y : ℝ)⌋₊ + 1)).image f).filter (· < Y), ?_, ?_, ?_⟩
  · have hc : (((range (⌊17 * log (Y : ℝ)⌋₊ + 1)).image f).filter (· < Y)).card ≤
        ⌊17 * log (Y : ℝ)⌋₊ + 1 :=
      (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    have hc' : ((((range (⌊17 * log (Y : ℝ)⌋₊ + 1)).image f).filter (· < Y)).card : ℝ) ≤
        (⌊17 * log (Y : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    have := Nat.floor_le (show 0 ≤ 17 * log (Y : ℝ) by positivity)
    linarith
  · intro R hR
    obtain ⟨hR', hRY⟩ := mem_filter.mp hR
    obtain ⟨i, -, rfl⟩ := mem_image.mp hR'
    exact ⟨hge i, hRY⟩
  · intro r hr0 hrY
    have hex : ∃ j, r ≤ f j := ⟨r, by have := hgrow r; omega⟩
    have hm := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by
      intro h; rw [h, hf0] at hm; omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hjr : f j < r := by
      by_contra h
      exact Nat.find_min hex (show j < Nat.find hex by omega) (by omega)
    rw [hj, hfs] at hm
    refine ⟨f j, mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_range.mpr ?_, rfl⟩, by omega⟩, hjr,
      by omega⟩
    have hlt : ((17 : ℝ) / 16) ^ j < Y :=
      (hgeom j).trans_lt (by exact_mod_cast (show f j < Y by omega))
    have hpos : (0 : ℝ) < ((17 : ℝ) / 16) ^ j := by positivity
    have hl := log_lt_log hpos hlt
    rw [log_pow] at hl
    have hl17 : (1 / 17 : ℝ) ≤ log (17 / 16) := by
      have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 17 / 16 by norm_num)
      norm_num at this ⊢; linarith
    have hj17 : (j : ℝ) ≤ 17 * log (Y : ℝ) := by
      have : (j : ℝ) * (1 / 17) ≤ j * log (17 / 16) :=
        mul_le_mul_of_nonneg_left hl17 (Nat.cast_nonneg j)
      linarith
    have := Nat.le_floor hj17
    omega

/-- Covering a sum by overlapping blocks: for finite sets `E`, `T` of natural numbers, a decidable
predicate `P` on pairs and a real-valued `f`, if `f ≥ 0` on `E` and every `r ∈ E` has `P R r` for
some `R ∈ T`, then `∑_{r ∈ E} f r ≤ ∑_{R ∈ T} ∑_{r ∈ E, P R r} f r`. -/
private theorem sum_le_sum_blocks (E T : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ R r, Decidable (P R r)]
    (f : ℕ → ℝ) (hf : ∀ r ∈ E, 0 ≤ f r) (hc : ∀ r ∈ E, ∃ R ∈ T, P R r) :
    ∑ r ∈ E, f r ≤ ∑ R ∈ T, ∑ r ∈ E.filter (P R), f r := by
  calc ∑ r ∈ E, f r ≤ ∑ r ∈ E, ∑ R ∈ T, if P R r then f r else 0 := by
        apply sum_le_sum
        intro r hr
        obtain ⟨R, hR, hP⟩ := hc r hr
        calc f r = if P R r then f r else 0 := by simp [hP]
          _ ≤ ∑ R ∈ T, if P R r then f r else 0 :=
            single_le_sum (f := fun R => if P R r then f r else 0)
              (fun R _ => by split_ifs <;> [exact hf r hr; exact le_rfl]) hR
    _ = ∑ R ∈ T, ∑ r ∈ E.filter (P R), f r := by
        rw [sum_comm]
        exact sum_congr rfl fun R _ => (sum_filter _ _).symm

/-- Few scarce prime moduli: for natural `d ≥ 1` and real `δ > 0` there is `a > 0` such that,
for all large natural `H`, with `Y = H^d` and `W = Y H`, every finite set `E` of primes
`r ∈ (H^δ, Y]` with fewer than `(3 / 4) (r W) / (r log (r W))` primes `p ≤ r W`, `p ≡ -1 (mod r)`,
has `∑_{r ∈ E} 1 / r ≤ Y^{-2a}`. -/
theorem scarce_mass_bound (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ H : ℕ in atTop, ∀ E : Finset ℕ,
      (∀ r ∈ E, r.Prime ∧ r ≤ H ^ d ∧ (H : ℝ) ^ δ < r ∧
        (((range (r * (H ^ d * H) + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card :
          ℝ) * log ((r * (H ^ d * H) : ℕ) : ℝ) / ((r * (H ^ d * H) : ℕ) : ℝ) < (3 / 4 : ℝ) / r) →
      ∑ r ∈ E, (r : ℝ)⁻¹ ≤ ((H ^ d : ℕ) : ℝ) ^ (-a - a) := by
  obtain ⟨C, hC, k, hb⟩ := block_scarce_mass
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp theta_lower
  set e := min δ (1 / 8) with he
  have he0 : 0 < e := lt_min hδ (by norm_num)
  have hed : e ≤ δ := min_le_left _ _
  have he8 : e ≤ 1 / 8 := min_le_right _ _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨e / (4 * d), by positivity, ?_⟩
  have hlarge : ∀ᶠ H : ℕ in atTop, (32 : ℝ) ≤ (H : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 32)
  filter_upwards [eventually_ge_atTop (max 8 N₀), hlarge,
    eventually_mul_log_pow_le (k + 1) (show 0 < e / 2 by positivity)
      (76 * C * d * (2 * (d : ℝ) + 1) ^ k)] with H hH hHδ hl
  intro E hE
  have hH3 : 8 ≤ H := le_of_max_le_left hH
  have hHN : N₀ ≤ H := le_of_max_le_right hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH0 : (0 : ℝ) < H := by linarith
  have hY1 : 1 ≤ H ^ d := Nat.one_le_pow d H (by omega)
  have hW2 : 2 ≤ H ^ d * H := by nlinarith
  have hR16 : 16 ≤ ⌊(H : ℝ) ^ δ⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨T, hTc, hTR, hTcov⟩ := exists_blocks ⌊(H : ℝ) ^ δ⌋₊ (H ^ d) hR16
  have hcov : ∀ r ∈ E, ∃ R ∈ T, R < r ∧ 8 * r ≤ 9 * R := by
    intro r hr
    obtain ⟨-, hry, hrδ, -⟩ := hE r hr
    exact hTcov r (Nat.floor_lt (by positivity) |>.mpr hrδ) hry
  have h1 := sum_le_sum_blocks E T (fun R r => R < r ∧ 8 * r ≤ 9 * R) (fun r => (r : ℝ)⁻¹)
    (fun r _ => by positivity) hcov
  set B := C * ((⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ + ((H ^ d * H : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) +
    (((H ^ d : ℕ) : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) *
      log ((H ^ d * (H ^ d * H) : ℕ) : ℝ) ^ k with hB
  have hblock : ∀ R ∈ T, ∑ r ∈ E.filter (fun r => R < r ∧ 8 * r ≤ 9 * R), (r : ℝ)⁻¹ ≤ B := by
    intro R hR
    obtain ⟨hR0R, hRY⟩ := hTR R hR
    have hRW : N₀ ≤ R * (H ^ d * H) := hHN.trans (by nlinarith)
    refine (hb R (H ^ d * H) (by omega) hW2 (hN₀ _ hRW) _ ?_).trans ?_
    · intro r hr
      obtain ⟨hrE, hRr, h9⟩ := mem_filter.mp hr
      obtain ⟨hp, -, -, hs⟩ := hE r hrE
      exact ⟨hp, hRr, h9, hs⟩
    · have hR0 : (0 : ℝ) < (⌊(H : ℝ) ^ δ⌋₊ : ℝ) := by
        exact_mod_cast (show 0 < ⌊(H : ℝ) ^ δ⌋₊ by omega)
      have hRR : (⌊(H : ℝ) ^ δ⌋₊ : ℝ) ≤ R := by exact_mod_cast hR0R
      have hRY' : (R : ℝ) ≤ ((H ^ d : ℕ) : ℝ) := by exact_mod_cast hRY.le
      have hW0 : (0 : ℝ) < ((H ^ d * H : ℕ) : ℝ) := by exact_mod_cast (show 0 < H ^ d * H by omega)
      have hRW0 : (0 : ℝ) < ((R * (H ^ d * H) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (show 0 < R by omega) (show 0 < H ^ d * H by omega)
      have hlog : log ((R * (H ^ d * H) : ℕ) : ℝ) ≤ log ((H ^ d * (H ^ d * H) : ℕ) : ℝ) :=
        log_le_log hRW0 (by exact_mod_cast Nat.mul_le_mul_right _ hRY.le)
      have h1 : (R : ℝ)⁻¹ ≤ (⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ := inv_anti₀ hR0 hRR
      have h2 : ((R : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤
          (((H ^ d : ℕ) : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hRY' hW0.le) (by norm_num)
      have h3 : log ((R * (H ^ d * H) : ℕ) : ℝ) ^ k ≤ log ((H ^ d * (H ^ d * H) : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (log_natCast_nonneg _) hlog k
      rw [hB]
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) h3
        (pow_nonneg (log_natCast_nonneg _) k) (by positivity)
  have hB0 : 0 ≤ B := by positivity
  calc ∑ r ∈ E, (r : ℝ)⁻¹ ≤ _ := h1
    _ ≤ ∑ R ∈ T, B := sum_le_sum hblock
    _ = T.card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (17 * log ((H ^ d : ℕ) : ℝ) + 2) * B := mul_le_mul_of_nonneg_right hTc hB0
    _ ≤ ((H ^ d : ℕ) : ℝ) ^ (-(e / (4 * d)) - e / (4 * d)) := by
      have hYc : ((H ^ d : ℕ) : ℝ) = (H : ℝ) ^ (d : ℝ) := by rw [Nat.cast_pow, rpow_natCast]
      have hWc : ((H ^ d * H : ℕ) : ℝ) = (H : ℝ) ^ ((d : ℝ) + 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, rpow_add hH0, rpow_natCast, rpow_one]
      have hYWc : ((H ^ d * (H ^ d * H) : ℕ) : ℝ) = (H : ℝ) ^ (2 * (d : ℝ) + 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, show 2 * (d : ℝ) + 1 = d + d + 1 by ring,
          rpow_add hH0, rpow_add hH0, rpow_natCast, rpow_one]; ring
      have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
        have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at this ⊢; linarith
      have hlH : 1 ≤ log (H : ℝ) := by
        have h8 : log (8 : ℝ) ≤ log H := log_le_log (by norm_num) (by exact_mod_cast hH3)
        have : log (8 : ℝ) = 3 * log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
        linarith
      have t1 : (⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ ≤ 2 * (H : ℝ) ^ (-e) := by
        have hf := Nat.sub_one_lt_floor ((H : ℝ) ^ δ)
        have hpos : (0 : ℝ) < (H : ℝ) ^ δ := by positivity
        have hhalf : (H : ℝ) ^ δ / 2 ≤ (⌊(H : ℝ) ^ δ⌋₊ : ℝ) := by linarith
        calc (⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ ≤ ((H : ℝ) ^ δ / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
          _ = 2 * (H : ℝ) ^ (-δ) := by rw [rpow_neg hH0.le]; field_simp
          _ ≤ 2 * (H : ℝ) ^ (-e) := by
            gcongr
      have t2 : ((H ^ d * H : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) ≤ (H : ℝ) ^ (-e) := by
        rw [hWc, ← rpow_mul hH0.le]
        exact rpow_le_rpow_of_exponent_le hH1 (by nlinarith)
      have t3 : (((H ^ d : ℕ) : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (-e) := by
        rw [hYc, hWc, ← rpow_sub hH0, show (d : ℝ) - ((d : ℝ) + 1) = -1 by ring,
          ← rpow_mul hH0.le]
        exact rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have hlogY : log ((H ^ d : ℕ) : ℝ) = d * log H := by rw [Nat.cast_pow, log_pow]
      have hlogYW : log ((H ^ d * (H ^ d * H) : ℕ) : ℝ) = (2 * d + 1) * log H := by
        rw [hYWc, log_rpow hH0]
      have hpe : 0 ≤ (H : ℝ) ^ (-e) := (rpow_pos_of_pos hH0 _).le
      have hlp : 0 ≤ log (H : ℝ) := by linarith
      have hrhs : ((H ^ d : ℕ) : ℝ) ^ (-(e / (4 * d)) - e / (4 * d)) =
          (H : ℝ) ^ (-e) * (H : ℝ) ^ (e / 2) := by
        rw [hYc, ← rpow_mul hH0.le, ← rpow_add hH0]
        congr 1
        field_simp
        ring
      rw [hrhs, hB, hlogY, hlogYW]
      have hbr : (⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ + ((H ^ d * H : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) +
          (((H ^ d : ℕ) : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ 4 * (H : ℝ) ^ (-e) := by
        linarith
      have hc1 : 17 * (d * log (H : ℝ)) + 2 ≤ 19 * d * log H := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have hpk : 0 ≤ ((2 * d + 1) * log (H : ℝ)) ^ k := by positivity
      calc (17 * (d * log (H : ℝ)) + 2) * (C * ((⌊(H : ℝ) ^ δ⌋₊ : ℝ)⁻¹ +
            ((H ^ d * H : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) +
            (((H ^ d : ℕ) : ℝ) / ((H ^ d * H : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) *
            ((2 * d + 1) * log (H : ℝ)) ^ k)
          ≤ (19 * d * log H) * (C * (4 * (H : ℝ) ^ (-e)) * ((2 * d + 1) * log (H : ℝ)) ^ k) := by
            apply mul_le_mul hc1 _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hC.le) hpk
        _ = (H : ℝ) ^ (-e) * (76 * C * d * (2 * (d : ℝ) + 1) ^ k * log (H : ℝ) ^ (k + 1)) := by
            rw [mul_pow]; ring
        _ ≤ (H : ℝ) ^ (-e) * (H : ℝ) ^ (e / 2) := mul_le_mul_of_nonneg_left hl hpe

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
