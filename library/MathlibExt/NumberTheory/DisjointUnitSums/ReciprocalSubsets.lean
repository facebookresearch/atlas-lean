/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.SignedReciprocals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.SmallModularInversesSums
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct sums of inverses of small primes

Fix `r ≥ 1` and `δ > 0` with `δr = 4/9`. For large primes `p`, take a set
of at least `cost r · (p^δ)^(9/10)` primes at most `p^δ`. The sums modulo
`p` of inverses on its `r`-element subsets are distinct by `seed_inj`.
Their count exceeds one and satisfies the two power inequalities of
`tripleDifference_cover`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset Real Filter SmallModularInversesSumsErdosProblem1180Wanted

/-- The real number `r! + r` used in the lower bound for the size of the prime set. -/
def cost (r : ℕ) : ℝ := r.factorial + (r : ℝ)

/-- For every natural number `r`, the real number `r! + r` is positive. -/
theorem cost_pos (r : ℕ) : 0 < cost r := by
  have := Nat.factorial_pos r
  unfold cost
  positivity

/-- If `r ≥ 1`, `a ≥ 1` and `(r! + r) a ≤ n`, then `n.choose r ≥ a^r`,
by `Nat.pow_le_choose` and the lower bound on `n + 1 - r`. -/
theorem choose_lower {n r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 1 ≤ a)
    (hn : cost r * a ≤ n) : a ^ r ≤ (n.choose r : ℝ) := by
  have hp : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hn' : (r : ℝ) + r.factorial * a ≤ n := by
    unfold cost at hn
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r)]
  have h : (r.factorial : ℝ) * a ≤ ((n + 1 - r : ℕ) : ℝ) := by
    have h' : (r : ℝ) ≤ n := by nlinarith
    have : r ≤ n := by exact_mod_cast h'
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  refine le_trans ?_ (Nat.pow_le_choose r n)
  rw [le_div_iff₀' (by linarith : (0 : ℝ) < r.factorial)]
  calc
    _ ≤ (r.factorial : ℝ) ^ r * a ^ r := by
      gcongr
      exact le_self_pow₀ hp (by omega)
    _ ≤ _ := by rw [← mul_pow]; gcongr

private theorem seeds_card {p H r : ℕ} [Fact p.Prime] (hH : 0 < H) (hHp : H < p)
    (hlift : r * H ^ (2 * r - 1) < p) {P : Finset ℕ} (hP : P ⊆ H.primesLE) :
    (seeds p r P).card = P.card.choose r := by
  have hi := (seed_inj hH hHp hlift).mono (coe_subset.mpr (powersetCard_mono hP))
  rw [seeds, card_image_of_injOn hi, card_powersetCard]

/-- Fix a natural number `r ≥ 1` and a real `δ > 0` with `δr = 4/9`. For all sufficiently large
primes `p`, let `P` be any set of at least `(r! + r) (p^δ)^(9/10)` primes at most `p^δ`. The
number `b` of distinct sums modulo `p` of inverses on the `r`-element subsets of `P` satisfies
`1 < b`, `2 b² ≤ p`, and `16 p³ < b⁸`. -/
theorem seed_bounds {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hd : 0 < δ)
    (he : δ * r = 4 / 9) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ P : Finset ℕ, P ⊆ ⌊(p : ℝ) ^ δ⌋₊.primesLE →
      cost r * ((p : ℝ) ^ δ) ^ ((9 : ℝ) / 10) ≤ P.card →
      1 < (seeds p r P).card ∧ 2 * (seeds p r P).card ^ 2 ≤ p ∧
      16 * p ^ 3 < (seeds p r P).card ^ 8 := by
  have hd' : δ < 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (absorb (a := 8 / 9) (b := 1) (by norm_num) (r + 2)),
    tendsto_natCast_atTop_atTop.eventually (absorb (a := 3) (b := 16 / 5) (by norm_num) 16),
    eventually_gt_atTop 1] with p hu hl hp
  intro inst P hP hc
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  let X := (p : ℝ) ^ δ
  have hX : 1 < X := one_lt_rpow hp' hd
  have hH : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX.le
  have hHp : ⌊X⌋₊ < p := (Nat.floor_lt (by linarith : 0 ≤ X)).mpr
    ((rpow_lt_rpow_of_exponent_lt hp' hd').trans_eq (rpow_one _))
  have ht : X ^ (2 * r) = (p : ℝ) ^ ((8 : ℝ) / 9) := by
    unfold X
    rw [← rpow_mul_natCast h0.le]
    push_cast
    rw [show δ * (2 * r) = 8 / 9 by linarith]
  rw [rpow_one, ← ht] at hu
  have hL : r * ⌊X⌋₊ ^ (2 * r - 1) < p := by
    have h1 : (r : ℝ) * (⌊X⌋₊ : ℝ) ^ (2 * r - 1) < p := by
      refine lt_of_le_of_lt ?_ hu
      have hx := Nat.floor_le (by linarith : 0 ≤ X)
      have h1 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hH
      gcongr
      · linarith
      exact (pow_le_pow_right₀ h1 (Nat.sub_le _ _)).trans (pow_le_pow_left₀ (by positivity) hx _)
    exact_mod_cast h1
  rw [seeds_card hH hHp hL hP]
  have hbig : (p : ℝ) ^ ((2 : ℝ) / 5) ≤ (P.card.choose r : ℝ) := by
    have h := choose_lower hr (one_lt_rpow hX (show (0 : ℝ) < 9 / 10 by norm_num)).le hc
    unfold X at h
    rw [← rpow_mul h0.le, ← rpow_mul_natCast h0.le,
      show δ * (9 / 10) * r = 2 / 5 by linarith] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (one_lt_rpow hp' (by norm_num : (0 : ℝ) < 2 / 5)).trans_le hbig
  · have hcard : P.card ≤ ⌊X⌋₊ := by
      simpa using card_le_card (show P ⊆ Icc 1 ⌊X⌋₊ from fun n hn =>
        mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (hP hn)).2.pos, (Nat.mem_primesLE.mp (hP hn)).1⟩)
    have hsmall : (P.card.choose r : ℝ) ≤ X ^ r := by
      refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_floor_iff (by linarith : 0 ≤ X) |>.mp hcard) _
    have h : 2 * (P.card.choose r : ℝ) ^ 2 ≤ p := by
      rw [mul_comm 2 r, pow_mul] at hu
      refine le_trans ?_ hu.le
      gcongr
      linarith
    exact_mod_cast h
  · rw [show (16 : ℝ) / 5 = 2 / 5 * (↑(8 : ℕ) : ℝ) by norm_num,
      rpow_mul_natCast h0.le, show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, rpow_natCast] at hl
    exact_mod_cast hl.trans_le (pow_le_pow_left₀ (by positivity) hbig 8)

end MathlibExt.NumberTheory.DisjointUnitSums
