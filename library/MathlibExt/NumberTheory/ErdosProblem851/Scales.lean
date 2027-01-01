/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.DyadicBlocks
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Cutoffs valid for every sufficiently large counting interval -/

namespace MathlibExt.NumberTheory.Brun

open Filter

/-- **Bracketing all interval lengths.** If $R\ge1$ and $N\ge Z_{j_0}^R$, where
$Z_j=2^{2^j}$, then some $j\ge j_0$ satisfies $Z_j^R\le N< Z_j^{2R}$. -/
public theorem exists_cutoff_bracket {R N j₀ : ℕ} (hR : R ≠ 0) (h₀ : cutoff j₀ ^ R ≤ N) :
    ∃ j ≥ j₀, cutoff j ^ R ≤ N ∧ N < cutoff j ^ (2 * R) := by
  have hx : ∃ t : ℕ, N < cutoff (j₀ + t) ^ R := by
    refine ⟨N, ?_⟩
    apply lt_of_lt_of_le _ (Nat.le_self_pow hR _)
    exact (lt_of_le_of_lt (Nat.le_add_left N j₀) Nat.lt_two_pow_self).trans Nat.lt_two_pow_self
  let k := Nat.find hx
  have hk : N < cutoff (j₀ + k) ^ R := Nat.find_spec hx
  have hk0 : k ≠ 0 := by rintro he; simp [he, not_lt_of_ge h₀] at hk
  have hprev := Nat.find_min hx (m := k - 1) (show k - 1 < k by omega)
  refine ⟨j₀ + (k - 1), by omega, le_of_not_gt hprev, ?_⟩
  have he : j₀ + k = (j₀ + (k - 1)) + 1 := by omega
  simpa only [he, cutoff, pow_succ (2 : ℕ) (j₀ + (k - 1)), pow_mul] using hk

/-- **Absorption of the total sieve error.** Fix natural numbers $D,s$. For every $\eta>0$ and
all sufficiently large $j$, simultaneously for every $N\ge Z_j^{D+1}$,
$(2j+1)(s2^j+1)^2 Z_j^D\le\eta N$, where $Z_j=2^{2^j}$. -/
public theorem eventually_error_budget (D s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, cutoff j ^ (D + 1) ≤ N →
      (2 * (j : ℝ) + 1) * ((s : ℝ) * 2 ^ j + 1) ^ 2 * (cutoff j : ℝ) ^ D ≤ η * N := by
  let C := 3 * ((s : ℝ) + 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : 1 < (2 : ℝ))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  filter_upwards [ht.eventually_lt_const (div_pos hη hC)] with j hj
  intro N hN
  let a := (2 : ℝ) ^ j
  have ha : (1 : ℝ) ≤ a := one_le_pow₀ (by norm_num)
  have hj' : (j : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hZ : 0 < (cutoff j : ℝ) := by dsimp [cutoff]; positivity
  change ((↑(2 ^ j : ℕ) : ℝ) ^ 3 / 2 ^ (2 ^ j : ℕ)) < η / C at hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  have hsmall : a ^ 3 / (cutoff j : ℝ) < η / C := by
    simpa only [a, cutoff, Nat.cast_pow, Nat.cast_ofNat] using hj
  have hcore := (div_lt_div_iff₀ hZ hC).mp hsmall
  have hs : (s : ℝ) * a + 1 ≤ ((s : ℝ) + 1) * a := by linarith
  have hb : 2 * (j : ℝ) + 1 ≤ 3 * a := by linarith
  calc
    _ ≤ (3 * a) * (((s : ℝ) + 1) * a) ^ 2 * (cutoff j : ℝ) ^ D := by gcongr
    _ = (a ^ 3 * C) * (cutoff j : ℝ) ^ D := by dsimp [C]; ring
    _ ≤ (η * cutoff j) * (cutoff j : ℝ) ^ D := mul_le_mul_of_nonneg_right hcore.le (by positivity)
    _ = η * ((cutoff j ^ (D + 1) : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hη.le

/-- **Exponent for the counting scale.** For sieve parameter $b$ and shift multiplier $s$,
take $R=1+\max(8(b+2),s+1)$. -/
@[expose] public def scalePower (b s : ℕ) := max (8 * (b + 2)) (s + 1) + 1

/-- **Simultaneous choice of sieve and shift scales.** Fix $b,s$ and $\eta>0$. At every
sufficiently large $N$, choose $Z=2^{2^j}$ with $N<Z^{2R}$, $R=1+\max(8(b+2),s+1)$.
For $L=s2^j$ and $E=Z^{8(b+2)}$, each of $L(2j+1)E$, $(L+L^2)E$, $2^L$ and $LZ$ is at
most $\eta N$. -/
public theorem eventually_scales (b s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, N < cutoff j ^ (2 * scalePower b s) ∧
      let L := s * 2 ^ j
      let E := (cutoff j : ℝ) ^ (8 * (b + 2))
      (L : ℝ) * (2 * j + 1) * E ≤ η * N ∧ (L + (L : ℝ) ^ 2) * E ≤ η * N ∧
        (2 : ℝ) ^ L ≤ η * N ∧ (L : ℝ) * cutoff j ≤ η * N := by
  let D := max (8 * (b + 2)) (s + 1)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (eventually_error_budget D s hη)
  filter_upwards [eventually_ge_atTop (cutoff j₀ ^ scalePower b s)] with N hN
  obtain ⟨j, hj, hlo, hhi⟩ := exists_cutoff_bracket (by simp [scalePower]) hN
  refine ⟨j, hhi, ?_⟩
  let L := s * 2 ^ j
  let Z : ℝ := cutoff j
  have hZ : 1 ≤ Z := by dsimp [Z, cutoff]; push_cast; exact one_le_pow₀ (by norm_num)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hL' : ((L : ℕ) : ℝ) = s * (2 : ℝ) ^ j := by simp [L]
  have hfac : 1 ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hbig := hj₀ j hj N hlo
  rw [← hL'] at hbig
  let E := Z ^ (8 * (b + 2))
  have he : E ≤ Z ^ D := pow_right_mono₀ hZ (le_max_left ..)
  have hzD : Z ≤ Z ^ D := by
    calc Z = Z ^ 1 := (pow_one _).symm
         _ ≤ _ := pow_right_mono₀ hZ (by dsimp [D]; omega)
  have hpow : (2 : ℝ) ^ L ≤ Z ^ D := by
    have hh : (2 : ℝ) ^ L = Z ^ s := by simp [Z, cutoff, L, ← pow_mul, Nat.mul_comm s]
    rw [hh]; exact pow_right_mono₀ hZ (by dsimp [D]; omega)
  have hsq : (L : ℝ) ≤ (L + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (L : ℝ)]
  have hs : 1 ≤ (2 * (j : ℝ) + 1) * (L + 1 : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hfac
    (one_le_pow₀ (by linarith))
  change (L : ℝ) * (2 * j + 1) * E ≤ _ ∧ (L + (L : ℝ) ^ 2) * E ≤ _ ∧ _ ∧ _
  have hlarge : (L + (L : ℝ) ^ 2) ≤ (2 * (j : ℝ) + 1) * (L + 1 : ℝ) ^ 2 := by
    calc _ ≤ (L + 1 : ℝ) ^ 2 := by nlinarith
         _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hfac
  refine ⟨le_trans ?_ hbig, le_trans ?_ hbig, le_trans hpow (le_trans ?_ hbig), le_trans ?_ hbig⟩
  · rw [mul_comm (L : ℝ)]; gcongr
  · exact mul_le_mul hlarge he (by dsimp [E,Z]; positivity) (by positivity)
  · exact le_mul_of_one_le_left (by dsimp [Z]; positivity) hs
  · exact mul_le_mul (by nlinarith [hlarge, sq_nonneg (L : ℝ)]) hzD (by linarith) (by positivity)

end MathlibExt.NumberTheory.Brun
