/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.BalancedBisection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An absolute count potential with summable relative bisection error
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private noncomputable def fourth (m : ℕ) := Real.sqrt (Real.sqrt m)

private theorem power (m : ℕ) : (fourth m) ^ 4 = m := by
  rw [show (fourth m) ^ 4 = ((fourth m) ^ 2) ^ 2 by ring]
  simp only [fourth, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem growth (m : ℕ) : (fourth (2 * m)) ^ 3 ≤ (7 / 4 : ℝ) * (fourth m) ^ 3 := by
  have base : (fourth 2) ^ 3 ≤ (7 / 4 : ℝ) := by
    by_contra! gt
    have gap := pow_lt_pow_left₀ gt (by norm_num : (0 : ℝ) ≤ 7 / 4) (by decide : 4 ≠ 0)
    rw [show ((fourth 2) ^ 3) ^ 4 = ((fourth 2) ^ 4) ^ 3 by ring, power] at gap
    norm_num at gap
  have mul : fourth (2 * m) = fourth 2 * fourth m := by
    simp only [fourth, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (Real.sqrt_nonneg _)]
  rw [mul, mul_pow]; exact mul_le_mul_of_nonneg_right base (by dsimp [fourth]; positivity)

/-- **A count envelope for halving the nominal scale.** At nominal population $m$, put
$E(m)=\rho m+16\epsilon(\sqrt{\sqrt m})^3$. Above a threshold depending only on
$\epsilon>0$, $E(m)/m\le\rho+\epsilon$. Moreover any counts satisfying $A\le E(2m)$
and $2B\le A+\epsilon(\sqrt{\sqrt{2m}})^3+1$ satisfy $B\le E(m)$. Thus the same envelope
propagates through every halving, with no depth factor. Floor and ceiling population
rounding can be handled separately from the nominal scale.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nested sampling; quantitative bisection drift estimate)][glockKuhnLoOsthus2023]. -/
public theorem summable_bisection_envelope (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, 0 < M ∧
    ∀ m ≥ M, ∀ ρ : ℝ, let E := fun n : ℕ ↦ ρ * n + 16 * ε * (Real.sqrt (Real.sqrt n)) ^ 3
    E m ≤ (ρ + ε) * m ∧ ∀ A B : ℝ, A ≤ E (2 * m) →
      2 * B ≤ A + ε * (Real.sqrt (Real.sqrt (2 * m : ℕ))) ^ 3 + 1 → B ≤ E m := by
  obtain ⟨K, big⟩ := exists_nat_gt (max 16 (1 / ε))
  refine ⟨K ^ 4 + 1, Nat.succ_pos _, ?_⟩
  intro m hm ρ E
  have hk : (K : ℝ) ^ 4 ≤ m := by exact_mod_cast (by omega : K ^ 4 ≤ m)
  have above : (K : ℝ) ≤ fourth m := by
    by_contra! gt
    have gap := pow_lt_pow_left₀ gt (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)
    rw [power] at gap; linarith
  have high := ((le_max_left (16 : ℝ) (1 / ε)).trans big.le).trans above
  have pos : 0 ≤ fourth m := Real.sqrt_nonneg _
  have eps : 1 ≤ ε * fourth m := by
    have h := (div_le_iff₀ he).mp (((le_max_right (16 : ℝ) (1 / ε)).trans big.le).trans above)
    linarith
  have unit : 1 ≤ ε * (fourth m) ^ 3 := by
    have h : fourth m ≤ (fourth m) ^ 3 := by
      nlinarith [mul_nonneg (show 0 ≤ fourth m - 1 by linarith) (sq_nonneg (fourth m)),
        mul_nonneg pos (show 0 ≤ fourth m - 1 by linarith)]
    exact eps.trans (mul_le_mul_of_nonneg_left h he.le)
  constructor
  · have small : 16 * (fourth m) ^ 3 ≤ m := by
      rw [← power m]; nlinarith [mul_nonneg (show 0 ≤ fourth m - 16 by linarith)
        (pow_nonneg pos 3)]
    change ρ * m + 16 * ε * (fourth m) ^ 3 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left small he.le]
  · intro A B ha hb
    change A ≤ ρ * (2 * m : ℕ) + 16 * ε * (fourth (2 * m)) ^ 3 at ha
    change 2 * B ≤ A + ε * (fourth (2 * m)) ^ 3 + 1 at hb
    push_cast at ha
    change B ≤ ρ * m + 16 * ε * (fourth m) ^ 3
    have bound := mul_le_mul_of_nonneg_left (growth m) he.le
    nlinarith

end MathlibExt.Combinatorics.UniversalCycles
