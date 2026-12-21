/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Feedback
public import Mathlib.Data.PNat.Basic

/-!
# Exp3.P for oblivious adversarial bandits

Exp3.P uses the same uniform mixing and importance weighting as Exp3, but adds a bonus
to every arm, even those not played. We store scores in the units used by `exp3Prob`, so
score `S` represents weight `exp (γ / k * S)`. The factor `1 / 3` thus enters the score rather
than the mixing parameter. `exp3PWeight_zero` and `exp3PWeight_snoc` recover the initial
weight and multiplicative update in the paper.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed
  Bandit Problem* (§2, pp. 51–52; §6, Figure 3, p. 59)][auer2002nonstochastic].
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ} (T : ℕ+) (α : Set.Ioi (0 : ℝ)) (γ : Set.Ioc (0 : ℝ) 1)

-- The initial score gives every arm the same weight. Each subsequent increment uses only
-- the most recent observed pair and the sampling probabilities before that observation.
@[nolint docBlame]
noncomputable def exp3PScore : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => fun _ ↦ α.val * k / 3 * Real.sqrt ((T : ℕ) / (k : ℝ))
  | t + 1, h =>
    let S := exp3PScore t (Fin.init h)
    let p := exp3Prob γ S
    let q := h (Fin.last t)
    fun j ↦ S j + (importanceEstimate j (fun _ ↦ q.2) p q.1 +
      α.val / (p j * Real.sqrt ((k : ℝ) * (T : ℕ)))) / 3

-- The weight after `t` observations, i.e. at the start of round `t + 1` in the paper.
@[nolint docBlame]
noncomputable def exp3PWeight (t : ℕ) (h : Fin t → Fin k × ℝ) (j : Fin k) : ℝ :=
  Real.exp (γ.val / k * exp3PScore T α γ t h j)

variable [NeZero k]

/-- **Exp3.P** with `k ≥ 1` arms, horizon `T ≥ 1`, `α > 0` and `0 < γ ≤ 1`.
Each arm starts with weight `exp ((αγ / 3) √(T / k))`. After `t` observations, the next
arm is drawn with probabilities `p j = (1 - γ) w j / (∑ i, w i) + γ / k`. When arm `a`
yields reward `r`, multiply each weight `w j` by
`exp (γ / (3k) * (x̂ j + α / (p j * √(kT))))`, where `x̂ a = r / p a` and the other
estimates vanish. Weights stay positive, so each `p j` is at least `γ / k > 0`.
Only the observed arm and reward enter the history.

The source uses rewards in `[0, 1]` and runs for `T` rounds. As a `Policy`, the same rule
is defined on all real reward histories and continues after `T` with unchanged parameters.
Arms are indexed from zero and `t = 0` gives the first draw.

Source: [P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic
Multiarmed Bandit Problem* (§2, pp. 51–52; §6, Figure 3, p. 59)][auer2002nonstochastic]. -/
noncomputable def exp3P : Policy k := fun t h ↦
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (exp3Prob γ (exp3PScore T α γ t h) j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (exp3Prob_pos γ.2.1 γ.2.2 _ j).le,
      sum_exp3Prob, ENNReal.ofReal_one])

theorem exp3P_apply_toReal (t : ℕ) (h : Fin t → Fin k × ℝ) (j : Fin k) :
    (exp3P T α γ t h j).toReal = (1 - γ.val) *
      (exp3PWeight T α γ t h j / ∑ i, exp3PWeight T α γ t h i) + γ.val / k := by
  rw [exp3P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp3Prob_pos γ.2.1 γ.2.2 _ j).le]
  rfl

theorem exp3P_prob_ge (t : ℕ) (h : Fin t → Fin k × ℝ) (j : Fin k) :
    γ.val / k ≤ (exp3P T α γ t h j).toReal := by
  rw [exp3P_apply_toReal]
  exact exp3Prob_ge γ.2.2 (exp3PScore T α γ t h) j

theorem exp3PWeight_zero (h : Fin 0 → Fin k × ℝ) (j : Fin k) :
    exp3PWeight T α γ 0 h j = Real.exp (α.val * γ.val / 3 * Real.sqrt ((T : ℕ) / (k : ℝ))) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [exp3PWeight, exp3PScore]
  congr 1
  field_simp

theorem exp3P_zero_apply_toReal (h : Fin 0 → Fin k × ℝ) (j : Fin k) :
    (exp3P T α γ 0 h j).toReal = 1 / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp only [exp3P_apply_toReal, exp3PWeight_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [Real.exp_ne_zero]
  ring

theorem exp3PWeight_snoc {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) (j : Fin k) :
    let p := fun i ↦ (exp3P T α γ t h i).toReal
    exp3PWeight T α γ (t + 1) (Fin.snoc h q) j = exp3PWeight T α γ t h j *
      Real.exp (γ.val / (3 * k) * (importanceEstimate j (fun _ ↦ q.2) p q.1 +
        α.val / (p j * Real.sqrt ((k : ℝ) * (T : ℕ))))) := by
  have hp : (fun i ↦ (exp3P T α γ t h i).toReal) = exp3Prob γ (exp3PScore T α γ t h) :=
    funext (exp3P_apply_toReal T α γ t h)
  rw [hp]
  simp only [exp3PWeight, exp3PScore, Fin.init_snoc, Fin.snoc_last, ← Real.exp_add]
  congr 1
  ring

end Cslib.MachineLearning.Bandit.Adversarial
