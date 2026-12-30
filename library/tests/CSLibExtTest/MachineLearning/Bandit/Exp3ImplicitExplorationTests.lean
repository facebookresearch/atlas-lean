/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3ImplicitExploration

/-!
# Tests for Exp3 with implicit exploration

* For `k ≥ 1`, losses in `[0, 1]` and graphs with all loops fixed in advance, `η > 0` and `γ ≥ 0`,
  the recursive estimates `ixL`, their exponential weights and `ixPolicy` realize the first
  algorithm. For bandit feedback, `γ > 0` and `δ > 0` they also realize the second.
* The estimates read the table only at the losses revealed by the arms played (`ixL_congr`).
* Exact values: in the first round the weights are uniform, and with two arms, bandit feedback and
  `γ = 1/2`, playing the first arm in the first round gives the estimates `(y₀(0), 0)`.
* Special cases of the first theorem: full information (`m = 1`) gives the regret bound
  `log k / η + (η/2 + γ) n`, and bandit feedback (`m = k`) gives `log k / η + (η/2 + γ) n k`.
* The second theorem applies to the policy with bandit feedback.
-/

open Finset Cslib.MachineLearning.Bandit.Adversarial
  Cslib.MachineLearning.Bandit.Adversarial.Exp3ImplicitExploration

namespace CSLibExtTest.MachineLearning.Bandit.Exp3ImplicitExploration

variable {k : ℕ}

/-- The exponential weights of a vector. -/
noncomputable def softmax (η : ℝ) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (-η * v i) / ∑ j, Real.exp (-η * v j)

/-- The cumulative estimates of Exp3 with implicit exploration for the graphs `G`. -/
noncomputable def ixL (η γ : ℝ) (G : ℕ → Fin k → Fin k → Bool) (y : ℕ → Fin k → ℝ) :
    (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ
  | 0, _ => fun _ => 0
  | t + 1, a => fun i => ixL η γ G y t (Fin.init a) i +
      if G t (a (Fin.last t)) i then
        y t i / ((∑ j, if G t j i then softmax η (ixL η γ G y t (Fin.init a)) j else 0) + γ)
      else 0

theorem softmax_pos [NeZero k] (η : ℝ) (v : Fin k → ℝ) (i : Fin k) : 0 < softmax η v i :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

theorem sum_softmax [NeZero k] (η : ℝ) (v : Fin k → ℝ) : ∑ i, softmax η v i = 1 := by
  simp only [softmax, ← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

/-- The policy that plays the exponential weights of the estimates after the arms played. -/
noncomputable def ixPolicy [NeZero k] (η γ : ℝ) (G : ℕ → Fin k → Fin k → Bool)
    (y : ℕ → Fin k → ℝ) : Policy k := fun t h =>
  PMF.ofFintype (fun i => ENNReal.ofReal (softmax η (ixL η γ G y t fun s => (h s).1) i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (softmax_pos η _ i).le, sum_softmax,
      ENNReal.ofReal_one])

theorem ixPolicy_apply [NeZero k] (η γ : ℝ) (G : ℕ → Fin k → Fin k → Bool) (y : ℕ → Fin k → ℝ)
    (t : ℕ) (h : Fin t → Fin k × ℝ) (i : Fin k) :
    ixPolicy η γ G y t h i = ENNReal.ofReal (softmax η (ixL η γ G y t fun s => (h s).1) i) :=
  PMF.ofFintype_apply _ _

/-- The estimates read the table only at the losses revealed by the arms played: two tables that
agree there give the same estimates. -/
theorem ixL_congr (η γ : ℝ) (G : ℕ → Fin k → Fin k → Bool) (y y' : ℕ → Fin k → ℝ) :
    ∀ (t : ℕ) (a : Fin t → Fin k), (∀ (s : Fin t) i, G s (a s) i = true → y s i = y' s i) →
      ixL η γ G y t a = ixL η γ G y' t a
  | 0, _, _ => rfl
  | t + 1, a, h => by
    have ih := ixL_congr η γ G y y' t (Fin.init a) fun s i hs => h (Fin.castSucc s) i hs
    funext i
    simp only [ixL, ih]
    split_ifs with hG
    · have hy := h (Fin.last t) i hG
      rw [Fin.val_last] at hy
      rw [hy]
    · rfl

/-- In the first round the weights are uniform. -/
example [NeZero k] (η γ : ℝ) (G : ℕ → Fin k → Fin k → Bool) (y : ℕ → Fin k → ℝ)
    (b : Fin 0 → Fin k) (i : Fin k) : softmax η (ixL η γ G y 0 b) i = 1 / k := by
  simp [softmax, ixL]

/-- With two arms, bandit feedback and `γ = 1/2`, playing the first arm in the first round gives
the estimates `(y₀(0), 0)`. -/
example (η : ℝ) (y : ℕ → Fin 2 → ℝ) :
    ixL η (1 / 2) (fun _ j i => decide (j = i)) y 1 (fun _ => 0) = ![y 0 0, 0] := by
  funext i
  fin_cases i
  · simp [ixL, softmax]
    norm_num
  · simp [ixL]

/-- **Full information.** For `k ≥ 1`, fixed losses in `[0, 1]`, `η > 0`, `γ ≥ 0` and full
information, the expected regret is at most `log k / η + (η/2 + γ) n`. -/
example [NeZero k] {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ) {y : ℕ → Fin k → ℝ}
    (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (i : Fin k) :
    (actionLaw (ixPolicy η γ (fun _ _ _ => true) y) (fun t : Fin n => y t)).expect
        (fun a => ∑ t : Fin n, y t (a t)) - ∑ t : Fin n, y t i ≤
      Real.log k / η + (η / 2 + γ) * n := by
  have h := ((exp3ix_side_observations hη hγ (G := fun _ _ _ => true) (fun _ _ => rfl) hy
    (L := ixL η γ (fun _ _ _ => true) y) (p := fun t a => softmax η (ixL η γ _ y t a))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (ixPolicy_apply η γ _ y) n).2.1) 1
    (fun _ _ => 0) (fun _ _ _ _ => rfl) i
  simpa using h

/-- **Bandit feedback.** For `k ≥ 1`, fixed losses in `[0, 1]`, `η > 0`, `γ ≥ 0` and bandit
feedback, the expected regret is at most `log k / η + (η/2 + γ) n k`. -/
example [NeZero k] {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ) {y : ℕ → Fin k → ℝ}
    (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (i : Fin k) :
    (actionLaw (ixPolicy η γ (fun _ j i => decide (j = i)) y) (fun t : Fin n => y t)).expect
        (fun a => ∑ t : Fin n, y t (a t)) - ∑ t : Fin n, y t i ≤
      Real.log k / η + (η / 2 + γ) * (n * k) :=
  ((exp3ix_side_observations hη hγ (G := fun _ j i => decide (j = i)) (fun _ _ => by simp) hy
    (L := ixL η γ (fun _ j i => decide (j = i)) y) (p := fun t a => softmax η (ixL η γ _ y t a))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (ixPolicy_apply η γ _ y) n).2.1) k
    (fun _ i => i) (fun _ i j h => by simp [h]) i

/-- The second theorem applies to the policy with bandit feedback. -/
example [NeZero k] {η γ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hδ : 0 < δ) {y : ℕ → Fin k → ℝ}
    (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (actionLaw (ixPolicy η γ (fun _ j i => decide (j = i)) y) (fun t : Fin n => y t)).toOuterMeasure
      {a | ∃ i, Real.log k / η + Real.log (2 * k / δ) / (2 * γ) +
          (η / 2 + γ) * (k * n + Real.log (2 / δ) / (2 * γ)) <
        ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i} ≤ ENNReal.ofReal δ := by
  refine (exp3ix_high_probability hη hγ hδ hy (L := ixL η γ (fun _ j i => decide (j = i)) y)
    (p := fun t a => softmax η (ixL η γ _ y t a)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun t a i => ?_) (ixPolicy_apply η γ _ y) n).1
  simp only [ixL, decide_eq_true_eq, sum_ite_eq', mem_univ, ↓reduceIte]

end CSLibExtTest.MachineLearning.Bandit.Exp3ImplicitExploration
