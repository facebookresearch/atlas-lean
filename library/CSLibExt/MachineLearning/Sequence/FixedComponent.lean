/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A finite mixture of independent emissions as a hidden Markov model

A hidden state consists of a component and a clock. The clock advances deterministically,
so the first traversal of its positions is a left-to-right model.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sequence.HiddenMarkov

open HiddenMarkovLaw
open scoped Fin.NatCast

/-- **A fixed component across a block of emissions.** Given a nonempty block length `n+1`,
real initial weights on components and real binary emission weights per component and position,
start at position zero, retain the component on every transition, and advance the position
by one modulo `n+1`. Only the first block is needed for the fixed-length string likelihood.

Sources: Bishop, Pattern Recognition and Machine Learning (2006), §9.3.3, mixture of independent
Bernoulli coordinates; the clock-state HMM realization is derived here. -/
noncomputable def fixedComponent {F : Type*} [DecidableEq F] {n : ℕ} (π : F → ℝ)
    (e : F → Fin (n + 1) → Bool → ℝ) : HMM (F × Fin (n + 1)) Bool ℝ where
  init s := if s.2 = 0 then π s.1 else 0
  trans p q := if p = (q.1, q.2 - 1) then 1 else 0
  emit p := e p.1 p.2

/-- **Stochastic parameters for a fixed-component HMM.** For finitely many components,
nonnegative initial weights totaling one, and nonnegative binary emission rows totaling one at
each of the `n+1` clock positions, the fixed-component HMM is normalized.

Sources: Bishop, Pattern Recognition and Machine Learning (2006), §9.3.3; derived here. -/
theorem normalized_fixedComponent {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} (π : F → ℝ)
    (e : F → Fin (n + 1) → Bool → ℝ) (hπ : ∀ f, 0 ≤ π f) (hπs : ∑ f, π f = 1)
    (he : ∀ f j b, 0 ≤ e f j b) (hes : ∀ f j, ∑ b, e f j b = 1) :
    Normalized (fixedComponent π e) := by
  constructor
  · intro s; by_cases h : s.2 = 0 <;> simp [fixedComponent, h, hπ]
  · simpa [fixedComponent, Fintype.sum_prod_type] using hπs
  · intro p q; by_cases h : p = (q.1, q.2 - 1) <;> simp [fixedComponent, h]
  · rintro ⟨f, i⟩
    have h (q : F × Fin (n + 1)) : ((f, i) = (q.1, q.2 - 1)) ↔ q = (f, i + 1) := by
      rcases q with ⟨u, j⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hi⟩; exact ⟨rfl, by rw [hi, sub_add_cancel]⟩
      · rintro ⟨rfl, rfl⟩; simp
    simp [fixedComponent, h]
  · intro s b; exact he _ _ b
  · intro s; exact hes _ _

private lemma forward_fixedComponent {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (π : F → ℝ) (e : F → Fin (n + 1) → Bool → ℝ) (x : ℕ → Bool) (k : ℕ)
    (f : F) (j : Fin (n + 1)) :
    forward (fixedComponent π e) x k (f, j) = if j = (k : Fin (n + 1)) then
      π f * ∏ i ∈ Finset.range (k + 1), e f (i : Fin (n + 1)) (x i) else 0 := by
  induction k generalizing j with
  | zero => by_cases hj : j = 0 <;> simp [forward, fixedComponent, hj]
  | succ k ih =>
    rw [forward]
    change (∑ p, forward (fixedComponent π e) x k p *
      (if p = (f, j - 1) then 1 else 0)) * e f j (x (k + 1)) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih,
      Nat.cast_succ]
    rw [Finset.prod_range_succ (n := k + 1)]
    by_cases hj : j = (k : Fin (n + 1)) + 1
    · subst j; simp [mul_assoc]
    · have hne : j - 1 ≠ (k : Fin (n + 1)) := fun h => hj (sub_eq_iff_eq_add.mp h)
      simp [hne, hj]

/-- **Likelihood of one full fixed-component block.** For real weights on finitely many
components, arbitrary real binary emission weights at each of `n+1` positions, and a binary
word of that length, the HMM likelihood is the sum over components of the component weight
times the product of the emission weights. This identity does not require stochastic weights.

Sources: Bishop, Pattern Recognition and Machine Learning (2006), §9.3.3; the HMM path-sum
identity for this realization is derived here. -/
theorem likelihood_fixedComponent {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} (π : F → ℝ)
    (e : F → Fin (n + 1) → Bool → ℝ) (x : Fin (n + 1) → Bool) :
    likelihood (fixedComponent π e) (extend n x) n = ∑ f, π f * ∏ j, e f j (x j) := by
  rw [likelihood_eq_sum_forward, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  simp only [forward_fixedComponent, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_range]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  simp [extend, hj]

end Cslib.MachineLearning.Sequence.HiddenMarkov
