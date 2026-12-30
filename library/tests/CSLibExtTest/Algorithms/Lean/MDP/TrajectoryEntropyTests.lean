/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.TrajectoryEntropy
import Mathlib.Tactic

/-!
# Tests for the policy with the most random trajectories

* Deterministic transitions: `V₀ = H log |A|`, the policy `π*` is uniform, and its trajectories have
  entropy `H log |A|`. This case is Lemma H.4 (p. 57) of D. Tiapkin, D. Belomestny,
  D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault, Y. Tang, M. Valko and P. Ménard,
  *Fast Rates for Maximum Entropy Exploration*, ICML 2023, arXiv:2303.08059 (not read;
  unverified).
* One step and two actions, one with a deterministic outcome and one with a fair coin:
  `V₀ = log 3`, and `π*` plays the second action with probability `2/3`.
-/

open Finset Real
open Cslib.Algorithms.Lean.MarkovDecision.TrajectoryEntropy

namespace CSLibExtTest.Algorithms.Lean.MDP.TrajectoryEntropy

/-! ### Deterministic transitions -/

section Deterministic

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

-- The deterministic transitions to `next h s a`.
private def detP (next : ℕ → S → A → S) (h : ℕ) (s : S) (a : A) (s' : S) : ℝ :=
  if s' = next h s a then 1 else 0

private theorem softValueAux_detP (next : ℕ → S → A → S) :
    ∀ (n h : ℕ) (s : S), softValueAux (detP next) n h s = n * log (Fintype.card A) := by
  intro n
  induction n with
  | zero => intro h s; simp [softValueAux]
  | succ n ih =>
    intro h s
    have e : ∀ a, ∑ s', negMulLog (detP next h s a s') = 0 := fun a =>
      sum_eq_zero fun s' _ => by unfold detP; split_ifs <;> simp
    rw [softValueAux]
    simp only [e]
    simp only [detP, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ih, zero_add,
      logSumExp, sum_const, card_univ, nsmul_eq_mul]
    rw [log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (exp_pos _).ne', log_exp]
    push_cast
    ring

example (next : ℕ → S → A → S) (H : ℕ) (s₀ : S) :
    softValue (detP next) H 0 s₀ = H * log (Fintype.card A) ∧
      (∀ h s a, softPolicy (detP next) H h s a = 1 / Fintype.card A) ∧
      ∑ τ, negMulLog (trajLaw (detP next) (softPolicy (detP next) H) H 0 s₀ τ) =
        H * log (Fintype.card A) := by
  have hV : softValue (detP next) H 0 s₀ = H * log (Fintype.card A) := by
    rw [softValue, softValueAux_detP, Nat.sub_zero]
  have hP0 : ∀ h < H, ∀ s a s', 0 ≤ detP next h s a s' := fun h _ s a s' => by
    unfold detP; split_ifs <;> norm_num
  have hP1 : ∀ h < H, ∀ s a, ∑ s', detP next h s a s' = 1 := fun h _ s a => by
    simp [detP]
  obtain ⟨-, -, -, -, hmax⟩ := softValue_eq_entropy_add_kl hP0 hP1
    (fun h _ s a => (softmax_pos (softQ (detP next) H h s) a).le) (fun h _ s => sum_softmax _) s₀
  refine ⟨hV, fun h s a => ?_, hmax.trans hV⟩
  have hQ : ∀ b, softQ (detP next) H h s b = (H - (h + 1) : ℕ) * log (Fintype.card A) := by
    intro b
    have e : ∑ s', negMulLog (detP next h s b s') = 0 :=
      sum_eq_zero fun s' _ => by unfold detP; split_ifs <;> simp
    rw [softQ, e]
    simp only [softValue, detP, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      zero_add, softValueAux_detP]
  simp only [softPolicy, softmax, hQ, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Deterministic

/-! ### One step: a deterministic action and a fair coin -/

-- The action `false` leads to the state `false`; the action `true` tosses a fair coin.
private noncomputable def coinP (_ : ℕ) (_ : Bool) (a s' : Bool) : ℝ :=
  if a then 1 / 2 else if s' = false then 1 else 0

private theorem softQ_coinP (s : Bool) :
    softQ coinP 1 0 s = fun a => if a then log 2 else 0 := by
  funext a
  have hV : ∀ s', softValue coinP 1 1 s' = 0 := fun s' => by simp [softValue, softValueAux]
  cases a <;> simp [softQ, coinP, hV, negMulLog, Real.log_inv]

example (s₀ : Bool) :
    softValue coinP 1 0 s₀ = log 3 ∧ softPolicy coinP 1 0 s₀ true = 2 / 3 := by
  have hV : softValue coinP 1 0 s₀ = logSumExp (softQ coinP 1 0 s₀) := rfl
  refine ⟨?_, ?_⟩
  · rw [hV, softQ_coinP, logSumExp]
    simp [exp_log (two_pos : (0 : ℝ) < 2)]
    norm_num
  · rw [softPolicy, softQ_coinP, softmax]
    simp [exp_log (two_pos : (0 : ℝ) < 2)]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.TrajectoryEntropy
