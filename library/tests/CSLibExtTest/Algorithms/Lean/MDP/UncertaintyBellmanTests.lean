/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.UncertaintyBellman

/-!
# Tests for the uncertainty Bellman equation

* One state, one action, two layers and random rewards only: the variance of the first action
  value is the sum of the variances of the two rewards, whatever their laws.
* Two states, one action and two layers, where the first layer has random transitions and no
  reward, and the second layer is deterministic and gives the two states the values `0` and `1`:
  the variance of the first action value is that of the probability of moving to the second
  state, and the local term of the second theorem, with values within `1 / 2` of `1 / 2`, bounds it.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UncertaintyBellman

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision.UncertaintyBellman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example {L : ℕ → Ω → Layer Unit Unit} (hmeas : ∀ h < 2, Measurable (L h))
    (hind : iIndepFun (fun h : Fin 2 => L h) μ) (hP : ∀ h ω, (L h ω).1 () () () = 1)
    (hr : ∀ h < 2, ∀ s a, MemLp (fun ω => (L h ω).2 s a) 2 μ) :
    Var[actionValue (fun _ _ _ => 1) L 2 0 () (); μ] =
      Var[fun ω => (L 0 ω).2 () (); μ] + Var[fun ω => (L 1 ω).2 () (); μ] := by
  obtain ⟨-, -, h2, -⟩ := uncertaintyBellman (π := fun _ _ _ => 1) hmeas hind
    (fun h _ s a s' ω => by simp [hP]) (fun h _ s a ω => by simp [hP]) hr
  have hV : ∀ ω, value (fun _ _ _ => 1) L 2 1 () ω = (L 1 ω).2 () () := fun ω => by
    simp [value, val]
  rw [h2 0 (by norm_num) () ()]
  simp only [Fintype.univ_unit, Finset.sum_singleton, hP, one_mul, hV]
  rw [variance_add_const (hr 0 (by norm_num) () ()).aestronglyMeasurable,
    ← variance_eq_integral (hr 1 (by norm_num) () ()).aestronglyMeasurable.aemeasurable]

/-- The second layer: from either state, move to the first state; reward `1` in the second. -/
def second : Layer (Fin 2) Unit := (fun _ _ s' => if s' = 0 then 1 else 0, fun s _ => s.val)

example {L : ℕ → Ω → Layer (Fin 2) Unit} (hmeas : ∀ h < 2, Measurable (L h))
    (hind : iIndepFun (fun h : Fin 2 => L h) μ)
    (hP0 : ∀ ω s a s', 0 ≤ (L 0 ω).1 s a s') (hP1 : ∀ ω s a, ∑ s', (L 0 ω).1 s a s' = 1)
    (hr : ∀ ω s a, (L 0 ω).2 s a = 0) (hL : ∀ ω, L 1 ω = second) (s : Fin 2) :
    Var[actionValue (fun _ _ _ => 1) L 2 0 s (); μ] = Var[fun ω => (L 0 ω).1 s () 1; μ] ∧
      Var[actionValue (fun _ _ _ => 1) L 2 0 s (); μ] ≤
        1 / 4 * ∑ s', Var[fun ω => (L 0 ω).1 s () s'; μ] / ∫ ω, (L 0 ω).1 s () s' ∂μ := by
  have hV : ∀ s' ω, value (fun _ _ _ => 1) L 2 1 s' ω = s'.val := fun s' ω => by
    simp [value, val, hL, second]
  obtain ⟨-, -, h2, -⟩ := uncertaintyBellman (π := fun _ _ _ => 1) hmeas hind
    (fun h hh s a s' ω => by
      interval_cases h
      · exact hP0 ω s a s'
      · simp only [hL, second]; split_ifs <;> norm_num)
    (fun h hh s a ω => by
      interval_cases h
      · exact hP1 ω s a
      · simp [hL, second])
    (fun h hh s a => by
      interval_cases h
      · simp only [hr]; exact memLp_const 0
      · simp only [hL, second]; exact memLp_const _)
  have hQ : Var[actionValue (fun _ _ _ => 1) L 2 0 s (); μ] =
      Var[fun ω => (L 0 ω).1 s () 1; μ] := by
    rw [h2 0 (by norm_num) s ()]
    simp [hV, hr]
  refine ⟨hQ, ?_⟩
  have h4 := (variance_add_transition_le (μ := μ) (r := fun _ => 0)
    (p := fun ω s' => (L 0 ω).1 s () s') (memLp_const 0)
    (measurable_pi_iff.2 fun s' => (by fun_prop : Measurable fun l : Layer (Fin 2) Unit =>
      l.1 s () s').comp (hmeas 0 (by norm_num))) (fun ω s' => hP0 ω s () s')
    (fun ω => hP1 ω s ()) (indepFun_const_left _ _) (fun s' => s'.val) (1 / 2)).2 (1 / 2)
    (fun s' => by fin_cases s' <;> norm_num [abs_of_pos, abs_of_neg])
  have hz : Var[fun _ : Ω => (0 : ℝ); μ] = 0 := variance_zero μ
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, zero_add, hz] at h4
  rw [hQ, Fin.sum_univ_two]
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.UncertaintyBellman
