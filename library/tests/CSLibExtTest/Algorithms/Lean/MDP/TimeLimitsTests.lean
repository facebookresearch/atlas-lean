/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.TimeLimits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for time limits taken for ends

* `one_state_horizon`: one state with reward `1`, `T = 1000` and `γ = 999/1000`: the values left
  unchanged are `1000000/1999` (about `500`) with the cut taken for an end and `1000` with the value
  after the cut.
* `one_step_episodes`: with `T = 1` every visit is a last step and the values left unchanged with
  the cut taken for an end are the rewards, for every discount.
* `zero_discount`: with `γ = 0` both kinds of updates leave unchanged only the rewards.
* `no_step`: with `T = 0` there is no visit and every mean update is `0`.
* `never_visited`: a state that is never visited has mean update `0` for every value, so the values
  left unchanged are not unique.
* `start_not_stationary`: two states that alternate, a start at the first state, `T = 3`,
  `γ = 1/2` and the rewards `1` and `-1`: the fractions of last steps are `1/2` and `0`, and the
  values left unchanged are `(6/7, -4/7)` with the cut taken for an end and `(2/3, -2/3)` with the
  value after the cut.
* `negative_weights`: the formula for the cut taken for an end needs start weights that are not
  negative. With the weights `1` and `-1` on two states that alternate and `T = 2`, the first state
  has `0` visits on average while its mean update is `γ V(2)`.
* `best_choice_changes_example`: the values compared in the third theorem exist.
-/

open Finset Matrix Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.TimeLimits

namespace CSLibExtTest.Algorithms.Lean.MDP.TimeLimits

-- The identity matrix on one state is stochastic.
theorem identity_mem : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ rowStochastic ℝ (Fin 1) :=
  Submonoid.one_mem _

theorem one_state_horizon :
    (∃! V : Fin 1 → ℝ,
      ∀ s, meanUpdate (fun _ => 1) 1 1000 (fun _ => 1) (999 / 1000) false V s = 0) ∧
    (∀ V : Fin 1 → ℝ,
      (∀ s, meanUpdate (fun _ => 1) 1 1000 (fun _ => 1) (999 / 1000) false V s = 0) →
        V 0 = 1000000 / 1999) ∧
    (∀ W : Fin 1 → ℝ,
      (∀ s, meanUpdate (fun _ => 1) 1 1000 (fun _ => 1) (999 / 1000) true W s = 0) →
        W 0 = 1000) := by
  have hν : (fun _ => (1 : ℝ)) ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℝ) = fun _ => 1 := vecMul_one _
  obtain ⟨hdl, -, h3⟩ := stationary_start (T := 1000) hν
  have hd : ∀ s, 0 < visits (fun _ => (1 : ℝ)) 1 1000 s := fun s => by
    rw [(hdl s).1]
    norm_num
  refine ⟨(meanUpdate_eq identity_mem).2.2.2.1 (fun _ => zero_le_one) hd (by norm_num)
    (by norm_num), fun V hV => ?_, fun W hW => ?_⟩
  · have h0 : (0 : ℝ) ≤ 999 / 1000 * (1 - 1 / ((1000 : ℕ) : ℝ)) := by norm_num
    have h1 : (999 / 1000 : ℝ) * (1 - 1 / ((1000 : ℕ) : ℝ)) < 1 := by norm_num
    rw [(h3 identity_mem (fun _ => one_pos) (by norm_num) h0 h1 V).1 hV,
      Simplex.mrpValue_const identity_mem h0 h1]
    norm_num
  · rw [((meanUpdate_eq identity_mem).2.2.2.2 (by norm_num) (by norm_num) hd W).1 hW,
      Simplex.mrpValue_const identity_mem]
    norm_num

theorem one_step_episodes {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {ν : S → ℝ} (hν : ∀ s, 0 < ν s) (r : S → ℝ) (γ : ℝ)
    (V : S → ℝ) : (∀ s, meanUpdate ν P 1 r γ false V s = 0) ↔ V = r := by
  have hd : ∀ s, visits ν P 1 s = ν s := fun s => by simp [visits]
  have hκ : ∀ s, endRate ν P 1 s = 1 := fun s => by
    rw [endRate, hd, lastState]
    simp [(hν s).ne']
  rw [(meanUpdate_eq hP).2.2.1 (fun s => (hν s).le) (fun s => by rw [hd]; exact hν s) V]
  simp only [hκ, sub_self, mul_zero, zero_mul, add_zero]
  exact ⟨funext, fun h s => congrFun h s⟩

theorem zero_discount {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {ν : S → ℝ} (hν : ∀ s, 0 ≤ ν s) {T : ℕ}
    (hd : ∀ s, 0 < visits ν P T s) (r V : S → ℝ) :
    ((∀ s, meanUpdate ν P T r 0 false V s = 0) ↔ V = r) ∧
      ((∀ s, meanUpdate ν P T r 0 true V s = 0) ↔ V = r) := by
  constructor
  · rw [(meanUpdate_eq hP).2.2.1 hν hd V]
    simp only [zero_mul, add_zero]
    exact ⟨funext, fun h s => congrFun h s⟩
  · refine ⟨fun h => funext fun s => ?_, fun h s => ?_⟩
    · have hs := h s
      rw [(meanUpdate_eq hP).1, mul_eq_zero, or_iff_right (hd s).ne'] at hs
      linarith
    · rw [(meanUpdate_eq hP).1, h]
      ring

theorem no_step {S : Type*} [Fintype S] [DecidableEq S] (ν : S → ℝ) (P : Matrix S S ℝ)
    (r : S → ℝ) (γ : ℝ) (b : Bool) (V : S → ℝ) (s : S) :
    visits ν P 0 s = 0 ∧ endRate ν P 0 s = 0 ∧ meanUpdate ν P 0 r γ b V s = 0 := by
  simp [visits, endRate, meanUpdate, episodeUpdate]

theorem never_visited (r : Fin 2 → ℝ) (c : ℝ) :
    visits ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1 = 0 ∧
    (∀ V, meanUpdate ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 r (1 / 2) false V 1 = 0) ∧
    ∀ s, meanUpdate ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 r (1 / 2) false
      ![4 / 3 * r 0, c] s = 0 := by
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ rowStochastic ℝ (Fin 2) := Submonoid.one_mem _
  have hν : ∀ s, (0 : ℝ) ≤ ![1, 0] s := fun s => by fin_cases s <;> norm_num
  have h2 := (meanUpdate_eq hP (T := 2) (r := r) (γ := 1 / 2)).2.1 hν
  have hv : ∀ s, visits ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 s = 2 * ![1, 0] s := fun s => by
    simp [visits]
  have hl : ∀ s, lastState ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 s = ![1, 0] s := fun s => by
    simp [lastState]
  refine ⟨by rw [hv]; simp, fun V => by rw [h2, hv]; simp, fun s => ?_⟩
  rw [h2]
  fin_cases s
  · rw [endRate, hv, hl]
    simp [Matrix.one_apply]
    ring
  · rw [hv]
    simp

-- The chain that alternates between two states.
theorem swap_mem_two : !![(0 : ℝ), 1; 1, 0] ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [Fin.sum_univ_two]

theorem start_not_stationary :
    endRate ![1, 0] !![(0 : ℝ), 1; 1, 0] 3 0 = 1 / 2 ∧
    endRate ![1, 0] !![(0 : ℝ), 1; 1, 0] 3 1 = 0 ∧
    (∀ V, (∀ s, meanUpdate ![1, 0] !![(0 : ℝ), 1; 1, 0] 3 ![1, -1] (1 / 2) false V s = 0) ↔
      V = ![6 / 7, -4 / 7]) ∧
    (∀ V, (∀ s, meanUpdate ![1, 0] !![(0 : ℝ), 1; 1, 0] 3 ![1, -1] (1 / 2) true V s = 0) ↔
      V = ![2 / 3, -2 / 3]) := by
  set P := !![(0 : ℝ), 1; 1, 0]
  have hμ1 : ![(1 : ℝ), 0] ᵥ* P = ![0, 1] := by
    funext i
    fin_cases i <;> simp [P, vecMul, dotProduct, Fin.sum_univ_two]
  have hμ2 : ![(1 : ℝ), 0] ᵥ* P ^ 2 = ![1, 0] := by
    rw [pow_two, ← vecMul_vecMul, hμ1]
    funext i
    fin_cases i <;> simp [P, vecMul, dotProduct, Fin.sum_univ_two]
  have hd : ∀ s, visits ![1, 0] P 3 s = ![1, 0] s + ![0, 1] s + ![1, 0] s := fun s => by
    simp only [visits, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, vecMul_one,
      pow_one, hμ1, hμ2]
  have hl : ∀ s, lastState ![1, 0] P 3 s = ![1, 0] s := fun s => by
    simp only [lastState, show 3 - 1 = 2 from rfl, hμ2]
  have hκ0 : endRate ![1, 0] P 3 0 = 1 / 2 := by
    rw [endRate, hd, hl]
    norm_num
  have hκ1 : endRate ![1, 0] P 3 1 = 0 := by
    rw [endRate, hd, hl]
    norm_num
  have hpos : ∀ s, 0 < visits ![1, 0] P 3 s := fun s => by
    rw [hd]
    fin_cases s <;> norm_num
  have hν : ∀ s, (0 : ℝ) ≤ ![1, 0] s := fun s => by fin_cases s <;> norm_num
  have hP : P ∈ rowStochastic ℝ (Fin 2) := swap_mem_two
  refine ⟨hκ0, hκ1, fun V => ?_, fun V => ?_⟩
  · rw [(meanUpdate_eq hP (T := 3) (r := ![1, -1]) (γ := 1 / 2)).2.2.1 hν hpos V]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [hκ0, hκ1, Fin.sum_univ_two, P, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one] at h0 h1
      norm_num at h0 h1
      funext s
      fin_cases s <;> simp <;> linarith
    · rintro rfl
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [hκ0]
        simp only [Fin.sum_univ_two, P, of_apply, cons_val', cons_val_zero, cons_val_one,
          cons_val_fin_one]
        norm_num
      · rw [hκ1]
        simp only [Fin.sum_univ_two, P, of_apply, cons_val', cons_val_zero, cons_val_one,
          cons_val_fin_one]
        norm_num
  · have hiff : (∀ s, meanUpdate ![1, 0] P 3 ![1, -1] (1 / 2) true V s = 0) ↔
        ∀ s, V s = ![1, -1] s + 1 / 2 * ∑ s', P s s' * V s' := by
      refine forall_congr' fun s => ?_
      rw [(meanUpdate_eq hP).1, mul_eq_zero, or_iff_right (hpos s).ne', sub_eq_zero, eq_comm]
    rw [hiff]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [Fin.sum_univ_two, P, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one] at h0 h1
      norm_num at h0 h1
      funext s
      fin_cases s <;> simp <;> linarith
    · rintro rfl s
      fin_cases s <;> simp [Fin.sum_univ_two, P] <;> norm_num

-- A sum over the sequences of `n + 1` states as a sum over the first state and the others.
theorem sum_fin_cons {n : ℕ} (F : (Fin (n + 1) → Fin 2) → ℝ) :
    ∑ x, F x = ∑ a, ∑ y : Fin n → Fin 2, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  rfl

theorem negative_weights (r V : Fin 2 → ℝ) (γ : ℝ) :
    visits ![1, -1] !![(0 : ℝ), 1; 1, 0] 2 0 = 0 ∧
      meanUpdate ![1, -1] !![(0 : ℝ), 1; 1, 0] 2 r γ false V 0 = γ * V 1 := by
  constructor
  · simp [visits, sum_range_succ, vecMul, dotProduct, Fin.sum_univ_two]
  · have h2 : ∀ (a b c : Fin 2) (f : Fin 0 → Fin 2),
        (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → Fin 2) 2 = c := fun _ _ _ _ => rfl
    simp only [meanUpdate, sum_fin_cons, Fintype.sum_unique, episodeWeight, episodeUpdate,
      Fin.sum_univ_two, Fin.prod_univ_two]
    simp [Fin.succ_zero_eq_one, h2]

theorem best_choice_changes_example :
    ∃ V₁ V₂ W₁ W₂ : Fin 2 → ℝ,
      (∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![1, 0] (9 / 10) false V₁ s = 0) ∧
      (∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![0, 6 / 5] (9 / 10) false V₂ s = 0) ∧
      (∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![1, 0] (9 / 10) true W₁ s = 0) ∧
      (∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![0, 6 / 5] (9 / 10) true W₂ s = 0) ∧
      V₂ 0 < V₁ 0 ∧ W₁ 0 < W₂ 0 := by
  have hν : (fun _ => (1 / 2 : ℝ)) ᵥ* !![(0 : ℝ), 1; 1, 0] = fun _ => 1 / 2 := by
    funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨hdl, -, -⟩ := stationary_start (T := 10) hν
  have hd : ∀ s, 0 < visits (fun _ => (1 / 2 : ℝ)) !![0, 1; 1, 0] 10 s := fun s => by
    rw [(hdl s).1]
    norm_num
  have h4 := fun r : Fin 2 → ℝ => (meanUpdate_eq swap_mem_two (T := 10) (r := r)
    (γ := 9 / 10)).2.2.2.1 (fun _ => by norm_num) hd (by norm_num) (by norm_num)
  have h5 := fun r : Fin 2 → ℝ => (meanUpdate_eq swap_mem_two (T := 10) (r := r)
    (γ := 9 / 10)).2.2.2.2 (by norm_num) (by norm_num) hd
  obtain ⟨V₁, hV₁, -⟩ := h4 ![1, 0]
  obtain ⟨V₂, hV₂, -⟩ := h4 ![0, 6 / 5]
  have hW₁ := (h5 ![1, 0] _).2 rfl
  have hW₂ := (h5 ![0, 6 / 5] _).2 rfl
  obtain ⟨h1, h2, -⟩ := best_choice_changes hV₁ hV₂ hW₁ hW₂
  exact ⟨V₁, V₂, _, _, hV₁, hV₂, hW₁, hW₂, h1, h2⟩

end CSLibExtTest.Algorithms.Lean.MDP.TimeLimits
