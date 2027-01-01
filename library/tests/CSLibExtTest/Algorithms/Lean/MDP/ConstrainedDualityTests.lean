/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ConstrainedDuality
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the zero duality gap of constrained Markov decision processes

One state, two actions, `γ = 1/2` and weight `1`. Action `0` earns reward `1` and cost `1`,
action `1` earns nothing and costs nothing, and the budget is `1`. A policy playing action `0`
with probability `p` has value `2p` for the reward and for the cost, so it is feasible exactly
when `p ≤ 1/2`.

* The constrained optimum is `1`, reached only by `p = 1/2`; every deterministic feasible policy
  has value `0`.
* The first theorem applies, with the strictly feasible policy that always plays action `1`, and
  its saddle point plays action `0` with probability `1/2` and has multiplier `1`.
* With the multiplier `1` the dual function of the second theorem is `1`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Constrained

namespace CSLibExtTest.Algorithms.Lean.MDP.ConstrainedDuality

/-- One state and two actions; action `0` earns `1`. -/
noncomputable def M : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 0
  prob _ _ _ := 1

theorem M_stochastic : M.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M]⟩

theorem hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num

theorem hγ1 : (1 / 2 : ℝ) < 1 := by norm_num

theorem reward_zero : M.reward () 0 = 1 := rfl

theorem reward_one : M.reward () 1 = 0 := rfl

/-- The value of a policy for the reward `f` is twice its expected one-step reward. -/
theorem value_eq (f : Unit → Fin 2 → ℝ) (π : {π : Unit → Fin 2 → ℝ // IsRowStochastic π})
    (s : Unit) :
    stochPolicyValue { reward := f, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 s =
      2 * (π.1 () 0 * f () 0 + π.1 () 1 * f () 1) := by
  set V := stochPolicyValue { reward := f, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2
  have h := stochPolicyValue_eq (M := { reward := f, prob := M.prob }) M_stochastic hγ0 hγ1 π.2
    ()
  have hs := π.2.2 ()
  simp only [qValue, Fin.sum_univ_two, Fintype.sum_unique, M, one_mul] at h hs
  change V () = π.1 () 0 * (f () 0 + 1 / 2 * V ()) + π.1 () 1 * (f () 1 + 1 / 2 * V ()) at h
  change V () = _
  linear_combination 2 * h + V () * hs

-- The weighted value for the reward of `M`: `2 p`.
theorem J_eq (π : {π : Unit → Fin 2 → ℝ // IsRowStochastic π}) :
    ∑ s : Unit, (fun _ => (1 : ℝ)) s *
      stochPolicyValue { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2
        s = 2 * π.1 () 0 := by
  have h := value_eq M.reward π ()
  rw [reward_zero, reward_one] at h
  simp only [Fintype.sum_unique, one_mul]
  exact h.trans (by ring)

/-- **The optimum is `1`, reached only by `p = 1/2`.** A policy playing action `0` with
probability `p` has value `2 p`, for the reward and for the cost. -/
example (π : {π : Unit → Fin 2 → ℝ // IsRowStochastic π})
    (hπ : stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 () ≤ 1) :
    stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 () ≤ 1 ∧
      (stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 () = 1 ↔ π.1 () 0 = 1 / 2) := by
  have h := value_eq M.reward π ()
  rw [reward_zero, reward_one] at h
  change stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 () = _ at h
  refine ⟨hπ, ⟨fun h' => by linarith, fun h' => by rw [h, h']; ring⟩⟩

/-- **Every deterministic feasible policy has value `0`.** -/
example (σ : Unit → Fin 2) (hσ : stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 (detPolicy σ)
      (isRowStochastic_detPolicy σ) () ≤ 1) :
    stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 (detPolicy σ)
      (isRowStochastic_detPolicy σ) () = 0 := by
  have h := value_eq M.reward ⟨detPolicy σ, isRowStochastic_detPolicy σ⟩ ()
  rw [reward_zero, reward_one] at h
  change stochPolicyValue M (1 / 2) M_stochastic hγ0 hγ1 (detPolicy σ) _ () = _ at h
  rw [h] at hσ ⊢
  simp only [detPolicy] at hσ ⊢
  split_ifs at hσ ⊢ <;> norm_num at hσ <;> norm_num

/-- **The saddle point of the first theorem.** The policy that always plays action `1` is
strictly feasible, so the first theorem applies, and its saddle point plays action `0` with
probability `1/2` and has multiplier `1`. -/
example : ∃ πs : {π : Unit → Fin 2 → ℝ // IsRowStochastic π}, ∃ ν : Unit → ℝ,
    πs.1 () 0 = 1 / 2 ∧ ν () = 1 := by
  have key : ∀ π : {π : Unit → Fin 2 → ℝ // IsRowStochastic π},
      (∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue { reward := M.reward, prob := M.prob }
        (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 s) = 2 * π.1 () 0 := J_eq
  obtain ⟨πs, ν, hfeas, -, hsad, hLs, -⟩ :=
    exists_saddlePoint_of_slater M_stochastic hγ0 hγ1 (w := fun _ => 1) (fun _ => zero_le_one)
      M.reward (K := Unit) (fun _ => M.reward) (fun _ => 1)
      ⟨detPolicy (fun _ => 1), isRowStochastic_detPolicy _⟩ (fun _ => by
        have h := J_eq ⟨detPolicy fun _ => 1, isRowStochastic_detPolicy _⟩
        exact h.trans_lt (by simp [detPolicy]))
  have hfeas' : (∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
      { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s) ≤ 1 :=
    hfeas ()
  have hLs' : (∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
      { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s) -
      ∑ k : Unit, ν k * ((∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
        { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s) -
          (fun _ => (1 : ℝ)) k) =
      ∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
        { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s := hLs
  have hsad' : ∀ π : {π : Unit → Fin 2 → ℝ // IsRowStochastic π},
      (∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
        { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 s) -
        ∑ k : Unit, ν k * ((∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
          { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 π.1 π.2 s) -
            (fun _ => (1 : ℝ)) k) ≤
      (∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
        { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s) -
        ∑ k : Unit, ν k * ((∑ s : Unit, (fun _ => (1 : ℝ)) s * stochPolicyValue
          { reward := M.reward, prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 πs.1 πs.2 s) -
            (fun _ => (1 : ℝ)) k) := hsad
  simp only [key, Fintype.sum_unique, PUnit.default_eq_unit] at hfeas' hLs' hsad'
  have h0 := hsad' ⟨detPolicy (fun _ => 0), isRowStochastic_detPolicy _⟩
  have h1 := hsad' ⟨detPolicy (fun _ => 1), isRowStochastic_detPolicy _⟩
  simp only [detPolicy] at h0 h1
  norm_num at h0 h1
  have hslack : ν () * (2 * πs.1 () 0 - 1) = 0 := by linarith
  have hν1 : 1 ≤ ν () := by linarith
  have hp : πs.1 () 0 = 1 / 2 := by
    rcases mul_eq_zero.1 hslack with h | h
    · linarith
    · linarith
  refine ⟨πs, ν, hp, ?_⟩
  rw [hp] at h1
  linarith

/-- **The dual function at the multiplier `1`.** The reward `r - c` is zero, so the
unconstrained optimal value is `0` and the dual function of the second theorem is
`0 + 1 · 1 = 1`, the constrained optimum. -/
example : (∑ s : Unit, (fun _ => (1 : ℝ)) s * optimalValue
      { reward := fun s a => M.reward s a - ∑ k : Unit, (fun _ => (1 : ℝ)) k * M.reward s a,
        prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 s) +
      ∑ k : Unit, (fun _ => (1 : ℝ)) k * (fun _ => (1 : ℝ)) k = 1 := by
  have hV : optimalValue
      { reward := fun s a => M.reward s a - ∑ k : Unit, (fun _ => (1 : ℝ)) k * M.reward s a,
        prob := M.prob } (1 / 2) M_stochastic hγ0 hγ1 = fun _ => 0 := by
    symm
    apply eq_optimalValue_of_bellman_eq
    funext s
    simp only [bellman]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
    · simp [qValue]
    · refine le_trans ?_ (Finset.le_sup' _ (mem_univ (0 : Fin 2)))
      simp [qValue]
  rw [hV]
  simp

end CSLibExtTest.Algorithms.Lean.MDP.ConstrainedDuality
