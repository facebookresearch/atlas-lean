/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RobustSaddlePoint

/-!
# Tests for robust Markov decision processes with rectangular uncertainty

* Two states and one action: state `0` pays `1` and stays in `0` with a probability `p` that nature
  chooses in `[p₁, p₂]`, otherwise moves to state `1`, which is absorbing without reward. The robust
  value is `(1 / (1 - γ p₁), 0)`, the value for `p = p₁`.
* One state and two actions: `false` pays a reward that nature chooses in `[0, 3]`, `true` pays `1`.
  When `false` pays `3` it is the better action, but the robust policy chooses `true`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RobustSaddlePoint

open Filter Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex StochasticPolicy

/-! ### Two states, an uncertain staying probability -/

/-- In state `0`, reward `1` and probability `p ∈ [p₁, p₂]` of staying; state `1` is absorbing
without reward. -/
noncomputable def chainSets (p₁ p₂ : ℝ) : Fin 2 → Unit → Set (ℝ × (Fin 2 → ℝ)) := fun s _ =>
  if s = 0 then (fun p => ((1 : ℝ), ![p, 1 - p])) '' Set.Icc p₁ p₂ else {((0 : ℝ), ![0, 1])}

/-- The model with staying probability `p`. -/
noncomputable def chain (p : ℝ) : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ => if s = 0 then 1 else 0, fun s _ => if s = 0 then ![p, 1 - p] else ![0, 1]⟩

theorem chain_mem {p₁ p₂ p : ℝ} (hp : p ∈ Set.Icc p₁ p₂) (s : Fin 2) (a : Unit) :
    ((chain p).reward s a, (chain p).prob s a) ∈ chainSets p₁ p₂ s a := by
  fin_cases s
  · exact ⟨p, hp, by simp [chain]⟩
  · simp [chain, chainSets]

theorem chainSets_prob {p₁ p₂ : ℝ} (h1 : 0 ≤ p₁) (h2 : p₂ ≤ 1) :
    ∀ s a, ∀ q ∈ chainSets p₁ p₂ s a, (∀ s', 0 ≤ q.2 s') ∧ ∑ s', q.2 s' = 1 := by
  intro s a q hq
  fin_cases s
  · obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hq
    exact ⟨fun s' => by fin_cases s' <;> simp <;> linarith, by simp⟩
  · simp only [chainSets, Fin.reduceFinMk, Fin.isValue, one_ne_zero, ↓reduceIte,
      Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨fun s' => by fin_cases s' <;> simp, by simp⟩

/-- The value of the model with staying probability `p` is `(1 / (1 - γ p), 0)`. -/
theorem policyValue_chain {p γ : ℝ} (hp1 : p ≤ 1) (hM : (chain p).Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (chain p) γ hM hγ0 hγ1 (fun _ => ()) = ![1 / (1 - γ * p), 0] := by
  have hd : 0 < 1 - γ * p := by nlinarith
  refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ (funext fun s => ?_)).symm
  fin_cases s
  · simp [policyBellman, qValue, chain]
    field_simp
    ring
  · simp [policyBellman, qValue, chain]

/-- The robust value is `(1 / (1 - γ p₁), 0)`, the value for the smallest staying probability. -/
example {p₁ p₂ γ : ℝ} (h1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ W, robustBellman (chainSets p₁ p₂) γ W = W → W = ![1 / (1 - γ * p₁), 0] := by
  have hc : ∀ s a, IsCompact (chainSets p₁ p₂ s a) := fun s a => by
    fin_cases s
    · exact isCompact_Icc.image (continuous_const.prodMk (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    · exact isCompact_singleton
  have hne : ∀ s a, (chainSets p₁ p₂ s a).Nonempty := fun s a =>
    ⟨_, chain_mem (p := p₁) ⟨le_rfl, h12⟩ s a⟩
  obtain ⟨-, V, -, huniq, -, π₀, M₀, h₀, -, -, hval, hmin⟩ :=
    exists_robust_saddlePoint (chainSets p₁ p₂) hc hne (chainSets_prob h1 h2) hγ0 hγ1
  intro W hW
  rw [huniq W hW]
  have hπ₀ : π₀ = fun _ => () := Subsingleton.elim _ _
  subst hπ₀
  -- The worst model is the chain with some staying probability `p ∈ [p₁, p₂]`.
  obtain ⟨p, hp, hp0⟩ := h₀ 0 ()
  have hp1 := h₀ 1 ()
  simp only [chainSets, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff,
    Prod.mk.injEq] at hp0 hp1
  have hM₀ : M₀ = chain p := by
    rcases M₀ with ⟨r, P⟩
    simp only [chain, MDP.mk.injEq]
    constructor <;> funext s a <;> fin_cases s
    exacts [hp0.1.symm, hp1.1, hp0.2.symm, hp1.2]
  subst hM₀
  have hpI : 0 ≤ p ∧ p ≤ 1 := ⟨h1.trans hp.1, hp.2.trans h2⟩
  rw [stochValue_ofDet, policyValue_chain hpI.2] at hval
  have h := hmin (chain p₁) (chain_mem ⟨le_rfl, h12⟩)
  rw [stochValue_ofDet, policyValue_chain (h12.trans h2), ← hval] at h
  have h0 := h 0
  simp only [Matrix.cons_val_zero] at h0
  have hd₁ : 0 < 1 - γ * p₁ := by nlinarith
  have hd : 0 < 1 - γ * p := by nlinarith
  have hge : 1 / (1 - γ * p₁) ≤ 1 / (1 - γ * p) :=
    one_div_le_one_div_of_le hd (by nlinarith [hp.1])
  rw [← hval]
  funext s
  fin_cases s
  · simpa using le_antisymm h0 hge
  · simp

/-! ### One state, an uncertain reward -/

/-- Action `false` pays a reward that nature chooses in `[0, 3]`; action `true` pays `1`. -/
noncomputable def gambleSets : Unit → Bool → Set (ℝ × (Unit → ℝ)) := fun _ b =>
  if b then {((1 : ℝ), fun _ => 1)} else (fun r => (r, fun _ => (1 : ℝ))) '' Set.Icc 0 3

/-- The model in which action `false` pays `r`. -/
noncomputable def gamble (r : ℝ) : MDP Unit Bool ℝ :=
  ⟨fun _ b => if b then 1 else r, fun _ _ _ => 1⟩

theorem gamble_stochastic (r : ℝ) : (gamble r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, by simp [gamble]⟩

theorem gamble_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 3) (s : Unit) (b : Bool) :
    ((gamble r).reward s b, (gamble r).prob s b) ∈ gambleSets s b := by
  cases b
  · exact ⟨r, hr, rfl⟩
  · simp [gamble, gambleSets]

theorem gambleSets_prob : ∀ s b, ∀ q ∈ gambleSets s b, (∀ s', 0 ≤ q.2 s') ∧ ∑ s', q.2 s' = 1 := by
  intro s b q hq
  cases b
  · obtain ⟨r, -, rfl⟩ := hq
    simp
  · simp only [gambleSets, ↓reduceIte, Set.mem_singleton_iff] at hq
    subst hq
    simp

/-- The value of the constant policy `b` in the model `gamble r`. -/
theorem policyValue_gamble (r γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (b : Bool) :
    policyValue (gamble r) γ (gamble_stochastic r) hγ0 hγ1 (fun _ => b) =
      fun _ => (if b then 1 else r) / (1 - γ) := by
  have hd : 1 - γ ≠ 0 := by linarith
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ (funext fun s => ?_)).symm
  simp only [policyBellman, qValue, gamble, one_mul, Finset.univ_unique, Finset.sum_singleton]
  field_simp
  ring

/-- When `false` pays `3`, it is the better action. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (gamble 3) γ (gamble_stochastic 3) hγ0 hγ1 (fun _ => true) () <
      policyValue (gamble 3) γ (gamble_stochastic 3) hγ0 hγ1 (fun _ => false) () := by
  simp only [policyValue_gamble, ↓reduceIte, Bool.false_eq_true]
  exact div_lt_div_of_pos_right (by norm_num) (by linarith)

/-- The robust policy chooses `true`, which guarantees the robust value against every model. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (V : Unit → ℝ) (π₀ : Unit → Bool), robustBellman gambleSets γ V = V ∧ π₀ () = true ∧
      ∀ (M : MDP Unit Bool ℝ) (hM : ∀ s b, (M.reward s b, M.prob s b) ∈ gambleSets s b),
        V ≤ stochValue M γ (stochastic_of_mem gambleSets_prob hM) hγ0 hγ1 (ofDet π₀) := by
  have hc : ∀ s b, IsCompact (gambleSets s b) := fun s b => by
    cases b
    · exact isCompact_Icc.image (continuous_id.prodMk continuous_const)
    · exact isCompact_singleton
  have hne : ∀ s b, (gambleSets s b).Nonempty := fun s b =>
    ⟨_, gamble_mem (r := 0) ⟨le_rfl, by norm_num⟩ s b⟩
  obtain ⟨-, V, hV, -, -, π₀, M₀, h₀, -, hle, -, hmin⟩ :=
    exists_robust_saddlePoint gambleSets hc hne gambleSets_prob hγ0 hγ1
  refine ⟨V, π₀, hV, ?_, hmin⟩
  -- The worst model is `gamble r` for some `r ∈ [0, 3]`.
  obtain ⟨r, hr, hr0⟩ := h₀ () false
  have hr1 := h₀ () true
  simp only [gambleSets, ↓reduceIte, Set.mem_singleton_iff, Prod.mk.injEq] at hr0 hr1
  have hM₀ : M₀ = gamble r := by
    rcases M₀ with ⟨rew, P⟩
    simp only [gamble, MDP.mk.injEq]
    constructor <;> funext s b <;> cases b
    exacts [hr0.1.symm, hr1.1, hr0.2.symm, hr1.2]
  subst hM₀
  -- `V ≥ 1 / (1 - γ)`, the value of always choosing `true`.
  have hlow := hle (ofDet fun _ => true) ()
  rw [stochValue_ofDet, policyValue_gamble] at hlow
  simp only [↓reduceIte] at hlow
  -- If `π₀` chose `false`, the model `gamble 0` would give it the value `0`.
  by_contra hπ
  have hπ₀ : π₀ = fun _ => false := funext fun s => by simpa using hπ
  subst hπ₀
  have hup := hmin (gamble 0) (gamble_mem ⟨le_rfl, by norm_num⟩) ()
  rw [stochValue_ofDet, policyValue_gamble] at hup
  simp only [Bool.false_eq_true, ↓reduceIte, zero_div] at hup
  have : 0 < 1 / (1 - γ) := one_div_pos.2 (by linarith)
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.RobustSaddlePoint
