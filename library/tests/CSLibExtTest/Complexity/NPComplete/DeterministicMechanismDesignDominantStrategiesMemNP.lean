/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesMemNP

/-!
# DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) NP membership tests

The tests check yes-instances (including negative utilities and non-uniform rational priors), a
well-formed infeasible instance, a 2-by-2 full-support instance where the unique goal-attaining
mechanism is truthful in expectation but not in dominant strategies, degenerate cases (zero
outcomes, empty priors, unnormalized priors, zero denominators), a noncanonical binary encoding of
a yes-instance, undecodable bit strings (empty and truncated), and the polynomial-time verifier
given by NP membership.
-/

namespace CSLibExtTest.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (RatCode)

private abbrev agent₁ : AgentData :=
  ([(1, 2), (1, 2)], [[((1, 0), 1), ((0, 0), 1)], [((0, 0), 1), ((1, 0), 1)]])

private abbrev agent₂ : AgentData := ([(1, 1)], [[((0, 0), 1), ((0, 0), 1)]])

private abbrev yesInst : DeterministicMechanismDesignDominantStrategiesInstance :=
  (2, agent₁, agent₂, [[[((1, 0), 1), ((0, 0), 1)]], [[((0, 0), 1), ((1, 0), 1)]]], ((1, 0), 1))

private abbrev noInst : DeterministicMechanismDesignDominantStrategiesInstance :=
  (2, agent₁, agent₂, [[[((0, 0), 1), ((1, 0), 1)]], [[((1, 0), 1), ((0, 0), 1)]]], ((1, 0), 1))

-- Well-formed instance with `m = 0` outcomes: no mechanism exists, so it is a no-instance.
private abbrev zeroOutcomesInst : DeterministicMechanismDesignDominantStrategiesInstance :=
  (0, ([(1, 1)], [[]]), ([(1, 1)], [[]]), [[[]]], ((0, 0), 1))

-- Both agents have two full-support types; objective forces `[[0, 1], [1, 0]]` at threshold 1.
-- Truthful reporting wins in expectation for agent 2 type 0 (3/4 vs 1/4) but fails at row 1.
private abbrev bayesOnlyInst : DeterministicMechanismDesignDominantStrategiesInstance :=
  (2,
    ([(3, 4), (1, 4)], [[((0, 0), 1), ((0, 0), 1)], [((0, 0), 1), ((0, 0), 1)]]),
    ([(1, 2), (1, 2)], [[((1, 0), 1), ((0, 0), 1)], [((0, 0), 1), ((0, 0), 1)]]),
    [[[((1, 0), 1), ((0, 0), 1)], [((0, 0), 1), ((1, 0), 1)]],
     [[((0, 0), 1), ((1, 0), 1)], [((1, 0), 1), ((0, 0), 1)]]],
    ((1, 0), 1))

private theorem yesInst_accepted :
    deterministicMechanismDesignDominantStrategiesDec (bitEncode yesInst) = true := by
  classical
  simp only [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by unfold WellFormed AgentWellFormed; decide +kernel, fun θ₁ _ => θ₁, ?_, ?_⟩
  · unfold IsDominantStrategyImplementation; decide +kernel
  · decide +kernel

private theorem noInst_rejected :
    deterministicMechanismDesignDominantStrategiesDec (bitEncode noInst) = false := by
  classical
  have h : ¬ DeterministicMechanismDesignDominantStrategiesFeasible noInst := by
    unfold DeterministicMechanismDesignDominantStrategiesFeasible
      IsDominantStrategyImplementation
    decide +kernel
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

private theorem zeroOutcomes_rejected :
    deterministicMechanismDesignDominantStrategiesDec (bitEncode zeroOutcomesInst) = false := by
  classical
  have h : ¬ DeterministicMechanismDesignDominantStrategiesFeasible zeroOutcomesInst := by
    rintro ⟨o, -, -⟩
    exact Fin.elim0 (o ⟨0, by decide⟩ ⟨0, by decide⟩)
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

private theorem bayesOnly_rejected :
    deterministicMechanismDesignDominantStrategiesDec (bitEncode bayesOnlyInst) = false := by
  classical
  have h : ¬ DeterministicMechanismDesignDominantStrategiesFeasible bayesOnlyInst := by
    unfold DeterministicMechanismDesignDominantStrategiesFeasible
      IsDominantStrategyImplementation
    decide +kernel
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

example : WellFormed bayesOnlyInst ∧ ∃ o : Mechanism bayesOnlyInst,
    expectedObjective bayesOnlyInst o = 1 ∧
    (∑ θ₁ : Fin 2, prior bayesOnlyInst.2.1 θ₁ *
      utility bayesOnlyInst.2.2.1 0 (o θ₁ ⟨0, by decide⟩)) = 3 / 4 ∧
    (∑ θ₁ : Fin 2, prior bayesOnlyInst.2.1 θ₁ *
      utility bayesOnlyInst.2.2.1 0 (o θ₁ ⟨1, by decide⟩)) = 1 / 4 :=
  ⟨by unfold WellFormed AgentWellFormed; decide +kernel,
   fun θ₁ θ₂ => if θ₁.1 = θ₂.1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide +kernel⟩

-- Non-uniform priors and negative utilities/objective (`E[g] = 1/3 * (-1) + 2/3 * (0) = -1/3`).
example : deterministicMechanismDesignDominantStrategiesDec
    (bitEncode ((2,
      ([(1, 3), (2, 3)], [[((0, 2), 1), ((0, 5), 1)], [((0, 3), 1), ((0, 1), 1)]]),
      ([(1, 1)], [[((0, 0), 1), ((0, 0), 1)]]),
      [[[((0, 1), 1), ((0, 4), 1)]], [[((0, 2), 1), ((0, 0), 1)]]],
      ((0, 1), 3)) : DeterministicMechanismDesignDominantStrategiesInstance)) = true := by
  classical
  simp only [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by unfold WellFormed AgentWellFormed; decide +kernel, fun θ₁ _ => θ₁, ?_, ?_⟩
  · unfold IsDominantStrategyImplementation; decide +kernel
  · decide +kernel

-- Degenerate malformed instances: empty prior list, priors not summing to 1, zero denominator.
example : deterministicMechanismDesignDominantStrategiesDec
    (bitEncode ((1, ([], []), ([(1, 1)], [[((0, 0), 1)]]), [], ((0, 0), 1)) :
      DeterministicMechanismDesignDominantStrategiesInstance)) = false := by
  classical
  have h : ¬ WellFormed (1, ([], []), ([(1, 1)], [[((0, 0), 1)]]), [], ((0, 0), 1)) := by
    unfold WellFormed AgentWellFormed; decide +kernel
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

private abbrev unnormPriorInst : DeterministicMechanismDesignDominantStrategiesInstance :=
  (1, ([(1, 3), (1, 3)], [[((0, 0), 1)], [((0, 0), 1)]]),
    ([(1, 1)], [[((0, 0), 1)]]), [[[((0, 0), 1)]], [[((0, 0), 1)]]], ((0, 0), 1))

example : (∀ q ∈ unnormPriorInst.2.1.1, 0 < q.2) ∧
    unnormPriorInst.2.1.2.length = unnormPriorInst.2.1.1.length ∧
    (∀ row ∈ unnormPriorInst.2.1.2, row.length = 1 ∧ ∀ r ∈ row, 0 < r.2) ∧
    AgentWellFormed 1 unnormPriorInst.2.2.1 ∧
    unnormPriorInst.2.2.2.1.length = unnormPriorInst.2.1.1.length ∧
    (∀ row ∈ unnormPriorInst.2.2.2.1, row.length = unnormPriorInst.2.2.1.1.length ∧
      ∀ col ∈ row, col.length = 1 ∧ ∀ r ∈ col, 0 < r.2) ∧ 0 < unnormPriorInst.2.2.2.2.2 ∧
    deterministicMechanismDesignDominantStrategiesDec (bitEncode unnormPriorInst) = false := by
  classical
  have h : ¬ WellFormed unnormPriorInst := by unfold WellFormed AgentWellFormed; decide +kernel
  refine ⟨by decide +kernel, by decide, by decide +kernel, by unfold AgentWellFormed; decide +kernel,
    by decide, by decide +kernel, by decide, ?_⟩
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

example : deterministicMechanismDesignDominantStrategiesDec
    (bitEncode ((1, ([(1, 1)], [[((0, 0), 1)]]), ([(1, 1)], [[((0, 0), 1)]]),
      [[[((0, 0), 1)]]], ((0, 0), 0)) :
      DeterministicMechanismDesignDominantStrategiesInstance)) = false := by
  classical
  have h : ¬ WellFormed (1, ([(1, 1)], [[((0, 0), 1)]]), ([(1, 1)], [[((0, 0), 1)]]),
      [[[((0, 0), 1)]]], ((0, 0), 0)) := by
    unfold WellFormed AgentWellFormed; decide +kernel
  simp [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode, h]

-- Noncanonical binary payload `[false]` decodes to `2`: the encoded `yesInst` is still accepted.
example : deterministicMechanismDesignDominantStrategiesDec
    (delimit [false] ++ bitEncode yesInst.2) = true := by
  classical
  have hpair : ∀ {α β : Type} [MetaMathlibExt.BitstringEncoding α]
      [MetaMathlibExt.BitstringEncoding β] {p r : List Bool} {a : α} {b : β},
      bitDecode p = some a → bitDecode r = some b →
      bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
    intro α β _ _ p r a b ha hb
    change (match undelimit (delimit p ++ r) with
      | none => none
      | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
        | some a', some b' => some (a', b')
        | _, _ => none) = _
    simp [undelimit_delimit, ha, hb]
  have hdec : bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance)
      (delimit [false] ++ bitEncode yesInst.2) = some yesInst :=
    hpair (show bitDecode (α := ℕ) [false] = some 2 from rfl) (bitDecode_bitEncode _)
  have hy := yesInst_accepted
  simp only [deterministicMechanismDesignDominantStrategiesDec, bitDecode_bitEncode] at hy
  simp only [deterministicMechanismDesignDominantStrategiesDec, hdec, hy]

-- Undecodable inputs: empty and truncated bit strings.
private theorem empty_rejected : deterministicMechanismDesignDominantStrategiesDec [] = false := by
  have hd : bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance) [] = none := rfl
  simp [deterministicMechanismDesignDominantStrategiesDec, hd]

example : deterministicMechanismDesignDominantStrategiesDec [true] = false := by
  have hd : bitDecode (α := DeterministicMechanismDesignDominantStrategiesInstance) [true] =
      none := rfl
  simp [deterministicMechanismDesignDominantStrategiesDec, hd]

-- Extract the polynomial-time verifier from NP membership.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInst).length ∧
      R (bitEncode yesInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode noInst).length →
      R (bitEncode noInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroOutcomesInst).length →
      R (bitEncode zeroOutcomesInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode bayesOnlyInst).length →
      R (bitEncode bayesOnlyInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length →
      R ([], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := deterministicMechanismDesignDominantStrategies_mem_NP
  have hrej : ∀ {x : List Bool},
      deterministicMechanismDesignDominantStrategiesDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp yesInst_accepted, hrej noInst_rejected, hrej zeroOutcomes_rejected,
    hrej bayesOnly_rejected, hrej empty_rejected⟩

end CSLibExtTest.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesMemNP
