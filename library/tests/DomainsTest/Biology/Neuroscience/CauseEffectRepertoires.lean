/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.CauseEffectRepertoires
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for cause and effect repertoires

Two binary future nodes independently copy the first of two binary past nodes with probability
`3 / 4`. The tests exercise the repertoire formulas, positive normalization, nonnegativity,
normalization to one, empty conditioning, and information comparisons. Conditioning on the first
past node leaves a nonempty complement; conditioning on the second marginalizes the relevant
parent. Both matching and mismatching future observations have positive transition probability.

Source: L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative
Account of Actual Causation Using Dynamical Causal Networks", Entropy 21 (2019), 459,
Sections 2.1–2.4, Eqs. 1–6, 11–12, https://doi.org/10.3390/e21050459.
-/

noncomputable section

namespace DomainsTest.Biology.Neuroscience.CauseEffectRepertoires

open WantedExt.Biology.CauseEffectRepertoiresWanted
open scoped BigOperators

private abbrev bits : Fin 2 → ℕ := fun _ => 2

private def copyKernel : NodeKernel bits bits :=
  fun _ z a => if a = z 0 then 3 / 4 else 1 / 4

private def past : FullState bits := fun _ => 0

private def future (b : Fin 2) : FullState bits := fun _ => b

private def joint (z : FullState bits) (v : FullState bits) : ℝ :=
  ∏ i, copyKernel i z (v i)

private abbrev specification (b : Fin 2) :=
  causeEffectRepertoires 2 2 bits bits (by intro i; norm_num [bits]) (by intro i; norm_num [bits])
    (fun _ => {0}) copyKernel
    (by
      intro i z z' h
      have hz := h 0 (by simp)
      funext a
      simp [copyKernel, hz])
    (by
      intro i z a
      unfold copyKernel
      split <;> norm_num)
    (by
      intro i z
      generalize h : z 0 = a
      fin_cases a <;> norm_num [copyKernel, Fin.sum_univ_two, h])
    joint (by intro z v; rfl) past (future b)
    (by fin_cases b <;> norm_num [joint, Fin.prod_univ_two, copyKernel, past, future])

private theorem complement_zero : ({0} : Finset (Fin 2))ᶜ = {1} := by decide

private theorem complement_one : ({1} : Finset (Fin 2))ᶜ = {0} := by decide

private theorem irrelevant_node (i : Fin 2) (b : Fin 2) :
    effectNode bits bits copyKernel {1} (occurrence bits {1} past) i b = 1 / 2 := by
  let : Unique ↥(({1} : Finset (Fin 2))ᶜ) := by
    rw [complement_one]
    infer_instance
  have hs : (∑ w : State bits ({1} : Finset (Fin 2))ᶜ,
      copyKernel i (intervention bits {1} (occurrence bits {1} past) w) b) = 1 := by
    rw [← (Equiv.funUnique ↥(({1} : Finset (Fin 2))ᶜ) (Fin 2)).symm.sum_comp
      (fun w : State bits ({1} : Finset (Fin 2))ᶜ =>
        copyKernel i (intervention bits {1} (occurrence bits {1} past) w) b),
      Fin.sum_univ_two]
    fin_cases b <;> norm_num [copyKernel, intervention, Equiv.funUnique_symm_apply]
  rw [effectNode, hs]
  norm_num [State, bits]

private theorem node_value (b : Fin 2) (i : Fin 2) :
    effectNode bits bits copyKernel {0} (occurrence bits {0} past) i b =
      if b = 0 then 3 / 4 else 1 / 4 := by
  simp [effectNode, copyKernel, intervention, occurrence, past, complement_zero,
    State, bits]

private theorem kernel_sum (i : Fin 2) (a : Fin 2) :
    (∑ z : FullState bits, copyKernel i z a) = 2 := by
  rw [← (piFinTwoEquiv (fun _ => Fin 2)).symm.sum_comp
    (fun z : FullState bits => copyKernel i z a), Fintype.sum_prod_type]
  fin_cases a <;> norm_num [copyKernel, piFinTwoEquiv_symm_apply, Fin.sum_univ_two]

private theorem node_cause (x : State bits {0}) (i : Fin 2) (b : Fin 2) :
    causeNode bits bits copyKernel {0} i b x =
      if b = x ⟨0, by simp⟩ then 3 / 4 else 1 / 4 := by
  rw [causeNode, kernel_sum]
  by_cases h : b = x ⟨0, by simp⟩ <;>
    norm_num [copyKernel, intervention, complement_zero, State, bits, h]

private theorem weight_value (b : Fin 2) (x : State bits {0}) :
    causeWeight bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future b)) x =
        (if b = x ⟨0, by simp⟩ then 3 / 4 else 1 / 4) ^ 2 := by
  by_cases h : b = x ⟨0, by simp⟩ <;>
    norm_num [causeWeight, occurrence, future, node_cause, h]

private theorem weight_sum (b : Fin 2) :
    (∑ x : State bits {0}, causeWeight bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future b)) x) = 5 / 8 := by
  rw [← (Equiv.funUnique ↥({0} : Finset (Fin 2)) (Fin 2)).symm.sum_comp
    (fun x : State bits {0} => causeWeight bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future b)) x), Fin.sum_univ_two]
  fin_cases b <;> norm_num [weight_value, Equiv.funUnique_symm_apply]

private theorem unconstrained_value (b : Fin 2) :
    unconstrainedEffect bits bits copyKernel Finset.univ
      (occurrence bits Finset.univ (future b)) = 1 / 4 := by
  norm_num [unconstrainedEffect, occurrence, future, kernel_sum, FullState, bits]

private theorem effect_value (b : Fin 2) :
    effect bits bits copyKernel {0} Finset.univ (occurrence bits {0} past)
      (occurrence bits Finset.univ (future b)) =
        (if b = 0 then 3 / 4 else 1 / 4) ^ 2 := by
  rw [(specification b).1 {0} Finset.univ (occurrence bits {0} past)]
  change (∏ i : (Finset.univ : Finset (Fin 2)),
    effectNode bits bits copyKernel {0} (occurrence bits {0} past) i b) = _
  fin_cases b <;> norm_num [node_value]

example : effect bits bits copyKernel {0} Finset.univ (occurrence bits {0} past)
    (occurrence bits Finset.univ (future 0)) = 9 / 16 := by
  norm_num [effect_value]

example : cause bits bits copyKernel {0} {0} (occurrence bits {0} (future 0))
    (occurrence bits {0} past) = 3 / 4 := by
  rw [((specification 0).2.1 {0} (occurrence bits {0} past) 0).2]
  change causeNode bits bits copyKernel {0} 0 0 (occurrence bits {0} past) = 3 / 4
  norm_num [node_cause, occurrence, past]

private theorem cause_value (b : Fin 2) :
    cause bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future b)) (occurrence bits {0} past) =
        if b = 0 then 9 / 10 else 1 / 10 := by
  rw [((specification b).2.2.2.1 {0} Finset.univ (occurrence bits {0} past)).1]
  change causeWeight bits bits copyKernel {0} Finset.univ
    (occurrence bits Finset.univ (future b)) (occurrence bits {0} past) /
      (∑ x : State bits {0}, causeWeight bits bits copyKernel {0} Finset.univ
        (occurrence bits Finset.univ (future b)) x) = _
  rw [weight_sum]
  fin_cases b <;> norm_num [weight_value, occurrence, past]

example : cause bits bits copyKernel {0} Finset.univ
    (occurrence bits Finset.univ (future 0)) (occurrence bits {0} past) = 9 / 10 := by
  norm_num [cause_value]

example : effect bits bits copyKernel {0} {0} (occurrence bits {0} past)
    (occurrence bits {0} (future 0)) = 3 / 4 := by
  rw [((specification 0).2.1 {0} (occurrence bits {0} past) 0).1]
  norm_num [future, node_value]

example : 0 < ∑ x : State bits {0},
    causeWeight bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future 0)) x :=
  (specification 0).2.2.1 {0} Finset.univ

example : 0 ≤ effect bits bits copyKernel {0} Finset.univ (occurrence bits {0} past)
    (occurrence bits Finset.univ (future 0)) *
      cause bits bits copyKernel {0} Finset.univ
        (occurrence bits Finset.univ (future 0)) (occurrence bits {0} past) := by
  have h := (specification 0).2.2.2.1 {0} Finset.univ (occurrence bits {0} past)
  exact mul_nonneg h.2.1 h.2.2

example : (∑ y : State bits Finset.univ,
    effect bits bits copyKernel {0} Finset.univ (occurrence bits {0} past) y) +
    (∑ x : State bits {0}, cause bits bits copyKernel {0} Finset.univ
      (occurrence bits Finset.univ (future 0)) x) = 2 := by
  have h := (specification 0).2.2.2.2.1 {0} Finset.univ (occurrence bits {0} past)
  rw [h.1, h.2]
  norm_num

example : cause bits bits copyKernel {0} ∅ (occurrence bits ∅ (future 0))
    (occurrence bits {0} past) = 1 / 2 ∧
    effect bits bits copyKernel {0} ∅ (occurrence bits {0} past)
      (occurrence bits ∅ (future 0)) = 1 ∧
    causeInformation bits bits copyKernel {0} ∅ (occurrence bits {0} past)
      (occurrence bits ∅ (future 0)) = 0 := by
  simpa [unconstrainedCause, State, bits] using
    (specification 0).2.2.2.2.2.1 {0} (occurrence bits {0} past)

example : effect bits bits copyKernel ∅ Finset.univ (occurrence bits ∅ past)
    (occurrence bits Finset.univ (future 0)) =
      unconstrainedEffect bits bits copyKernel Finset.univ
        (occurrence bits Finset.univ (future 0)) ∧
    cause bits bits copyKernel ∅ Finset.univ
      (occurrence bits Finset.univ (future 0)) (occurrence bits ∅ past) = 1 ∧
    effectInformation bits bits copyKernel ∅ Finset.univ (occurrence bits ∅ past)
      (occurrence bits Finset.univ (future 0)) = 0 :=
  (specification 0).2.2.2.2.2.2.1 Finset.univ

example : effect bits bits copyKernel {1} Finset.univ (occurrence bits {1} past)
    (occurrence bits Finset.univ (future 0)) = 1 / 4 := by
  rw [(specification 0).1 {1} Finset.univ (occurrence bits {1} past)]
  change (∏ i : (Finset.univ : Finset (Fin 2)),
    effectNode bits bits copyKernel {1} (occurrence bits {1} past) i 0) = 1 / 4
  norm_num [irrelevant_node]

example : 0 < effectInformation bits bits copyKernel {0} Finset.univ
    (occurrence bits {0} past) (occurrence bits Finset.univ (future 0)) ∧
    0 < causeInformation bits bits copyKernel {0} Finset.univ
      (occurrence bits {0} past) (occurrence bits Finset.univ (future 0)) := by
  have h := (specification 0).2.2.2.2.2.2.2 {0} Finset.univ
  constructor
  · apply h.1.mpr
    norm_num [unconstrained_value, effect_value]
  · apply h.2.mpr
    norm_num [unconstrainedCause, State, bits, cause_value]

example : effectInformation bits bits copyKernel {0} Finset.univ
    (occurrence bits {0} past) (occurrence bits Finset.univ (future 1)) ≤ 0 ∧
    causeInformation bits bits copyKernel {0} Finset.univ
      (occurrence bits {0} past) (occurrence bits Finset.univ (future 1)) ≤ 0 := by
  have h := (specification 1).2.2.2.2.2.2.2 {0} Finset.univ
  constructor
  · apply le_of_not_gt
    rw [h.1]
    norm_num [unconstrained_value, effect_value]
  · apply le_of_not_gt
    rw [h.2]
    norm_num [unconstrainedCause, State, bits, cause_value]

end DomainsTest.Biology.Neuroscience.CauseEffectRepertoires
