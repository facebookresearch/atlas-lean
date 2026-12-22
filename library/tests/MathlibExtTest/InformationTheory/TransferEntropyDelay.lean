/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.TransferEntropyDelay

/-!
# Consequences of maximality at the interaction delay

The tests derive the equality criterion for a positive lag to maximize
`WantedExt.Biology.TransferEntropyDelayWanted.transferEntropySPO` and strict maximality
when the positive-lag maximizer is unique, using
`WantedExt.Biology.TransferEntropyDelayWanted.transferEntropySPO_maximal_at_interactionDelay`.
-/

public section

namespace DomainsTest.Biology.Neuroscience.TransferEntropyDelay

open MeasureTheory WantedExt.Biology.TransferEntropyDelayWanted
open scoped ENNReal ProbabilityTheory

example
    {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : ProbabilityMeasure Ω) (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (dx dy δ : ℕ) (hδ : 0 < δ)
    (hsingleDelay : ∀ (t : ℤ) (n : ℕ) (s : Fin n → ℤ), (∀ i, s i < t) →
      InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦
        ((delayState X dx (t - (δ : ℤ)) ω, delayState Y dy (t - 1) ω),
          (Y t ω, fun (i : Fin n) ↦ X (s i) ω)))).toMeasure = 0) (t : ℤ) :
    (∀ u : ℕ, 0 < u →
      (IsMaxOn (transferEntropySPO μ X Y dx dy t) {v : ℕ | 0 < v} u ↔
        transferEntropySPO μ X Y dx dy t u = transferEntropySPO μ X Y dx dy t δ)) ∧
    ((∃! u : ℕ, 0 < u ∧ IsMaxOn (transferEntropySPO μ X Y dx dy t)
      {v : ℕ | 0 < v} u) →
      ∀ u : ℕ, 0 < u → u ≠ δ →
        transferEntropySPO μ X Y dx dy t u < transferEntropySPO μ X Y dx dy t δ) := by
  obtain ⟨hbound, hmem, hrecover⟩ := transferEntropySPO_maximal_at_interactionDelay
    μ X Y hX hY dx dy δ hδ hsingleDelay t
  have heq : ∀ u : ℕ, 0 < u →
      (IsMaxOn (transferEntropySPO μ X Y dx dy t) {v : ℕ | 0 < v} u ↔
        transferEntropySPO μ X Y dx dy t u = transferEntropySPO μ X Y dx dy t δ) := by
    intro u hu
    refine ⟨fun h ↦ le_antisymm (hbound u hu) (h hmem.1), ?_⟩
    intro h v hv
    rw [h]
    exact hbound v hv
  refine ⟨heq, ?_⟩
  intro hunique u hu hne
  refine (lt_iff_le_and_ne).mpr ⟨hbound u hu, ?_⟩
  intro h
  exact hne (hrecover hunique u hu ((heq u hu).mpr h))

end DomainsTest.Biology.Neuroscience.TransferEntropyDelay
