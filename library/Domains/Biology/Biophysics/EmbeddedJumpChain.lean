/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Stationary weights at the jumps of a Markov environment

The generator and the jump matrix have source states in columns. The existing `jumpProb`
uses the source state first, so we pass it the transposed rates.
-/

public section

namespace Domains.Biology.Biophysics.EmbeddedJumpChain

open WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted (jumpProb totalRate)

variable {ι : Type*} [DecidableEq ι] {Λ : ι → ι → ℝ}

/-- At zero exit every off-diagonal rate vanishes, so the flux identity still holds. -/
private lemma jump_flux (hn : ∀ y z, 0 ≤ if y = z then 0 else Λ y z)
    (exit : ∀ z, HasSum (fun y => if y = z then 0 else Λ y z) (-Λ z z)) (y z : ι) :
    jumpProb (Function.swap Λ) z y * -Λ z z = if y = z then 0 else Λ y z := by
  have rate : totalRate (Function.swap Λ) z = -Λ z z := (exit z).tsum_eq
  rw [jumpProb, rate]
  by_cases h : -Λ z z = 0
  · rw [h, mul_zero]
    exact le_antisymm (hn y z) ((le_hasSum (exit z) y fun i _ => hn i z).trans_eq h)
  · rw [ite_eq_right h]
    split
    · exact zero_mul _
    · exact div_mul_cancel₀ _ h

/-- Let `Λ` have nonnegative off-diagonal rates whose sum in each column is the negative
of its diagonal entry. If nonnegative weights `π` satisfy `Λπ = 0`, then the embedded
jump chain is stochastic and has unnormalized stationary weights `π z * (-Λ z z)`.
Its off-diagonal probabilities are the rates divided by the exit rate. A state with zero
exit rate has a self-loop and zero weight. This applies to countable state spaces without
requiring irreducibility or a finite mean exit rate.

Source: M. Sinzger-D'Angelo, S. Startceva, H. Koeppl, "Bye bye, linearity, bye:
quantification of the mean for linear CRNs in a random environment", Journal of Mathematical
Biology (2023), Eqs. (2)–(6), Definitions 1–2, Proposition 1,
<https://doi.org/10.1007/s00285-023-01973-x>, PMCID PMC10423146 (not read; unverified) -/
theorem stationary (hn : ∀ y z, y ≠ z → 0 ≤ Λ y z)
    (exit : ∀ z, HasSum (fun y => if y = z then 0 else Λ y z) (-Λ z z))
    {π : ι → ℝ} (hπ : ∀ z, 0 ≤ π z) (balance : ∀ y, HasSum (fun z => Λ y z * π z) 0)
    (y : ι) :
    (∀ z, z ≠ y → jumpProb (Function.swap Λ) y z = Λ z y / -Λ y y) ∧
    (∀ z, 0 ≤ jumpProb (Function.swap Λ) y z) ∧
    HasSum (fun z => jumpProb (Function.swap Λ) y z) 1 ∧
    0 ≤ π y * -Λ y y ∧
    HasSum (fun z => jumpProb (Function.swap Λ) z y * (π z * -Λ z z)) (π y * -Λ y y) := by
  have nn (i j : ι) : 0 ≤ if i = j then 0 else Λ i j := by
    split
    · exact le_rfl
    · exact hn _ _ ‹_›
  have rate : totalRate (Function.swap Λ) y = -Λ y y := (exit y).tsum_eq
  have pos := (exit y).nonneg fun i => nn i y
  refine ⟨?_, ?_, ?_, mul_nonneg (hπ y) pos, ?_⟩
  · intro z hz
    by_cases h : -Λ y y = 0 <;> simp [jumpProb, rate, h, hz, Function.swap]
  · intro z
    rw [jumpProb, rate]
    split
    · split <;> simp
    · split
      · exact le_rfl
      · exact div_nonneg (hn _ _ ‹_›) pos
  · by_cases h : -Λ y y = 0
    · simp only [jumpProb, rate, h, ite_true]
      exact hasSum_ite_eq y 1
    · have hs := (exit y).div_const (-Λ y y)
      rw [div_self h] at hs
      apply hs.congr_fun
      intro z
      rw [jumpProb, rate, ite_eq_right h]
      split <;> simp [Function.swap]
  · have hs := (balance y).add (hasSum_ite_eq' y (π y * -Λ y y))
    rw [zero_add] at hs
    apply hs.congr_fun
    intro z
    rw [← mul_assoc, mul_right_comm, jump_flux nn exit]
    by_cases h : y = z
    · subst z
      simp [mul_comm]
    · simp [h]

end Domains.Biology.Biophysics.EmbeddedJumpChain
