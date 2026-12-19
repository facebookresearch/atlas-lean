/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Tactic.Linarith

/-!
# Participation and payment shifts in a Groves mechanism

At a truthful profile, an agent's utility equals total welfare less the term fixed by the
other reports. This gives the exact participation test relative to a zero outside option, even
for signed valuations. Increasing that fixed part can destroy participation without changing
truthfulness or the choice of outcome.

These results are derived from the proofs in N. Nisan, “Introduction to Mechanism Design (for
Computer Scientists),” *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.3.3,
Theorem 9.17, and §9.3.4, Lemma 9.20. The source treats Groves truthfulness and Clarke
participation; neither general equivalence below is stated there.
-/

public section

namespace MathlibExt.GameTheory.MechanismDesign.VCG

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- At a truthful profile, a nonnegative utility under Groves transfers is equivalent to
achieved welfare covering the pivot term. No sign condition on valuations is necessary for
this equivalence. With the Clarke term the right side compares against maximum others' welfare.
Derived from the welfare calculation in the proof of Nisan, *Algorithmic Game Theory*, §9.3.4,
Lemma 9.20, which proves participation for Clarke payments under nonnegative valuations. -/
theorem groves_utility_nonneg_iff (f : (ι → A → ℝ) → A) (h : ι → (ι → A → ℝ) → ℝ)
    (v : ι → A → ℝ) (i : ι) :
    0 ≤ v i (f v) - grovesPayment f h v i ↔ h i v ≤ welfare v (f v) := by
  rw [welfare_eq v i, grovesPayment]
  constructor <;> intro h' <;> linarith only [h']

omit [Fintype ι] in
/-- Adding an opponents-only amount to each agent's charge preserves incentive compatibility
in both directions. The allocation and alternatives are unchanged; neither individual
rationality nor payment normalization is asserted to be invariant.
Derived from the cancellation of the opponents-only term in the proof of Nisan,
*Algorithmic Game Theory*, §9.3.3, Theorem 9.17; here the payment rule need not be Groves. -/
theorem isIncentiveCompatible_add_iff (f : (ι → A → ℝ) → A) (p : (ι → A → ℝ) → ι → ℝ)
    {d : ι → (ι → A → ℝ) → ℝ} (hd : IndependentOfOwn d) :
    IsIncentiveCompatible f (fun v i ↦ p v i + d i v) ↔ IsIncentiveCompatible f p := by
  constructor
  · intro h i v w
    have hh := h i v w
    dsimp only at hh
    rw [hd i v w] at hh
    linarith only [hh]
  · intro h i v w
    have hh := h i v w
    dsimp only
    rw [hd i v w]
    linarith only [hh]

end MathlibExt.GameTheory.MechanismDesign.VCG
