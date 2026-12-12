/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Conformal risk control for monotone bounded losses (wanted statement)

For an exchangeable vector of random loss functions, the conformal-risk threshold is the infimum
of the parameters where the empirical calibration risk, corrected by the worst possible test loss,
is at most the target level. The expected loss at that threshold is at most the target.

The parameter space is a set `Λ ⊆ ℝ` with a designated greatest element `lamMax`, the source's
`λmax`. If the feasible set is nonempty, the real value of the measurable function `lamHat` is the
greatest lower bound in `ℝ` of that set; if it is empty, `lamHat = lamMax`, the source's empty-set
convention. The bound has to be taken in `ℝ`, not in the subtype `Λ`: for `n = 1`,
`Λ = {0} ∪ (1, 2]`, `B = 1`, `α = 1 / 2` and both losses equal to `1` at `0` and to `0` elsewhere,
the feasible set `(1, 2]` has greatest lower bound `0` in `Λ`, where the test loss is `1`.

The source bounds losses above by `B` but does not bound them below. The conclusion therefore uses
the extended expectation in `EReal`, written as the lower integral of the positive part minus the
lower integral of the negative part. The upper bound makes the positive part finite, so this is
unambiguous even when the negative part has infinite expectation; for an integrable selected loss it
is the usual real expectation.

The lower risk bound `α - 2B / (n + 1)` is not part of this statement. It is Theorem 2 of the source
and requires the stronger assumptions that the losses are i.i.d., nonnegative, and have no fixed
jump with positive probability.

## References

* A. N. Angelopoulos, S. Bates, A. Fisch, L. Lei and T. Schuster, *Conformal Risk Control*,
  ICLR 2024, §1.1 and equation (4), p. 2; Theorem 1, p. 3,
  <https://proceedings.iclr.cc/paper_files/paper/2024/file/f3549ef9b5ff520a7e41ff3cc306ab2b-Paper-Conference.pdf>.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MathlibExt.Probability.Statistics.ConformalRiskControl

/-- **Conformal risk control for monotone bounded losses.** Let `n ≥ 1`, let `Λ ⊆ ℝ` have
greatest element `lamMax`, and let `L₁, …, Lₙ₊₁` be jointly measurable random real-valued
functions on `Λ`. Suppose their joint law is invariant under every permutation of the `n + 1`
coordinates and, almost surely, every path is nonincreasing, right-continuous, bounded above by
`B`, and at `lamMax` is at most `α`, where `α < B`.

Let `lamHat` be measurable. For each outcome, if the set

`{x | n/(n+1) * ((L₁(x) + ⋯ + Lₙ(x))/n) + B/(n+1) ≤ α}`

is nonempty, let the real value of `lamHat` be its greatest lower bound in `ℝ`; if it is empty, let
`lamHat = lamMax`, the convention in the source. Then the extended expected test loss is at most
`α`. The left-hand side below is the extended expectation of `Lₙ₊₁(lamHat)` as its
positive lower integral minus its negative lower integral; it agrees with the ordinary integral
whenever the selected loss is integrable.

`_hn`, `_hα` and `_hlamMax` are the source's standing assumptions.

Source: A. N. Angelopoulos, S. Bates, A. Fisch, L. Lei and T. Schuster, *Conformal Risk Control*,
ICLR 2024, §1.1 and equation (4), p. 2; Theorem 1, p. 3. The source assumes exchangeability,
not independence. Its separate lower bound is Theorem 2 and needs additional hypotheses. -/
theorem_wanted expectedLoss_le {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set ℝ) (lamMax : Λ) (_hlamMax : IsGreatest Λ (lamMax : ℝ))
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (_hn : 1 ≤ n)
    (L : Ω → Fin (n + 1) → Λ → ℝ) (lamHat : Ω → Λ) (B α : ℝ) (_hα : α < B)
    (hLmeas : ∀ i, Measurable fun p : Ω × Λ => L p.1 i p.2)
    (hlamHatMeas : Measurable lamHat)
    (hExchangeable : ∀ σ : Equiv.Perm (Fin (n + 1)),
      P.map (fun ω i x => L ω (σ i) x) = P.map (fun ω i x => L ω i x))
    (hpaths : ∀ᵐ ω ∂P, ∀ i,
      Antitone (L ω i) ∧
      (∀ x, ContinuousWithinAt (L ω i) (Ici x) x) ∧
      (∀ x, L ω i x ≤ B) ∧ L ω i lamMax ≤ α)
    (hlamHat : ∀ ω,
      let S : Set Λ := {x | (n : ℝ) / (n + 1) * ((∑ i : Fin n, L ω i.castSucc x) / n) +
        B / (n + 1) ≤ α}
      (S.Nonempty → IsGLB (Subtype.val '' S) (lamHat ω : ℝ)) ∧
        (¬S.Nonempty → lamHat ω = lamMax)) :
    (((∫⁻ ω, ENNReal.ofReal (L ω (Fin.last n) (lamHat ω)) ∂P : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (-L ω (Fin.last n) (lamHat ω)) ∂P : ℝ≥0∞) : EReal)) ≤
        (α : EReal)

end MathlibExt.Probability.Statistics.ConformalRiskControl
