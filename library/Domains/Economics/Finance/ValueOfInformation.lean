/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
public import Domains.Economics.Finance.RealOptionValue

/-!
# Expected value of information

For a finite one-shot decision with nonnegative (unnormalized) joint weights
`w ω e` over states and evidence outcomes, the expected value of imperfect
information `evii` is the value of acting after seeing the evidence minus the
best committed value. It is nonnegative (`evii_nonneg`), and it is zero
exactly when some single action is optimal under every evidence outcome in
the support (`evii_eq_zero_iff`). Perfect information is the diagonal special
case (`evii_diagonal_eq_optionValue_sub`), identifying EVPI with the real
option value of `RealOptionValue.optionValue` minus the best commitment; in
particular EVPI is nonnegative (`evpi_nonneg`).

## References

* H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory*, Harvard
  University (1961), Chapter 4, Section 5.
* S. Russell and P. Norvig, *Artificial Intelligence: A Modern Approach*,
  4th ed., Chapter 16 (value of information).
-/

@[expose] public section

namespace MathlibExt.Economics.Finance.ValueOfInformation

open MathlibExt.Probability.Decision.ValueOfInformation
open MathlibExt.Probability.FiniteProbability
open MathlibExt.Economics.Finance.RealOptionValue

/-- With nonnegative state weights `p` and diagonal evidence weights, the gain from information is
the real option value minus the best commitment. -/
theorem evii_diagonal_eq_optionValue_sub {α Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {actions : Finset α} {hne : actions.Nonempty}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (U : α → Ω → ℝ) :
    evii actions hne (fun ω e => if e = ω then p ω else 0) U =
      optionValue actions hne p U -
        actions.sup' hne (fun a => expectation p (U a)) := by
  have h_commit : ∀ a,
    commitValue (fun ω e => if e = ω then p ω else 0) U a = expectation p (U a) := by
    intro a
    simp only [commitValue, expectation]
    apply Finset.sum_congr rfl
    simp
  have h_informed : informedValue actions hne (fun ω e => if e = ω then p ω else 0) U =
    optionValue actions hne p U := by
    simp only [informedValue, optionValue, expectation]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul₀_sup' (hp e)]
    simp [ite_mul]
  simp only [evii]
  rw [h_informed]
  congr 1
  apply Finset.sup'_congr hne rfl
  intro a _
  exact h_commit a

/-- **Expected value of perfect information is nonnegative** (Raiffa and
Schlaifer, Chapter 4, Section 5) for nonnegative state weights `p`, as the diagonal special case. -/
theorem evpi_nonneg {α Ω : Type*} [Fintype Ω]
    {actions : Finset α} {hne : actions.Nonempty}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {U : α → Ω → ℝ} :
    0 ≤ optionValue actions hne p U -
      actions.sup' hne (fun a => expectation p (U a)) := by
  apply sub_nonneg.mpr
  exact maxCommitment_le_optionValue hp

end MathlibExt.Economics.Finance.ValueOfInformation
