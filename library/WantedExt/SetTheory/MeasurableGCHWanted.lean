/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable

/-!
# The generalized continuum hypothesis at a measurable cardinal

If the generalized continuum hypothesis holds below a measurable cardinal $\kappa$, it holds at
$\kappa$.

## References

* [P. Koepke, *Set Theory* (Section 22, Theorem 182)][koepke2018settheory] (not read; unverified)
* K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals*, 2019 (Corollary 32)
  (not read; unverified)
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.MeasurableGCHWanted

universe u

/-- **The generalized continuum hypothesis cannot first fail at a measurable cardinal.** Let
$\kappa$ be a measurable cardinal (`MetaMathlibExt.IsMeasurable`) and suppose that
$2^\lambda = \lambda^+$ for every infinite cardinal $\lambda < \kappa$, where $2^\lambda$ is
cardinal exponentiation and $\lambda^+$ is the successor cardinal of $\lambda$, the least cardinal
greater than $\lambda$. Then $2^\kappa = \kappa^+$.

Source: [P. Koepke, *Set Theory* (Section 22, Theorem 182)][koepke2018settheory] (not read;
unverified).

Source: K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals*, 2019
(Corollary 32) (not read; unverified). -/
theorem_wanted two_power_eq_succ_of_isMeasurable_of_gch {κ : Cardinal.{u}}
    (hκ : MetaMathlibExt.IsMeasurable κ)
    (hgch : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → μ < κ → (2 : Cardinal.{u}) ^ μ = Order.succ μ) :
    (2 : Cardinal.{u}) ^ κ = Order.succ κ

end MathlibExt.SetTheory.MeasurableGCHWanted
