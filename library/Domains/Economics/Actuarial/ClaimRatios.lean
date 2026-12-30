/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Earned exposure and observed claim ratios

Fix a coverage, an observation period, a valuation date and an exposure unit. A class of risks
is observed through its earned exposure `e > 0`, the coverage provided during the period in that
unit, its number `n` of observed claims, and the recorded losses `x_k ≥ 0` of those claims on a
common basis, a zero payment being a recorded loss of zero. With the total loss `L = ∑_k x_k`
(zero when `n = 0`), its claim frequency is `n / e`, its loss cost `L / e`, and, when `n > 0`,
its mean severity `L / n`; a class with no claims has no observed mean severity.

## Main definitions

* `Domains.Economics.Actuarial.ClaimRecord`: the observations of a class.
* `ClaimRecord.frequency`: the number of claims per unit of exposure.
* `ClaimRecord.lossCost`: the total loss per unit of exposure.
* `ClaimRecord.severity`: the total loss per claim, `none` for a class with no claims.

## Implementation notes

The losses of a record are indexed by its claims, `Fin n`, so the count and the losses are of
the same claims. `ClaimRecord.totalLoss` (undocumented) is the total loss `L`. The mean severity
is an `Option ℝ`: a class with no claims has none, where a division by zero would give `0`. The
undocumented lemmas `severity_eq_none_iff` and `severity_of_pos` unfold it.

## References

* G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016):
  ch. 1, "Basic Insurance Terms" (p. 2) and "Basic Insurance Ratios" (pp. 7–8); ch. 6, "Common
  Ratios Involving Loss Statistics" (pp. 93–94).
-/

@[expose] public section

namespace Domains.Economics.Actuarial

/-- **Observed claim record of a class.** For a fixed coverage, observation period, valuation
date and exposure unit, the observations of one class of risks: its earned exposure `e > 0`, the
coverage provided during the period, in units of exposure; its number `n` of observed claims;
and the recorded loss `x_k ≥ 0` of its `k`-th claim for `k < n`, all on a common basis, where a
claim with a recorded payment of zero has the loss `0`.

The source's version: Werner and Modlin write that earned exposures "represent the portion of
the written exposures for which coverage has already been provided as of a certain point in
time".

Source: G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016),
ch. 1, "Basic Insurance Terms", p. 2. -/
structure ClaimRecord where
  /-- The earned exposure. -/
  exposure : ℝ
  /-- The earned exposure is positive. -/
  exposure_pos : 0 < exposure
  /-- The number of observed claims. -/
  count : ℕ
  /-- The recorded loss of each observed claim. -/
  loss : Fin count → ℝ
  /-- Every recorded loss is nonnegative. -/
  loss_nonneg : ∀ k, 0 ≤ loss k

namespace ClaimRecord

/-- **Total loss of a class.** In the observed claim record of a class, with recorded losses
$x_1, \dots, x_n \ge 0$ on its $n$ observed claims, the total loss is $L = \sum_{k=1}^{n} x_k$;
when $n = 0$ the sum is empty and the total loss is $0$.

Source: as defined on the repository page `loss-cost.md` in the folder
`claim-frequency-severity-and-loss-cost/` of `graph/roadmap/Economics/actuarial-mathematics/`,
which credits [G. Werner and C. Modlin, *Basic Ratemaking*][wernerModlin2016BasicRatemaking]
(ch. 1, Basic Insurance Ratios (pure premium), and ch. 6, Common Ratios Involving Loss
Statistics) (not read; unverified). -/
noncomputable def totalLoss (r : ClaimRecord) : ℝ := ∑ k, r.loss k

/-- **Claim frequency of a class.** For an observed claim record with earned exposure `e` and
`n` observed claims, the claim frequency `f = n / e`, in claims per unit of exposure.

The source's version: Werner and Modlin write that frequency "is normally calculated as" the
number of claims divided by the number of exposures, and add: "Normally, the numerator is the
number of reported claims and the denominator is the number of earned exposures."

Source: G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016),
ch. 1, "Basic Insurance Ratios", p. 7, and ch. 6, "Common Ratios Involving Loss Statistics",
p. 93. -/
noncomputable def frequency (r : ClaimRecord) : ℝ := r.count / r.exposure

/-- **Loss cost of a class.** For an observed claim record with earned exposure `e` and recorded
losses `x_k`, the loss cost `c = L / e`, where `L = ∑_k x_k` is the total recorded loss (zero for
a class with no claims), in currency per unit of exposure.

The source's version: Werner and Modlin write that pure premium, "also known as loss cost or
burning cost", "is calculated as" the losses divided by the number of exposures.

Source: G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016),
ch. 1, "Basic Insurance Ratios", p. 8, and ch. 6, "Common Ratios Involving Loss Statistics",
p. 94. -/
noncomputable def lossCost (r : ClaimRecord) : ℝ := r.totalLoss / r.exposure

/-- **Mean severity of a class.** For an observed claim record with `n` observed claims and
recorded losses `x_k`, the mean severity is `some (L / n)` when `n > 0`, where `L = ∑_k x_k` is
the total recorded loss, in currency per claim; a class with no claims has no observed mean
severity, `none`.

The source's version: Werner and Modlin write that severity "is calculated as" the losses
divided by the number of claims.

Source: G. Werner and C. Modlin, *Basic Ratemaking*, 5th ed., Casualty Actuarial Society (2016),
ch. 1, "Basic Insurance Ratios", p. 7, and ch. 6, "Common Ratios Involving Loss Statistics",
p. 94. -/
noncomputable def severity (r : ClaimRecord) : Option ℝ :=
  if r.count = 0 then none else some (r.totalLoss / r.count)

theorem severity_eq_none_iff (r : ClaimRecord) : r.severity = none ↔ r.count = 0 := by
  unfold severity
  split_ifs with h <;> simp [h]

theorem severity_of_pos (r : ClaimRecord) (h : 0 < r.count) :
    r.severity = some (r.totalLoss / r.count) := by
  unfold severity
  rw [ite_eq_right h.ne']

end ClaimRecord

end Domains.Economics.Actuarial
