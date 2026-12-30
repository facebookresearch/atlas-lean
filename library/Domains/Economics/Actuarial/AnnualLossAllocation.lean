/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.CappedLossLayer

/-!
# Deductibles, limits and annual loss allocation

The split of one year's gross loss into the loss the policyholder retains and the insurer's
payment, when an ordinary deductible and a payment limit apply to each occurrence or once to the
year's total eligible loss (`annualLossAllocation`).

## Main definitions

* `annualLossAllocation`: the year's retained loss and insurer payment, per occurrence or
  annual aggregate.
-/

@[expose] public section

namespace Domains.Economics.Actuarial

open MathlibExt.Probability.Finance.OptionPayoffs

-- Where a policy applies its deductible and payment limit: to each occurrence separately, or once
-- to the year's total eligible loss.
@[nolint docBlame]
inductive ApplicationUnit where
  | perOccurrence
  | annualAggregate

/-- **Deductibles, limits and annual loss allocation.** Let one year have $n \ge 0$ distinct
occurrences with eligible losses $x_1, \dots, x_n \ge 0$, let $u \ge 0$ be an additional,
ineligible loss, counted nowhere in the list, and let $G = u + \sum_i x_i$ be the gross loss.
Assume full payment within the insured layer, no coinsurance and no other coverage. For an
ordinary deductible $d \ge 0$ and a payment limit $L > 0$, the payment on an input $x$ is

$$h(x) = \min\{\max(x - d, 0), L\},$$

where $L$ is the width of the insured layer, which is exhausted at the ground-up loss $d + L$;
for an uncapped quote the outer minimum is omitted. The allocation of the year's gross loss is
the ordered pair $(R, I)$ of retained loss and insurer payment:

* per occurrence, both the deductible and the payment limit reset for each occurrence, with no
  annual cap, and $I = \sum_i h(x_i)$;
* annual aggregate, both terms apply once per year, with no per-occurrence deductible or limit,
  and $I = h(\sum_i x_i)$.

In either case, $R = G - I$: the ineligible loss, the deductibles and the eligible loss above the
payment limits stay with the policyholder.

Here `unit` is the unit of application and the occurrences are indexed by `Fin n`. The limit
argument is optional: a payment limit $L$ is passed as `some L`, and `none` is the uncapped
quote. The payment $h(x)$ is the ceded loss `cededLoss d L 1 x` of the layer at share one, and
the retained loss is $u$ plus the retained part $x - h(x)$ (`retainedLoss d L 1 x`) of each
input to $h$, which is $G - I$.

Allowing every real $d$, $L$, $u$ and $x_i$ is introduced here; the ranges above are the intended
ones.

Source: as defined on the repository page
`graph/roadmap/Economics/corporate-finance/insurance-and-risk-financing/annual-loss-allocation.md`,
which credits *Loss Data Analytics*,
[§3.4.1, “Policy Deductibles”](https://openacttexts.github.io/Loss-Data-Analytics/ChapSeverity.html#S:PolicyDeduct)
(ordinary deductible, per covered loss or per benefit period), and
[§3.4.2, “Policy Limits”](https://openacttexts.github.io/Loss-Data-Analytics/ChapSeverity.html#S:PolicyLimits)
(not read; unverified);
and *Loss Data Analytics*,
[§5.3, “Collective Risk Model”](https://openacttexts.github.io/Loss-Data-Analytics/ChapAggLossModels.html#S:AggLoss:CRM),
and [§5.3.2, “Stop-loss Insurance”](https://openacttexts.github.io/Loss-Data-Analytics/ChapAggLossModels.html#stop-loss-insurance)
(not read; unverified). -/
noncomputable def annualLossAllocation (unit : ApplicationUnit) (d : ℝ) (L : Option ℝ) (u : ℝ)
    {n : ℕ} (x : Fin n → ℝ) : ℝ × ℝ :=
  let ceded : ℝ → ℝ := fun s => match L with
    | some L => cededLoss d L 1 s
    | none => europeanCallPayoff s d
  let retained : ℝ → ℝ := fun s => match L with
    | some L => retainedLoss d L 1 s
    | none => s - europeanCallPayoff s d
  match unit with
  | .perOccurrence => (u + ∑ i, retained (x i), ∑ i, ceded (x i))
  | .annualAggregate => (u + retained (∑ i, x i), ceded (∑ i, x i))

end Domains.Economics.Actuarial
