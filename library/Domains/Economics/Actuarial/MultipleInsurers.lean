/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Pareto optimal insurance with several insurers

A policyholder with a nonnegative loss $X \in L^p(P)$ shares it with finitely many insurers in
exchange for nonnegative premiums. Every agent evaluates risks by a functional on $L^p(P)$ that is
law-invariant, vanishes at $0$ and is translation invariant. A contract is feasible when each
insurer's evaluation of its share net of its premium is nonpositive and the policyholder's
evaluation of its retained share plus the premiums is at most its evaluation of the whole loss; it
is Pareto optimal when it is feasible and no feasible contract weakly lowers every evaluation and
strictly lowers one. This module defines the model and proves that every feasible contract
minimizing, among feasible contracts, the sum of the agents' evaluations of their shares is Pareto
optimal.

## Conventions

- The probability space is `P : Measure Ω` with `IsProbabilityMeasure P`, and risks are the
  elements of `Lp ℝ p P` for an exponent `p : ℝ≥0∞`; the source takes `1 ≤ p ≤ ∞`. A risk is
  nonnegative in the order of `Lp`, that is almost surely, and a real number `m` stands for the
  constant risk `Lp.const p P m`.
- The law of a risk `Y` is the image measure `P.map Y` of `P` under a representative of `Y`.
- The insurers form a finite type `ι`; the policyholder is not one of them.

## References

* [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
  approach*][asimit2018insurance] (not read; unverified).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Domains.Economics.Actuarial.MultipleInsurers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}

variable (P p) in
/-- **Risk evaluation.** Let $P$ be a probability measure on a measurable space $\Omega$ and
$p \in [0, \infty]$. A functional $\rho : L^p(P) \to \mathbb{R}$ on the real random variables in
$L^p(P)$, taken up to almost sure equality, is a risk evaluation when it is law-invariant,
$\rho(Y) = \rho(Z)$ whenever $Y$ and $Z$ have the same law under $P$, satisfies $\rho(0) = 0$, and
is translation invariant, $\rho(Y + m) = \rho(Y) + m$ for every real number $m$, read as a
constant risk.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2 (property (P2), law-invariance, $\rho(0) = 0$, feasibility
(2.2)))][asimit2018insurance] (not read; unverified). -/
def IsRiskEvaluation (ρ : Lp ℝ p P → ℝ) : Prop :=
  (∀ Y Z : Lp ℝ p P, P.map Y = P.map Z → ρ Y = ρ Z) ∧ ρ 0 = 0 ∧
    ∀ (Y : Lp ℝ p P) (m : ℝ), ρ (Y + Lp.const p P m) = ρ Y + m

-- Unfolds the unexposed definition, for computations in the tests.
theorem isRiskEvaluation_iff {ρ : Lp ℝ p P → ℝ} :
    IsRiskEvaluation P p ρ ↔ (∀ Y Z : Lp ℝ p P, P.map Y = P.map Z → ρ Y = ρ Z) ∧ ρ 0 = 0 ∧
      ∀ (Y : Lp ℝ p P) (m : ℝ), ρ (Y + Lp.const p P m) = ρ Y + m := by
  rw [IsRiskEvaluation]

variable (P p) in
/-- **Insurance market with several insurers.** Let $P$ be a probability measure on a measurable
space $\Omega$ and $p \in [0, \infty]$. A market consists of a policyholder's loss $X \in L^p(P)$
with $X \ge 0$ almost surely, a set $S$ of insurers, a risk evaluation
$\rho_i : L^p(P) \to \mathbb{R}$ (law-invariant, $\rho_i(0) = 0$ and translation invariant,
$\rho_i(Y + m) = \rho_i(Y) + m$ for every real constant $m$) for each insurer $i \in S$, and a
risk evaluation $\rho_{\mathrm{PH}} : L^p(P) \to \mathbb{R}$ with the same three properties for
the policyholder. Allowing every exponent $p$, where the page takes $1 \le p \le \infty$, is
introduced here.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2)][asimit2018insurance] (not read; unverified). -/
structure InsuranceMarket (ι : Type*) where
  /-- The policyholder's loss $X$. -/
  loss : Lp ℝ p P
  /-- The loss is nonnegative. -/
  loss_nonneg : 0 ≤ loss
  /-- The risk evaluation $\rho_i$ of insurer $i$. -/
  insurerRisk : ι → Lp ℝ p P → ℝ
  /-- The risk evaluation $\rho_{\mathrm{PH}}$ of the policyholder. -/
  holderRisk : Lp ℝ p P → ℝ
  /-- Every insurer evaluates risks by a risk evaluation. -/
  isRiskEvaluation_insurerRisk : ∀ i, IsRiskEvaluation P p (insurerRisk i)
  /-- The policyholder evaluates risks by a risk evaluation. -/
  isRiskEvaluation_holderRisk : IsRiskEvaluation P p holderRisk

variable (P p) in
/-- **Contract.** For a probability measure $P$ on a measurable space $\Omega$, an exponent
$p \in [0, \infty]$ and a set $S$ of insurers, a contract consists of a premium
$\pi_i \in \mathbb{R}$ for each insurer $i \in S$ and a risk allocation: a risk $X_i \in L^p(P)$
for each insurer $i \in S$ and a risk $X_{\mathrm{PH}} \in L^p(P)$ for the policyholder. Imposing
the conditions on premiums and shares separately, as admissibility, is introduced here.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2)][asimit2018insurance] (not read; unverified). -/
structure Contract (ι : Type*) where
  /-- The premium $\pi_i$ paid to insurer $i$. -/
  premium : ι → ℝ
  /-- The share $X_i$ of the loss borne by insurer $i$. -/
  insurerShare : ι → Lp ℝ p P
  /-- The share $X_{\mathrm{PH}}$ of the loss retained by the policyholder. -/
  holderShare : Lp ℝ p P

namespace InsuranceMarket

variable {ι : Type*} [Fintype ι]

/-- **Admissible contract.** In a market with loss $X$ and a finite set $S$ of insurers, a contract
with premiums $\pi_i$ and shares $X_i$ for the insurers $i \in S$ and share $X_{\mathrm{PH}}$ for
the policyholder is admissible when $\pi_i \ge 0$ and $X_i \ge 0$ almost surely for every
$i \in S$, $X_{\mathrm{PH}} \ge 0$ almost surely, and the shares add up to the loss,
$\sum_{i \in S} X_i + X_{\mathrm{PH}} = X$.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2)][asimit2018insurance] (not read; unverified). -/
def IsContract (M : InsuranceMarket P p ι) (c : Contract P p ι) : Prop :=
  (∀ i, 0 ≤ c.premium i) ∧ (∀ i, 0 ≤ c.insurerShare i) ∧ 0 ≤ c.holderShare ∧
    ∑ i, c.insurerShare i + c.holderShare = M.loss

-- Unfolds the unexposed definition, for computations in the tests.
theorem isContract_iff {M : InsuranceMarket P p ι} {c : Contract P p ι} :
    M.IsContract c ↔ (∀ i, 0 ≤ c.premium i) ∧ (∀ i, 0 ≤ c.insurerShare i) ∧
      0 ≤ c.holderShare ∧ ∑ i, c.insurerShare i + c.holderShare = M.loss := by
  rw [IsContract]

/-- **Insurer's evaluation of a contract.** In a market where insurer $i$ evaluates risks by the
functional $\rho_i$, insurer $i$ evaluates a contract giving it the share $X_i$ of the loss and the
premium $\pi_i$ by $\rho_i(X_i - \pi_i)$, the premium read as a constant risk.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2 (property (P2), law-invariance, $\rho(0) = 0$, feasibility
(2.2)))][asimit2018insurance] (not read; unverified). -/
noncomputable def insurerValue (M : InsuranceMarket P p ι) (c : Contract P p ι) (i : ι) : ℝ :=
  M.insurerRisk i (c.insurerShare i - Lp.const p P (c.premium i))

-- Unfolds the unexposed definition, for computations in the tests.
omit [Fintype ι] in
theorem insurerValue_eq {M : InsuranceMarket P p ι} {c : Contract P p ι} {i : ι} :
    M.insurerValue c i = M.insurerRisk i (c.insurerShare i - Lp.const p P (c.premium i)) := by
  rw [insurerValue]

/-- **Policyholder's evaluation of a contract.** In a market with a finite set $S$ of insurers
where the policyholder evaluates risks by the functional $\rho_{\mathrm{PH}}$, the policyholder
evaluates a contract with premiums $\pi_i$, $i \in S$, and retained share $X_{\mathrm{PH}}$ by
$\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i)$, the total premium read as a constant
risk.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2 (property (P2), law-invariance, $\rho(0) = 0$, feasibility
(2.2)))][asimit2018insurance] (not read; unverified). -/
noncomputable def holderValue (M : InsuranceMarket P p ι) (c : Contract P p ι) : ℝ :=
  M.holderRisk (c.holderShare + Lp.const p P (∑ i, c.premium i))

-- Unfolds the unexposed definition, for computations in the tests.
theorem holderValue_eq {M : InsuranceMarket P p ι} {c : Contract P p ι} :
    M.holderValue c = M.holderRisk (c.holderShare + Lp.const p P (∑ i, c.premium i)) := by
  rw [holderValue]

/-- **Feasible contract.** In a market with loss $X$, a finite set $S$ of insurers and risk
evaluations $\rho_i$ for the insurers $i \in S$ and $\rho_{\mathrm{PH}}$ for the policyholder, a
contract with premiums $\pi_i$ and shares $X_i$, $i \in S$, and $X_{\mathrm{PH}}$ is feasible when
it is admissible (every $\pi_i \ge 0$, every share nonnegative almost surely, and
$\sum_{i \in S} X_i + X_{\mathrm{PH}} = X$), $\rho_i(X_i - \pi_i) \le 0$ for every $i \in S$,
and $\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i) \le \rho_{\mathrm{PH}}(X)$.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 2 (property (P2), law-invariance, $\rho(0) = 0$, feasibility
(2.2)))][asimit2018insurance] (not read; unverified). -/
def IsFeasible (M : InsuranceMarket P p ι) (c : Contract P p ι) : Prop :=
  M.IsContract c ∧ (∀ i, M.insurerValue c i ≤ 0) ∧ M.holderValue c ≤ M.holderRisk M.loss

-- Unfolds the unexposed definition, for computations in the tests.
theorem isFeasible_iff {M : InsuranceMarket P p ι} {c : Contract P p ι} :
    M.IsFeasible c ↔
      M.IsContract c ∧ (∀ i, M.insurerValue c i ≤ 0) ∧ M.holderValue c ≤ M.holderRisk M.loss := by
  rw [IsFeasible]

/-- **Pareto optimal contract.** In a market with loss $X$, a finite set $S$ of insurers and risk
evaluations $\rho_i$ for the insurers $i \in S$ and $\rho_{\mathrm{PH}}$ for the policyholder, call
a contract with premiums $\pi_i$ and shares $X_i$, $i \in S$, and $X_{\mathrm{PH}}$ feasible when
every $\pi_i \ge 0$, every share is nonnegative almost surely,
$\sum_{i \in S} X_i + X_{\mathrm{PH}} = X$, $\rho_i(X_i - \pi_i) \le 0$ for every $i \in S$ and
$\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i) \le \rho_{\mathrm{PH}}(X)$. A contract
is Pareto optimal when it is feasible and no feasible contract makes every evaluation,
$\rho_i(X_i - \pi_i)$ for each $i \in S$ and $\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S}
\pi_i)$, weakly smaller with at least one of them strictly smaller.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Section 3, the definition of Pareto optimality)][asimit2018insurance] (not read;
unverified). -/
def IsParetoOptimal (M : InsuranceMarket P p ι) (c : Contract P p ι) : Prop :=
  M.IsFeasible c ∧ ¬ ∃ c' : Contract P p ι, M.IsFeasible c' ∧
    (∀ i, M.insurerValue c' i ≤ M.insurerValue c i) ∧ M.holderValue c' ≤ M.holderValue c ∧
    ((∃ i, M.insurerValue c' i < M.insurerValue c i) ∨ M.holderValue c' < M.holderValue c)

/-- **Sum of the evaluations of the shares.** In a market with a finite set $S$ of insurers and risk
evaluations $\rho_i$ for the insurers $i \in S$ and $\rho_{\mathrm{PH}}$ for the policyholder, the
sum $\sum_{i \in S} \rho_i(X_i) + \rho_{\mathrm{PH}}(X_{\mathrm{PH}})$ of every agent's evaluation
of its share of a contract with shares $X_i$, $i \in S$, and $X_{\mathrm{PH}}$; the premiums do not
enter.

Source: as defined on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
which credits [V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach* (Theorem 3.1)][asimit2018insurance] (not read; unverified). -/
noncomputable def riskSum (M : InsuranceMarket P p ι) (c : Contract P p ι) : ℝ :=
  ∑ i, M.insurerRisk i (c.insurerShare i) + M.holderRisk c.holderShare

-- Unfolds the unexposed definition, for computations in the tests.
theorem riskSum_eq {M : InsuranceMarket P p ι} {c : Contract P p ι} :
    M.riskSum c = ∑ i, M.insurerRisk i (c.insurerShare i) + M.holderRisk c.holderShare := by
  rw [riskSum]

/-- By translation invariance the premiums cancel: the evaluations of a contract add up to the sum
of the evaluations of the shares. -/
private theorem sum_insurerValue_add_holderValue (M : InsuranceMarket P p ι)
    (c : Contract P p ι) : ∑ i, M.insurerValue c i + M.holderValue c = M.riskSum c := by
  have hi (i : ι) : M.insurerValue c i = M.insurerRisk i (c.insurerShare i) - c.premium i := by
    rw [insurerValue, sub_eq_add_neg, ← map_neg, (M.isRiskEvaluation_insurerRisk i).2.2,
      sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun i _ => hi i, holderValue, M.isRiskEvaluation_holderRisk.2.2,
    riskSum, Finset.sum_sub_distrib]
  ring

/-- **Feasible contracts minimizing the sum of evaluations are Pareto optimal.** Let $P$ be a
probability measure, $p \in [0, \infty]$, and let a policyholder with a nonnegative loss
$X \in L^p(P)$ share it with the insurers $i$ of a finite set $S$. Each agent
$i \in S \cup \{\mathrm{PH}\}$ evaluates risks by a functional $\rho_i : L^p(P) \to \mathbb{R}$
that is law-invariant, has $\rho_i(0) = 0$ and is translation invariant,
$\rho_i(Y + m) = \rho_i(Y) + m$ for every real number $m$. A contract consists of premiums
$\pi_i \ge 0$ for $i \in S$ and nonnegative shares $X_i$ for $i \in S \cup \{\mathrm{PH}\}$ with
$\sum_{i \in S \cup \{\mathrm{PH}\}} X_i = X$; it is feasible if $\rho_i(X_i - \pi_i) \le 0$ for
every $i \in S$ and $\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i) \le
\rho_{\mathrm{PH}}(X)$. If a feasible contract minimizes
$\sum_{i \in S \cup \{\mathrm{PH}\}} \rho_i(X_i)$ among feasible contracts, then it is Pareto
optimal: no feasible contract makes every evaluation, $\rho_i(X_i - \pi_i)$ for $i \in S$ and
$\rho_{\mathrm{PH}}(X_{\mathrm{PH}} + \sum_{i \in S} \pi_i)$, weakly smaller with at least one
of them strictly smaller. Allowing every exponent $p$, not only $1 \le p \le \infty$, is
introduced here.

Source: as stated on the repository page
[Pareto optimal insurance with several insurers](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/insurance-contract-design/pareto-optimal-insurance-with-several-insurers.md),
one inclusion of the equality there, which credits [V. Asimit and T. J. Boonen, *Insurance with
multiple insurers: a game-theoretic approach* (Theorem 3.1)][asimit2018insurance] (not read;
unverified). -/
theorem isParetoOptimal_of_isFeasible_of_riskSum_le (M : InsuranceMarket P p ι)
    {c : Contract P p ι} (hc : M.IsFeasible c)
    (hmin : ∀ c' : Contract P p ι, M.IsFeasible c' → M.riskSum c ≤ M.riskSum c') :
    M.IsParetoOptimal c := by
  refine ⟨hc, ?_⟩
  rintro ⟨c', hc', hins, hhold, hstrict⟩
  have hlt : ∑ i, M.insurerValue c' i + M.holderValue c' <
      ∑ i, M.insurerValue c i + M.holderValue c := by
    rcases hstrict with ⟨j, hj⟩ | hh
    · exact add_lt_add_of_lt_of_le
        (Finset.sum_lt_sum (fun i _ => hins i) ⟨j, Finset.mem_univ j, hj⟩) hhold
    · exact add_lt_add_of_le_of_lt (Finset.sum_le_sum fun i _ => hins i) hh
  rw [sum_insurerValue_add_holderValue, sum_insurerValue_add_holderValue] at hlt
  exact (hmin c' hc').not_gt hlt

end InsuranceMarket

end Domains.Economics.Actuarial.MultipleInsurers
