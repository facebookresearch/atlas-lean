/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand

/-!
# Kelso–Crawford job-matching markets with gross substitutes

Firms hire sets of workers and each worker works for at most one firm, at a salary negotiated
with it. A Kelso–Crawford market (`KelsoCrawfordMarket`) gives each firm–worker pair a finite set
of feasible salaries, each worker a utility of working for each firm, strictly increasing in the
salary, and a utility of unemployment, and each firm a gross product of each set of workers, so
that its profit is quasilinear in salaries; each firm has a chosen hiring set at each salary
vector, maximizing its profit, and these chosen sets satisfy the gross-substitutes condition.
An allocation assigns each worker to at most one firm and gives her a salary; it can be
individually rational (`KelsoCrawfordMarket.IsIndividuallyRational`) and lie in the strict core
(`KelsoCrawfordMarket.IsStrictCore`).

## Implementation notes

A firm's profit-maximizing hiring sets at a salary vector are
`MechanismDesign.CombinatorialAuction.demand` of its gross product at those salaries, the bundles
being the sets of workers and the item prices the salaries. The gross-substitutes condition is
stated for the chosen hiring sets, so it is a condition on the market's choice of a maximizer at
each salary vector; Kelso and Crawford's condition (GS) asks instead, for each maximizer at the
lower salary vector, for some maximizer at the higher one, as
`MechanismDesign.CombinatorialAuction.IsGrossSubstitutes` does for nonnegative prices. With finitely
many workers, the condition on the chosen sets at all real salary vectors implies (GS) at all real
salary vectors, and so `IsGrossSubstitutes`: lowering the salaries of a maximizer slightly makes it
the only one, so it is the chosen set there; Kelso and Crawford ask (GS) only at integer salaries.
An allocation is an assignment `μ : W → Option F`, `none` for an unemployed worker, with a salary
vector `s : W → ℝ`, whose values at unemployed workers play no role. A firm alone, hiring no worker,
gets its gross product of the empty set, so a firm's individual rationality compares its profit with
that value.

## References

* A. S. Kelso, Jr. and V. P. Crawford, *Job matching, coalition formation, and gross
  substitutes*, Econometrica 50 (1982), 1483–1504, Section 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching

open Finset

/-- **Kelso–Crawford job-matching market.** For firms $F$ and workers $W$, a market consists of:
a finite set $S(f,w)$ of feasible salaries for each pair of a firm $f$ and a worker $w$ (a
bounded discrete grid of salaries); each worker $w$'s utility $u_w(f,s)$ of working for firm $f$
at salary $s$, strictly increasing in $s$, and her utility of unemployment; each firm $f$'s gross
product $y_f(A)$ of each finite set $A$ of workers, its profit from hiring $A$ at the salary
vector $s:W\to\mathbb{R}$ being $y_f(A)-\sum_{w\in A}s_w$; for each firm $f$ and salary vector $s$ a
chosen hiring set $C_f(s)$ maximizing this profit over all finite sets of workers; and the
gross-substitutes condition: for salary vectors $s\le s'$ (coordinatewise), every worker
$w\in C_f(s)$ with $s_w=s'_w$ belongs to $C_f(s')$.

Source: introduced here, for the discrete markets of A. S. Kelso, Jr. and V. P. Crawford, "Job
matching, coalition formation, and gross substitutes", Econometrica 50(6) (1982), 1483–1504 (read in
the copy of the published article posted on Crawford's website), Section 2 (pp. 1486–1488), which
are stated there with finitely many workers and firms, integer salaries, a utility $u^i(j;s)$
strictly increasing and continuous in the salary with the value $u^i(0;0)$ of unemployment, net
profits $\pi^j(C;s)=y^j(C)-\sum_{i\in C}s_{ij}$, the conditions (MP) and (NFL) on gross products,
and the gross-substitutes condition (GS) on the set $M^j(s)$ of all profit-maximizing sets of
workers: if $C\in M^j(s)$ and $s\le s'$, then some $C'\in M^j(s')$ contains the workers of $C$ whose
salaries did not change. -/
structure KelsoCrawfordMarket (F W : Type*) where
  /-- The feasible salaries `S(f, w)` of worker `w` at firm `f`. -/
  salaries : F → W → Finset ℝ
  /-- Worker `w`'s utility `u_w(f, s)` of working for firm `f` at salary `s`. -/
  utility : W → F → ℝ → ℝ
  utility_strictMono : ∀ w f, StrictMono (utility w f)
  /-- Worker `w`'s utility of unemployment. -/
  reservation : W → ℝ
  /-- Firm `f`'s gross product `y_f(A)` of hiring the set `A` of workers. -/
  product : F → Finset W → ℝ
  /-- Firm `f`'s chosen hiring set `C_f(s)` at the salary vector `s`. -/
  choice : F → (W → ℝ) → Finset W
  choice_mem_demand :
    ∀ f s, choice f s ∈ MechanismDesign.CombinatorialAuction.demand (product f) s
  grossSubstitutes :
    ∀ f (s s' : W → ℝ), s ≤ s' → ∀ w ∈ choice f s, s w = s' w → w ∈ choice f s'

namespace KelsoCrawfordMarket

variable {F W : Type*} (M : KelsoCrawfordMarket F W)

-- The workers whom the assignment `μ` gives to firm `f`.
def hired [Fintype W] [DecidableEq F] (μ : W → Option F) (f : F) : Finset W :=
  univ.filter fun w => μ w = some f

-- Firm `f`'s profit under the allocation `(μ, s)`: its gross product of the workers `μ` gives it,
-- minus their salaries.
def profit [Fintype W] [DecidableEq F] (μ : W → Option F) (s : W → ℝ) (f : F) : ℝ :=
  M.product f (hired μ f) - ∑ w ∈ hired μ f, s w

-- Worker `w`'s utility under the allocation `(μ, s)`: `u_w(f, s w)` if `μ` assigns her to the
-- firm `f`, and her utility of unemployment if it assigns her to no firm.
def payoff (μ : W → Option F) (s : W → ℝ) (w : W) : ℝ :=
  (μ w).elim (M.reservation w) fun f => M.utility w f (s w)

/-- **Individually rational allocation.** In a Kelso–Crawford market with finitely many workers,
an allocation $(\mu,s)$ assigns each worker $w$ to at most one firm $\mu(w)$ (`none` when she is
unemployed) at the salary $s_w$. It is individually rational if every worker assigned to a firm
$f$ has a feasible salary $s_w\in S(f,w)$ and utility $u_w(f,s_w)$ at least her utility of
unemployment, and every firm's profit $y_f(A_f)-\sum_{w\in A_f}s_w$, where $A_f$ is the set of
workers assigned to $f$, is at least its gross product $y_f(\varnothing)$ of hiring no worker.

Source: introduced here, for the individually rational allocations of A. S. Kelso, Jr. and V. P.
Crawford, "Job matching, coalition formation, and gross substitutes", Econometrica 50(6) (1982),
1483–1504 (read in the copy of the published article posted on Crawford's website), Section 2 (pp.
1486–1488), Definition D1, which assigns every worker to a firm, at a salary at least the salary
$\sigma_{ij}$ that makes her indifferent to unemployment, with every firm's net profit nonnegative,
where (NFL) makes the gross product of no worker zero. -/
def IsIndividuallyRational [Fintype W] [DecidableEq F] (μ : W → Option F) (s : W → ℝ) : Prop :=
  (∀ w f, μ w = some f → s w ∈ M.salaries f w ∧ M.reservation w ≤ M.utility w f (s w)) ∧
    ∀ f, M.product f ∅ ≤ M.profit μ s f

/-- **Strict core of a Kelso–Crawford market.** An individually rational allocation $(\mu,s)$ of a
Kelso–Crawford market with finitely many workers lies in the strict core if no firm $f$, finite
set $A$ of workers and feasible salaries $r_w\in S(f,w)$ for $w\in A$ make every member of
$\{f\}\cup A$ weakly better off and at least one of them strictly better off: every $w\in A$ with
$u_w(f,r_w)$ at least her utility under $(\mu,s)$ ($u_w(f',s_w)$ when assigned to $f'$, her
utility of unemployment otherwise), and $f$ with profit $y_f(A)-\sum_{w\in A}r_w$ at least its
profit under $(\mu,s)$, with a strict inequality for some worker of $A$ or for $f$.

Source: introduced here, for the discrete strict core of A. S. Kelso, Jr. and V. P. Crawford, "Job
matching, coalition formation, and gross substitutes", Econometrica 50(6) (1982), 1483–1504 (read in
the copy of the published article posted on Crawford's website), Section 2 (pp. 1486–1488),
Definition D2, which is stated there for allocations assigning every worker to a firm, with integer
salaries $r_{ij}$. -/
def IsStrictCore [Fintype W] [DecidableEq F] (μ : W → Option F) (s : W → ℝ) : Prop :=
  M.IsIndividuallyRational μ s ∧
    ¬ ∃ (f : F) (A : Finset W) (r : W → ℝ), (∀ w ∈ A, r w ∈ M.salaries f w) ∧
      (∀ w ∈ A, M.payoff μ s w ≤ M.utility w f (r w)) ∧
      M.profit μ s f ≤ M.product f A - ∑ w ∈ A, r w ∧
      ((∃ w ∈ A, M.payoff μ s w < M.utility w f (r w)) ∨
        M.profit μ s f < M.product f A - ∑ w ∈ A, r w)

/-- **Core of a Kelso–Crawford market.** An individually rational allocation $(\mu,s)$ of a
Kelso–Crawford market with finitely many workers lies in the core if no firm $f$, finite set $A$
of workers and feasible salaries $r_w\in S(f,w)$ for $w\in A$ make every member of $\{f\}\cup A$
strictly better off: every $w\in A$ with $u_w(f,r_w)$ above her utility under $(\mu,s)$
($u_w(f',s_w)$ when assigned to $f'$, her utility of unemployment otherwise), and $f$ with
profit $y_f(A)-\sum_{w\in A}r_w$ above its profit under $(\mu,s)$.

Source: introduced here, for the discrete core of A. S. Kelso, Jr. and V. P. Crawford, "Job
matching, coalition formation, and gross substitutes", Econometrica 50(6) (1982), 1483–1504 (read in
the copy of the published article posted on Crawford's website), Section 2 (pp. 1486–1488),
Definition D3, which is stated there for allocations assigning every worker to a firm, with integer
salaries $r_{ij}$. -/
def IsCore [Fintype W] [DecidableEq F] (μ : W → Option F) (s : W → ℝ) : Prop :=
  M.IsIndividuallyRational μ s ∧
    ¬ ∃ (f : F) (A : Finset W) (r : W → ℝ), (∀ w ∈ A, r w ∈ M.salaries f w) ∧
      (∀ w ∈ A, M.payoff μ s w < M.utility w f (r w)) ∧
      M.profit μ s f < M.product f A - ∑ w ∈ A, r w

end KelsoCrawfordMarket

end MathlibExt.GameTheory.Matching
