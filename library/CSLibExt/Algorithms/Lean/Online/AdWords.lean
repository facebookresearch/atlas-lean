/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MatchingLowerBound
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Geometry.LinearProgramming
import CSLibExt.Algorithms.Lean.Online.CompetitiveFramework
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# The AdWords problem and its LP relaxation

`Instance` records a finite table of nonnegative real bids and strictly positive initial
budgets. For an instance `I`, the online run takes the budgets and `List.ofFn I.bid`, so rows
arrive in increasing query-index order. The deterministic policy sees only the previous rows
and the current row. Each query is assigned irrevocably to at most one bidder, with no fallback.
In truncated-spend mode, every proposal is accepted and pays the smaller of the bid and the
remaining budget, possibly zero. In all-or-nothing mode, a proposal is rejected if the bid
exceeds the remaining budget; otherwise it pays the full bid, including at equality. `run`
records assignments and adds the payments. Revenue is zero when there are no queries or no
bidders. There is no small-bid or bid-cap assumption.

In the unit-budget specialization with bids one on edges and zero elsewhere, `strategyOfMatcher`
uses the positive bids as neighbors. All-or-nothing settlement (`Ledger.step`) accepts such a
proposal only when the bidder still has its unit of budget, and then charges one.

`Instance.primalLP` represents the offline maximization of $\sum_{t,j} b_{tj} x_{tj}$ subject to
$x\geq 0$, $\sum_t b_{tj} x_{tj}\leq B_j$, and $\sum_j x_{tj}\leq 1$. The dual minimizes
$\sum_j B_j\alpha_j+\sum_t\beta_t$ with $\alpha,\beta\geq 0$ and
$\beta_t\geq b_{tj}(1-\alpha_j)$. Zero bids do not force fractions to zero, and empty sums are zero.
`Instance.primalObjective_eq_dualObjective_iff` characterizes equality for a feasible pair by
vanishing slack products. Together with weak duality (`Instance.primalObjective_le_dualObjective`),
such an equality certifies optimality on both sides.

`Instance.bidRatio_le_iff` identifies `Instance.bidRatio` as the least nonnegative $R$ with
$b_{tj}\leq R B_j$ for all pairs. It is zero on an empty grid, and the positive budgets ensure
that no quotient divides by zero.

## References

* Aranyak Mehta, Amin Saberi, Umesh Vazirani and Vijay Vazirani,
  [*AdWords and generalized online matching*](https://doi.org/10.1145/1284320.1284321),
  Journal of the ACM 54(5), Article 22 (2007), §§1, 1.1 and 6 (problem, unit-budget matching
  special case, and unequal budgets).
* Sébastien Lahaie, David M. Pennock, Amin Saberi and Rakesh V. Vohra, *Sponsored Search Auctions*,
  in *Algorithmic Game Theory*, Cambridge University Press (2007), pp. 699–716, §28.4.1,
  equation (28.11) and the dual immediately following it. We use one row per arrival (rather than
  aggregating repeated keywords), with capacity one, and name bidder and query prices `α` and `β`,
  respectively, the reverse of that chapter's naming.
* Aranyak Mehta, *Online Matching and Ad Allocation*, Foundations and Trends in Theoretical
  Computer Science 8(4), pp. 265–368 (2013), §5.2, p. 308 (capping bids at the remaining budget).
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.AdWords

open scoped BigOperators Matrix

/-- **AdWords instance data.** An instance has `q` queries and `b` bidders, indexed from zero by
`Fin q` and `Fin b`; either count may be zero. It records each bidder's strictly positive real
initial budget and each query–bidder pair's nonnegative real bid. Bids need not fit the initial
budgets, and zero bids are allowed. Query indices represent arrival order.

See Aranyak Mehta, Amin Saberi, Umesh Vazirani and Vijay Vazirani, *AdWords and generalized online
matching*, §§1, 1.1 and 6, for the budgeted input model. -/
structure Instance (q b : ℕ) where
  /-- Strictly positive initial budget of each bidder. -/
  budget : Fin b → ℝ
  /-- Every bidder's initial budget is positive. -/
  budget_pos : ∀ j, 0 < budget j
  /-- The nonnegative bids, indexed by query first and bidder second. -/
  bid : Fin q → Fin b → ℝ
  /-- Each bid is nonnegative. -/
  bid_nonneg : ∀ t j, 0 ≤ bid t j

/-- **AdWords spending conventions.** A proposed bidder pays the bid capped at the remaining
budget in `truncated` mode. In `allOrNothing` mode it pays the full bid if it fits; otherwise the
query remains unassigned. -/
inductive SpendMode where
  | truncated
  | allOrNothing
  deriving DecidableEq

/-- **State of a finite AdWords run.** The ledger stores each bidder's remaining budget,
the sum of payments so far, and the irrevocable assignments in arrival order. -/
structure Ledger (b : ℕ) where
  /-- The budget remaining for each bidder. -/
  remaining : Fin b → ℝ
  /-- Total revenue collected. -/
  revenue : ℝ
  /-- One entry per processed query, with `none` for an unassigned query. -/
  assignments : List (Option (Fin b))

variable {q b : ℕ}

/-- **Settle one query.** A missing proposal, or one that exceeds the proposed bidder's remaining
budget in all-or-nothing mode, appends `none` without changing money balances. Otherwise append
the chosen bidder and move the smaller of the bid and remaining budget from that bidder's
balance to revenue. When the bid fits this is the full bid. There is no fallback to another bidder.
This operation is intended for nonnegative bid rows and remaining budgets. -/
noncomputable def Ledger.step (L : Ledger b) (mode : SpendMode) (row : Fin b → ℝ)
    (proposal : Option (Fin b)) : Ledger b :=
  let skip := { L with assignments := L.assignments ++ [none] }
  match proposal with
  | none => skip
  | some j =>
      if mode = .allOrNothing ∧ L.remaining j < row j then skip
      else
        let payment := min (row j) (L.remaining j)
        ⟨Function.update L.remaining j (L.remaining j - payment), L.revenue + payment,
          L.assignments ++ [some j]⟩

/-- **Skipped query.** No proposal, or a proposal whose bid does not fit in all-or-nothing mode,
leaves the ledger unchanged except for recording one unassigned query. -/
theorem Ledger.step_of_skipped (L : Ledger b) (mode : SpendMode) (row : Fin b → ℝ)
    (proposal : Option (Fin b))
    (h : proposal = none ∨ ∃ j, proposal = some j ∧ mode = .allOrNothing ∧ L.remaining j < row j) :
    L.step mode row proposal = { L with assignments := L.assignments ++ [none] } := by
  rcases h with rfl | ⟨j, rfl, rfl, hj⟩
  · simp [Ledger.step]
  · simp [Ledger.step, hj]

/-- **Accepted query.** A truncated bid or an all-or-nothing bid that fits accepts the selected
bidder `j`. Only `j`'s remaining budget changes, by the amount added to revenue, and the ledger
records `some j`. The payment is `min (row j) (L.remaining j)`, including a possible zero. -/
theorem Ledger.step_of_accepted (L : Ledger b) (mode : SpendMode) (row : Fin b → ℝ) (j : Fin b)
    (h : mode = .truncated ∨ row j ≤ L.remaining j) :
    L.step mode row (some j) =
      ⟨Function.update L.remaining j (L.remaining j - min (row j) (L.remaining j)),
        L.revenue + min (row j) (L.remaining j), L.assignments ++ [some j]⟩ := by
  rcases h with rfl | hfit
  · simp [Ledger.step]
  · simp [Ledger.step, not_lt.mpr hfit]

/-- **Run a deterministic AdWords policy.** Fix a spending mode and the initial budgets (positive
on a valid instance). For each bid row in the finite list, `A` sees the whole prefix through that
row and proposes one bidder or none. Settle the proposal before seeing the next row; neither later
bids nor later proposals change an earlier assignment. With no rows the initial budgets are
unchanged, revenue is zero and there are no assignments.

Source: Aranyak Mehta, Amin Saberi, Umesh Vazirani and Vijay Vazirani, *AdWords and generalized
online matching*, Journal of the ACM 54(5), Article 22 (2007), §1 (read in the authors' copy,
https://people.eecs.berkeley.edu/~vazirani/pubs/adwords.pdf), for queries arriving online, each
assigned to a bidder, with the total revenue as the objective and the budgets respected; the two
spending modes and the option of leaving a query unassigned are this definition's conventions. -/
noncomputable def run (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
    (budget : Fin b → ℝ) (rows : List (Fin b → ℝ)) : Ledger b :=
  (CompetitiveFramework.run A rows).foldl
    (fun L (row, j) => L.step mode row j) ⟨budget, 0, []⟩

/-- **Empty AdWords run.** With no queries, no proposal is settled and the entire initial budget
remains for each bidder. -/
theorem run_nil (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
    (budget : Fin b → ℝ) : run mode A budget [] = ⟨budget, 0, []⟩ := by
  rw [run, CompetitiveFramework.run_nil (Req := Fin b → ℝ) (Ans := Option (Fin b)) (A := A),
    List.foldl_nil]

/-- **Extend an AdWords run by one query.** Keep the state reached on the old rows, then settle the
new proposal made using only those rows and the new row. -/
theorem run_append_singleton (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
    (budget : Fin b → ℝ) (rows : List (Fin b → ℝ)) (row : Fin b → ℝ) :
    run mode A budget (rows ++ [row]) =
      (run mode A budget rows).step mode row (A (rows ++ [row])) := by
  rw [run, CompetitiveFramework.run_append_singleton (A := A) rows row, List.foldl_append,
    List.foldl_cons, List.foldl_nil, run]

/-- **AdWords proposal from an online matcher.** Turn each observed row into a list of strictly
positive bidders in increasing index order and give those lists to the matcher's proposal rule.
Return `none` if the prefix is empty or the proposed bidder is not on the current neighbor list.
The rule returns only a proposal; it takes no budgets and makes no assignment or payment. -/
noncomputable def strategyOfMatcher (A : MatchingLowerBound.OnlineMatcher b) :
    List (Fin b → ℝ) → Option (Fin b) := fun seen =>
  let neighbors := fun (row : Fin b → ℝ) => (List.finRange b).filter (fun j => 0 < row j)
  match seen.getLast? with
  | none => none
  | some row => (A.choose (seen.dropLast.map neighbors) (neighbors row)).filter (fun j => 0 < row j)

/-- **Matcher proposal on a new row.** Filter the earlier rows and the current row to their
strictly positive bidders in increasing index order, and pass those lists to `OnlineMatcher.choose`.
Discard a proposal that is not a positive bidder for the current row. The remaining proposal is
not yet a budget-checked assignment. -/
theorem strategyOfMatcher_append_singleton (A : MatchingLowerBound.OnlineMatcher b)
    (rows : List (Fin b → ℝ)) (row : Fin b → ℝ) :
    strategyOfMatcher A (rows ++ [row]) =
      (A.choose (rows.map fun r => (List.finRange b).filter (fun j => 0 < r j))
        ((List.finRange b).filter (fun j => 0 < row j))).filter (fun j => 0 < row j) := by
  simp [strategyOfMatcher]

namespace Instance

open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry (LinearProgram)

variable (I : Instance q b)

private abbrev rowIndex : Fin b ⊕ Fin q ≃ Fin (b + q) := finSumFinEquiv
private abbrev columnIndex : Fin q × Fin b ≃ Fin (q * b) := finProdFinEquiv

private def fractionVector (x : Fin q → Fin b → ℝ) : Fin (q * b) → ℝ :=
  Function.uncurry x ∘ columnIndex.symm

private def priceVector (α : Fin b → ℝ) (β : Fin q → ℝ) : Fin (b + q) → ℝ :=
  Sum.elim α β ∘ rowIndex.symm

/-- Budget rows have the bid as coefficient in the corresponding bidder's columns; query rows
have coefficient one in the corresponding query's columns. The two sorts of row are disjoint. -/
private def lpMatrix : Matrix (Fin b ⊕ Fin q) (Fin q × Fin b) ℝ :=
  fun row (t, j) => match row with
    | .inl k => if j = k then I.bid t j else 0
    | .inr s => if t = s then 1 else 0

/-- **The AdWords primal as an inequality-form linear program.** Index one variable per
query–bidder pair by `finProdFinEquiv`, in query-major order. The objective coefficient is
that pair's bid. Constraints are the bidder rows (bounded by their budgets), followed by the
query rows (bounded by one), with indices given by `finSumFinEquiv`. Empty index types are
allowed. The program maximizes its objective over nonnegative vectors satisfying these rows.

Source: Sébastien Lahaie, David M. Pennock, Amin Saberi and Rakesh V. Vohra, *Sponsored Search
Auctions*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press (2007), pp. 699–716, §28.4.1, equation (28.11)
(not read; unverified), for the fractional relaxation; one row per arrival, with capacity one, is
this definition's convention. -/
def primalLP : LinearProgram (q * b) (b + q) where
  c := fun k => I.bid (columnIndex.symm k).1 (columnIndex.symm k).2
  b := Sum.elim I.budget (fun _ => 1) ∘ rowIndex.symm
  A := fun r k => I.lpMatrix (rowIndex.symm r) (columnIndex.symm k)

private theorem primalLP_mulVec (x : Fin q → Fin b → ℝ) (r : Fin b ⊕ Fin q) :
    (I.primalLP.A.mulVec (fractionVector x)) (rowIndex r) =
      Sum.elim (fun j => ∑ t, I.bid t j * x t j) (fun t => ∑ j, x t j) r := by
  rw [Matrix.mulVec, dotProduct, ← (columnIndex (q := q) (b := b)).sum_comp]
  simp only [primalLP, fractionVector, Function.comp_apply, Equiv.symm_apply_apply]
  cases r with
  | inl j => simp [lpMatrix, Fintype.sum_prod_type, ite_mul]
  | inr t =>
    simp only [lpMatrix, Sum.elim_inr, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Function.uncurry_apply_pair]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      simp [hst]
    · simp

private theorem primalLP_transpose_mulVec (α : Fin b → ℝ) (β : Fin q → ℝ) (t : Fin q) (j : Fin b) :
    (I.primalLP.Aᵀ.mulVec (priceVector α β)) (columnIndex (t, j)) = I.bid t j * α j + β t := by
  change (∑ i : Fin (b + q), I.primalLP.A i (columnIndex (t, j)) * priceVector α β i) = _
  rw [← (rowIndex (q := q) (b := b)).sum_comp]
  simp only [primalLP, priceVector, Function.comp_apply, Equiv.symm_apply_apply]
  simp [lpMatrix, Fintype.sum_sum_type, ite_mul]

/-- **Feasible fractions in the AdWords primal LP.** Fractions `x t j` are nonnegative, the total
fraction of any query assigned is at most one, and the sum of bid times fraction for each bidder
is at most that bidder's budget. Equivalently the flattened vector belongs to `primalLP.feasible`.
-/
def PrimalFeasible (x : Fin q → Fin b → ℝ) : Prop := fractionVector x ∈ I.primalLP.feasible

/-- **Feasible prices in the AdWords dual LP.** The bidder prices `α` and query prices `β` are
nonnegative, and each query price bounds every bid discounted by its bidder price:
$\beta_t \geq b_{tj}(1-\alpha_j)$.

Source: Sébastien Lahaie, David M. Pennock, Amin Saberi and Rakesh V. Vohra, *Sponsored Search
Auctions*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press (2007), pp. 699–716, §28.4.1, the dual of equation (28.11)
(not read; unverified); the names `α` for bidder prices and `β` for query prices are this
definition's convention. -/
structure DualFeasible (α : Fin b → ℝ) (β : Fin q → ℝ) : Prop where
  /-- The bidder prices are nonnegative. -/
  bidder_nonneg : ∀ j, 0 ≤ α j
  /-- The query prices are nonnegative. -/
  query_nonneg : ∀ t, 0 ≤ β t
  /-- The query price bounds every discounted bid on that query. -/
  bid_bound : ∀ t j, I.bid t j * (1 - α j) ≤ β t

/-- **Check primal feasibility constraint by constraint.** A fraction vector is feasible
exactly when all its entries are nonnegative, its budget rows fit, and its query rows fit. -/
theorem primalFeasible_iff {x : Fin q → Fin b → ℝ} :
    I.PrimalFeasible x ↔
      (∀ t j, 0 ≤ x t j) ∧ (∀ j, ∑ t, I.bid t j * x t j ≤ I.budget j) ∧
        (∀ t, ∑ j, x t j ≤ 1) := by
  rw [PrimalFeasible, LinearProgram.mem_feasible_iff]
  simp only [Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨hAx, hx⟩
    refine ⟨fun t j => ?_, fun j => ?_, fun t => ?_⟩
    · simpa [fractionVector] using hx (columnIndex (t, j))
    · have h := hAx (rowIndex (Sum.inl j))
      rw [primalLP_mulVec] at h
      simpa [primalLP] using h
    · have h := hAx (rowIndex (Sum.inr t))
      rw [primalLP_mulVec] at h
      simpa [primalLP] using h
  · rintro ⟨hx, hb, hq⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · obtain ⟨r, rfl⟩ := rowIndex.surjective i
      rw [primalLP_mulVec]
      cases r with
      | inl j => simpa [primalLP] using hb j
      | inr t => simpa [primalLP] using hq t
    · obtain ⟨⟨t, j⟩, rfl⟩ := columnIndex.surjective k
      simpa [fractionVector] using hx t j

/-- **Check dual feasibility constraint by constraint.** Bidder and query prices are feasible
exactly when each price is nonnegative and every discounted bid is bounded by its query price. -/
theorem dualFeasible_iff {α : Fin b → ℝ} {β : Fin q → ℝ} :
    I.DualFeasible α β ↔
      (∀ j, 0 ≤ α j) ∧ (∀ t, 0 ≤ β t) ∧ (∀ t j, I.bid t j * (1 - α j) ≤ β t) :=
  ⟨fun h => ⟨h.bidder_nonneg, h.query_nonneg, h.bid_bound⟩, fun ⟨ha, hb, hc⟩ => ⟨ha, hb, hc⟩⟩

/-- **Primal AdWords objective.** The value to maximize is the objective of `primalLP` on the
flattened vector of fractions, the dot product of bids and fractions over query–bidder pairs. -/
noncomputable def primalObjective (x : Fin q → Fin b → ℝ) : ℝ :=
  I.primalLP.objective (fractionVector x)

/-- **Dual AdWords objective.** The value to minimize is the dot product of the right-hand sides
(budgets and unit query capacities) and their respective prices.

Source: Sébastien Lahaie, David M. Pennock, Amin Saberi and Rakesh V. Vohra, *Sponsored Search
Auctions*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press (2007), pp. 699–716, §28.4.1, the dual of equation (28.11)
(not read; unverified). -/
noncomputable def dualObjective (α : Fin b → ℝ) (β : Fin q → ℝ) : ℝ :=
  I.primalLP.b ⬝ᵥ priceVector α β

/-- **Primal objective by query.** The pair-indexed dot product is the sum of the bid-weighted
fractions over bidders within each query and then over queries. -/
theorem primalObjective_eq_sum (x : Fin q → Fin b → ℝ) :
    I.primalObjective x = ∑ t, ∑ j, I.bid t j * x t j := by
  rw [primalObjective, LinearProgram.objective, ← comp_equiv_dotProduct_comp_equiv _ _
    (columnIndex (q := q) (b := b))]
  simp only [dotProduct, Fintype.sum_prod_type, primalLP, fractionVector, Function.comp_apply,
    Equiv.symm_apply_apply, Function.uncurry_apply_pair]

/-- **Dual objective by row type.** The dual value is the sum of budget times price over all
bidders, plus the sum of the query prices. -/
theorem dualObjective_eq_sum (α : Fin b → ℝ) (β : Fin q → ℝ) :
    I.dualObjective α β = (∑ j, I.budget j * α j) + ∑ t, β t := by
  rw [dualObjective, dotProduct, ← (rowIndex (q := q) (b := b)).sum_comp]
  simp only [primalLP, priceVector, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]

/-- **Weak duality for AdWords.** For any primal feasible fractions and dual feasible bidder and
query prices, the primal objective is at most the dual objective. -/
theorem primalObjective_le_dualObjective {x : Fin q → Fin b → ℝ} {α : Fin b → ℝ} {β : Fin q → ℝ}
    (hx : I.PrimalFeasible x) (hy : I.DualFeasible α β) :
    I.primalObjective x ≤ I.dualObjective α β := by
  have hx' := (LinearProgram.mem_feasible_iff I.primalLP).mp hx
  have hAy (k : Fin (q * b)) : I.primalLP.c k ≤ (I.primalLP.Aᵀ.mulVec (priceVector α β)) k := by
    obtain ⟨⟨t, j⟩, rfl⟩ := columnIndex.surjective k
    rw [primalLP_transpose_mulVec]
    simp only [primalLP, Equiv.symm_apply_apply]
    linarith only [hy.bid_bound t j]
  have hY (i : Fin (b + q)) : 0 ≤ priceVector α β i := by
    obtain ⟨r, rfl⟩ := rowIndex.surjective i
    cases r with
    | inl j => simpa [priceVector] using hy.bidder_nonneg j
    | inr t => simpa [priceVector] using hy.query_nonneg t
  rw [primalObjective, LinearProgram.objective]
  exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
    I.primalLP.A I.primalLP.b I.primalLP.c (fun k => hx'.2 k) (fun i => hx'.1 i) hY hAy

private theorem duality_gap (x : Fin q → Fin b → ℝ) (α : Fin b → ℝ) (β : Fin q → ℝ) :
    I.dualObjective α β - I.primalObjective x =
      (∑ j, α j * (I.budget j - ∑ t, I.bid t j * x t j)) +
      (∑ t, β t * (1 - ∑ j, x t j)) +
      ∑ t, ∑ j, (β t - I.bid t j * (1 - α j)) * x t j := by
  have hterm (t : Fin q) (j : Fin b) : (β t - I.bid t j * (1 - α j)) * x t j =
      α j * (I.bid t j * x t j) + β t * x t j - I.bid t j * x t j := by ring
  simp only [primalObjective_eq_sum, dualObjective_eq_sum, hterm]
  simp only [mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun t j => α j * (I.bid t j * x t j))]
  have hcomm : (∑ j, α j * I.budget j) = ∑ j, I.budget j * α j := by
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm]
  ring

/-- **Complementary slackness for AdWords.** For a feasible primal and dual pair, the objectives
are equal exactly when every bidder price times unused budget, every query price times unused
query capacity, and every primal fraction times its dual inequality slack are zero. -/
theorem primalObjective_eq_dualObjective_iff {x : Fin q → Fin b → ℝ} {α : Fin b → ℝ} {β : Fin q → ℝ}
    (hx : I.PrimalFeasible x) (hy : I.DualFeasible α β) :
    I.primalObjective x = I.dualObjective α β ↔
      (∀ j, α j * (I.budget j - ∑ t, I.bid t j * x t j) = 0) ∧
      (∀ t, β t * (1 - ∑ j, x t j) = 0) ∧
      (∀ t j, (β t - I.bid t j * (1 - α j)) * x t j = 0) := by
  obtain ⟨hx₀, hxB, hxQ⟩ := (I.primalFeasible_iff).mp hx
  have hb j := mul_nonneg (hy.bidder_nonneg j) (sub_nonneg.mpr (hxB j))
  have hq t := mul_nonneg (hy.query_nonneg t) (sub_nonneg.mpr (hxQ t))
  have hc t j := mul_nonneg (sub_nonneg.mpr (hy.bid_bound t j)) (hx₀ t j)
  rw [eq_comm, ← sub_eq_zero, duality_gap]
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hb j)
    (Finset.sum_nonneg fun t _ => hq t)) (Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun j _ => hc t j)]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun j _ => hb j)
    (Finset.sum_nonneg fun t _ => hq t)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j),
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hq t),
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Finset.sum_nonneg fun j _ => hc t j),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hc _ _), Finset.mem_univ, true_implies, and_assoc]

/-- **Bid-to-budget ratio.** The maximum of zero and all `bid t j / budget j`. Each budget is
strictly positive. In particular the ratio is zero if either of the two finite index sets is
empty (and also if all bids are zero). -/
noncomputable def bidRatio : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun (p : Option (Fin q × Fin b)) =>
    match p with
    | none => 0
    | some (t, j) => I.bid t j / I.budget j

/-- **Least nonnegative uniform bid bound.** A real number bounds the bid ratio from above if
and only if it is nonnegative and each bid is at most that number times its bidder's budget.
The nonnegativity clause makes the characterization valid even when there are no bids. -/
theorem bidRatio_le_iff {R : ℝ} : I.bidRatio ≤ R ↔ 0 ≤ R ∧ ∀ t j, I.bid t j ≤ R * I.budget j := by
  rw [bidRatio, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies]
  refine ⟨fun h => ⟨h none, fun t j => (div_le_iff₀ (I.budget_pos j)).mp (h (some (t, j)))⟩, ?_⟩
  rintro ⟨hR, h⟩ (_ | ⟨t, j⟩)
  · exact hR
  · exact (div_le_iff₀ (I.budget_pos j)).mpr (h t j)

end Instance
end Cslib.Algorithms.Lean.Online.AdWords
