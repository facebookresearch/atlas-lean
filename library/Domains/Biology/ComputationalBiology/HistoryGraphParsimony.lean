/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Multiset.Basic

@[expose] public section

/-!
# Cost functions and bound invariants for history graphs

Paten, Zerbino, Hickey and Haussler (2014) measure a history graph `G` of genome evolution by the
minimum, over its realisations (fully specified simple histories), of a cost function `c(s, r)` of
the substitution count `s` and rearrangement count `r`. A cost function is monotone and charges
positive cost to each extra substitution and each extra rearrangement. Their Theorem 1 bounds the
parsimony cost `C(G, c)` between `c` evaluated at two pairs of integer invariants of `G`, and the
bounds coincide when `G` is an ancestral variation graph (AVG).

This module formalizes the cost-function framework and the integer arithmetic the bounds rest on:

* `CostFunction`: a map `ℕ → ℕ → ℝ` strictly increasing in each argument.
* `CostFunction.mono`: monotonicity in both arguments together, the property the source's bound
  argument uses.
* `costBounds_consistent` and `avg_cost_pinned`: for componentwise ordered bounds the lower bound
  never exceeds the upper bound, and when the two counts coincide any value sandwiched between the
  given bounds equals them, the mechanism by which an AVG pins the parsimony cost.
* `moduleRepairCost`: the module lower-bound rearrangement count `r_l(G) = ∑_M (⌈|V_M|/2⌉ − 1)`,
  with its additivity and the per-module facts.

The graph-theoretic invariants `s_l, s_u, r_l, r_u` of a history graph and the parsimony cost
`C(G, c)` itself are defined over the thread and history graph structures of the source. Those
structures, and with them Theorem 1 (the bounds), the NP-hardness of `C(G, c)` (Lemma 4) and the
finite-search-space results (Theorems 2–4), need a development of history graphs that this module
does not contain; they are left as follow-up work and are not stated here.

## References

* B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, "A unifying model of genome evolution under
  parsimony", BMC Bioinformatics 15 (2014) 206, Lemmas 1, 4, 5, Theorems 1–4 and Methods.
-/

namespace Domains.Biology.ComputationalBiology.HistoryGraphParsimony

/-- A **cost function** assigns a real cost to a realisation with `s` substitutions and `r`
rearrangements. It is strictly increasing in each argument: one more substitution or one more
rearrangement costs strictly more. This is the source's monotone cost function with positive
substitution and rearrangement costs.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, "A unifying model of genome evolution
under parsimony", BMC Bioinformatics 15 (2014) 206, Results ("Simple histories"), the definition of
a cost function monotone in the numbers of substitutions and rearrangements with each event type
costing more than none. -/
structure CostFunction where
  /-- The cost of a realisation with `s` substitutions and `r` rearrangements. -/
  cost : ℕ → ℕ → ℝ
  /-- Each additional substitution costs strictly more. -/
  cost_lt_substitution : ∀ s r, cost s r < cost (s + 1) r
  /-- Each additional rearrangement costs strictly more. -/
  cost_lt_rearrangement : ∀ s r, cost s r < cost s (r + 1)

namespace CostFunction

/-- The cost is monotone in the substitution count. Derived here from the one-step increase
`cost_lt_substitution`. -/
theorem mono_substitution (c : CostFunction) (r : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    c.cost s₁ r ≤ c.cost s₂ r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c.cost_lt_substitution _ _).le

/-- The cost is monotone in the rearrangement count. Derived here from the one-step increase
`cost_lt_rearrangement`. -/
theorem mono_rearrangement (c : CostFunction) (s : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    c.cost s r₁ ≤ c.cost s r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c.cost_lt_rearrangement _ _).le

/-- **Monotonicity of a cost function.** If `s₁ ≤ s₂` and `r₁ ≤ r₂`, then
`c.cost s₁ r₁ ≤ c.cost s₂ r₂`.

Derived here from the one-step increases of a cost function (`cost_lt_substitution`,
`cost_lt_rearrangement`). The source invokes this monotonicity when it turns the per-count bounds
into a bound on the cost in the proof of Theorem 1 (Methods).

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Results ("Simple histories"), the cost-function definition. -/
theorem mono (c : CostFunction) {s₁ s₂ r₁ r₂ : ℕ} (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) :
    c.cost s₁ r₁ ≤ c.cost s₂ r₂ :=
  (c.mono_substitution r₁ hs).trans (c.mono_rearrangement s₂ hr)

end CostFunction

/-- **The parsimony bounds are consistent.** For a cost function `c`, if the lower-bound counts are
at most the upper-bound counts (as the source's `s_l ≤ s_u` and `r_l ≤ r_u` give for a history
graph), the lower bound `c(s_l, r_l)` does not exceed the upper bound `c(s_u, r_u)`. This is the
arithmetic consequence of monotonicity; the ordering of the counts themselves is the source's
result, not proved here.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 ("Bounds on cost"). -/
theorem costBounds_consistent (c : CostFunction) {sl su rl ru : ℕ} (hs : sl ≤ su) (hr : rl ≤ ru) :
    c.cost sl rl ≤ c.cost su ru :=
  c.mono hs hr

/-- **An AVG pins the parsimony cost.** When the lower and upper bound counts coincide, as the
source's `s_l = s_u` and `r_l = r_u` give for an ancestral variation graph, any value `C` already
known to lie between the two bounds equals them. Fed Theorem 1's sandwich and the AVG equalities
this gives `C(G, c) = c(s_l, r_l)`; the sandwich and the equalities are the source's results, and
this lemma only draws the arithmetic conclusion from them.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 ("with equality throughout when `G` is an AVG"). -/
theorem avg_cost_pinned (c : CostFunction) {sl su rl ru : ℕ} (hs : sl = su) (hr : rl = ru)
    {C : ℝ} (hlo : c.cost sl rl ≤ C) (hhi : C ≤ c.cost su ru) : C = c.cost sl rl := by
  have h : c.cost su ru = c.cost sl rl := by rw [hs, hr]
  exact le_antisymm (h ▸ hhi) hlo

/-- The contribution `⌈v/2⌉ − 1` of a module of `v` sides to the rearrangement lower bound `r_l`,
one summand of the source's printed sum. It is a lower-bound summand, not the exact number of DCJ
operations a module needs: the source distinguishes the lower count `r_l` from the upper count
`r_u` (its Figure 2(B) has 3 against 6) and proves the lower bound by tracking it under graph
reductions and matching simple-history costs (Methods, Lemma 23), not by a side-resolving
construction. (`⌈v/2⌉` is `(v + 1) / 2` in `ℕ`; for `v = 0` the `ℕ` subtraction truncates to `0` by
convention, though an actual module component is nonempty.)

Derived here: isolating a single summand of the printed sum, and the natural-number encoding.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 ("Bounds on cost") and Methods, Lemma 23 (the rearrangement lower bound `r_l`). -/
def moduleRepair (v : ℕ) : ℕ := (v + 1) / 2 - 1

/-- The rearrangement lower bound `r_l(G) = ∑_M (⌈|V_M|/2⌉ − 1)`, summed over the sizes of the
modules of the module graph.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 ("Bounds on cost") and Methods, Lemma 23. -/
def moduleRepairCost (sizes : Multiset ℕ) : ℕ := (sizes.map moduleRepair).sum

/-- The empty module graph contributes nothing to the lower bound. -/
@[simp] theorem moduleRepairCost_zero : moduleRepairCost 0 = 0 := rfl

/-- The lower bound is additive over a disjoint union of module graphs; an elementary consequence of
the summation formula. -/
theorem moduleRepairCost_add (s t : Multiset ℕ) :
    moduleRepairCost (s + t) = moduleRepairCost s + moduleRepairCost t := by
  simp only [moduleRepairCost, Multiset.map_add]
  exact Multiset.sum_add _ _

/-- A module contributes zero to the lower bound exactly when it has at most two sides; an
elementary arithmetic fact about the summand, not a claim that such a module needs no
rearrangement. -/
theorem moduleRepair_eq_zero_iff {v : ℕ} : moduleRepair v = 0 ↔ v ≤ 2 := by
  unfold moduleRepair; omega

/-- The summand never exceeds `v − 1`; a derived numerical bound on the contribution, not a
construction resolving one side at a time.

Derived here from the formula of `moduleRepair`. -/
theorem moduleRepair_le (v : ℕ) : moduleRepair v ≤ v - 1 := by
  unfold moduleRepair; omega

/-- Hence the lower bound is at most `∑_M (|V_M| − 1)`; an elementary consequence of the per-module
bound. -/
theorem moduleRepairCost_le (sizes : Multiset ℕ) :
    moduleRepairCost sizes ≤ (sizes.map fun v => v - 1).sum := by
  induction sizes using Multiset.induction with
  | empty => simp [moduleRepairCost]
  | cons a s ih =>
    simp only [moduleRepairCost, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    exact add_le_add (moduleRepair_le a) ih

end Domains.Biology.ComputationalBiology.HistoryGraphParsimony
