/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Equality subgraph and flow network of a Fisher price vector

A buyer is adjacent to every good maximizing utility per unit of money. Arcs run from the
source to goods, from goods to adjacent buyers, and from buyers to the sink.

## Main definitions and results

* `MathlibExt.Economics.PriceNetwork.fromMarket` equips a linear Fisher market with prices.
* `MathlibExt.Economics.PriceNetwork.edge_iff` matches the cross-multiplied utility comparisons
  in the equilibrium conditions, without assuming equilibrium.
* `MathlibExt.Economics.PriceNetwork.cut_eq` computes a cut from the prices, budgets and
  neighborhood. The extended nonnegative reals allow equality arcs to have infinite capacity.
* `MathlibExt.Economics.PriceNetwork.invariant_iff` identifies the least cut value under the
  Invariant. The reference for these definitions appears under `invariant`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Economics.PriceNetwork

open Finset
open scoped ENNReal

/-- Positive prices for unit-supply goods, positive buyer budgets and nonnegative linear
utility rates. Each buyer values some good, but a good need not have a buyer who values it.
The network uses finite index types. -/
structure Data (B G : Type*) where
  /-- Money available to each buyer. -/
  budget : B → ℝ
  /-- Utility of one unit of a good for a buyer. -/
  utility : B → G → ℝ
  /-- Price of one unit of a good. -/
  price : G → ℝ
  /-- Every budget is positive. -/
  budget_pos : ∀ i, 0 < budget i
  /-- No buyer has negative utility for a good. -/
  utility_nonneg : ∀ i j, 0 ≤ utility i j
  /-- Each buyer values at least one good positively. -/
  exists_valued_good : ∀ i, ∃ j, 0 < utility i j
  /-- Every price is positive. -/
  price_pos : ∀ j, 0 < price j

variable {B G : Type*}

/-- One unit of each good is available. -/
def supply : G → ℝ := fun _ => 1

/-- Add positive prices to a `LinearFisherMarket`, dropping only the requirement that every
good be valued by some buyer. -/
def fromMarket (L : LinearFisherMarket B G) (p : G → ℝ) (hp : ∀ j, 0 < p j) : Data B G :=
  ⟨L.budget, L.utility, p, L.budget_pos, L.utility_nonneg, L.exists_valued_good, hp⟩

/-- For finitely many buyers and positive prices, `fromMarket` preserves budgets and utility
rates, uses the given prices, and has the unit supplies of `LinearFisherMarket.IsFeasible`. -/
lemma fromMarket_spec [Fintype B] (L : LinearFisherMarket B G) (p : G → ℝ)
    (hp : ∀ j, 0 < p j) (x : B → G → ℝ) :
    (fromMarket L p hp).budget = L.budget ∧ (fromMarket L p hp).utility = L.utility ∧
    (fromMarket L p hp).price = p ∧
    (LinearFisherMarket.IsFeasible x ↔ (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i, x i j ≤ supply j) :=
  ⟨rfl, rfl, rfl, Iff.rfl⟩

variable [Fintype G] (M : Data B G)

/-- The bang per buck of buyer `i`: the maximum utility-to-price ratio over all goods. -/
def bangPerBuck (i : B) : ℝ :=
  univ.sup' (by obtain ⟨j, _⟩ := M.exists_valued_good i; exact ⟨j, mem_univ j⟩)
    (fun j => M.utility i j / M.price j)

/-- Good `j` and buyer `i` form an equality edge if their ratio attains the maximum.
All ties are included. -/
def Edge (j : G) (i : B) : Prop := M.utility i j / M.price j = bangPerBuck M i

/-- For finitely many goods, the bang per buck of each buyer is attained and bounds all ratios
by `Finset.exists_mem_eq_sup'` and `Finset.le_sup'`. The buyer values at least one good. -/
lemma isGreatest_bangPerBuck (i : B) :
    IsGreatest (Set.range fun j => M.utility i j / M.price j) (bangPerBuck M i) := by
  obtain ⟨j, _⟩ := M.exists_valued_good i
  let f := fun k => M.utility i k / M.price k
  obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' (show (univ : Finset G).Nonempty from ⟨j, mem_univ j⟩) f
  refine ⟨⟨k, hk.symm⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact le_sup' f (mem_univ a)

/-- With finite goods and positive prices, an equality edge is exactly the comparison for all
competing goods used by `LinearFisherMarket.SatisfiesEquilibriumConditions`. This uses
`div_le_div_iff₀` and does not require that every good have a valuing buyer. -/
lemma edge_iff (j : G) (i : B) :
    Edge M j i ↔ ∀ k, M.utility i k * M.price j ≤ M.utility i j * M.price k := by
  have h := isGreatest_bangPerBuck M i
  constructor
  · intro e k
    unfold Edge at e
    rw [← div_le_div_iff₀ (M.price_pos k) (M.price_pos j), e]
    exact h.2 ⟨k, rfl⟩
  · intro he
    obtain ⟨k, hk⟩ := h.1
    apply le_antisymm (h.2 ⟨j, rfl⟩)
    rw [← hk]
    exact (div_le_div_iff₀ (M.price_pos k) (M.price_pos j)).mpr (he k)

/-- The four disjoint classes of vertices of the price network. -/
inductive Node (B G : Type*) where
  /-- The source. -/
  | source
  /-- The vertex for good `j`. -/
  | good (j : G)
  /-- The vertex for buyer `i`. -/
  | buyer (i : B)
  /-- The sink. -/
  | sink

open Classical in
/-- Directed capacities: the price of the available unit from source to good, infinity from
good to buyer on each equality edge, and the buyer's budget from buyer to sink. All other
capacities vanish. -/
def capacity : Node B G → Node B G → ℝ≥0∞
  | .source, .good j => ENNReal.ofReal (M.price j * supply j)
  | .good j, .buyer i => if Edge M j i then ⊤ else 0
  | .buyer i, .sink => ENNReal.ofReal (M.budget i)
  | _, _ => 0

/-- With finitely many goods and positive prices, the arc from the source to good `j` has
capacity equal to its price and the arc from buyer `i` to the sink has capacity equal to the
budget. The arc from `j` to `i` has infinite capacity exactly for the maximizing comparisons
in `LinearFisherMarket.SatisfiesEquilibriumConditions`, by `edge_iff`. -/
lemma capacity_spec (j : G) (i : B) :
    capacity M .source (.good j) = ENNReal.ofReal (M.price j) ∧
    (capacity M (.good j) (.buyer i) = ⊤ ↔
      ∀ k, M.utility i k * M.price j ≤ M.utility i j * M.price k) ∧
    capacity M (.buyer i) .sink = ENNReal.ofReal (M.budget i) := by
  rw [← edge_iff]
  by_cases e : Edge M j i <;> simp [capacity, supply, e]

/-- The money of a set of goods: their total price. -/
def goodsMoney (S : Finset G) : ℝ := ∑ j ∈ S, M.price j

/-- The money of a set of buyers: their total budget. -/
def buyerMoney (T : Finset B) : ℝ := ∑ i ∈ T, M.budget i

variable [Fintype B]

open Classical in
/-- The neighborhood of `S` consists of the buyers adjacent to at least one good in `S`. -/
def neighbors (S : Finset G) : Finset B := univ.filter fun i => ∃ j ∈ S, Edge M j i

open Classical in
/-- An `s`–`t` cut has the source, the goods `S` and the buyers `T` on the source side,
with the sink and all remaining vertices on the other side. Sum the capacities of the arcs
leaving the source side, counting each of the three layers once. -/
def cut (S : Finset G) (T : Finset B) : ℝ≥0∞ :=
  (∑ j ∈ univ \ S, capacity M .source (.good j)) +
    (∑ j ∈ S, ∑ i ∈ univ \ T, capacity M (.good j) (.buyer i)) +
    ∑ i ∈ T, capacity M (.buyer i) .sink

/-- For finite sets of goods and buyers with positive prices and budgets, unit supplies and
nonnegative utility rates, each buyer valuing some good, the Invariant says that the cut
isolating the source has minimum capacity among all source–sink cuts.

Source: N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium
via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008,
<https://doi.org/10.1145/1411509.1411512>: Section 3, the bang per buck, the equality subgraph,
the network $N(p)$ and the Invariant, and Section 5, the money $m$ and the neighborhood $\Gamma$.
Locators refer to the published article, copy on the fourth author's university page,
pages 22:6–22:8 (not read; unverified). -/
def invariant : Prop := ∀ S T, cut M ∅ ∅ ≤ cut M S T

open Classical in
/-- For finite goods and buyers, the cut has capacity equal to the price of goods outside `S`
plus the budgets of buyers in `T` if `T` contains every neighbor of `S`, and infinity otherwise. -/
lemma cut_eq (S : Finset G) (T : Finset B) :
    cut M S T = if neighbors M S ⊆ T then
      ENNReal.ofReal (goodsMoney M (univ \ S)) + ENNReal.ofReal (buyerMoney M T) else ⊤ := by
  unfold cut
  split
  next h =>
    have zero : (∑ j ∈ S, ∑ i ∈ univ \ T, capacity M (.good j) (.buyer i)) = 0 := by
      refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
      have hn : ¬Edge M j i := fun e => (mem_sdiff.mp hi).2
        (h (mem_filter.mpr ⟨mem_univ i, j, hj, e⟩))
      simp [capacity, hn]
    rw [zero, add_zero, goodsMoney, buyerMoney,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => (M.price_pos j).le),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => (M.budget_pos i).le)]
    simp [capacity, supply]
  next h =>
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp h
    obtain ⟨j, hj, e⟩ := (mem_filter.mp hi).2
    have inf : (∑ j ∈ S, ∑ i ∈ univ \ T, capacity M (.good j) (.buyer i)) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨j, hj, ENNReal.sum_eq_top.mpr
        ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiT⟩, by simp [capacity, e]⟩⟩
    simp [inf]

/-- For a finite price network, the cut isolating the source has capacity equal to the total
price of the goods, by `cut_eq`. -/
lemma cut_empty : cut M ∅ ∅ = ENNReal.ofReal (goodsMoney M univ) := by
  rw [cut_eq]
  simp [neighbors, buyerMoney]

/-- For finite buyers and goods, the Invariant holds exactly when the total price of all
goods is the least of the cut capacities. The source-only value is `cut_empty`. -/
lemma invariant_iff :
    invariant M ↔ IsLeast (Set.range fun z : Finset G × Finset B => cut M z.1 z.2)
      (ENNReal.ofReal (goodsMoney M univ)) := by
  rw [← cut_empty]
  constructor
  · intro h
    refine ⟨⟨(∅, ∅), rfl⟩, ?_⟩
    rintro _ ⟨⟨S, T⟩, rfl⟩
    exact h S T
  · exact fun h S T => h.2 ⟨(S, T), rfl⟩

end MathlibExt.Economics.PriceNetwork
