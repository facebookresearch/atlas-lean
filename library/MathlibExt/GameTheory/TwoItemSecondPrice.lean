/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic

/-!
# Two simultaneous second-price sales with fixed unit-demand values

Bidder and item labels are bits (`false` means the first, `true` the second). Each bidder's
favorite is the item with its own label. Bid vectors are unrestricted finite nonnegative reals;
a tie winner may depend deterministically on the entire bid profile and on the item. Every
item is allocated, even when both bids for it are zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (allocation, equilibrium and inefficiency questions). The solution, arbitrary-tie best-response characterization and explicit separation of unrestricted from conservative bids are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TwoItemSecondPrice

open Function
open scoped NNReal

/-- **Winning bidder in each separate second-price sale.**
Two bidders submit simultaneous nonnegative real bids for two items. The larger bid wins each
item. At equality, including two zero bids, a specified deterministic rule maps the entire
profile and the item to its winner. Both bidder and item labels are binary.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9, p. 167 (highest bidder receives each item). The results with this explicit tie and zero-bid convention are proved here. -/
noncomputable def winner (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) (b : Bool → Bool → ℝ≥0)
    (j : Bool) : Bool :=
  if b true j < b false j then false else if b false j < b true j then true else tie b j

/-- **Valuation of a bidder's assigned items.**
For a complete allocation of the two labelled items to the two labelled bidders, bidder $i$
values its favorite item $i$ at two and the other item at one. Receiving both is worth two;
receiving neither is worth zero. Values are fixed and known to both players.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Table 1 for Exercise 8.9, p. 168 (all eight values). The allocation and equilibrium results for this binary indexing are proved here. -/
def value (i : Bool) (allocation : Bool → Bool) : ℝ :=
  if allocation i = i then 2 else if allocation (!i) = i then 1 else 0

/-- **Second-price bill for a bidder's bundle.**
For two bidders submitting nonnegative real vectors on two items and a deterministic tie
rule, a bidder pays the rival bid on each item it wins, including tied wins, and nothing
on an item it loses. The bill is the sum over both items.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9, p. 167 (separate second prices). The two-coordinate payment formula and its use with arbitrary deterministic ties are proved here. -/
noncomputable def bill (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) (b : Bool → Bool → ℝ≥0)
    (i : Bool) : ℝ :=
  (if winner tie b i = i then (b (!i) i : ℝ) else 0) +
    (if winner tie b (!i) = i then (b (!i) (!i) : ℝ) else 0)

/-- **Complete-information two-item bidding game.**
Each of two bidders may choose any pair of nonnegative finite real bids. Each item goes to
the higher bidder or to the designated winner on a tie. A bidder earns its fixed bundle
value (two for its favorite or both, one for the other item alone, zero for neither) minus
its bill at the two second prices.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (simultaneous item sales and fixed values). The unrestricted-bid strategic game and its solution for every deterministic tie rule are formalized and proved here. -/
noncomputable def game (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) :
    StrategicGame Bool (fun _ => Bool → ℝ≥0) where
  payoff i b := value i (winner tie b) - bill tie b i
  strategy_nonempty _ := ⟨fun _ => 0⟩

/-- **Total surplus including the seller's receipts.**
In the two-bidder, two-item game with fixed unit-demand values, arbitrary nonnegative real
bids and a deterministic tie rule, total surplus is the sum of bidder utilities and all
payments received by the seller. Payments are transfers, not a social loss.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9, p. 167 (social-surplus question; see the surplus convention in Exercise 8.8 on the same page). The transfer cancellation and exact possible surplus values are proved here. -/
noncomputable def surplus (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) (b : Bool → Bool → ℝ≥0) : ℝ :=
  (game tie).payoff false b + (game tie).payoff true b + (bill tie b false + bill tie b true)

variable (tie : (Bool → Bool → ℝ≥0) → Bool → Bool)

private lemma winning_bid {b : Bool → Bool → ℝ≥0} {i j : Bool} (h : winner tie b j = i) :
    b (!i) j ≤ b i j := by
  cases i <;> simp only [winner, Bool.not_true, Bool.not_false] at * <;> split_ifs at h <;> grind

private lemma wins {b : Bool → Bool → ℝ≥0} {i j : Bool} (h : b (!i) j < b i j) :
    winner tie b j = i := by
  cases i <;> simp_all [winner, not_lt_of_gt]

private lemma free {b : Bool → Bool → ℝ≥0} {i j : Bool} (z : b i j = 0) :
    (if winner tie b j = i then (b (!i) j : ℝ) else 0) = 0 := by
  split_ifs with h
  · have p := winning_bid tie h; rw [z] at p; simp [nonpos_iff_eq_zero.mp p]
  · rfl

private def target (q : Bool → ℝ≥0) (j : Bool) (k : Bool) : ℝ≥0 := if k = j then q j + 1 else 0

private lemma opp {b : Bool → Bool → ℝ≥0} (i : Bool) (t : Bool → ℝ≥0) :
    update b i t (!i) = b (!i) := update_of_ne (by cases i <;> decide) ..

-- Bid strictly above the opponent on a target item and zero on its complement. Even a
-- compulsory tied win on the complement then costs zero and cannot lower the value.
private lemma can_target (b : Bool → Bool → ℝ≥0) (i j : Bool) :
    let dev := update b i (target (b (!i)) j)
    (if j = i then (2 : ℝ) else 1) - b (!i) j ≤ (game tie).payoff i dev := by
  let dev := update b i (target (b (!i)) j)
  have win : winner tie dev j = i := wins tie (by simp [dev, target])
  have bc : dev i (!j) = 0 := by cases j <;> simp [dev, target]
  have fr := free tie bc
  have p : dev (!i) = b (!i) := opp ..
  change _ ≤ value i (winner tie dev) - bill tie dev i
  unfold value bill
  cases i <;> cases j <;> simp_all <;> split_ifs <;> simp_all

private lemma can_abstain (b : Bool → Bool → ℝ≥0) (i : Bool) :
    0 ≤ (game tie).payoff i (update b i (fun _ => 0)) := by
  let dev := update b i (fun _ => (0 : ℝ≥0))
  have z (j : Bool) : dev i j = 0 := by simp [dev]
  change 0 ≤ value i (winner tie dev) - bill tie dev i
  rw [bill, free tie (z i), free tie (z (!i))]; unfold value; split_ifs <;> norm_num

/-- **Exact unilateral-deviation test at arbitrary bids.**
In the fixed-value two-bidder, two-item game, let bids be arbitrary nonnegative reals and
fix any deterministic tie rule. A profile is a pure Nash equilibrium iff each bidder $i$'s
current utility is at least zero, at least two minus the rival bid on $i$'s favorite, and at
least one minus the rival bid on the other item. The test covers ties at positive or zero
prices and simultaneous changes to both bids; no bound by value is imposed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (two equilibrium questions). The necessary and sufficient deviation test for arbitrary profiles and tie rules is proved here. -/
theorem nash_iff (b : Bool → Bool → ℝ≥0) : (game tie).IsNash b ↔ ∀ i : Bool,
    0 ≤ (game tie).payoff i b ∧ 2 - (b (!i) i : ℝ) ≤ (game tie).payoff i b ∧
      1 - (b (!i) (!i) : ℝ) ≤ (game tie).payoff i b := by
  rw [StrategicGame.isNash_iff_update_le]; constructor
  · intro h i
    refine ⟨(can_abstain tie b i).trans (h i _), ?_, ?_⟩
    · have hh := (can_target tie b i i).trans (h i _)
      simpa using hh
    · have ne : (!i) ≠ i := by cases i <;> decide
      have hh := (can_target tie b i (!i)).trans (h i _)
      simpa [ne] using hh
  · intro h i t
    let dev := update b i t
    have q : dev (!i) = b (!i) := opp ..
    change value i (winner tie dev) - bill tie dev i ≤ (game tie).payoff i b
    rw [value, bill, q]; obtain ⟨h0,h2,h1⟩ := h i
    have p0 := (b (!i) i).coe_nonneg; have p1 := (b (!i) (!i)).coe_nonneg
    split_ifs <;> linarith

/-- **Optimal surplus and the cost of every other complete allocation.**
With the two fixed valuations from Table 1 (favorite or both worth two, other alone worth one),
for all nonnegative bid profiles and deterministic tie rules, bidder utilities plus seller
receipts equal the sum of assigned values. Total surplus is four exactly when each bidder
wins its favorite, and is two in every other allocation, even when one bidder gets both items.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (optimal-allocation question; values as printed). The exhaustive surplus formula for complete allocations is proved here. -/
theorem surplus_allocation (b : Bool → Bool → ℝ≥0) :
    surplus tie b = value false (winner tie b) + value true (winner tie b) ∧
    surplus tie b = (if winner tie b false = false ∧ winner tie b true = true then 4 else 2) := by
  have e : surplus tie b = value false (winner tie b) + value true (winner tie b) := by
    unfold surplus game; dsimp; ring
  refine ⟨e, ?_⟩; rw [e]; unfold value
  cases h : winner tie b false <;> cases k : winner tie b true <;> norm_num [h,k]

/-- **Efficient bids and the exact threshold for a crossed-bid equilibrium.**
Two bidders with the fixed unit-demand values each bid the same positive amount $k$ on one
item and zero on the other. For every deterministic tie rule, if both bid on their favorites
the result is a pure equilibrium with surplus four. If both instead bid on their less-valued
items then surplus is two, and the bids form a pure equilibrium exactly when $k\ge1$. All
unilateral deviations may use arbitrary nonnegative bids on both items.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168, asks for an efficient equilibrium and about crossed bids of size one. Both constructions, including the general positive bid threshold, are proved here. -/
theorem separated_equilibria (k : ℝ≥0) (hk : 0 < k) :
    let good := fun i j : Bool => if i = j then k else 0
    let cross := fun i j : Bool => if i = j then 0 else k
    (game tie).IsNash good ∧ surplus tie good = 4 ∧ surplus tie cross = 2 ∧
      ((game tie).IsNash cross ↔ 1 ≤ k) := by
  let good := fun i j : Bool => if i = j then k else 0
  let cross := fun i j : Bool => if i = j then 0 else k
  have g (j : Bool) : winner tie good j = j := by cases j <;> simp [winner, good, hk]
  have c (j : Bool) : winner tie cross j = !j := by cases j <;> simp [winner, cross, hk]
  have mg (i : Bool) : (game tie).payoff i good = 2 := by
    change value i (winner tie good) - bill tie good i = 2
    cases i <;> simp [value, bill, good, winner, hk]
  have mc (i : Bool) : (game tie).payoff i cross = 1 := by
    cases i <;> simp [game, value, bill, winner, cross, hk]
  change (game tie).IsNash good ∧ _ ∧ _ ∧ ((game tie).IsNash cross ↔ _)
  rw [nash_iff, (surplus_allocation tie good).2, (surplus_allocation tie cross).2, nash_iff]
  simp only [mg, mc, g, c]; norm_num
  constructor
  · simp only [good, ite_true]; constructor <;> linarith [k.coe_nonneg]
  · change ((2 : ℝ) ≤ 1 + k ∧ (2 : ℝ) ≤ 1 + k) ↔ 1 ≤ k
    rw [and_self]
    constructor
    · intro h; exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
    · intro h; have hr : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith

/-- **No overbidding on any bundle in the two-item example.**
For each of the two bidders, the sum of bids over any bundle must not exceed its fixed value.
For nonnegative bids this amounts to three conditions: at most two on the favorite alone, at
most one on the other item alone, and at most two in total. The empty bundle costs zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Table 1 for Exercise 8.9, p. 168 (bundle values only). This optional bid restriction and the results contrasting it with unrestricted bidding are formulated and proved here. -/
def conservative (b : Bool → Bool → ℝ≥0) : Prop :=
  ∀ i : Bool, b i i ≤ 2 ∧ b i (!i) ≤ 1 ∧ b i i + b i (!i) ≤ 2

/-- **Optimal surplus four and exact pure price of anarchy two.**
For the complete-information two-item second-price game with fixed favorite value two, other
singleton value one and both worth two, fix any deterministic tie rule. Among all finite
nonnegative bid profiles the greatest surplus is four. The least surplus among pure Nash
equilibria is two; the greatest ratio of optimal to equilibrium surplus is exactly two.
That worst ratio is attained even among equilibria whose bids do not exceed their values on
any bundle. All equilibrium conditions still test every nonnegative bid-vector deviation.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (optimum, crossed-bid equilibrium and price-of-anarchy questions). The attained extrema, ratio and conservative witness against unrestricted deviations for every deterministic tie rule are proved here. -/
theorem pure_price_of_anarchy :
    IsGreatest (Set.range (surplus tie)) 4 ∧
    IsLeast {z | ∃ b, (game tie).IsNash b ∧ surplus tie b = z} 2 ∧
    IsGreatest {z | ∃ b, (game tie).IsNash b ∧ 4 / surplus tie b = z} 2 ∧
    IsGreatest {z | ∃ b, conservative b ∧ (game tie).IsNash b ∧ 4 / surplus tie b = z} 2 := by
  let g := fun i j : Bool => if i = j then (1 : ℝ≥0) else 0
  let c := fun i j : Bool => if i = j then 0 else (1 : ℝ≥0)
  have h := separated_equilibria tie 1 zero_lt_one
  have opt : surplus tie g = 4 := h.2.1
  have bad : surplus tie c = 2 := h.2.2.1
  have eq : (game tie).IsNash c := h.2.2.2.mpr le_rfl
  have cap : conservative c := by intro i; cases i <;> norm_num [c]
  have ratio : 4 / surplus tie c = 2 := by rw [bad]; norm_num
  have casesCost (b) : surplus tie b = 4 ∨ surplus tie b = 2 := by
    rw [(surplus_allocation tie b).2]; split_ifs <;> simp
  have lim (b) : 4 / surplus tie b ≤ 2 := by rcases casesCost b with e | e <;> norm_num [e]
  refine ⟨⟨⟨g, opt⟩, ?_⟩, ⟨⟨c, eq, bad⟩, ?_⟩, ⟨⟨c, eq, ratio⟩, ?_⟩, ⟨⟨c, cap, eq, ratio⟩, ?_⟩⟩
  · rintro _ ⟨b, rfl⟩; rcases casesCost b with e | e <;> norm_num [e]
  · rintro _ ⟨b, _, rfl⟩; rcases casesCost b with e | e <;> norm_num [e]
  · rintro _ ⟨b, _, rfl⟩; exact lim _
  · rintro _ ⟨b, _, _, rfl⟩; exact lim _

end MathlibExt.GameTheory.TwoItemSecondPrice
