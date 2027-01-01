/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Single-item ascending bids in a square assignment market

**In a finite square market with nonnegative integer values, affordable best-item bids
terminate with an optimal integral assignment at the book's increment.**
One free bidder takes a utility-maximizing affordable item at its current price, displacing
any previous winner; only that item's price rises. The process tolerates arbitrary choices
of free bidder and demanded item. Prices after the bids yield an approximate demand
inequality, not necessarily exact envy-freeness or nonnegative final buyer utility.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, Theorem 17.4.1 and Exercise 17.a, pp. 305–306,
give the auction, exact matching guarantee and a question about iteration count. We formalize
the transition system and bound all legal executions, with an arbitrary positive increment
for the real-valued estimate and the book's increment for the integer conclusion.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.IncrementAuction

open Finset

variable {I : Type*}

/-- **Provisional owners and individual bid counts.**
Buyers and items are separately indexed by the same finite type in the auction. The
permutation sends each item to its current owner when its count is positive. An item with
zero count is unassigned: its permutation entry is only a placeholder for a free bidder.
This completes a partial matching without awarding unsold items to anyone.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, keeps a partial matching and item prices.
The completion by placeholders and integer bid counters is defined here. -/
structure State (I : Type*) where
  holder : Equiv.Perm I
  ticks : I → ℕ

/-- **Start with every item unassigned at price zero.**
The identity permutation pairs free bidders with placeholder slots; it represents no sales.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, specifies the empty initial assignment
and zero prices. This state implements that initialization. -/
def initial : State I := ⟨Equiv.refl _, fun _ => 0⟩

/-- **Current price in units of a fixed increment.**
The public price of item $j$ in state $s$ equals the real increment times its integer bid
count. The process below assumes a positive increment; unsold items always cost zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, raises an item's price once per bid.
This encoding uses a counter and allows an arbitrary positive increment. -/
noncomputable def price (δ : ℝ) (s : State I) (j : I) : ℝ := δ * s.ticks j

/-- **An affordable utility-maximizing choice at the old prices.**
For values $V$, buyer $i$ can choose item $b$ in the current state if its price is at most
that buyer's value and no alternative gives strictly larger value net of price. Ties are
allowed, and this compares prices before the next increment, not afterwards.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, gives the demand rule in the auction;
the two inequalities are encoded here. -/
def Demands (V : I → I → ℝ) (δ : ℝ) (s : State I) (i b : I) : Prop :=
  price δ s b ≤ V i b ∧ ∀ j, V i j - price δ s j ≤ V i b - price δ s b

/-- **Award one item and raise just its price.**
Given a free bidder's placeholder slot $a$ and the chosen item $b$, exchange their entries
in the owner permutation and add one bid to the count at $b$. Its former owner becomes
free if the item was already sold. Buying the placeholder slot itself needs no exchange.
The update is legal only with the preconditions in the step relation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, describes a bid displacing any old holder.
This swap implements its partial-matching update. -/
def bid [DecidableEq I] (s : State I) (a b : I) : State I :=
  ⟨(Equiv.swap a b).trans s.holder, Function.update s.ticks b (s.ticks b + 1)⟩

/-- **Decode the partial matching represented by the counters.**
At item $j$, return no buyer before the first bid and otherwise return the owner at that
slot. Thus the auxiliary completion of the permutation does not create spurious sales.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, tracks a partial matching. This decoder
for the counter representation is defined here. -/
def winner (s : State I) (j : I) : Option I := if s.ticks j = 0 then none else some (s.holder j)

/-- **A single bid changes only the chosen item's winner in the decoded matching.**
If $a$ is unsold, its free buyer becomes the winner of $b$, and every other item's decoded
winner remains exactly what it was, even if $a$ differs from $b$. As the slot owners are a
permutation, a displaced winner cannot simultaneously hold another item. In particular, an
item that already had a winner never returns to the unassigned state.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, p. 305, uses persistence of a sale.
The exact update of the decoded partial assignment is proved here. -/
theorem winner_bid [DecidableEq I] (s : State I) (a b : I) (free : s.ticks a = 0) :
    winner (bid s a b) b = some (s.holder a) ∧
    ∀ j, j ≠ b → winner (bid s a b) j = winner s j := by
  refine ⟨by simp [winner, bid], ?_⟩
  intro j ne; by_cases e : j = a
  · subst j; simp [winner, bid, ne, free]
  · simp [winner, bid, ne, Equiv.swap_apply_of_ne_of_ne e ne]

/-- **One legal bid by an unmatched buyer.**
There must be a slot $a$ still unassigned, and an item $b$ demanded at current prices by
the free buyer represented there. The next state must be precisely the single-item update.
There is no requirement to find, or raise prices on, any overdemanded set.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, chooses one unmatched buyer and one
item from its demand set per round. This relation retains all such choices. -/
def Step [DecidableEq I] (V : I → I → ℝ) (δ : ℝ) (s t : State I) : Prop :=
  ∃ a b, s.ticks a = 0 ∧ Demands V δ s (s.holder a) b ∧ t = bid s a b

/-- **A finished auction assigns all items.**
Every count must be positive. Then the owner permutation is a genuine perfect matching
with no placeholder slots; on empty sides the condition holds from the outset.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, stops at a perfect matching. The count
criterion for that stopping rule is used here. -/
def Finished (s : State I) : Prop := ∀ j, 0 < s.ticks j

/-- **Old winners satisfy approximate affordability and approximate demand.**
For each sold item $j$ the current buyer's value plus one increment bounds its price.
That buyer's net value at an alternative exceeds its current net value by at most one
increment. No assertion is made about the placeholder entry of an unsold item.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, gives the end inequality
and argues from the time of the last bid. For a nonnegative increment, we prove these two
invariants at every state reachable from `initial`. -/
def Valid (V : I → I → ℝ) (δ : ℝ) (s : State I) : Prop := ∀ j, 0 < s.ticks j →
  price δ s j ≤ V (s.holder j) j + δ ∧ ∀ k,
    V (s.holder j) k - price δ s k ≤ V (s.holder j) j - price δ s j + δ

private theorem initial_valid (V : I → I → ℝ) (δ : ℝ) : Valid V δ initial := by
  simp [Valid, initial]

variable [DecidableEq I]

private theorem price_bid (δ : ℝ) (s : State I) (a b j : I) : price δ (bid s a b) j =
    if j = b then price δ s j + δ else price δ s j := by
  by_cases h : j = b <;> simp [price, bid, h, mul_add]

private theorem valid_step {V : I → I → ℝ} {δ : ℝ} (hd : 0 ≤ δ) {s t : State I}
    (h : Valid V δ s) (st : Step V δ s t) : Valid V δ t := by
  obtain ⟨a, b, free, best, rfl⟩ := st
  have mono (k) : price δ s k ≤ price δ (bid s a b) k := by
    rw [price_bid]; split <;> linarith
  intro j sold
  by_cases eq : j = b
  · subst j
    have own : (bid s a b).holder b = s.holder a := by simp [bid]
    rw [own, price_bid, ite_eq_left rfl]
    exact ⟨by linarith [best.1], fun k => by linarith [best.2 k, mono k]⟩
  · have old : 0 < s.ticks j := by simpa [bid, eq] using sold
    have ne : j ≠ a := by rintro rfl; omega
    have own : (bid s a b).holder j = s.holder j := by
      simp [bid, Equiv.swap_apply_of_ne_of_ne ne eq]
    rw [own, price_bid, ite_eq_right eq]
    exact ⟨(h j old).1, fun k => by linarith [(h j old).2 k, mono k]⟩

variable [Fintype I]

omit [Fintype I] in
/-- **Every unfinished state admits another bid.**
In a finite square market with nonnegative values, a free buyer can compare every item
with its own zero-priced placeholder. Even the most expensive among the ties for best
net value must therefore be affordable. A finished state has no legal bid.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, p. 305, uses an unallocated item at
price zero to show demand is nonempty. The exact terminal equivalence is proved here. -/
theorem can_bid_iff [Finite I] {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) (δ : ℝ) (s : State I) :
    (∃ t, Step V δ s t) ↔ ¬ Finished s := by
  let := Fintype.ofFinite I
  constructor
  · rintro ⟨t, a, b, free, _⟩ fin; have := fin a; omega
  · intro h; obtain ⟨a, ha⟩ := not_forall.mp h
    have free : s.ticks a = 0 := by omega
    let w k := V (s.holder a) k - price δ s k
    obtain ⟨b, _, best⟩ := exists_max_image univ w ⟨a, mem_univ _⟩
    have wa : 0 ≤ w a := by simpa [w, price, free] using pos (s.holder a) a
    refine ⟨bid s a b, a, b, free, ?_, rfl⟩
    exact ⟨sub_nonneg.mp (wa.trans (best a (mem_univ _))), fun j => best j (mem_univ _)⟩

/-- **A finite legal sequence with its exact number of bids.**
The empty sequence has length zero, and a legal next bid followed by $n$ more bids has
length $n+1$. All nondeterministic buyer and item choices are represented, not just one
tie-breaking scheme. The start and end states are part of the relation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.4, p. 305, describes repeated bidding. This
length-indexed execution relation is defined here. -/
inductive Bids (V : I → I → ℝ) (δ : ℝ) : ℕ → State I → State I → Prop
  | nil (s) : Bids V δ 0 s s
  | cons {n s t z} : Step V δ s t → Bids V δ n t z → Bids V δ (n + 1) s z

private theorem tick_step {V : I → I → ℝ} {δ : ℝ} {s t : State I} (st : Step V δ s t) :
    ∑ j, t.ticks j = (∑ j, s.ticks j) + 1 := by
  obtain ⟨a, b, _, _, rfl⟩ := st
  rw [← sum_erase_add _ (bid s a b).ticks (mem_univ b), ← sum_erase_add _ s.ticks (mem_univ b)]
  have eq : ∑ j ∈ univ.erase b, (bid s a b).ticks j = ∑ j ∈ univ.erase b, s.ticks j := by
    apply sum_congr rfl; intro j hj; simp [bid, (mem_erase.mp hj).1]
  rw [eq]; simp [bid, Nat.add_assoc]

private theorem trace_info {V : I → I → ℝ} {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {s t : State I}
    (run : Bids V δ n s t) (vs : Valid V δ s) :
    Valid V δ t ∧ (∑ j, t.ticks j) = (∑ j, s.ticks j) + n := by
  induction run with
  | nil => exact ⟨vs, by simp⟩
  | cons st _ ih =>
    obtain ⟨vt, eq⟩ := ih (valid_step hd vs st)
    exact ⟨vt, by rw [eq, tick_step st]; omega⟩

omit [DecidableEq I] in
private theorem count_le {V : I → I → ℝ} {δ : ℝ} (hd : 0 < δ) {s : State I}
    (vs : Valid V δ s) {C : I → ℝ} (pos : ∀ i, 0 ≤ C i) (cap : ∀ i j, V i j ≤ C i) :
    (∑ j, s.ticks j) ≤ ⌊(∑ i, (C i + δ)) / δ⌋₊ := by
  apply Nat.le_floor; rw [le_div_iff₀ hd]
  push_cast; rw [sum_mul, ← Equiv.sum_comp s.holder (fun i => C i + δ)]
  apply sum_le_sum; intro j _; rw [mul_comm]
  change price δ s j ≤ _
  by_cases sold : 0 < s.ticks j
  · exact (vs j sold).1.trans (add_le_add (cap _ _) le_rfl)
  · have e : s.ticks j = 0 := by omega
    simp only [price, e, Nat.cast_zero, mul_zero]; linarith [pos (s.holder j)]

/-- **Row-maximum bound on the number of bids.**
For a finite square market with nonnegative values and positive real increment $δ$, sum each
bidder's highest
item value plus one increment, divide by $δ$, and round down to a natural number. With no
bidders the sum is zero. The maximum for each existing bidder is over a nonempty item set.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 17.a, p. 306, asks for a bound using the row
maxima. This integer budget is defined here for arbitrary positive increments. -/
noncomputable def budget (V : I → I → ℝ) (δ : ℝ) : ℕ :=
  ⌊(∑ i, (univ.sup' ⟨i, mem_univ _⟩ (V i) + δ)) / δ⌋₊

omit [DecidableEq I] in
private theorem within {V : I → I → ℝ} {δ : ℝ} (pos : ∀ i j, 0 ≤ V i j) (hd : 0 < δ) {s : State I}
    (v : Valid V δ s) : (∑ j, s.ticks j) ≤ budget V δ := by
  classical
  apply count_le hd v (C := fun i => univ.sup' ⟨i, mem_univ _⟩ (V i))
  · intro i; exact (pos i i).trans (le_sup' _ (mem_univ i))
  · intro i j; exact le_sup' _ (mem_univ j)

/-- **Every auction prefix obeys the bid budget and the one-increment inequalities.**
With nonnegative real valuations and positive increment, start with no assigned items.
After any $n$ legal bids the counts sum to $n$, every winner still satisfies approximate
demand and affordability, and $n$ cannot exceed the row-maximum budget. The bound is
uniform over arbitrary ties and bidder orders; it is not just a bound for one favorable run.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, bounds prices in its proof;
Exercise 17.a, p. 306, asks for the iteration bound. The prefix invariant and floor form are
proved here. -/
theorem prefix_budget {V : I → I → ℝ} {δ : ℝ} (pos : ∀ i j, 0 ≤ V i j) (hd : 0 < δ)
    {n : ℕ} {s : State I} (run : Bids V δ n initial s) :
    Valid V δ s ∧ (∑ j, s.ticks j) = n ∧ n ≤ budget V δ := by
  obtain ⟨v, eq⟩ := trace_info hd.le run (initial_valid V δ)
  have e : (∑ j, s.ticks j) = n := by simpa [initial] using eq
  exact ⟨v, e, e ▸ within pos hd v⟩

/-- **Every bid sequence can continue to a perfect matching within the remaining budget.**
Take a finite square market with nonnegative real values, a positive fixed increment, and
any prefix from the empty matching. From its final state some finite extension reaches a
perfect matching. Prefix and extension together stay within the row-maximum bound. Since
all legal prefixes are bounded and unfinished states always have a bid, no choice of bids
can produce an infinite play or stop at a nonperfect dead end.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, p. 305, proves termination by increasing
prices. We give the extension from every prefix by induction on its remaining bid budget. -/
theorem finish_from_prefix {V : I → I → ℝ} {δ : ℝ} (pos : ∀ i j, 0 ≤ V i j) (hd : 0 < δ)
    {n : ℕ} {s : State I} (pref : Bids V δ n initial s) :
    ∃ m t, Bids V δ m s t ∧ Finished t ∧ n + m ≤ budget V δ := by
  classical
  let remaining (z : State I) := budget V δ - ∑ j, z.ticks j
  have finish (z : State I) (vz : Valid V δ z) : ∃ m t, Bids V δ m z t ∧ Finished t := by
    induction z using (measure remaining).wf.induction with
    | h z ih =>
      by_cases done : Finished z
      · exact ⟨0, z, .nil z, done⟩
      · obtain ⟨w, step⟩ := (can_bid_iff pos δ z).mpr done
        have vw := valid_step hd.le vz step
        have dec : remaining w < remaining z := by
          have a := within pos hd vw; have b := tick_step step; dsimp [remaining]; omega
        obtain ⟨m, t, path, ok⟩ := ih w dec vw
        exact ⟨m + 1, t, .cons step path, ok⟩
  obtain ⟨vs, eq, _⟩ := prefix_budget pos hd pref
  obtain ⟨m, t, path, hf⟩ := finish s vs
  obtain ⟨vt, more⟩ := trace_info hd.le path vs
  refine ⟨m, t, path, hf, ?_⟩; have := within pos hd vt; omega

/-- **A completed real auction loses at most one increment per bidder in total value.**
For a completed legal run in a finite square real market with nonnegative increment, the
winner permutation satisfies the approximate-demand inequalities even after all later bids.
For any alternative perfect assignment, its total value exceeds the auction's by at most
$nδ$, where $n$ is the number of bidders. Given such a run, no valuation sign assumption
is needed for this comparison, nor need the final assignment satisfy exact demand.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, equation (17.11) and its
sum bound the welfare loss. We prove the real-increment comparison for every alternative. -/
theorem final_gap {V : I → I → ℝ} {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {s : State I}
    (run : Bids V δ n initial s) (done : Finished s) :
    (∀ i j, V i j - price δ s j ≤ V i (s.holder.symm i) - price δ s (s.holder.symm i) + δ) ∧
    ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ (∑ i, V i (s.holder.symm i)) + Fintype.card I * δ := by
  have vs := (trace_info hd run (initial_valid V δ)).1
  have h (i j) := (vs (s.holder.symm i) (done _)).2 j
  simp only [Equiv.apply_symm_apply] at h
  refine ⟨h, fun M => ?_⟩
  have total := sum_le_sum (s := univ) fun i _ => h i (M i)
  simp only [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp, sum_const, card_univ,
    nsmul_eq_mul] at total
  linarith

-- A nonempty execution ending in a state has a last step. Keep the actual state before
-- that bid: the stronger price comparison uses the change in its chosen item's price.
omit [Fintype I] in
private theorem last_bid {V : I → I → ℝ} {δ : ℝ} {n : ℕ} {s t : State I}
    (run : Bids V δ n s t) (v : Valid V δ s) (hd : 0 ≤ δ) (hn : 0 < n) :
    ∃ r, Valid V δ r ∧ Step V δ r t := by
  induction run with
  | nil => omega
  | @cons n s w t st path ih =>
    cases n with
    | zero => cases path; exact ⟨s, v, st⟩
    | succ n => exact ih (valid_step hd v st) (by omega)

omit [Fintype I] in
private theorem last_exact {V : I → I → ℝ} {δ : ℝ} {r s : State I} (vr : Valid V δ r)
    (st : Step V δ r s) (fin : Finished s) : ∃ b, ∀ j,
    V (s.holder j) b - price δ s b ≤ V (s.holder j) j - price δ s j := by
  obtain ⟨a, b, free, _, rfl⟩ := st
  refine ⟨b, fun j => ?_⟩
  by_cases e : j = b
  · subst j; rfl
  · have sold : 0 < r.ticks j := by simpa [bid, e] using fin j
    have ne : j ≠ a := by rintro rfl; omega
    have h := (vr j sold).2 b
    simp only [bid, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ne e, price,
      Function.update_self, Function.update_of_ne e, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    dsimp [price] at h; linarith

/-- **The final price increase saves one error term in the welfare bound.**
For a nonempty finite square market and nonnegative increment, take a completed legal run.
For every alternative perfect assignment, its value minus the final value is at most
$(n-1)δ$, where $n$ is the number of buyers (and of items). The buyer to whom the
alternative gives the last bid's item cannot prefer that item at the final prices: its last
price rise removes the entire one-increment error.
All other buyers each contribute at most one increment. This uses the actual last bid, not
just an arbitrary approximate-demand certificate.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, sums an error term for
every buyer. The improvement by one increment for completed executions is proved here. -/
theorem last_bid_gap [Nonempty I] {V : I → I → ℝ} {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {s : State I}
    (run : Bids V δ n initial s) (fin : Finished s) (M : Equiv.Perm I) :
    (∑ i, V i (M i)) ≤ (∑ i, V i (s.holder.symm i)) + (Fintype.card I - 1 : ℕ) * δ := by
  have hn : 0 < n := by
    by_contra! no; obtain rfl : n = 0 := by omega
    cases run; exact (Nat.lt_irrefl 0) (fin (Classical.arbitrary I))
  obtain ⟨r, vr, st⟩ := last_bid run (initial_valid V δ) hd hn
  obtain ⟨b, exactB⟩ := last_exact vr st fin
  let i₀ := M.symm b
  let diff i := (V i (M i) - price δ s (M i)) -
    (V i (s.holder.symm i) - price δ s (s.holder.symm i))
  have one : diff i₀ ≤ 0 := by
    dsimp [diff, i₀]; rw [M.apply_symm_apply]; apply sub_nonpos.mpr
    simpa only [Equiv.apply_symm_apply] using exactB (s.holder.symm (M.symm b))
  have approx := (final_gap hd run fin).1
  have rest : (∑ i ∈ univ.erase i₀, diff i) ≤ ∑ _i ∈ univ.erase i₀, δ := by
    apply sum_le_sum; intro i _; dsimp [diff]; linarith [approx i (M i)]
  have all : (∑ i, diff i) ≤ (Fintype.card I - 1 : ℕ) * δ := by
    rw [← sum_erase_add _ diff (mem_univ i₀)]
    simp only [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, nsmul_eq_mul] at rest
    linarith
  simp only [diff, sum_sub_distrib, Equiv.sum_comp] at all
  linarith

omit [Fintype I] in
private theorem snoc {V : I → I → ℝ} {δ : ℝ} {n : ℕ} {s t z : State I}
    (run : Bids V δ n s t) (st : Step V δ t z) : Bids V δ (n + 1) s z := by
  induction run with
  | nil => exact .cons st (.nil _)
  | cons h _ ih => exact .cons h (ih st)

omit [Fintype I] in
/-- **No infinite sequence of legal bids starts at the empty auction.**
For nonnegative values in a finite square market and any positive fixed increment, every
infinite sequence of states beginning at the initial state fails to be a legal bidding
sequence somewhere. This quantifies over all choices without a fairness condition.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, p. 305, proves termination of the
specified auction. The universal stream statement follows here from the prefix budget. -/
theorem no_infinite_bids [Finite I] {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) {δ : ℝ} (hd : 0 < δ) :
    ¬ ∃ x : ℕ → State I, x 0 = initial ∧ ∀ k, Step V δ (x k) (x (k + 1)) := by
  let := Fintype.ofFinite I
  rintro ⟨x, h0, hx⟩
  have paths (k) : Bids V δ k initial (x k) := by
    induction k with
    | zero => rw [h0]; exact .nil _
    | succ k ih => exact snoc ih (hx k)
  have h := (prefix_budget pos hd (paths (budget V δ + 1))).2.2; omega

private def stage (n k : ℕ) : State (Fin n) :=
  ⟨Equiv.refl _, fun j => if j.val < k then 1 else 0⟩

private theorem self_bid (n k : ℕ) (lt : k < n) :
    bid (stage n k) ⟨k, lt⟩ ⟨k, lt⟩ = stage n (k + 1) := by
  simp only [bid, stage, Equiv.swap_self, Equiv.refl_trans, State.mk.injEq, true_and]
  funext j; by_cases eq : j = ⟨k, lt⟩
  · subst j; simp
  · have ne : j.val ≠ k := fun h => eq (Fin.ext h)
    simp only [Function.update_of_ne eq]; split_ifs <;> omega

/-- **The improved welfare bound is attained in every nonempty size.**
For any $m+1$ buyers and items and positive real increment $δ$, there is a nonnegative
valuation matrix and a legal completed run with a welfare gap of exactly $mδ$ to another
perfect assignment. In the example each bidder values every lower-indexed item at $δ$ and
all other items at zero. Selling items in index order to the same-index bidders respects
demand at the old prices, whereas rotating the assignments gives $m$ valuable trades.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, bounds the summed error
for the prescribed increment. This sharp family for general increments is constructed here. -/
theorem sharp_last_bid (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (V : Fin (m + 1) → Fin (m + 1) → ℝ) (s : State (Fin (m + 1))) (M : Equiv.Perm (Fin (m + 1))),
      (∀ i j, 0 ≤ V i j) ∧ Bids V δ (m + 1) initial s ∧ Finished s ∧
      (∑ i, V i (M i)) - (∑ i, V i (s.holder.symm i)) = m * δ := by
  let V (i j : Fin (m + 1)) : ℝ := if j < i then δ else 0
  have path (k : ℕ) (hk : k ≤ m + 1) : Bids V δ k initial (stage (m + 1) k) := by
    induction k with
    | zero => simpa [stage, initial] using
        (Bids.nil (V := V) (δ := δ) (initial : State (Fin (m + 1))))
    | succ k ih =>
      let a : Fin (m + 1) := ⟨k, by omega⟩
      apply snoc (ih (by omega))
      refine ⟨a, a, by simp [stage, a], ⟨by simp [stage, a, V, price], ?_⟩,
        (self_bid _ _ a.isLt).symm⟩
      intro j; change V a j - price δ (stage (m + 1) k) j ≤ V a a - price δ (stage (m + 1) k) a
      rw [show V a a = 0 by simp [V],
        show price δ (stage (m + 1) k) a = 0 by simp [price, stage, a]]
      change (if j.val < k then δ else 0) - δ * ((if j.val < k then 1 else 0 : ℕ) : ℝ) ≤ 0 - 0
      by_cases before : j.val < k <;> simp [before]
  let M := (finRotate (m + 1)).symm
  refine ⟨V, stage (m + 1) (m + 1), M, fun i j => by dsimp [V]; split <;> linarith, path _ le_rfl,
    fun j => by simp only [stage, ite_eq_left j.isLt]; decide, ?_⟩
  have v (i : Fin (m + 1)) : V i (M i) = if i ≠ 0 then δ else 0 := by
    simp only [M, V, finRotate_symm_lt_iff_ne_zero]
  simp [v, stage, V, Fin.sum_univ_succ, Fin.succ_ne_zero]

/-- **An integer market also admits a larger sufficient increment.**
For a nonempty square integer market, any completed legal auction run maximizes welfare
if the nonnegative increment satisfies $(n-1)δ<1$, where $n$ is the number of buyers (and of
items). In particular $δ=1/n$ suffices; for a single item there is no welfare error.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, uses the smaller increment
$1/(n+1)$. The sufficient condition using the actual last bid is derived here. -/
theorem integer_optimal_of_small [Nonempty I] (V : I → I → ℤ) {δ : ℝ} (hd : 0 ≤ δ)
    (small : ((Fintype.card I - 1 : ℕ) : ℝ) * δ < 1) {n : ℕ} {s : State I}
    (run : Bids (fun i j => (V i j : ℝ)) δ n initial s) (fin : Finished s) (M : Equiv.Perm I) :
    (∑ i, V i (M i)) ≤ ∑ i, V i (s.holder.symm i) := by
  apply Int.lt_add_one_iff.mp
  have lt : (∑ i, (V i (M i) : ℝ)) < (∑ i, (V i (s.holder.symm i) : ℝ)) + 1 := by
    have g := last_bid_gap hd run fin M; linarith
  exact_mod_cast lt

/-- **The textbook increment yields a maximum-weight integer assignment.**
For any square table of nonnegative integers, set the real price increment to $1/(n+1)$,
where $n$ is the number of buyers (and of items). From the empty auction, some legal run is
completed after at most the row-maximum budget of bids (the number Exercise 17.a asks for).
Every completed run satisfies the one-increment price inequality and has at least the integer
weight of every alternative perfect assignment. This quantifies over all tie choices,
including zero-valued items whose last bid can take their price just above the winner's value.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, chooses this increment
and deduces exact optimality from integral weights. The empty instance is included here. -/
theorem integer_optimal (V : I → I → ℤ) (pos : ∀ i j, 0 ≤ V i j) :
    let δ := (1 : ℝ) / (Fintype.card I + 1)
    let W (i j) : ℝ := V i j
    (∃ n s, Bids W δ n initial s ∧ Finished s ∧ n ≤ budget W δ) ∧
    ∀ n s, Bids W δ n initial s → Finished s →
      (∀ i j, W i j - price δ s j ≤ W i (s.holder.symm i) - price δ s (s.holder.symm i) + δ) ∧
      ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ ∑ i, V i (s.holder.symm i) := by
  intro δ W
  have hd : 0 < δ := by dsimp [δ]; positivity
  have pos' (i j) : 0 ≤ W i j := by dsimp [W]; exact_mod_cast pos i j
  obtain ⟨n, s, path, done, b⟩ := finish_from_prefix pos' hd (Bids.nil (initial : State I))
  refine ⟨⟨n, s, path, done, by simpa using b⟩, fun n s run hf => ?_⟩
  obtain ⟨h, gap⟩ := final_gap hd.le run hf
  refine ⟨h, fun M => ?_⟩
  have small : (Fintype.card I : ℝ) * δ < 1 := by
    dsimp [δ]; rw [← div_eq_mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  apply Int.lt_add_one_iff.mp
  have lt : (∑ i, W i (M i)) < (∑ i, W i (s.holder.symm i)) + 1 := by linarith [gap M]
  dsimp [W] at lt; exact_mod_cast lt

end MathlibExt.GameTheory.Matching.IncrementAuction
