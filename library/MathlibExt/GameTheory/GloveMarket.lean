/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import MathlibExt.GameTheory.ShapleyRandomOrder
import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Tactic

/-!
# Shapley allocation in a glove market with one capacity holder

**The holder's rank and the suppliers' pivotal orders determine their allocations.**
One player holds $c$ left gloves; every other player holds one right glove. With $n$ players
and $d=\min(c,n-1)$ usable pairs, the holder's share is $d-d(d+1)/(2n)$. The remaining
worth is shared equally by the suppliers. For two left gloves and three players the shares
are $1,1/2,1/2$, rather than the shares of the one-left-glove market.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(a,b), p. 215, asks for coalition worths and
Shapley shares with two left gloves; §12.3.2 gives the random-order interpretation. The
pivotal-order calculation and arbitrary-capacity formulas are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GloveMarket

open Finset MathlibExt.GameTheory.ShapleyValue

variable {P : Type*}

/-- **Coalition worth in the one-holder glove market.**
Let $h$ be a distinguished player and $c$ a natural capacity. On any finite player set,
a coalition containing $h$ can form the smaller of $c$ and the number of its other members
in pairs. Without $h$ the coalition is worth zero, including the empty coalition. Each pair
contributes one unit and each player other than $h$ supplies just one complementary glove.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1, p. 215, specifies this worth for two
left gloves; the transferable-utility game at arbitrary natural capacity is defined here. -/
noncomputable def market [Finite P] (h : P) (c : ℕ) : CoopGame P := by
  classical
  exact ⟨fun S => if h ∈ S then (min c (S.toFinite.toFinset.card - 1) : ℕ) else 0, by simp⟩

private theorem market_apply [Finite P] (h : P) (c : ℕ) (S : Set P) [Decidable (h ∈ S)] :
    (market h c).charFun S = (if h ∈ S then (min c (S.ncard - 1) : ℕ) else 0) := by
  by_cases m : h ∈ S <;> simp [market, m, Set.ncard_eq_toFinset_card S S.toFinite]

private theorem worth [Finite P] [DecidableEq P] (h : P) (c : ℕ) (S : Finset P) :
    (market h c).charFun ↑S = if h ∈ S then (min c (S.card - 1) : ℕ) else 0 := by
  classical simp [market_apply]

variable [Fintype P] [DecidableEq P]

private abbrev Order (P : Type*) [Fintype P] := Fin (Fintype.card P) ≃ P

/-- **Marginal contributions in an individual arrival order.**
For a finite type of player labels with decidable equality, fix a holder $h$, capacity
$c\ge0$ integral, and an ordering $e$ of all players. The holder adds the smaller of $c$
and its zero-based rank. A supplier $i\ne h$ contributes one precisely when $h$ precedes
$i$ and the rank of $i$ is at most $c$; it contributes zero otherwise.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §12.3.2 and Exercise 12.1, p. 215, give the random-order
principle and the two-glove question, respectively. The marginal test at every rank and
capacity is proved here. -/
theorem marginal_in_order (h : P) (c : ℕ) (e : Fin (Fintype.card P) ≃ P) (i : P) :
    marginalVector (market h c) e i = if i = h then (min c (e.symm i).val : ℕ)
      else if e.symm h < e.symm i ∧ (e.symm i).val ≤ c then 1 else 0 := by
  rw [marginalVector, worth, worth, card_insert_of_notMem (notMem_predecessors_self e i),
    Nat.add_sub_cancel, card_predecessors]
  simp only [mem_insert, mem_predecessors]
  by_cases hi : i = h
  · subst i; simp
  · by_cases earlier : e.symm h < e.symm i
    · have pos : 0 < (e.symm i).val := by change (e.symm h).val < (e.symm i).val at earlier; omega
      simp only [hi, earlier, true_and, or_true, ite_true, ite_false]
      split_ifs with le
      · have pred : (e.symm i).val - 1 ≤ c := by omega
        rw [min_eq_right le, min_eq_right pred, Nat.cast_sub (by omega : 1 ≤ (e.symm i).val)]
        push_cast; ring
      · rw [min_eq_left (by omega : c ≤ (e.symm i).val),
          min_eq_left (by omega : c ≤ (e.symm i).val - 1)]; simp
    · simp [hi, Ne.symm hi, earlier]

-- Swapping the holder and any other player is a bijection of all arrival orders. Thus
-- each player's total rank reward is identical; summing first over players counts each
-- rank exactly once in every permutation.
private theorem rank_average (h : P) (f : Fin (Fintype.card P) → ℝ) :
    (∑ e : Order P, f (e.symm h)) / (Fintype.card P).factorial = (∑ k, f k) / Fintype.card P := by
  classical
  let n := Fintype.card P
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨h⟩
  have swap (j : P) : (∑ e : Order P, f (e.symm j)) = ∑ e : Order P, f (e.symm h) := by
    let E := (Equiv.refl (Fin n)).equivCongr (Equiv.swap j h)
    have eq := E.sum_comp (fun e : Order P => f (e.symm h))
    convert eq using 1
    apply sum_congr rfl; intro e _
    change f (e.symm j) = f (e.symm ((Equiv.swap j h) h))
    rw [Equiv.swap_apply_right]
  have cards : Fintype.card (Order P) = (Fintype.card P).factorial := by
    simpa using Fintype.card_equiv (Fintype.equivFin P).symm
  have H : (Fintype.card P : ℝ) * (∑ e : Order P, f (e.symm h)) =
      ((Fintype.card P).factorial : ℝ) * ∑ k, f k := by
    calc _ = ∑ j : P, ∑ e : Order P, f (e.symm j) := by
           simp only [swap, sum_const, card_univ, nsmul_eq_mul]
         _ = ∑ e : Order P, ∑ j : P, f (e.symm j) := sum_comm
         _ = _ := by simp only [fun e : Order P => e.symm.sum_comp f, sum_const, card_univ,
             cards, nsmul_eq_mul]
  have pos : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) pos).mpr
  linarith only [H]

-- Split the rank sum where the capacity is exhausted. The uncapped prefix has a
-- triangular sum; the remaining ranks contribute exactly the usable capacity each.
private theorem capped_sum (n c : ℕ) : let d := min c (n - 1)
    2 * (∑ k ∈ range n, (min c k : ℝ)) = 2 * (n : ℝ) * d - (d : ℝ) * (d + 1) := by
  let d := min c (n - 1)
  have hd : d ≤ n := by dsimp [d]; omega
  have clip (k : ℕ) (hk : k < n) : min c k = min d k := by dsimp [d]; omega
  have trunc : (∑ k ∈ range n, (min c k : ℝ)) = ∑ k ∈ range n, (min d k : ℝ) := by
    apply sum_congr rfl; intro k hk
    exact_mod_cast clip k (mem_range.mp hk)
  have triangle (m : ℕ) : 2 * (∑ k ∈ range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; push_cast; linarith only [ih]
  have formula (m : ℕ) (hm : d ≤ m) : 2 * (∑ k ∈ range m, min (d : ℝ) k) =
      2 * (m : ℝ) * d - (d : ℝ) * (d + 1) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have H : (∑ k ∈ range d, min (d : ℝ) k) = ∑ k ∈ range d, (k : ℝ) := by
        apply sum_congr rfl; intro k hk
        exact min_eq_right (by exact_mod_cast (mem_range.mp hk).le)
      rw [H, triangle]; ring
    | succ m hm ih =>
      rw [sum_range_succ, min_eq_left (by exact_mod_cast hm : (d : ℝ) ≤ m)]
      push_cast; linarith only [ih]
  rw [trunc]; exact formula n hd

/-- **Shapley share of the player holding all left gloves.**
For a finite type with decidable equality and a designated holder $h$, let $n$ be its
cardinality, $c$ the holder's natural capacity, and $d=\min(c,n-1)$ the number of usable
pairs. The holder receives $d-d(d+1)/(2n)$. Having a holder ensures $n\ge1$; the formula
includes no suppliers, zero capacity and capacity larger than the available supply.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(b), p. 215, asks for shares with two left
gloves. The capped-capacity rank average and its evaluation are proved here. -/
theorem holder_share (h : P) (c : ℕ) : let n := Fintype.card P; let d := min c (n - 1)
    shapleyFormula (market h c) h = d - (d : ℝ) * (d + 1) / (2 * n) := by
  let n := Fintype.card P
  let d := min c (n - 1)
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨h⟩
  rw [shapleyFormula_eq_average_marginal]
  change (∑ e : Order P, marginalVector (market h c) e h) / _ = _
  simp only [marginal_in_order, ↓reduceIte]
  rw [rank_average h (fun k => (min c k.val : ℕ))]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((min c k : ℕ) : ℝ))]
  change (∑ k ∈ range n, ((min c k : ℕ) : ℝ)) / (n : ℝ) =
    (d : ℝ) - (d : ℝ) * (d + 1) / (2 * (n : ℝ))
  have eq : 2 * (∑ k ∈ range n, min (c : ℝ) k) = 2 * (n : ℝ) * d - (d : ℝ) * (d + 1) :=
    capped_sum n c
  simp only [Nat.cast_min]; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  linarith only [eq]

private theorem same_supply (h i j : P) (c : ℕ) (hi : i ≠ h) (hj : j ≠ h) :
    shapleyFormula (market h c) i = shapleyFormula (market h c) j := by
  apply shapleyFormula_eq_of_areInterchangeable; intro S ni nj
  classical
  simp [market_apply, Set.ncard_insert_of_notMem ni, Set.ncard_insert_of_notMem nj,
    hi.symm, hj.symm]

/-- **Shapley share of each single-glove supplier.**
Let $h$ hold $c$ left gloves and every other player one right glove, on a finite label type
with decidable equality. For any supplier $i\ne h$, there are $n\ge2$ players. Writing
$d=\min(c,n-1)$, that supplier receives $d(d+1)/(2n(n-1))$. The formula allows zero
capacity and also applies when left supply exceeds the total number of right gloves.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(b), p. 215, asks for shares at capacity
two. The general share is derived here using symmetry and efficiency of the Shapley value. -/
theorem supplier_share (h i : P) (hi : i ≠ h) (c : ℕ) : let n := Fintype.card P
    let d := min c (n - 1)
    shapleyFormula (market h c) i = (d : ℝ) * (d + 1) / (2 * n * (n - 1)) := by
  let n := Fintype.card P
  let d := min c (n - 1)
  let v := market h c
  have hn : 1 < n := Fintype.one_lt_card_iff.mpr ⟨i, h, hi⟩
  have hpos : (1 : ℝ) < n := by exact_mod_cast hn
  have hv : v.charFun Set.univ = (d : ℝ) := by
    classical simp [v, market_apply, n, d, Nat.card_eq_fintype_card]
  have eff := shapleyFormula_isEfficient v
  rw [hv, ← sum_erase_add (a := h) univ _ (mem_univ _)] at eff
  have other : (∑ j ∈ univ.erase h, shapleyFormula v j) = (n - 1 : ℕ) * shapleyFormula v i := by
    calc _ = ∑ _j ∈ univ.erase h, shapleyFormula v i := by
           apply sum_congr rfl; intro j hj; exact same_supply h j i c (mem_erase.mp hj).1 hi
         _ = _ := by simp [n, card_erase_of_mem]
  rw [other, Nat.cast_sub (by omega : 1 ≤ n)] at eff
  have owner : shapleyFormula v h = (d : ℝ) - (d : ℝ) * (d + 1) / (2 * n) := holder_share h c
  rw [owner] at eff; push_cast at eff
  change shapleyFormula v i = (d : ℝ) * (d + 1) / (2 * n * (n - 1))
  have nz : (n : ℝ) ≠ 0 := by linarith
  have pred : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [nz, pred] at eff ⊢; linarith only [eff]

/-- **Allocation added by one more usable left glove.**
Let $n$ be the size of a finite player type with decidable equality and $h$ its holder.
If $c+1<n$, increasing left capacity from $c$ to $c+1$ raises the holder's Shapley share
by $1-(c+1)/n$ and each other player's share by $(c+1)/(n(n-1))$. These are the Shapley
allocations of the difference game, so consecutive units add to the total allocation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §12.3 and Exercise 12.1, p. 215, for Shapley additivity
and the two-glove question, respectively. The per-unit allocation for arbitrary usable
capacity is derived here. -/
theorem added_glove (h : P) (c : ℕ) (usable : c + 1 < Fintype.card P) : let n := Fintype.card P
    let Δ := shapleyFormula (market h (c + 1) - market h c)
    Δ h = 1 - ((c : ℝ) + 1) / n ∧ ∀ i ≠ h, Δ i = ((c : ℝ) + 1) / ((n : ℝ) * (n - 1)) := by
  dsimp only
  rw [map_sub]; simp only [Pi.sub_apply]
  have m : min c (Fintype.card P - 1) = c := min_eq_left (by omega)
  have m' : min (c + 1) (Fintype.card P - 1) = c + 1 := min_eq_left (by omega)
  have pos : (1 : ℝ) < Fintype.card P := by exact_mod_cast (by omega : 1 < Fintype.card P)
  constructor
  · rw [holder_share, holder_share, m, m']; push_cast; field_simp; ring
  · intro i hi
    rw [supplier_share h i hi, supplier_share h i hi, m, m']; push_cast; field_simp; ring

/-- **Pivotal probability for a right-glove supplier.**
Choose a uniformly random ordering of all $n$ players of a finite type with decidable
equality. For a supplier $i$ distinct from the holder $h$ of $c$ left gloves, let $d$ be
$\min(c,n-1)$. The probability that $h$ occurs before $i$ and the zero-based rank of $i$ is
at most $c$ equals $d(d+1)/(2n(n-1))$. This is exactly the event that $i$ adds a pair.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §12.3.2, p. 208, gives the uniform-order interpretation;
Exercise 12.1, p. 215, specifies two gloves. This event and its capacity-dependent probability
are derived here. -/
theorem pivotal_probability (h i : P) (hi : i ≠ h) (c : ℕ) : let n := Fintype.card P
    let d := min c (n - 1)
    let orders := (univ : Finset (Fin (Fintype.card P) ≃ P)).filter fun e =>
      e.symm h < e.symm i ∧ (e.symm i).val ≤ c
    (orders.card : ℝ) / n.factorial = (d : ℝ) * (d + 1) / (2 * n * (n - 1)) := by
  dsimp only
  rw [← supplier_share h i hi c, shapleyFormula_eq_average_marginal]
  change _ = (∑ e : Order P, marginalVector (market h c) e i) / _
  simp only [marginal_in_order, hi, ite_false, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_boole]

/-- **Allocations when the holder owns two left gloves.**
In a market of $n\ge3$ players of a finite type with decidable equality, let $h$ own two
left gloves and every other player one right glove. In Shapley allocation the holder gets
$2-3/n$, and each supplier gets $3/(n(n-1))$. Together these shares allocate exactly the
two units of worth attainable by the grand coalition.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(b), p. 215, asks for the general player
count; the shares and total for $n\ge3$ are proved here. -/
theorem two_left (h : P) (hn : 3 ≤ Fintype.card P) : let n := Fintype.card P
    shapleyFormula (market h 2) h = 2 - 3 / (n : ℝ) ∧
    (∀ i ≠ h, shapleyFormula (market h 2) i = 3 / ((n : ℝ) * (n - 1))) ∧
    ∑ i, shapleyFormula (market h 2) i = 2 := by
  have m : min 2 (Fintype.card P - 1) = 2 := min_eq_left (by omega)
  have hn' : (3 : ℝ) ≤ Fintype.card P := by exact_mod_cast hn
  constructor
  · rw [holder_share, m]; push_cast; field_simp; ring
  · constructor
    · intro i hi; rw [supplier_share h i hi, m]; push_cast; field_simp; ring
    · rw [shapleyFormula_isEfficient]
      classical simp [market_apply, Nat.card_eq_fintype_card, show 2 ≤ Fintype.card P - 1 by omega]

/-- **All seven nonempty coalition worths for three players.**
Number the players $0,1,2$, with player zero holding two left gloves and players one and two
a right glove each. All three singletons have worth zero. The pairs $01,02,12$ have worths
$1,1,0$ respectively, and all three players together have worth two.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(a), p. 215, asks for the coalition table;
the zero-indexed list and its seven values are computed here. -/
theorem three_worths : let v := market (0 : Fin 3) 2
    ([{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] : List (Finset (Fin 3))).map
      (fun S : Finset (Fin 3) => v.charFun ↑S) = [0, 0, 0, 1, 1, 0, 2] := by
  dsimp only
  simp only [List.map_cons, List.map_nil, worth]
  norm_num

/-- **The three-player Shapley vector for two left gloves.**
With player zero holding both left gloves and players one and two each holding a right glove,
the Shapley allocations, in that order, are $1,1/2,1/2$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 12.1(a), p. 215, asks for the allocation; this
vector is evaluated here. -/
theorem three_shares : shapleyFormula (market (0 : Fin 3) 2) = ![1, 1 / 2, 1 / 2] := by
  obtain ⟨a, b, _⟩ := two_left (0 : Fin 3) (by decide)
  funext i; fin_cases i
  · norm_num at a ⊢; exact a
  · have H := b 1 (by decide); norm_num at H ⊢; exact H
  · have H := b 2 (by decide); norm_num at H ⊢; exact H

end MathlibExt.GameTheory.GloveMarket
