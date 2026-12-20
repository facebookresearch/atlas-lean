/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.ExactPotentialRectangle
public import MathlibExt.GameTheory.PotentialTypes
import Mathlib.Tactic

/-!
# Binary consensus with player-specific disagreement weights

An undirected edge can carry two different loss coefficients. The first index of a weight
identifies the player who pays. Exactness compares actual cost differences, including their
magnitude; a nonzero sum around a rectangle is not a cycle of strict improvements.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 4.20–4.21, pp. 97–98 (weighted consensus questions), following Example 4.4.7, pp. 88–89. The exact and scaled-potential criteria, explicit circulation, and synchronous period bound with inertia on ties are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.WeightedConsensus

open Finset Function PotentialGame

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)

/-- **A player's weighted disagreement loss.**
At a binary profile on a finite simple undirected graph, player $i$ pays $w_{ij}$ for a
neighbor $j$ choosing the opposite bit, and zero for a matching neighbor. The two charges on an
edge may differ. We allow real weights; nonedges and diagonal entries do not affect the loss.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 4.20–4.21, pp. 97–98, for the neighbor-disagreement loss and the distinction between the two directions. The results for real coefficients extended by zero off the graph are proved here. -/
def loss (i : V) (s : V → Bool) : ℝ := ∑ j, if G.Adj i j ∧ s i ≠ s j then w i j else 0

private def side (s : V → Bool) (i : V) (b : Bool) : ℝ :=
  ∑ j, if G.Adj i j ∧ b ≠ s j then w i j else 0

private def energy (s t : V → Bool) := ∑ i, side G w s i (t i)

private lemma energy_swap (sym : ∀ i j, G.Adj i j → w i j = w j i) (s t : V → Bool) :
    energy G w s t = energy G w t s := by
  unfold energy side; rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : G.Adj i j
  · simp only [h, h.symm, true_and, sym i j h]; split_ifs <;> grind
  · simp [h, show ¬G.Adj j i from fun hh => h hh.symm]

variable [DecidableEq V]

private lemma side_update (s : V → Bool) (i : V) (b : Bool) :
    loss G w i (update s i b) = side G w s i b := by
  unfold loss side; apply sum_congr rfl; intro j _
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

-- Changing one argument of the cross-time energy changes only one row of the sum. The
-- loopless graph lets us use the same row after the player's own old bit has changed.
private lemma row_difference (s t : V → Bool) (i : V) (b : Bool) :
    energy G w s (update t i b) - energy G w s t = side G w s i b - side G w s i (t i) := by
  unfold energy; rw [← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [update_of_ne h]
  · simp

/-- **Symmetric edge charges give an exact potential for binary consensus.**
Let finitely many vertices of an undirected simple graph choose bits. Assume the real weights
the two endpoints assign to each edge agree. Half the sum of the players' disagreement losses
is an exact cost potential: changing one player's bit changes the potential by precisely that
player's loss change, even for a tie or an isolated vertex.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.4.7, p. 88 (unweighted potential), and Exercise 4.20, pp. 97–98 (weighted question). Exactness of the half-sum for symmetric real coefficients is proved here. -/
theorem half_sum_exact (sym : ∀ i j, G.Adj i j → w i j = w j i) :
    IsExactPotential (loss G w) (fun s => (∑ i, loss G w i s) / 2) := by
  intro s i b
  let t := update s i b
  have one := row_difference G w s s i b
  have two := row_difference G w t s i b
  rw [energy_swap G w sym t s] at two
  have stable (a : Bool) : side G w t i a = side G w s i a := by
    apply sum_congr rfl; intro j _; by_cases e : j = i
    · subst j; simp
    · simp [t, update_of_ne e]
  rw [stable, stable] at two
  change energy G w t t - energy G w s t = _ at two
  change energy G w s t - energy G w s s = _ at one
  rw [side_update]; change side G w s i b - side G w s i (s i) =
    energy G w t t / 2 - energy G w s s / 2
  linarith

private lemma field_change {i j : V} (s : V → Bool) (b a : Bool) :
    side G w (update s j a) i b - side G w s i b =
      (if G.Adj i j ∧ b ≠ a then w i j else 0) -
        (if G.Adj i j ∧ b ≠ s j then w i j else 0) := by
  unfold side; rw [← sum_sub_distrib, sum_eq_single j]
  · simp
  · intro k _ h; simp [update_of_ne h]
  · simp

/-- **Circulation around two neighboring players' four flips.**
Start all players at false on a finite simple undirected graph with real disagreement weights.
For distinct adjacent vertices $i,j$, change their bits in order $i,j,i,j$, each time flipping
the selected bit. The profile returns to its start. The sum of the four movers' signed loss
changes is $2(w_{ij}-w_{ji})$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.21, p. 98 (nonpotentiality question for unequal edge weights). The explicit closed-flip circulation in the loss convention is proved here. -/
theorem flip_rectangle {i j : V} (h : G.Adj i j) :
    rectangleSum (loss G w) (fun _ => false) i j true true = 2 * (w i j - w j i) := by
  let s : V → Bool := fun _ => false
  let x := update s i true
  let y := update s j true
  have ei : update y i true = update x j true := (update_comm h.ne true true s).symm
  have h1 (b : Bool) := field_change G w (i := i) (j := j) s b true
  have h2 (b : Bool) := field_change G w (i := j) (j := i) s b true
  simp only [h, h.symm, true_and] at h1 h2
  unfold rectangleSum
  change loss G w i x - loss G w i s + (loss G w j (update x j true) - loss G w j x) +
    (loss G w i y - loss G w i (update x j true)) + (loss G w j s - loss G w j y) = _
  have ix : loss G w i x = side G w s i true := side_update ..
  have jy : loss G w j y = side G w s j true := side_update ..
  have ij : loss G w i (update x j true) = side G w y i true := ei ▸ side_update G w y i true
  have ji : loss G w j (update x j true) = side G w x j true := side_update ..
  have xi : loss G w j x = side G w x j false := by
    change side G w x j (x j) = _; rw [show x j = false from update_of_ne h.ne.symm ..]
  have yj : loss G w i y = side G w y i false := by
    change side G w y i (y i) = _; rw [show y i = false from update_of_ne h.ne ..]
  rw [ix, jy, ij, ji, xi, yj]; change side G w s i true - side G w s i false +
    (side G w x j true - side G w x j false) + (side G w y i false - side G w y i true) +
    (side G w s j false - side G w s j true) = _
  have a := h1 false; have b := h1 true; have c := h2 false; have d := h2 true
  change side G w y i false - _ = _ at a; change side G w y i true - _ = _ at b
  change side G w x j false - _ = _ at c; change side G w x j true - _ = _ at d
  simp [s] at a b c d; dsimp [s, x, y] at *; linarith only [a, b, c, d]

/-- **Exact potential exists precisely when the two weights agree on each edge.**
For a finite simple undirected graph with binary actions and real directed disagreement
charges, a real exact cost potential exists if and only if $w_{ij}=w_{ji}$ on every edge.
Nonedge weights are unrestricted. The criterion concerns equality of deviations, not just
agreement of their signs.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 4.20–4.21, pp. 97–98, ask the symmetric existence and asymmetric nonexistence questions. The two-way criterion with arbitrary real edge weights and irrelevant nonedge weights is proved here. -/
theorem exact_iff : (∃ Φ, IsExactPotential (loss G w) Φ) ↔ ∀ i j, G.Adj i j → w i j = w j i := by
  constructor
  · rintro ⟨Φ, hΦ⟩ i j adj
    have z := hΦ.rectangleSum_eq_zero (fun _ => false) adj.ne true true
    rw [flip_rectangle G w adj] at z; linarith
  · exact fun h => ⟨_, half_sum_exact G w h⟩

/-- **Player-scaled potentials correspond to symmetric rescaled disagreement charges.**
Fix a positive real multiplier $d_i$ for each vertex of a finite simple undirected graph.
For the binary disagreement game with real directed weights, there is a potential whose change
times $d_i$ equals player $i$'s loss change for every unilateral move iff
$w_{ij}/d_i=w_{ji}/d_j$ on every edge. Equal multipliers recover exactness.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.21, p. 98, asks about exact potentials, not rescaling. The player-scaled characterization is proved here. -/
theorem scaled_iff (d : V → ℝ) (hd : ∀ i, 0 < d i) :
    (∃ Φ, IsWeightedPotential (loss G w) Φ d) ↔ ∀ i j, G.Adj i j → w i j / d i = w j i / d j := by
  let v := fun i j => w i j / d i
  have eq : (fun i s => loss G w i s / d i) = loss G v := by
    funext i s; unfold loss; rw [sum_div]; apply sum_congr rfl; intro j _; split_ifs <;> simp [v]
  rw [← exact_iff G v]; simp [isWeightedPotential_iff_isExactPotential_div, eq, hd]

/-- **Synchronous strict-improvement update for binary disagreement.**
Each player on a finite simple undirected graph compares its current real disagreement loss
with the loss from flipping its bit while all neighboring bits stay fixed. All players with a
strict decrease flip simultaneously; every tied player retains its bit.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.4.7, pp. 88–89 (simultaneous improving flips), and Exercise 4.20, pp. 97–98 (weighted question). The precise tie-retaining update and its weighted period bound are proved here. -/
noncomputable def step (s : V → Bool) (i : V) : Bool :=
  if loss G w i (update s i (!(s i))) < loss G w i s then !(s i) else s i

private lemma best (s : V → Bool) (i : V) (a : Bool) :
    side G w s i (step G w s i) ≤ side G w s i a ∧
    (side G w s i (step G w s i) = side G w s i a →
      (if step G w s i = s i then 0 else 1 : ℕ) ≤ (if a = s i then 0 else 1)) := by
  have formula : step G w s i =
      (if side G w s i (!(s i)) < side G w s i (s i) then !(s i) else s i) := by
    unfold step; rw [side_update]; rfl
  rw [formula]; cases h : s i <;> cases a <;> simp only [Bool.not_true, Bool.not_false] <;>
    split_ifs <;> grind

private def changes (s t : V → Bool) : ℕ := ∑ i, if t i = s i then 0 else 1

-- Minimize cross-time energy over the visited consecutive pairs; among those minimizing
-- it, minimize the number of changed bits. The latter comparison handles tied best replies.
/-- **Synchronous strict improvement eventually repeats every two rounds.**
On a finite simple undirected graph let the real disagreement weights be symmetric on every
edge. From any binary profile, simultaneously flip every bit whose owner strictly benefits
against the previous profile, keeping ties fixed. For every such trajectory there is a time
$T$ after which the profile two rounds later always equals the current profile. This allows
both a fixed point and a cycle of least period two.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.4.7, pp. 88–89 (the previous/current disagreement sum in the unweighted case), and Exercise 4.20, pp. 97–98 (weighted period question). The bound for symmetric real weights with explicit tie handling is proved here. -/
theorem eventually_period_two (sym : ∀ i j, G.Adj i j → w i j = w j i) (x : ℕ → V → Bool)
    (hx : ∀ t, x (t + 1) = step G w (x t)) : ∃ T, ∀ t ≥ T, x (t + 2) = x t := by
  classical
  let pair t := (x t, x (t + 1))
  let R := Set.range pair
  let visit (t : ℕ) : R := ⟨pair t, t, rfl⟩
  let E (p : R) := energy G w p.val.1 p.val.2
  let _ : Nonempty R := ⟨visit 0⟩
  obtain ⟨m, low⟩ := Finite.exists_min E
  let M := {p : R // E p = E m}
  let _ : Nonempty M := ⟨⟨m, rfl⟩⟩
  obtain ⟨p, small⟩ := Finite.exists_min (fun p : M => changes p.val.val.1 p.val.val.2)
  obtain ⟨T, hT⟩ := p.val.property
  have pv : visit T = p.val := Subtype.ext hT
  have emin : E (visit T) = E m := pv ▸ p.property
  have localBest (i : V) := best G w (x (T + 1)) i (x T i)
  simp only [← hx (T + 1)] at localBest
  have energyLe : E (visit (T + 1)) ≤ E (visit T) := by
    change energy G w (x (T + 1)) (x (T + 2)) ≤ energy G w (x T) (x (T + 1))
    rw [energy_swap G w sym (x T)]; exact sum_le_sum (fun i _ => (localBest i).1)
  have equal := le_antisymm energyLe (emin ▸ low (visit (T + 1)))
  have point : ∀ i, side G w (x (T + 1)) i (x (T + 2) i) = side G w (x (T + 1)) i (x T i) := by
    change energy G w (x (T + 1)) (x (T + 2)) = energy G w (x T) (x (T + 1)) at equal
    rw [energy_swap G w sym (x T)] at equal
    exact fun i => (sum_eq_sum_iff_of_le (fun j _ => (localBest j).1)).mp equal i (mem_univ _)
  let q : M := ⟨visit (T + 1), equal.trans emin⟩
  have dl := small q
  change changes p.val.val.1 p.val.val.2 ≤ changes (x (T + 1)) (x (T + 2)) at dl
  rw [← hT] at dl
  have dr (i : V) := (localBest i).2 (point i)
  have rev : changes (x (T + 1)) (x T) ≤ changes (x (T + 1)) (x (T + 2)) := by
    simpa only [changes, eq_comm] using dl
  have each := (sum_eq_sum_iff_of_le (fun i _ => dr i)).mp
    (le_antisymm (sum_le_sum (fun i _ => dr i)) rev)
  have start : x (T + 2) = x T := by
    funext i; have a := each i (mem_univ _)
    cases h : x (T + 2) i <;> cases h' : x T i <;> cases h'' : x (T + 1) i <;> simp_all
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact start
  | succ n _ ih => exact (hx (n + 2)).trans ((congrArg (step G w) ih).trans (hx n).symm)

end MathlibExt.GameTheory.WeightedConsensus
