/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# When searching deeper makes the choice worse

A program that plays a two-player game looks a few moves ahead, judges the positions it reaches
with a fallible evaluation, and computes back the value of each move. One expects that looking
further ahead gives better moves. This module shows that it is not always so.

In the complete binary tree, each internal position has two moves and is won for the player to move
exactly when some child is lost for the opponent. Each leaf has a true value, won or lost, and a
judged value, given by the evaluation; the pairs of values of the leaves are independent with a
common law `μ` on `Bool × Bool` (first the true value, then the judged one, `true` for won). The
search computes the value of the root from the judged values by the same rule (`rootValue`). Let
`p = (√5 - 1) / 2`, the solution of `p^2 = 1 - p` in `(0, 1)`, and suppose that a leaf is won with
probability `p` both truly and as judged. Then every position is won with probability `p` truly and
as judged. Let `e_d` be the probability that the true and the computed values of a root of height
`d` differ (`rootError`).

* `rootLaw_succ_and_rootError_succ`: one more level of search changes the error probability from
  `e` to `e (2 p - e / 2)`; the law of the values one level up is that of the rule applied to two
  independent copies.
* `rootError_tendsto`: from `0 < e_0 < 2 √5 - 4` the error strictly increases with the depth and
  tends to `2 √5 - 4 = 2 p (1 - p)`, the probability that two independent values of this law
  differ; from `e_0 > 2 √5 - 4` it strictly decreases to the same limit; `0` and `2 √5 - 4` stay
  fixed.
* `chosenWinProb_eq_and_tendsto`: a player whose two moves lead to independent positions of height
  `d` searches both and plays the first move judged lost for the opponent, or the first move if
  both are judged won. The chosen move wins with probability `p - e_d / 2`, which for
  `0 < e_0 < 2 √5 - 4` strictly decreases with `d` to `1 - p`, the probability that the first
  move, chosen without looking, wins.

So in this model, whenever the evaluation errs, but less often than an independent value with the
same probability `p` of a win, whose error is `2 p (1 - p)`, a deeper search gives a worse move, and
in the limit a move that wins as often as one chosen without looking. The model uses the same joint
law for all leaves at every depth. The theorem shows that "deeper is better" needs a reason. Nothing
is claimed about game-playing programs.

## Proof outline

* The leaves of a tree of height `d + 1` are those of its two subtrees, so the product law of the
  leaves is the product of the laws of the two subtrees, and the values of the root are the rule
  applied to two independent copies of the values at height `d`.
* With `r` the probability that both values are won, `e = 2 (p - r)`, and one level up both are
  won with probability `1 - 2 p^2 + r^2`, so the new error is `2 (p^2 - r^2) = e (2 p - e / 2)`.
* The map `e ↦ e (2 p - e / 2)` has the fixed points `0` and `2 √5 - 4`, lies above the diagonal
  between them and below it above `2 √5 - 4`, and the marginals force `e ≤ 2 (1 - p)`; monotone
  bounded sequences converge, to a fixed point.
* The chosen move wins with probability `q (1 + p) + p (p - r)`, where `q = 1 - 2 p + r` is the
  probability that both values are lost; with `p^2 = 1 - p` this is `r = p - e / 2`.

## References

* D. S. Nau, *Pathology on game trees revisited, and an alternative to minimaxing*, Artificial
  Intelligence 21 (1983), 221–244 (not read; unverified)
* J. Pearl, *On the nature of pathology in game searching*, Artificial Intelligence 20(4) (1983),
  427–453, doi:10.1016/0004-3702(83)90004-8 (not read; unverified)
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Cslib.Algorithms.Lean.DeeperSearch

/-! ### Random game trees -/

/-- **Leaves of the complete binary tree of height $d$.** At height $0$ there is one leaf; at height
$d+1$ the leaves are those of two disjoint copies of the tree of height $d$ for each natural number
$d$.

Source: introduced here. -/
def Leaves : ℕ → Type
  | 0 => Unit
  | d + 1 => Leaves d ⊕ Leaves d

/-- **A complete binary tree of finite height has finitely many leaves.** For every natural number
$d$, the leaves of the complete binary tree of height $d$ form a finite set: one leaf for $d = 0$,
and the leaves of the two subtrees of height $d - 1$ for $d \ge 1$.

Source: introduced here as notation. -/
instance instFintypeLeaves : (d : ℕ) → Fintype (Leaves d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => @instFintypeSum _ _ (instFintypeLeaves d) (instFintypeLeaves d)

/-- **One level up in a game tree, for true and computed values.** Pairs of booleans are pairs (true
value, computed value), with true for won. For two such pairs $u = (u_1, u_2)$ and $v = (v_1, v_2)$,
the pair $(\lnot(u_1 \wedge v_1), \lnot(u_2 \wedge v_2))$: a position is won for the player to move
exactly when one of the two next positions is lost for the opponent, applied to the true values and
to the computed ones.

Source: the binary minimax rule applied to both values, as in the study of game-tree pathology by J.
Pearl, *On the nature of pathology in game searching*, Artificial Intelligence 20(4) (1983),
427–453, doi:10.1016/0004-3702(83)90004-8 (not read; unverified). -/
def up (u v : Bool × Bool) : Bool × Bool := (!(u.1 && v.1), !(u.2 && v.2))

/-- **True and computed values of the root of a complete binary game tree.** Pairs of booleans are
pairs (true value, computed value), with true for won. For a natural number $d$ and a pair for each
leaf of the complete binary tree of height $d$, the pair of the root: for $d = 0$ the pair of the
only leaf, and for height $d + 1$ the rule one level up, a position being won exactly when one of
the two next positions is lost, applied to the pairs of the roots of the two subtrees.

Source: the minimax backup of true and judged values studied in game-tree pathology by J. Pearl, *On
the nature of pathology in game searching*, Artificial Intelligence 20(4) (1983), 427–453,
doi:10.1016/0004-3702(83)90004-8 (not read; unverified). -/
def rootValue : (d : ℕ) → (Leaves d → Bool × Bool) → Bool × Bool
  | 0, ω => ω ()
  | d + 1, ω => up (rootValue d fun l => ω (Sum.inl l)) (rootValue d fun l => ω (Sum.inr l))

/-- **Law of the values of the root when the leaves are independent.** Pairs of booleans are pairs
(true value, computed value), with true for won. For a measure $\mu$ on these pairs and a natural
number $d$, the image of the product of copies of $\mu$ over the $2^d$ leaves of the complete binary
tree of height $d$ under the map that gives the true and the computed values of the root.

Source: introduced here. -/
noncomputable def rootLaw (μ : Measure (Bool × Bool)) (d : ℕ) : Measure (Bool × Bool) :=
  (Measure.pi fun _ : Leaves d => μ).map (rootValue d)

/-- **Real mass of disagreement between the true and computed root values.** Pairs of booleans are
pairs (true value, computed value), with true for won. For a measure $\mu$ on these pairs and a
natural number $d$, take the product of copies of $\mu$ over the leaves of a complete binary tree of
height $d$ and map it to the pair of root values. The result is the real mass of disagreement under
this image measure, read as $0$ for infinite mass; for a probability measure it is the error
probability.

Source: introduced here. -/
noncomputable def rootError (μ : Measure (Bool × Bool)) (d : ℕ) : ℝ :=
  (rootLaw μ d).real {z | z.1 ≠ z.2}

/-- **Whether the move chosen from two judged positions wins.** Pairs of booleans are pairs (true
value, computed value), with true for won. Let $u$ and $v$ be the pairs of the positions reached by
the first and by the second move. The player plays the first move whose computed value is lost for
the opponent, or the first move if both are won; the result is true when the position reached by the
chosen move is truly lost for the opponent.

Source: introduced here. -/
def chosenMoveWins (u v : Bool × Bool) : Bool :=
  if u.2 = false then !u.1 else if v.2 = false then !v.1 else !u.1

/-- **Real mass of wins by the move chosen after a search of depth $d$.** Pairs of booleans are
pairs (true value, computed value), with true for won. For a natural number $d$, choose the first
move whose computed value is lost for the opponent, or the first move if both are won. Under the
product of copies of a measure $\mu$ on pairs over the leaves of the complete binary tree of height
$d+1$, take the real mass of assignments for which the chosen move wins, read as $0$ for infinite
mass. For a probability measure this is the win probability.

Source: introduced here. -/
noncomputable def chosenWinProb (μ : Measure (Bool × Bool)) (d : ℕ) : ℝ :=
  (Measure.pi fun _ : Leaves (d + 1) => μ).real {ω | chosenMoveWins
    (rootValue d fun l => ω (Sum.inl l)) (rootValue d fun l => ω (Sum.inr l)) = true}

/-! ### Laws on finite sets -/

section Finite

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

-- A finite measure of a set of a finite type is the sum of the masses of its points.
private theorem measureReal_eq_sum (ν : Measure α) [IsFiniteMeasure ν] (S : Set α)
    [DecidablePred (· ∈ S)] : ν.real S = ∑ z, if z ∈ S then ν.real {z} else 0 := by
  rw [← Finset.sum_filter, sum_measureReal_singleton]
  congr 1
  ext z
  simp

-- The masses of the points of a probability law on a finite type sum to `1`.
private theorem sum_measureReal_singleton_eq_one (ν : Measure α) [IsProbabilityMeasure ν] :
    ∑ z, ν.real {z} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

end Finite

-- A pushforward of the product of a probability law on `Bool × Bool` with itself, as a sum over
-- pairs of points.
private theorem measureReal_map_prod (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    {β : Type*} [MeasurableSpace β] (g : (Bool × Bool) × (Bool × Bool) → β) (S : Set β)
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    ((ν.prod ν).map g).real S =
      ∑ x, ∑ y, if g (x, y) ∈ S then ν.real {x} * ν.real {y} else 0 := by
  classical
  rw [map_measureReal_apply (measurable_of_finite g) hS, measureReal_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Set.mem_preimage]
  split_ifs
  · rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  · rfl

/-! ### Laws on pairs of values -/

section Pairs

variable (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]

-- The masses of the four pairs of values sum to `1`.
private theorem masses_sum : ν.real {(true, true)} + ν.real {(true, false)} +
    ν.real {(false, true)} + ν.real {(false, false)} = 1 := by
  have h := sum_measureReal_singleton_eq_one ν
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  linarith

-- The probability that the first value is `won`.
private theorem measureReal_fst : ν.real {z | z.1 = true} =
    ν.real {(true, true)} + ν.real {(true, false)} := by
  classical
  rw [measureReal_eq_sum]
  simp [Fintype.sum_prod_type]

-- The probability that the second value is `won`.
private theorem measureReal_snd : ν.real {z | z.2 = true} =
    ν.real {(true, true)} + ν.real {(false, true)} := by
  classical
  rw [measureReal_eq_sum]
  simp [Fintype.sum_prod_type]

-- The probability that the two values differ.
private theorem measureReal_ne : ν.real {z | z.1 ≠ z.2} =
    ν.real {(true, false)} + ν.real {(false, true)} := by
  classical
  rw [measureReal_eq_sum]
  simp [Fintype.sum_prod_type]

-- One level up, the first value is `won` with probability `1 - P(first value won)^2`.
private theorem measureReal_up_fst :
    (((ν.prod ν).map fun z => up z.1 z.2)).real {z | z.1 = true} =
      1 - (ν.real {(true, true)} + ν.real {(true, false)}) ^ 2 := by
  classical
  have h := masses_sum ν
  rw [measureReal_map_prod ν _ _ (MeasurableSet.of_discrete)]
  simp [Fintype.sum_prod_type, up]
  linear_combination (ν.real {(true, true)} + ν.real {(true, false)} + ν.real {(false, true)} +
    ν.real {(false, false)} + 1) * h

-- One level up, the second value is `won` with probability `1 - P(second value won)^2`.
private theorem measureReal_up_snd :
    (((ν.prod ν).map fun z => up z.1 z.2)).real {z | z.2 = true} =
      1 - (ν.real {(true, true)} + ν.real {(false, true)}) ^ 2 := by
  classical
  have h := masses_sum ν
  rw [measureReal_map_prod ν _ _ (MeasurableSet.of_discrete)]
  simp [Fintype.sum_prod_type, up]
  linear_combination (ν.real {(true, true)} + ν.real {(true, false)} + ν.real {(false, true)} +
    ν.real {(false, false)} + 1) * h

-- One level up, the two values differ with probability
-- `P(second won)^2 + P(first won)^2 - 2 P(both won)^2`.
private theorem measureReal_up_ne :
    (((ν.prod ν).map fun z => up z.1 z.2)).real {z | z.1 ≠ z.2} =
      (ν.real {(true, true)} + ν.real {(false, true)}) ^ 2 +
        (ν.real {(true, true)} + ν.real {(true, false)}) ^ 2 - 2 * ν.real {(true, true)} ^ 2 := by
  classical
  rw [measureReal_map_prod ν _ _ (MeasurableSet.of_discrete)]
  simp [Fintype.sum_prod_type, up]
  ring

-- The chosen move wins with probability `a f + c (a + c + f) + f`, with `a, c, f` the masses of
-- the pairs (won, won), (lost, won) and (lost, lost).
private theorem measureReal_chosen :
    (((ν.prod ν).map fun z => chosenMoveWins z.1 z.2)).real {true} =
      ν.real {(true, true)} * ν.real {(false, false)} +
        ν.real {(false, true)} * (ν.real {(true, true)} + ν.real {(false, true)} +
          ν.real {(false, false)}) + ν.real {(false, false)} := by
  classical
  have h := masses_sum ν
  rw [measureReal_map_prod ν _ _ (MeasurableSet.of_discrete)]
  simp [Fintype.sum_prod_type, chosenMoveWins]
  linear_combination ν.real {(false, false)} * h

end Pairs

/-! ### The law one level up -/

-- The law of the leaves of a tree of height `d + 1`: the product of the laws of the leaves of its
-- two subtrees.
private theorem measurePreserving_split (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (d : ℕ) : MeasurePreserving (fun ω : Leaves (d + 1) → Bool × Bool =>
      ((fun l => ω (Sum.inl l)), (fun l => ω (Sum.inr l))))
      (Measure.pi fun _ : Leaves (d + 1) => μ)
      ((Measure.pi fun _ : Leaves d => μ).prod (Measure.pi fun _ : Leaves d => μ)) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : Leaves d ⊕ Leaves d => Bool × Bool)
    (fun _ => μ)

-- A function of the values of the two subtrees of a tree of height `d + 1` has the law of that
-- function of two independent copies of the root of height `d`.
private theorem map_pi_succ (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ] (d : ℕ)
    {β : Type*} [MeasurableSpace β] (g : (Bool × Bool) × (Bool × Bool) → β) :
    (Measure.pi fun _ : Leaves (d + 1) => μ).map
        (fun ω => g (rootValue d fun l => ω (Sum.inl l), rootValue d fun l => ω (Sum.inr l))) =
      ((rootLaw μ d).prod (rootLaw μ d)).map g := by
  have hsplit := measurePreserving_split μ d
  have h : (fun ω : Leaves (d + 1) → Bool × Bool =>
      g (rootValue d fun l => ω (Sum.inl l), rootValue d fun l => ω (Sum.inr l))) =
      g ∘ Prod.map (rootValue d) (rootValue d) ∘
      (fun ω : Leaves (d + 1) → Bool × Bool =>
        ((fun l => ω (Sum.inl l)), (fun l => ω (Sum.inr l)))) := rfl
  rw [rootLaw, h, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    ← Measure.map_map (measurable_of_finite _) hsplit.measurable, hsplit.map_eq,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]

-- The law of the root one level up: `up` applied to two independent copies.
private theorem rootLaw_succ (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ] (d : ℕ) :
    rootLaw μ (d + 1) = ((rootLaw μ d).prod (rootLaw μ d)).map (fun z => up z.1 z.2) :=
  map_pi_succ μ d fun z => up z.1 z.2

/-- **The values of a root of height zero have the law of a leaf.** For every measure $\mu$ on pairs
of booleans, the law of the true and the computed values of the root of the tree of height $0$ whose
leaf carries a pair of law $\mu$ is $\mu$.

Source: derived here. -/
theorem rootLaw_zero (μ : Measure (Bool × Bool)) : rootLaw μ 0 = μ :=
  (measurePreserving_funUnique (β := Bool × Bool) μ Unit).map_eq

-- The law of the root is a probability measure.
private theorem isProbabilityMeasure_rootLaw (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (d : ℕ) : IsProbabilityMeasure (rootLaw μ d) := by
  unfold rootLaw
  infer_instance

-- With leaves won with probability `p = (√5 - 1) / 2` truly and as judged, so is every root.
private theorem rootLaw_marginals (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (h1 : μ.real {z | z.1 = true} = (√5 - 1) / 2) (h2 : μ.real {z | z.2 = true} = (√5 - 1) / 2) :
    ∀ d, (rootLaw μ d).real {z | z.1 = true} = (√5 - 1) / 2 ∧
      (rootLaw μ d).real {z | z.2 = true} = (√5 - 1) / 2
  | 0 => by rw [rootLaw_zero]; exact ⟨h1, h2⟩
  | d + 1 => by
    have := isProbabilityMeasure_rootLaw μ d
    obtain ⟨ih1, ih2⟩ := rootLaw_marginals μ h1 h2 d
    have hp : ((√5 - 1) / 2) ^ 2 = 1 - (√5 - 1) / 2 := by
      have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination h5 / 4
    rw [rootLaw_succ, measureReal_up_fst, measureReal_up_snd, ← measureReal_fst,
      ← measureReal_snd, ih1, ih2, hp]
    constructor <;> ring

/-- **For binary minimax with i.i.d. true and judged leaf pairs of common win marginal $p =
(\sqrt5 - 1)/2$, both win marginals stay at $p$ and an error probability $e$ becomes $e(2p-e/2)$ in
one step.** In a game, every position has two moves, and a position is won for the player to move
exactly when one of the two next positions is lost for the opponent, who moves there. Consider the
complete binary tree of height $d$ of such a game, whose root is the current position. Each of its
$2^d$ leaves has a true value, won or lost, and a value judged by a fallible evaluation; the pairs
of values of the leaves are independent with a common law, under which a leaf is won with
probability $p = (\sqrt5 - 1)/2$ truly and with the same probability $p$ as judged. The true value
of every position follows from those of the leaves by the rule of the game, and the search computes
a value of every position from the judged values of the leaves by the same rule. Let $e_d$ be the
probability that the true and the computed values of the root of the tree of height $d$ differ. Then
for every $d$:

1. the pair of the true and the computed values of the root of height $d + 1$ has the law of the
   rule applied to two independent pairs with the law of those of the root of height $d$;
2. the root of height $d$ is truly won with probability $p$;
3. its computed value is won with probability $p$;
4. $e_{d+1} = e_d\,(2p - e_d/2)$.

Source: items 2 and 3, the win probability $p$ kept by the rule in independent binary minimax trees,
are in J. Pearl, *On the nature of pathology in game searching*, Artificial Intelligence 20(4)
(1983), 427–453, doi:10.1016/0004-3702(83)90004-8 (not read; unverified); item 4 is the case of
equal win marginals of the recursion of the probabilities of a false win and of a false loss one
level up, for uniform trees with independent leaves, of the same work, as D. S. Nau, *Pathology on
game trees revisited, and an alternative to minimaxing*, Artificial Intelligence 21 (1983), 221–244,
p. 222 (not read; unverified) describes it. Derived here: item 1, the recursion of the law of the
values as a product measure, with its proof. -/
theorem rootLaw_succ_and_rootError_succ (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (h1 : μ.real {z | z.1 = true} = (√5 - 1) / 2) (h2 : μ.real {z | z.2 = true} = (√5 - 1) / 2)
    (d : ℕ) :
    rootLaw μ (d + 1) = ((rootLaw μ d).prod (rootLaw μ d)).map (fun z => up z.1 z.2) ∧
    (rootLaw μ d).real {z | z.1 = true} = (√5 - 1) / 2 ∧
    (rootLaw μ d).real {z | z.2 = true} = (√5 - 1) / 2 ∧
    rootError μ (d + 1) = rootError μ d * (√5 - 1 - rootError μ d / 2) := by
  have := isProbabilityMeasure_rootLaw μ d
  obtain ⟨hm1, hm2⟩ := rootLaw_marginals μ h1 h2 d
  refine ⟨rootLaw_succ μ d, hm1, hm2, ?_⟩
  rw [rootError, rootError, rootLaw_succ, measureReal_up_ne, measureReal_ne]
  rw [measureReal_fst] at hm1
  rw [measureReal_snd] at hm2
  set ν := rootLaw μ d
  have hb : ν.real {(true, false)} = (√5 - 1) / 2 - ν.real {(true, true)} := by linarith
  have hc : ν.real {(false, true)} = (√5 - 1) / 2 - ν.real {(true, true)} := by linarith
  rw [hb, hc]
  ring

-- The error probability lies between `0` and `3 - √5 = 2 (1 - p)`.
private theorem rootError_mem (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (h1 : μ.real {z | z.1 = true} = (√5 - 1) / 2) (h2 : μ.real {z | z.2 = true} = (√5 - 1) / 2)
    (d : ℕ) : 0 ≤ rootError μ d ∧ rootError μ d ≤ 3 - √5 := by
  have := isProbabilityMeasure_rootLaw μ d
  obtain ⟨hm1, hm2⟩ := rootLaw_marginals μ h1 h2 d
  rw [measureReal_fst] at hm1
  rw [measureReal_snd] at hm2
  have hs := masses_sum (rootLaw μ d)
  have hf : 0 ≤ (rootLaw μ d).real {(false, false)} := measureReal_nonneg
  refine ⟨measureReal_nonneg, ?_⟩
  rw [rootError, measureReal_ne]
  linarith

-- The iteration `e ↦ e (q - e / 2)` with `q = √5 - 1`, on `[0, 3 - √5]`: from `0 < e₀ < 2 √5 - 4`
-- it increases strictly to `2 √5 - 4`, and from `2 √5 - 4 < e₀` it decreases strictly to it.
private theorem iterate_tendsto {e : ℕ → ℝ} (hrec : ∀ d, e (d + 1) = e d * (√5 - 1 - e d / 2))
    (hmem : ∀ d, 0 ≤ e d ∧ e d ≤ 3 - √5) :
    (0 < e 0 → e 0 < 2 * √5 - 4 → StrictMono e ∧ Tendsto e atTop (𝓝 (2 * √5 - 4))) ∧
    (2 * √5 - 4 < e 0 → StrictAnti e ∧ Tendsto e atTop (𝓝 (2 * √5 - 4))) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : (2 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h53 : √5 < (3 : ℝ) := by nlinarith [Real.sqrt_nonneg 5]
  -- the map and its two fixed points
  set f : ℝ → ℝ := fun x => x * (√5 - 1 - x / 2) with hf
  have hfc : Continuous f := by continuity
  have hfix : ∀ L, f L = L → L = 0 ∨ L = 2 * √5 - 4 := fun L hL => by
    have : L * (2 * √5 - 4 - L) = 0 := by simp only [hf] at hL; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- the limit of a convergent sequence of iterates is a fixed point
  have hlim : ∀ L, Tendsto e atTop (𝓝 L) → f L = L := fun L hL => by
    have h1 : Tendsto (fun d => e (d + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hL
    have h2 : Tendsto (fun d => e (d + 1)) atTop (𝓝 (f L)) := by
      have := (hfc.tendsto L).comp hL
      exact this.congr fun d => (hrec d).symm
    exact tendsto_nhds_unique h2 h1
  refine ⟨fun h0 hlt => ?_, fun hgt => ?_⟩
  · -- below the fixed point
    have hin : ∀ d, 0 < e d ∧ e d < 2 * √5 - 4 := by
      intro d
      induction d with
      | zero => exact ⟨h0, hlt⟩
      | succ d ih =>
        obtain ⟨ha, hb⟩ := ih
        rw [hrec]
        constructor
        · have : 0 < √5 - 1 - e d / 2 := by linarith
          positivity
        · nlinarith
    have hmono : StrictMono e := strictMono_nat_of_lt_succ fun d => by
      obtain ⟨ha, hb⟩ := hin d
      rw [hrec]
      nlinarith
    refine ⟨hmono, ?_⟩
    have hbdd : BddAbove (Set.range e) := ⟨2 * √5 - 4, by
      rintro _ ⟨d, rfl⟩
      exact (hin d).2.le⟩
    have ht := tendsto_atTop_ciSup hmono.monotone hbdd
    have hpos : 0 < ⨆ d, e d := h0.trans_le (le_ciSup hbdd 0)
    rcases hfix _ (hlim _ ht) with h | h
    · exact absurd h hpos.ne'
    · rwa [h] at ht
  · -- above the fixed point
    have hin : ∀ d, 2 * √5 - 4 < e d := by
      intro d
      induction d with
      | zero => exact hgt
      | succ d ih =>
        have hle := (hmem d).2
        rw [hrec]
        nlinarith
    have hanti : StrictAnti e := strictAnti_nat_of_succ_lt fun d => by
      have := hin d
      have hle := (hmem d).2
      rw [hrec]
      nlinarith
    refine ⟨hanti, ?_⟩
    have hbdd : BddBelow (Set.range e) := ⟨2 * √5 - 4, by
      rintro _ ⟨d, rfl⟩
      exact (hin d).le⟩
    have ht := tendsto_atTop_ciInf hanti.antitone hbdd
    have hge : 2 * √5 - 4 ≤ ⨅ d, e d := le_ciInf fun d => (hin d).le
    rcases hfix _ (hlim _ ht) with h | h
    · rw [h] at hge
      linarith
    · rwa [h] at ht

/-- **For binary minimax with i.i.d. true and judged leaf pairs of win marginal $p = (\sqrt5 - 1)/2$
in each coordinate, the error probability increases strictly to $2\sqrt5-4$ from strictly between
$0$ and that limit, decreases strictly to it from above, and stays fixed at either endpoint.** In a
game, every position has two moves, and a position is won for the player to move exactly when one of
the two next positions is lost for the opponent, who moves there. Consider the complete binary tree
of height $d$ of such a game, whose root is the current position. Each of its $2^d$ leaves has a
true value, won or lost, and a value judged by a fallible evaluation; the pairs of values of the
leaves are independent with a common law, under which a leaf is won with probability $p = (\sqrt5 -
1)/2$ truly and with the same probability $p$ as judged. The true value of every position follows
from those of the leaves by the rule of the game, and the search computes a value of every position
from the judged values of the leaves by the same rule. Let $e_d$ be the probability that the true
and the computed values of the root of the tree of height $d$ differ. Then:

1. if $e_0 = 0$, a perfect evaluation, then $e_d = 0$ for every $d$;
2. if $0 < e_0 < 2\sqrt5 - 4$, then $e_d$ strictly increases with $d$ and tends to $2\sqrt5 - 4$;
3. if $e_0 = 2\sqrt5 - 4$, then $e_d = 2\sqrt5 - 4$ for every $d$;
4. if $e_0 > 2\sqrt5 - 4$, then $e_d$ strictly decreases with $d$ and tends to $2\sqrt5 - 4$.

The limit $2\sqrt5 - 4$ equals $2p(1 - p)$, the probability that two independent values, each won
with probability $p$, differ.

Source: in uniform binary trees with independent leaves, the drift of the error of the backed-up
value, as the depth of the search grows, toward the error of an evaluation independent of the true
values is in J. Pearl, *On the nature of pathology in game searching*, Artificial Intelligence 20(4)
(1983), 427–453, doi:10.1016/0004-3702(83)90004-8 (not read; unverified), as D. S. Nau, *Pathology
on game trees revisited, and an alternative to minimaxing*, Artificial Intelligence 21 (1983),
221–244, p. 222 (not read; unverified) describes it; pathology is also the subject of D. S. Nau,
*Pathology on game trees revisited, and an alternative to minimaxing*, Artificial Intelligence 21
(1983), 221–244 (not read; unverified). Derived here: the statement in this form, with one error
probability for leaves whose two marginals are $p$, the strict monotonicity on both sides and the
fixed endpoints, with its proof. -/
theorem rootError_tendsto (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (h1 : μ.real {z | z.1 = true} = (√5 - 1) / 2)
    (h2 : μ.real {z | z.2 = true} = (√5 - 1) / 2) :
    (rootError μ 0 = 0 → ∀ d, rootError μ d = 0) ∧
    (0 < rootError μ 0 → rootError μ 0 < 2 * √5 - 4 →
      StrictMono (rootError μ) ∧ Tendsto (rootError μ) atTop (𝓝 (2 * √5 - 4))) ∧
    (rootError μ 0 = 2 * √5 - 4 → ∀ d, rootError μ d = 2 * √5 - 4) ∧
    (2 * √5 - 4 < rootError μ 0 →
      StrictAnti (rootError μ) ∧ Tendsto (rootError μ) atTop (𝓝 (2 * √5 - 4))) := by
  have hrec : ∀ d, rootError μ (d + 1) = rootError μ d * (√5 - 1 - rootError μ d / 2) :=
    fun d => (rootLaw_succ_and_rootError_succ μ h1 h2 d).2.2.2
  obtain ⟨hup, hdown⟩ := iterate_tendsto hrec (rootError_mem μ h1 h2)
  refine ⟨fun h0 d => ?_, hup, fun h0 d => ?_, hdown⟩
  · induction d with
    | zero => exact h0
    | succ d ih => rw [hrec, ih, zero_mul]
  · induction d with
    | zero => exact h0
    | succ d ih => rw [hrec, ih]; ring

/-- **For binary minimax with i.i.d. true and judged leaf pairs of win marginal $p = (\sqrt5 - 1)/2$
in each coordinate, taking the first move judged winning or otherwise the first move wins with
probability $p-e_d/2$ at subtree depth $d$ with root error $e_d$; this decreases strictly to $1-p$
if $0<e_0<2\sqrt5-4$.** In a game, every position has two moves, and a position is won for the
player to move exactly when one of the two next positions is lost for the opponent, who moves there.
Consider the complete binary tree of height $d$ of such a game, whose root is the current position.
Each of its $2^d$ leaves has a true value, won or lost, and a value judged by a fallible evaluation;
the pairs of values of the leaves are independent with a common law, under which a leaf is won with
probability $p = (\sqrt5 - 1)/2$ truly and with the same probability $p$ as judged. The true value
of every position follows from those of the leaves by the rule of the game, and the search computes
a value of every position from the judged values of the leaves by the same rule. Let $e_d$ be the
probability that the true and the computed values of the root of the tree of height $d$ differ. A
player is at a position whose two moves lead to two independent positions, each the root of such a
tree of height $d$. The player searches both trees and plays the first move whose computed value is
lost for the opponent, or the first move if both computed values are won; a move wins when the
position it leads to is truly lost for the opponent. Let $w_d$ be the probability that the chosen
move wins. Then:

1. $w_d = p - e_d/2$ for every $d$;
2. the first move, chosen without looking, wins with probability $1 - p$, for every $d$;
3. if $0 < e_0 < 2\sqrt5 - 4$, then $w_d$ strictly decreases with $d$ and tends to $1 - p$.

Source: the deterioration of the move choice with depth in item 3 is the game-tree pathology studied
by D. S. Nau, *Pathology on game trees revisited, and an alternative to minimaxing*, Artificial
Intelligence 21 (1983), 221–244 (not read; unverified), and J. Pearl, *On the nature of pathology in
game searching*, Artificial Intelligence 20(4) (1983), 427–453, doi:10.1016/0004-3702(83)90004-8
(not read; unverified). Derived here: items 1 and 2, the win probability $p - e_d/2$ of the first
move judged winning under equal win marginals, and item 3 in this form, with their proofs. -/
theorem chosenWinProb_eq_and_tendsto (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (h1 : μ.real {z | z.1 = true} = (√5 - 1) / 2)
    (h2 : μ.real {z | z.2 = true} = (√5 - 1) / 2) :
    (∀ d, chosenWinProb μ d = (√5 - 1) / 2 - rootError μ d / 2) ∧
    (∀ d, (Measure.pi fun _ : Leaves (d + 1) => μ).real
      {ω | (rootValue d fun l => ω (Sum.inl l)).1 = false} = 1 - (√5 - 1) / 2) ∧
    (0 < rootError μ 0 → rootError μ 0 < 2 * √5 - 4 →
      StrictAnti (chosenWinProb μ) ∧
        Tendsto (chosenWinProb μ) atTop (𝓝 (1 - (√5 - 1) / 2))) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((√5 - 1) / 2) ^ 2 = 1 - (√5 - 1) / 2 := by linear_combination h5 / 4
  have hwin : ∀ d, chosenWinProb μ d = (√5 - 1) / 2 - rootError μ d / 2 := by
    intro d
    have := isProbabilityMeasure_rootLaw μ d
    obtain ⟨hm1, hm2⟩ := rootLaw_marginals μ h1 h2 d
    rw [measureReal_fst] at hm1
    rw [measureReal_snd] at hm2
    have hs := masses_sum (rootLaw μ d)
    have hset : {ω : Leaves (d + 1) → Bool × Bool | chosenMoveWins
        (rootValue d fun l => ω (Sum.inl l)) (rootValue d fun l => ω (Sum.inr l)) = true} =
        (fun ω => (fun z : (Bool × Bool) × (Bool × Bool) => chosenMoveWins z.1 z.2)
          (rootValue d fun l => ω (Sum.inl l), rootValue d fun l => ω (Sum.inr l))) ⁻¹'
            {true} := rfl
    rw [chosenWinProb, hset, ← map_measureReal_apply (measurable_of_finite _)
      (MeasurableSet.of_discrete), map_pi_succ μ d (fun z => chosenMoveWins z.1 z.2),
      measureReal_chosen, rootError, measureReal_ne]
    set ν := rootLaw μ d
    have hb : ν.real {(true, false)} = (√5 - 1) / 2 - ν.real {(true, true)} := by linarith
    have hc : ν.real {(false, true)} = (√5 - 1) / 2 - ν.real {(true, true)} := by linarith
    have hf : ν.real {(false, false)} = 1 - (√5 - 1) + ν.real {(true, true)} := by linarith
    rw [hb, hc, hf]
    linear_combination (-1 : ℝ) * hp
  refine ⟨hwin, fun d => ?_, fun h0 hlt => ?_⟩
  · have := isProbabilityMeasure_rootLaw μ d
    obtain ⟨hm1, -⟩ := rootLaw_marginals μ h1 h2 d
    rw [measureReal_fst] at hm1
    have hs := masses_sum (rootLaw μ d)
    have hset : {ω : Leaves (d + 1) → Bool × Bool |
        (rootValue d fun l => ω (Sum.inl l)).1 = false} =
        (fun ω => (fun z : (Bool × Bool) × (Bool × Bool) => z.1.1)
          (rootValue d fun l => ω (Sum.inl l), rootValue d fun l => ω (Sum.inr l))) ⁻¹'
            {false} := rfl
    rw [hset, ← map_measureReal_apply (measurable_of_finite _) (MeasurableSet.of_discrete),
      map_pi_succ μ d (fun z => z.1.1), measureReal_map_prod _ _ _ (MeasurableSet.of_discrete)]
    simp [Fintype.sum_prod_type]
    linear_combination ((rootLaw μ d).real {(false, true)} + (rootLaw μ d).real {(false, false)} +
      1) * hs - hm1
  · obtain ⟨hmono, htend⟩ := (rootError_tendsto μ h1 h2).2.1 h0 hlt
    refine ⟨fun m n hmn => ?_, ?_⟩
    · rw [hwin, hwin]
      linarith [hmono hmn]
    · have : Tendsto (fun d => (√5 - 1) / 2 - rootError μ d / 2) atTop
          (𝓝 ((√5 - 1) / 2 - (2 * √5 - 4) / 2)) :=
        tendsto_const_nhds.sub (htend.div_const 2)
      rw [show (√5 - 1) / 2 - (2 * √5 - 4) / 2 = 1 - (√5 - 1) / 2 by ring] at this
      exact this.congr fun d => (hwin d).symm

end Cslib.Algorithms.Lean.DeeperSearch
