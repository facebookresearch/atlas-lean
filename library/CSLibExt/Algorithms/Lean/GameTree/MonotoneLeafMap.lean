/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.KnuthMooreLowerBound

/-!
# Minimax and alpha–beta depend only on the order of the leaf values

Deterministic game-tree search compares leaf values and never adds or averages them. So changing
the leaf values by an increasing map changes the results by the same map.

* `minimax_map_of_monotone`: for a monotone map `f` between bounded linear orders with
  `f ⊥ = ⊥` and `f ⊤ = ⊤`, `minimax p (t.map f) = f (minimax p t)`. The conditions on `⊥` and
  `⊤` are needed, as a position without moves is worth `⊥` to the maximizer and `⊤` to the
  minimizer.
* `alphaBeta_map_of_strictMono`: for a strictly increasing map `f` between linear orders,
  alpha–beta on `t.map f` with the window `[f a, f b]` returns `f` of the value it returns on `t`
  with the window `[a, b]`, at exactly the same cost: the two runs evaluate the same leaves.

The leaf values are mapped with `GameTree.map` from `KnuthMooreLowerBound`. The hypotheses
cannot be dropped: the tests give a monotone map that is not strictly increasing and changes
alpha–beta's cost, and a monotone map of the leaves of a tree with a chance node that changes
the expectimax choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

variable {α β : Type*}

section Minimax

variable [LinearOrder α] [BoundedOrder α] [LinearOrder β] [BoundedOrder β]

mutual
-- The minimax value of a tree commutes with the map.
private theorem minimax_map_aux {f : α → β} (hf : Monotone f) (hbot : f ⊥ = ⊥)
    (htop : f ⊤ = ⊤) : ∀ (p : Bool) (t : GameTree α), minimax p (t.map f) = f (minimax p t)
  | _, .leaf _ => rfl
  | p, .node ts => by
      rw [minimax_map_node, minimax]
      exact minimaxList_map_aux hf hbot htop p ts

-- The best child value of a list of trees commutes with the map.
private theorem minimaxList_map_aux {f : α → β} (hf : Monotone f) (hbot : f ⊥ = ⊥)
    (htop : f ⊤ = ⊤) : ∀ (p : Bool) (ts : List (GameTree α)),
      minimaxList p (ts.map (GameTree.map f)) = f (minimaxList p ts)
  | true, [] => hbot.symm
  | false, [] => htop.symm
  | true, t :: ts => by
      rw [List.map_cons, minimaxList, minimaxList, minimax_map_aux hf hbot htop false t,
        minimaxList_map_aux hf hbot htop true ts, hf.map_max]
  | false, t :: ts => by
      rw [List.map_cons, minimaxList, minimaxList, minimax_map_aux hf hbot htop true t,
        minimaxList_map_aux hf hbot htop false ts, hf.map_min]
end

/-- **Minimax commutes with monotone maps of the leaf values.** Let $\alpha$ and $\beta$ be
linear orders with a least element $\bot$ and a greatest element $\top$, and let
$f : \alpha \to \beta$ be monotone with $f(\bot) = \bot$ and $f(\top) = \top$. For every game tree
$t$ with values in $\alpha$ and either player $p$ to move, the minimax value of the tree obtained
by replacing each leaf value $x$ by $f(x)$ is $f$ of the minimax value of $t$.

Source: derived here. -/
theorem minimax_map_of_monotone {f : α → β} (hf : Monotone f) (hbot : f ⊥ = ⊥)
    (htop : f ⊤ = ⊤) (p : Bool) (t : GameTree α) : minimax p (t.map f) = f (minimax p t) :=
  minimax_map_aux hf hbot htop p t

end Minimax

section AlphaBeta

variable [LinearOrder α] [LinearOrder β]

mutual
-- Alpha–beta on a tree commutes with the map.
private theorem alphaBeta_map_aux {f : α → β} (hf : StrictMono f) :
    ∀ (p : Bool) (a b : α) (t : GameTree α), alphaBeta p (f a) (f b) (t.map f) =
      ⟨f (alphaBeta p a b t).ret, (alphaBeta p a b t).time⟩
  | _, _, _, .leaf _ => by
      simp only [GameTree.map_leaf, alphaBeta]
      ext <;> simp
  | p, a, b, .node ts => by
      rw [GameTree.map_node]
      simp only [alphaBeta]
      exact alphaBetaList_map_aux hf p a b ts

-- The alpha–beta scan of a list of trees commutes with the map.
private theorem alphaBetaList_map_aux {f : α → β} (hf : StrictMono f) :
    ∀ (p : Bool) (a b : α) (ts : List (GameTree α)),
      alphaBetaList p (f a) (f b) (ts.map (GameTree.map f)) =
        ⟨f (alphaBetaList p a b ts).ret, (alphaBetaList p a b ts).time⟩
  | true, _, _, [] => by
      simp only [List.map_nil, alphaBetaList]
      ext <;> simp
  | false, _, _, [] => by
      simp only [List.map_nil, alphaBetaList]
      ext <;> simp
  | true, a, b, t :: ts => by
      simp only [List.map_cons, alphaBetaList]
      rw [alphaBeta_map_aux hf false a b t]
      set v := (alphaBeta false a b t).ret
      have step : (if f b ≤ max (f a) (f v) then pure (max (f a) (f v))
          else alphaBetaList true (max (f a) (f v)) (f b) (ts.map (GameTree.map f))) =
          (⟨f (if b ≤ max a v then pure (max a v) else alphaBetaList true (max a v) b ts).ret,
            (if b ≤ max a v then pure (max a v) else alphaBetaList true (max a v) b ts).time⟩ :
            TimeM ℕ β) := by
        rw [← hf.monotone.map_max]
        by_cases h : b ≤ max a v
        · rw [ite_eq_left (hf.le_iff_le.2 h), ite_eq_left h]
          rfl
        · rw [ite_eq_right (mt hf.le_iff_le.1 h), ite_eq_right h]
          exact alphaBetaList_map_aux hf true (max a v) b ts
      ext
      · simp only [TimeM.ret_bind]
        rw [step]
      · simp only [TimeM.time_bind]
        rw [step]
  | false, a, b, t :: ts => by
      simp only [List.map_cons, alphaBetaList]
      rw [alphaBeta_map_aux hf true a b t]
      set v := (alphaBeta true a b t).ret
      have step : (if min (f b) (f v) ≤ f a then pure (min (f b) (f v))
          else alphaBetaList false (f a) (min (f b) (f v)) (ts.map (GameTree.map f))) =
          (⟨f (if min b v ≤ a then pure (min b v) else alphaBetaList false a (min b v) ts).ret,
            (if min b v ≤ a then pure (min b v) else alphaBetaList false a (min b v) ts).time⟩ :
            TimeM ℕ β) := by
        rw [← hf.monotone.map_min]
        by_cases h : min b v ≤ a
        · rw [ite_eq_left (hf.le_iff_le.2 h), ite_eq_left h]
          rfl
        · rw [ite_eq_right (mt hf.le_iff_le.1 h), ite_eq_right h]
          exact alphaBetaList_map_aux hf false a (min b v) ts
      ext
      · simp only [TimeM.ret_bind]
        rw [step]
      · simp only [TimeM.time_bind]
        rw [step]
end

/-- **Alpha–beta commutes with strictly increasing maps of the leaf values.** Let $\alpha$ and
$\beta$ be linear orders and let $f : \alpha \to \beta$ be strictly increasing. For every game tree
$t$ with values in $\alpha$, either player $p$ to move and all values $a, b \in \alpha$, run
alpha–beta pruning on $t$ with the window $[a, b]$, and on the tree obtained by replacing each
leaf value $x$ by $f(x)$ with the window $[f(a), f(b)]$. The second run returns $f$ of the value
the first run returns, and it has the same cost: both evaluate the same number of leaves.

Source: derived here. -/
theorem alphaBeta_map_of_strictMono {f : α → β} (hf : StrictMono f) (p : Bool) (a b : α)
    (t : GameTree α) : alphaBeta p (f a) (f b) (t.map f) =
      ⟨f (alphaBeta p a b t).ret, (alphaBeta p a b t).time⟩ :=
  alphaBeta_map_aux hf p a b t

end AlphaBeta

end Cslib.Algorithms.Lean.AlphaBeta
