/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.Expectimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pruning at chance nodes

Chance nodes seem to defeat alpha-beta pruning: every child enters the weighted sum. With given
bounds $L \le U$ on the leaves and a window $\alpha < \beta$, Star1 gives each child it searches at
a chance node a window computed from the exact weighted sum so far and the bounds $U$ and $L$ for
the later children. If the child's return is at or below the lower endpoint or at or above the upper
endpoint, the remaining children of that node are skipped. Is the result exact, and what does it say
outside the window?

**Setting.** Chance trees and their expectimax values are those of
`CSLibExt.Algorithms.Lean.GameTree.Expectimax`: maximum at max nodes, minimum at min nodes, weighted
sum at chance nodes. The trees considered have leaves in $[L, U]$, nonempty max and min nodes,
positive chance weights of sum $1$, and no edge with a reward and a factor.

* `star1`, `star1Max`, `star1MaxFrom`, `star1Min`, `star1MinFrom`, `star1Chance`: the search with
  window $(\alpha, \beta)$ and its count of leaves read.
* `Bounded`, `BoundedList`, `BoundedChance`: trees with bounded leaves; `leafCount`,
  `leafCountList`, `leafCountChance`: numbers of leaves.
* `star1_spec`: for $\alpha < \beta$, a returned value at most $\alpha$ is an upper bound of the
  value, one at least $\beta$ a lower bound, one in between the value itself; with $\alpha \le L$
  and $U \le \beta$ the search returns the value; it reads at most all the leaves.
* `star1_example`: with bounds $[0, 1]$ and window $(0, 1)$, a max node over the leaf $3/5$ followed
  by a fair coin with leaves $0$ then $1$ is solved after reading $2$ of its $3$ leaves.

**Reading.** In the example, after the first branch of the coin, of value $0$, even the value $1$ on
the second branch gives $1/2 < 3/5$: the max player already prefers the leaf $3/5$, and the second
leaf of the coin is never read. 

## References

* B. W. Ballard, *The \*-minimax search procedure for trees containing chance nodes*, Artificial
  Intelligence 21 (1983).
* D. E. Knuth and R. W. Moore, *An analysis of alpha-beta pruning*, Artificial Intelligence 6
  (1975).
* J. P. Fishburn, *Analysis of Speedup in Distributed Algorithms*, UMI Research Press, 1984, for
  fail-soft alpha-beta search.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.GameTree.ChanceNodePruning

open Cslib.Algorithms.Lean.GameTree

mutual
/-- **Search with pruning at chance nodes.** For bounds $L \le U$ on the leaves, a chance tree $t$
and a window $(\alpha, \beta)$, a returned value and the number of leaves read. A leaf $u$ returns
$u$ and reads one leaf. A max node searches its children in order, the first with the window
$(\alpha, \beta)$ and each later one with $(\max(\alpha, b), \beta)$, where $b$ is the largest value
returned so far; it stops as soon as $b \ge \beta$ and returns $b$. A min node is symmetric. A
chance node with weights $p_1, \dots, p_m$ starts with $d = 0$ and searches in order. With $r$ the
total weight after child $i$, its window is $((\alpha - d - U r)/p_i, (\beta - d - L r)/p_i)$, with
division by zero giving zero. If the child's return $v$ is at most the lower end, return $d + p_i
v + U r$; otherwise, if it is at least the upper end, return $d + p_i v + L r$; otherwise add $p_i
v$ to $d$ and continue, returning $d$ on exhaustion. An edge with reward $c$ and factor $\gamma$
maps both ends of the window by $x \mapsto (x - c)/\gamma$, without exchanging them, and returns
$c + \gamma v$. A max, min or chance node without children returns $0$ and reads no leaf.

Source: the procedure Star1 of B. W. Ballard, *The \*-minimax search procedure for trees containing
chance nodes*, Artificial Intelligence 21 (1983); written here as a recursion on the tree. -/
noncomputable def star1 (L U : ℝ) : ChanceTree → ℝ → ℝ → ℝ × ℕ
  | .leaf u, _, _ => (u, 1)
  | .maxNode ts, α, β => star1Max L U ts α β
  | .minNode ts, α, β => star1Min L U ts α β
  | .chanceNode ps, α, β => star1Chance L U 0 ps α β
  | .affine c γ t, α, β =>
    let r := star1 L U t ((α - c) / γ) ((β - c) / γ)
    (c + γ * r.1, r.2)

/-- **Search of the children of a max node.** For bounds $L \le U$, a list of chance trees and a
window $(\alpha, \beta)$: the first child is searched with $(\alpha, \beta)$; if its value is at
least $\beta$ it is returned, otherwise the later children are searched as at a max node with that
value as the best so far. The empty list returns $0$ and reads no leaf.

Source: the alpha-beta procedure of D. E. Knuth and R. W. Moore, *An analysis of alpha-beta
pruning*, Artificial Intelligence 6 (1975), in the fail-soft form of J. P. Fishburn, *Analysis of
Speedup in Distributed Algorithms*, UMI Research Press, 1984; written here for chance trees. -/
noncomputable def star1Max (L U : ℝ) : List ChanceTree → ℝ → ℝ → ℝ × ℕ
  | [], _, _ => (0, 0)
  | t :: ts, α, β =>
    let r := star1 L U t α β
    if β ≤ r.1 then r else
      let r' := star1MaxFrom L U r.1 ts α β
      (r'.1, r.2 + r'.2)

/-- **Search of the later children of a max node.** For real parameters $L, U, \alpha, \beta$, an
initial best $b$ and a list of chance trees, the empty list returns $b$ and reads no leaf. Otherwise
search the first child with $(\max(\alpha, b), \beta)$ even if initially $b \ge \beta$, and replace
$b$ by the larger of $b$ and the child's return. Return the updated $b$ if $b \ge \beta$; otherwise
continue with the remaining list.

Source: the alpha-beta procedure of D. E. Knuth and R. W. Moore, *An analysis of alpha-beta
pruning*, Artificial Intelligence 6 (1975), in the fail-soft form of J. P. Fishburn, *Analysis of
Speedup in Distributed Algorithms*, UMI Research Press, 1984; written here for chance trees. -/
noncomputable def star1MaxFrom (L U best : ℝ) : List ChanceTree → ℝ → ℝ → ℝ × ℕ
  | [], _, _ => (best, 0)
  | t :: ts, α, β =>
    let r := star1 L U t (max α best) β
    if β ≤ max best r.1 then (max best r.1, r.2) else
      let r' := star1MaxFrom L U (max best r.1) ts α β
      (r'.1, r.2 + r'.2)

/-- **Search of the children of a min node.** For bounds $L \le U$, a list of chance trees and a
window $(\alpha, \beta)$: the first child is searched with $(\alpha, \beta)$; if its value is at
most $\alpha$ it is returned, otherwise the later children are searched as at a min node with that
value as the best so far. The empty list returns $0$ and reads no leaf.

Source: the alpha-beta procedure of D. E. Knuth and R. W. Moore, *An analysis of alpha-beta
pruning*, Artificial Intelligence 6 (1975), in the fail-soft form of J. P. Fishburn, *Analysis of
Speedup in Distributed Algorithms*, UMI Research Press, 1984; written here for chance trees. -/
noncomputable def star1Min (L U : ℝ) : List ChanceTree → ℝ → ℝ → ℝ × ℕ
  | [], _, _ => (0, 0)
  | t :: ts, α, β =>
    let r := star1 L U t α β
    if r.1 ≤ α then r else
      let r' := star1MinFrom L U r.1 ts α β
      (r'.1, r.2 + r'.2)

/-- **Search of the later children of a min node.** For real parameters $L, U, \alpha, \beta$, an
initial best $b$ and a list of chance trees, the empty list returns $b$ and reads no leaf. Otherwise
search the first child with $(\alpha, \min(\beta, b))$ even if initially $b \le \alpha$, and replace
$b$ by the smaller of $b$ and the child's return. Return the updated $b$ if $b \le \alpha$;
otherwise continue with the remaining list.

Source: the alpha-beta procedure of D. E. Knuth and R. W. Moore, *An analysis of alpha-beta
pruning*, Artificial Intelligence 6 (1975), in the fail-soft form of J. P. Fishburn, *Analysis of
Speedup in Distributed Algorithms*, UMI Research Press, 1984; written here for chance trees. -/
noncomputable def star1MinFrom (L U best : ℝ) : List ChanceTree → ℝ → ℝ → ℝ × ℕ
  | [], _, _ => (best, 0)
  | t :: ts, α, β =>
    let r := star1 L U t α (min β best)
    if min best r.1 ≤ α then (min best r.1, r.2) else
      let r' := star1MinFrom L U (min best r.1) ts α β
      (r'.1, r.2 + r'.2)

/-- **Search of the children of a chance node.** For real parameters $L, U, \alpha, \beta$, an
initial sum $d$ and a list of weighted chance trees $(p_i, t_i)$, the empty list returns $d$ and
reads no leaf. With $r$ the total weight after child $i$, search that child with $((\alpha - d - U
r)/p_i, (\beta - d - L r)/p_i)$, with division by zero giving zero. If its return $v$ is at most the
lower end, return $d + p_i v + U r$; otherwise, if it is at least the upper end, return $d + p_i v +
L r$; otherwise continue with $d + p_i v$ on the remaining list.

Source: the procedure Star1 of B. W. Ballard, *The \*-minimax search procedure for trees containing
chance nodes*, Artificial Intelligence 21 (1983); written here as a recursion on the children. -/
noncomputable def star1Chance (L U done : ℝ) : List (ℝ × ChanceTree) → ℝ → ℝ → ℝ × ℕ
  | [], _, _ => (done, 0)
  | (p, t) :: ps, α, β =>
    let rest := (ps.map Prod.fst).sum
    let A := (α - done - U * rest) / p
    let B := (β - done - L * rest) / p
    let r := star1 L U t A B
    if r.1 ≤ A then (done + p * r.1 + U * rest, r.2)
    else if B ≤ r.1 then (done + p * r.1 + L * rest, r.2)
    else
      let r' := star1Chance L U (done + p * r.1) ps α β
      (r'.1, r.2 + r'.2)
end

mutual
/-- **Chance trees with bounded leaves.** For real numbers $L$ and $U$, a chance tree whose leaves
lie in $[L, U]$, whose max and min nodes have at least one child, whose chance nodes have positive
weights of sum $1$, and which has no edge with a reward and a factor.

Source: introduced here, as notation. -/
def Bounded (L U : ℝ) : ChanceTree → Prop
  | .leaf u => L ≤ u ∧ u ≤ U
  | .maxNode ts => ts ≠ [] ∧ BoundedList L U ts
  | .minNode ts => ts ≠ [] ∧ BoundedList L U ts
  | .chanceNode ps => (ps.map Prod.fst).sum = 1 ∧ BoundedChance L U ps
  | .affine _ _ _ => False

/-- **Lists of chance trees with bounded leaves.** For real numbers $L$ and $U$, a list of chance
trees each of which has its leaves in $[L, U]$, nonempty max and min nodes, chance weights that are
positive with sum $1$, and no edge with a reward and a factor.

Source: introduced here, as notation. -/
def BoundedList (L U : ℝ) : List ChanceTree → Prop
  | [] => True
  | t :: ts => Bounded L U t ∧ BoundedList L U ts

/-- **Weighted lists of chance trees with bounded leaves.** For real numbers $L$ and $U$, a list of
pairs $(p_i, t_i)$ with every weight $p_i$ positive and every tree $t_i$ with its leaves in
$[L, U]$, nonempty max and min nodes, chance weights that are positive with sum $1$, and no edge
with a reward and a factor.

Source: introduced here, as notation. -/
def BoundedChance (L U : ℝ) : List (ℝ × ChanceTree) → Prop
  | [] => True
  | (p, t) :: ps => 0 < p ∧ Bounded L U t ∧ BoundedChance L U ps
end

mutual
/-- **Number of leaves of a chance tree.** A leaf counts one; a max, min or chance node counts the
leaves of its children; an edge with a reward and a factor counts those of its subtree.

Source: introduced here as notation. -/
def leafCount : ChanceTree → ℕ
  | .leaf _ => 1
  | .maxNode ts => leafCountList ts
  | .minNode ts => leafCountList ts
  | .chanceNode ps => leafCountChance ps
  | .affine _ _ t => leafCount t

/-- **Number of leaves of a list of chance trees.** The sum of the numbers of leaves of the trees.

Source: introduced here as notation. -/
def leafCountList : List ChanceTree → ℕ
  | [] => 0
  | t :: ts => leafCount t + leafCountList ts

/-- **Number of leaves of a weighted list of chance trees.** The sum of the numbers of leaves of the
trees, the weights playing no role.

Source: introduced here as notation. -/
def leafCountChance : List (ℝ × ChanceTree) → ℕ
  | [] => 0
  | (_, t) :: ps => leafCount t + leafCountChance ps
end

/-! ### Values of bounded trees -/

-- The minimum over a nonempty list lies between two bounds of its values.
private theorem valueMin_mem {L U : ℝ} : ∀ ts : List ChanceTree, ts ≠ [] →
    (∀ t ∈ ts, L ≤ expectimax t ∧ expectimax t ≤ U) → L ≤ expectimaxMin ts ∧ expectimaxMin ts ≤ U
  | [], h, _ => absurd rfl h
  | [t], _, h => by simpa [expectimaxMin] using h t (by simp)
  | t :: u :: ts, _, h => by
    have h1 := h t (by simp)
    have h2 := valueMin_mem (u :: ts) (by simp) fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [expectimaxMin]
    exact ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩

mutual
-- The value of a bounded tree lies between the bounds of its leaves.
private theorem value_mem {L U : ℝ} : ∀ t : ChanceTree, Bounded L U t →
    L ≤ expectimax t ∧ expectimax t ≤ U
  | .leaf u, h => by simpa [Bounded] using h
  | .maxNode ts, h => by
    simp only [Bounded] at h
    have hm := valueList_mem ts h.2
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ts h.1
    simpa using And.intro ((hm t ht).1.trans (le_expectimaxMax_of_mem ht))
      (expectimaxMax_le_of_forall h.1 fun u hu => (hm u hu).2)
  | .minNode ts, h => by
    simp only [Bounded] at h
    simpa using valueMin_mem ts h.1 (valueList_mem ts h.2)
  | .chanceNode ps, h => by
    simp only [Bounded] at h
    have := valueChance_mem ps h.2
    rw [h.1, mul_one, mul_one] at this
    simpa using ⟨this.1, this.2.1⟩
  | .affine _ _ _, h => by simp [Bounded] at h

-- Every tree of a bounded list has its value between the bounds.
private theorem valueList_mem {L U : ℝ} : ∀ ts : List ChanceTree, BoundedList L U ts →
    ∀ t ∈ ts, L ≤ expectimax t ∧ expectimax t ≤ U
  | [], _, _, ht => by simp at ht
  | u :: ts, h, t, ht => by
    simp only [BoundedList] at h
    have hu := value_mem u h.1
    have hts := valueList_mem ts h.2
    rcases List.mem_cons.1 ht with e | ht
    · rwa [e]
    · exact hts t ht

-- A weighted sum over bounded branches lies between the bounds times the total weight.
private theorem valueChance_mem {L U : ℝ} : ∀ ps : List (ℝ × ChanceTree), BoundedChance L U ps →
    L * (ps.map Prod.fst).sum ≤ expectimaxChance ps ∧
      expectimaxChance ps ≤ U * (ps.map Prod.fst).sum ∧ 0 ≤ (ps.map Prod.fst).sum
  | [], _ => by simp [expectimaxChance]
  | (p, t) :: ps, h => by
    simp only [BoundedChance] at h
    obtain ⟨hp, ht, hps⟩ := h
    have h1 := value_mem t ht
    have h2 := valueChance_mem ps hps
    simp only [expectimaxChance, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, by linarith⟩
    · nlinarith [h1.1]
    · nlinarith [h1.2]
end

/-! ### Folds of maxima and minima -/

-- Maximum of a start value and the values of a list.
private noncomputable def maxFrom (m : ℝ) : List ChanceTree → ℝ
  | [] => m
  | t :: ts => maxFrom (max m (expectimax t)) ts

-- Minimum of a start value and the values of a list.
private noncomputable def minFrom (m : ℝ) : List ChanceTree → ℝ
  | [] => m
  | t :: ts => minFrom (min m (expectimax t)) ts

-- A maximum taken first can be taken last.
private theorem maxFrom_max (a : ℝ) : ∀ (b : ℝ) (ts : List ChanceTree),
    maxFrom (max a b) ts = max a (maxFrom b ts)
  | _, [] => rfl
  | b, t :: ts => by
    simp only [maxFrom]
    rw [max_assoc]
    exact maxFrom_max a _ ts

-- A minimum taken first can be taken last.
private theorem minFrom_min (a : ℝ) : ∀ (b : ℝ) (ts : List ChanceTree),
    minFrom (min a b) ts = min a (minFrom b ts)
  | _, [] => rfl
  | b, t :: ts => by
    simp only [minFrom]
    rw [min_assoc]
    exact minFrom_min a _ ts

-- The fold of maxima is at least its start value.
private theorem le_maxFrom : ∀ (m : ℝ) (ts : List ChanceTree), m ≤ maxFrom m ts
  | _, [] => le_rfl
  | m, _ :: ts => (le_max_left m _).trans (le_maxFrom _ ts)

-- The fold of minima is at most its start value.
private theorem minFrom_le : ∀ (m : ℝ) (ts : List ChanceTree), minFrom m ts ≤ m
  | _, [] => le_rfl
  | m, _ :: ts => (minFrom_le _ ts).trans (min_le_left m _)

-- The value of a max node is the fold of maxima from its first child.
private theorem expectimaxMax_cons (t : ChanceTree) :
    ∀ ts : List ChanceTree, expectimaxMax (t :: ts) = maxFrom (expectimax t) ts
  | [] => rfl
  | u :: ts => by
    rw [expectimaxMax, expectimaxMax_cons u ts, maxFrom, maxFrom_max]

-- The value of a min node is the fold of minima from its first child.
private theorem expectimaxMin_cons (t : ChanceTree) :
    ∀ ts : List ChanceTree, expectimaxMin (t :: ts) = minFrom (expectimax t) ts
  | [] => rfl
  | u :: ts => by
    rw [expectimaxMin, expectimaxMin_cons u ts, minFrom, minFrom_min]

/-! ### Correctness -/

-- The fail-soft property of a returned value `v` for the value `V` and the window `(α, β)`.
private def FailSoft (v V α β : ℝ) : Prop :=
  (v ≤ α → V ≤ v) ∧ (β ≤ v → v ≤ V) ∧ (α < v → v < β → v = V)

mutual
-- Correctness of the search on a tree.
private theorem spec_tree {L U : ℝ} : ∀ t : ChanceTree, Bounded L U t → ∀ α β : ℝ, α < β →
    FailSoft (star1 L U t α β).1 (expectimax t) α β ∧ (star1 L U t α β).2 ≤ leafCount t
  | .leaf u, _, α, β, _ => by
    simp only [star1, expectimax_leaf, leafCount, le_refl, and_true]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
  | .maxNode ts, h, α, β, hαβ => by
    simp only [Bounded] at h
    simpa [star1, leafCount] using spec_max ts h.1 h.2 α β hαβ
  | .minNode ts, h, α, β, hαβ => by
    simp only [Bounded] at h
    simpa [star1, leafCount] using spec_min ts h.1 h.2 α β hαβ
  | .chanceNode ps, h, α, β, hαβ => by
    simp only [Bounded] at h
    simpa [star1, leafCount] using spec_chance 0 ps h.2 α β hαβ
  | .affine _ _ _, h, _, _, _ => by simp [Bounded] at h

-- Correctness at a max node.
private theorem spec_max {L U : ℝ} : ∀ ts : List ChanceTree, ts ≠ [] → BoundedList L U ts →
    ∀ α β : ℝ, α < β →
    FailSoft (star1Max L U ts α β).1 (expectimaxMax ts) α β ∧
      (star1Max L U ts α β).2 ≤ leafCountList ts
  | [], h, _, _, _, _ => absurd rfl h
  | t :: ts, _, h, α, β, hαβ => by
    simp only [BoundedList] at h
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t h.1 α β hαβ
    rw [expectimaxMax_cons]
    simp only [star1Max, leafCountList]
    by_cases hcut : β ≤ (star1 L U t α β).1
    · rw [ite_eq_left hcut]
      refine ⟨⟨fun hle => absurd (hle.trans_lt hαβ) (not_lt.2 hcut), fun _ =>
        (h2 hcut).trans (le_maxFrom _ ts), fun _ hlt => absurd hlt (not_lt.2 hcut)⟩, by omega⟩
    · rw [ite_eq_right hcut]
      push Not at hcut
      have hW : expectimax t ≤ (star1 L U t α β).1 := by
        rcases le_or_gt (star1 L U t α β).1 α with hle | hgt
        · exact h1 hle
        · exact (h3 hgt hcut).ge
      obtain ⟨hfs, hc'⟩ := spec_maxFrom (star1 L U t α β).1 (expectimax t) ts h.2 α β hαβ hcut
        hW fun hgt => (h3 hgt hcut).le
      exact ⟨hfs, by omega⟩

-- Correctness at a max node after its first child.
private theorem spec_maxFrom {L U : ℝ} : ∀ (best M₀ : ℝ) (ts : List ChanceTree),
    BoundedList L U ts → ∀ α β : ℝ, α < β → best < β → M₀ ≤ best → (α < best → best ≤ M₀) →
    FailSoft (star1MaxFrom L U best ts α β).1 (maxFrom M₀ ts) α β ∧
      (star1MaxFrom L U best ts α β).2 ≤ leafCountList ts
  | best, M₀, [], _, α, β, _, hb, hM, hB => by
    simp only [star1MaxFrom, maxFrom, leafCountList, le_refl, and_true]
    exact ⟨fun _ => hM, fun h => absurd (h.trans_lt hb) (lt_irrefl _),
      fun h _ => le_antisymm (hB h) hM⟩
  | best, M₀, t :: ts, h, α, β, hαβ, hb, hM, hB => by
    simp only [BoundedList] at h
    have hw : max α best < β := max_lt hαβ hb
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t h.1 (max α best) β hw
    set v := (star1 L U t (max α best) β).1 with hv
    simp only [star1MaxFrom, maxFrom, leafCountList]
    rw [← hv]
    by_cases hcut : β ≤ max best v
    · rw [ite_eq_left hcut]
      have hvβ : β ≤ v := by
        rcases le_total best v with hle | hle
        · rwa [max_eq_right hle] at hcut
        · rw [max_eq_left hle] at hcut; exact absurd (hcut.trans_lt hb) (lt_irrefl _)
      have hbv : max best v = v := max_eq_right (hb.le.trans hvβ)
      rw [hbv]
      refine ⟨⟨fun hle => absurd (hle.trans_lt hαβ) (not_lt.2 hvβ), fun _ =>
        ((h2 hvβ).trans (le_max_right _ _)).trans (le_maxFrom _ ts),
        fun _ hlt => absurd hlt (not_lt.2 hvβ)⟩, by omega⟩
    · rw [ite_eq_right hcut]
      push Not at hcut
      have hvβ : v < β := (le_max_right _ _).trans_lt hcut
      have hW : expectimax t ≤ max best v := by
        rcases le_or_gt v (max α best) with hle | hgt
        · exact (h1 hle).trans (le_max_right _ _)
        · exact (h3 hgt hvβ).ge.trans (le_max_right _ _)
      have hM' : max M₀ (expectimax t) ≤ max best v :=
        max_le (hM.trans (le_max_left _ _)) hW
      have hB' : α < max best v → max best v ≤ max M₀ (expectimax t) := by
        intro hα
        rcases le_total v best with hle | hle
        · rw [max_eq_left hle] at hα ⊢
          exact (hB hα).trans (le_max_left _ _)
        · rw [max_eq_right hle] at hα ⊢
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact (h3 (max_lt hα hlt) hvβ).le.trans (le_max_right _ _)
          · rw [← heq] at hα ⊢
            exact (hB hα).trans (le_max_left _ _)
      obtain ⟨hfs, hc'⟩ := spec_maxFrom (max best v) (max M₀ (expectimax t)) ts h.2 α β hαβ
        hcut hM' hB'
      exact ⟨hfs, by omega⟩

-- Correctness at a min node.
private theorem spec_min {L U : ℝ} : ∀ ts : List ChanceTree, ts ≠ [] → BoundedList L U ts →
    ∀ α β : ℝ, α < β →
    FailSoft (star1Min L U ts α β).1 (expectimaxMin ts) α β ∧
      (star1Min L U ts α β).2 ≤ leafCountList ts
  | [], h, _, _, _, _ => absurd rfl h
  | t :: ts, _, h, α, β, hαβ => by
    simp only [BoundedList] at h
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t h.1 α β hαβ
    rw [expectimaxMin_cons]
    simp only [star1Min, leafCountList]
    by_cases hcut : (star1 L U t α β).1 ≤ α
    · rw [ite_eq_left hcut]
      refine ⟨⟨fun _ => (minFrom_le _ ts).trans (h1 hcut),
        fun hle => absurd (hcut.trans_lt hαβ) (not_lt.2 hle),
        fun hlt => absurd hlt (not_lt.2 hcut)⟩, by omega⟩
    · rw [ite_eq_right hcut]
      push Not at hcut
      have hW : (star1 L U t α β).1 ≤ expectimax t := by
        rcases le_or_gt β (star1 L U t α β).1 with hle | hlt
        · exact h2 hle
        · exact (h3 hcut hlt).le
      obtain ⟨hfs, hc'⟩ := spec_minFrom (star1 L U t α β).1 (expectimax t) ts h.2 α β hαβ hcut
        hW fun hlt => (h3 hcut hlt).ge
      exact ⟨hfs, by omega⟩

-- Correctness at a min node after its first child.
private theorem spec_minFrom {L U : ℝ} : ∀ (best M₀ : ℝ) (ts : List ChanceTree),
    BoundedList L U ts → ∀ α β : ℝ, α < β → α < best → best ≤ M₀ → (best < β → M₀ ≤ best) →
    FailSoft (star1MinFrom L U best ts α β).1 (minFrom M₀ ts) α β ∧
      (star1MinFrom L U best ts α β).2 ≤ leafCountList ts
  | best, M₀, [], _, α, β, _, hb, hM, hB => by
    simp only [star1MinFrom, minFrom, leafCountList, le_refl, and_true]
    exact ⟨fun h => absurd (h.trans_lt hb) (lt_irrefl _), fun _ => hM,
      fun _ h => le_antisymm hM (hB h)⟩
  | best, M₀, t :: ts, h, α, β, hαβ, hb, hM, hB => by
    simp only [BoundedList] at h
    have hw : α < min β best := lt_min hαβ hb
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t h.1 α (min β best) hw
    set v := (star1 L U t α (min β best)).1 with hv
    simp only [star1MinFrom, minFrom, leafCountList]
    rw [← hv]
    by_cases hcut : min best v ≤ α
    · rw [ite_eq_left hcut]
      have hvα : v ≤ α := by
        rcases le_total best v with hle | hle
        · rw [min_eq_left hle] at hcut; exact absurd (hcut.trans_lt hb) (lt_irrefl _)
        · rwa [min_eq_right hle] at hcut
      have hbv : min best v = v := min_eq_right (hvα.trans hb.le)
      rw [hbv]
      refine ⟨⟨fun _ => (minFrom_le _ ts).trans ((min_le_right _ _).trans (h1 hvα)),
        fun hle => absurd (hvα.trans_lt hαβ) (not_lt.2 hle),
        fun hlt => absurd hlt (not_lt.2 hvα)⟩, by omega⟩
    · rw [ite_eq_right hcut]
      push Not at hcut
      have hvα : α < v := hcut.trans_le (min_le_right _ _)
      have hW : min best v ≤ expectimax t := by
        rcases le_or_gt (min β best) v with hle | hlt
        · exact (min_le_right _ _).trans (h2 hle)
        · exact (min_le_right _ _).trans (h3 hvα hlt).le
      have hM' : min best v ≤ min M₀ (expectimax t) :=
        le_min ((min_le_left _ _).trans hM) hW
      have hB' : min best v < β → min M₀ (expectimax t) ≤ min best v := by
        intro hβ
        rcases le_total best v with hle | hle
        · rw [min_eq_left hle] at hβ ⊢
          exact (min_le_left _ _).trans (hB hβ)
        · rw [min_eq_right hle] at hβ ⊢
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact (min_le_right _ _).trans (h3 hvα (lt_min hβ hlt)).ge
          · rw [heq] at hβ ⊢
            exact (min_le_left _ _).trans (hB hβ)
      obtain ⟨hfs, hc'⟩ := spec_minFrom (min best v) (min M₀ (expectimax t)) ts h.2 α β hαβ
        hcut hM' hB'
      exact ⟨hfs, by omega⟩

-- Correctness at a chance node.
private theorem spec_chance {L U : ℝ} : ∀ (done : ℝ) (ps : List (ℝ × ChanceTree)),
    BoundedChance L U ps → ∀ α β : ℝ, α < β →
    FailSoft (star1Chance L U done ps α β).1 (done + expectimaxChance ps) α β ∧
      (star1Chance L U done ps α β).2 ≤ leafCountChance ps
  | done, [], _, α, β, _ => by
    simp only [star1Chance, expectimaxChance, add_zero, leafCountChance, le_refl, and_true]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
  | done, (p, t) :: ps, h, α, β, hαβ => by
    simp only [BoundedChance] at h
    obtain ⟨hp, ht, hps⟩ := h
    obtain ⟨hWL, hWU⟩ := value_mem t ht
    obtain ⟨hSL, hSU, hr0⟩ := valueChance_mem ps hps
    set rest := (ps.map Prod.fst).sum with hrest
    set S := expectimaxChance ps with hS
    set A := (α - done - U * rest) / p with hA
    set B := (β - done - L * rest) / p with hB
    have hpA : p * A = α - done - U * rest := by rw [hA]; field_simp
    have hpB : p * B = β - done - L * rest := by rw [hB]; field_simp
    have hAB : A < B := by
      rw [hA, hB]
      apply div_lt_div_of_pos_right _ hp
      nlinarith
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t ht A B hAB
    set v := (star1 L U t A B).1 with hv
    have hval : done + expectimaxChance ((p, t) :: ps) = done + (p * expectimax t + S) := by
      simp [expectimaxChance, hS]
    rw [hval]
    simp only [star1Chance, leafCountChance]
    rw [← hrest, ← hA, ← hB, ← hv]
    by_cases hlo : v ≤ A
    · rw [ite_eq_left hlo]
      have hWv := h1 hlo
      have hr : done + p * v + U * rest ≤ α := by nlinarith
      refine ⟨⟨fun _ => by nlinarith, fun hle => absurd (hr.trans_lt hαβ) (not_lt.2 hle),
        fun hlt => absurd hlt (not_lt.2 hr)⟩, by omega⟩
    · rw [ite_eq_right hlo]
      push Not at hlo
      by_cases hhi : B ≤ v
      · rw [ite_eq_left hhi]
        have hvW := h2 hhi
        have hr : β ≤ done + p * v + L * rest := by nlinarith
        refine ⟨⟨fun hle => absurd (hle.trans_lt hαβ) (not_lt.2 hr), fun _ => by nlinarith,
          fun _ hlt => absurd hlt (not_lt.2 hr)⟩, by omega⟩
      · rw [ite_eq_right hhi]
        push Not at hhi
        have hvW : v = expectimax t := h3 hlo hhi
        obtain ⟨hfs, hc'⟩ := spec_chance (done + p * v) ps hps α β hαβ
        have e : done + p * v + expectimaxChance ps = done + (p * expectimax t + S) := by
          rw [hvW, ← hS]; ring
        rw [e] at hfs
        exact ⟨hfs, by omega⟩
end

/-- **For a chance tree with no affine edges, leaves in $[L, U]$, nonempty max and min nodes and
positive chance weights of sum one, and a window $\alpha < \beta$, the search with pruning at chance
nodes returns an upper bound of the expectimax value when it returns at most $\alpha$, a lower bound
when it returns at least $\beta$, the value itself in between, and the value itself when $\alpha \le
L$ and $U \le \beta$; it reads at most all the leaves.** Let $t$ be a chance tree whose leaves lie
in $[L, U]$, whose max and min nodes have at least one child and whose chance nodes have positive
weights of sum $1$; trees with an edge carrying a reward and a factor are excluded. Let $V$ be its
expectimax value (maximum at max nodes, minimum at min nodes, weighted sum at chance nodes), let
$\alpha < \beta$, and let $v$ be the value returned by the search with window $(\alpha, \beta)$.
Then:

1. $L \le V \le U$;
2. if $v \le \alpha$, then $V \le v$;
3. if $\beta \le v$, then $v \le V$;
4. if $\alpha < v < \beta$, then $v = V$;
5. if $\alpha \le L$ and $U \le \beta$, then $v = V$;
6. the number of leaves read is at most the number of leaves of $t$.

Source: in substance, the procedure and its correctness are in B. W. Ballard, *The \*-minimax search
procedure for trees containing chance nodes*, Artificial Intelligence 21 (1983); the conditions on
the window are those of alpha-beta pruning in D. E. Knuth and R. W. Moore, *An analysis of
alpha-beta pruning*, Artificial Intelligence 6 (1975); for trees without chance nodes, items 2 and
3, by which a returned value outside the window bounds the value, are the fail-soft property of
alpha-beta search of J. P. Fishburn, *Analysis of Speedup in Distributed Algorithms*, UMI Research
Press, 1984. Derived here: items 2 and 3 for trees with chance nodes in this form, and the bound of
item 6, with their proofs. -/
theorem star1_spec {L U : ℝ} {t : ChanceTree} (ht : Bounded L U t) {α β : ℝ} (hαβ : α < β) :
    L ≤ expectimax t ∧ expectimax t ≤ U ∧
    ((star1 L U t α β).1 ≤ α → expectimax t ≤ (star1 L U t α β).1) ∧
    (β ≤ (star1 L U t α β).1 → (star1 L U t α β).1 ≤ expectimax t) ∧
    (α < (star1 L U t α β).1 → (star1 L U t α β).1 < β →
      (star1 L U t α β).1 = expectimax t) ∧
    (α ≤ L → U ≤ β → (star1 L U t α β).1 = expectimax t) ∧
    (star1 L U t α β).2 ≤ leafCount t := by
  obtain ⟨hL, hU⟩ := value_mem t ht
  obtain ⟨⟨h1, h2, h3⟩, hc⟩ := spec_tree t ht α β hαβ
  refine ⟨hL, hU, h1, h2, h3, fun hα hβ => ?_, hc⟩
  rcases le_or_gt (star1 L U t α β).1 α with hle | hgt
  · have := h1 hle
    linarith
  · rcases le_or_gt β (star1 L U t α β).1 with hle' | hlt
    · have := h2 hle'
      linarith
    · exact h3 hgt hlt

/-- **On the tree with a max node over the leaf $3/5$ followed by a fair coin with leaves $0$ then
$1$, with leaf bounds $[0, 1]$ and window $(0, 1)$, the search returns the value $3/5$ after reading
$2$ of the $3$ leaves.** After the first branch of the coin, of value $0$, even the value $1$ on the
second branch gives $1/2 < 3/5$, so the second leaf of the coin is not read. Precisely, the tree
satisfies the conditions on bounded trees with $L = 0$ and $U = 1$, its expectimax value is $3/5$,
the search returns $(3/5, 2)$, and the tree has $3$ leaves.

Source: derived here, with its proof. -/
theorem star1_example :
    let t : ChanceTree := .maxNode [.leaf (3 / 5), .chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 1)]]
    Bounded 0 1 t ∧ expectimax t = 3 / 5 ∧ star1 0 1 t 0 1 = (3 / 5, 2) ∧ leafCount t = 3 := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [t, Bounded, BoundedList, BoundedChance]
    norm_num
  · simp only [t, expectimax_maxNode, expectimaxMax, expectimax_leaf, expectimax_chanceNode,
      expectimaxChance]
    norm_num
  · simp only [t, star1, star1Max, star1MaxFrom, star1Chance]
    norm_num
  · rfl

end Cslib.Algorithms.Lean.GameTree.ChanceNodePruning
