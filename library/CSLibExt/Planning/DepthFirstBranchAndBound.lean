/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-first branch and bound and the order of the children

Depth-first branch and bound searches a tree for a cheapest leaf. It keeps the cost of the cheapest
leaf found so far, the incumbent, and does not enter a node whose cost is not below it. How much
does the order in which the children are tried change the number of nodes it visits? On a uniform
tree in which some child costs nothing, the order changes the number of visited nodes from $d + 1$
to at most $(d + 1)(Cd + 2)/2$, where $d$ is the depth and $C$ the largest cost of a child; for the
costs $0, 1, \dots, C$ suitable orders attain both.

**Setting.** Every inner node of a tree of depth $d$ has $m$ children, reached by edges of costs
$c_1, \dots, c_m \in \mathbb{N}$ tried in this order, the same list at every node; the cost of a
node is the sum of the costs of the edges from the root. The incumbent starts at $\infty$. A node is
visited when its cost is strictly below the incumbent; a visited leaf sets the incumbent to its
cost; a visited inner node tries its children in the order of the list, each with the incumbent that
the earlier ones left.

* `branchAndBound`: the number of visited nodes and the incumbent after the search of a subtree,
  for a list of costs, a number of levels, the cost of the subtree's root and an incumbent.
* `branchAndBound_bounds`: if some $c_i = 0$ and every $c_i \le C$, the search of the tree of depth
  $d$ ends with the incumbent $0$ and visits $N$ nodes with $d + 1 \le N$ and
  $2N \le (d + 1)(Cd + 2)$.
* `branchAndBound_zero_cons`: if the first cost is $c_1 = 0$, then $N = d + 1$, whatever the other
  costs are.
* `branchAndBound_range_reverse`: for the costs $C, C - 1, \dots, 0$ in this order,
  $2N = (d + 1)(Cd + 2)$.

**Reading.** With $b \ge 1$ children of costs $0, 1, \dots, b - 1$, trying the cheapest child first
visits $d + 1$ nodes, and trying them in decreasing order of cost visits $(d + 1)((b - 1)d + 2)/2$
nodes; when one child costs nothing, no order visits more than $(d + 1)(Cd + 2)/2$ nodes, a number
at most quadratic in the depth. With the costs $1$ and $2$ in this order, which contain no $0$, and
the depth $5$, the search visits $13$ nodes (tests).

## References

* E. L. Lawler and D. E. Wood, *Branch-and-bound methods: a survey*, Operations Research 14 (1966).
-/

@[expose] public section

namespace Cslib.Planning.DepthFirstBranchAndBound

/-- **Depth-first branch and bound on a uniform tree.** For a list $c_1, \dots, c_m$ of natural
numbers, consider the tree in which every inner node has $m$ children, the $i$-th reached by an edge
of cost $c_i$. For a number $k$ of levels below a node, the cost $g$ of that node and an incumbent
$U \in \mathbb{N} \cup \{\infty\}$, the value is the pair (number of visited nodes of the subtree of
depth $k$ below that node, incumbent after its search), where the search goes as follows. The node
is visited exactly when $g < U$; otherwise nothing in the subtree is visited and the incumbent stays
$U$. A visited node with $k = 0$ is a leaf and sets the incumbent to $g$. A visited node with
$k \ge 1$ searches the subtrees of its children in the order of the list, the child reached by the
edge of cost $c$ having the cost $g + c$ and $k - 1$ levels below it, each search starting from the
incumbent that the previous one left; for the empty list it has no children, and the incumbent stays
$U$. The whole tree of depth $d$ is searched from the root with $k = d$, $g = 0$ and $U = \infty$.

Source: in substance, the depth-first branch and bound of E. L. Lawler and D. E. Wood,
*Branch-and-bound methods: a survey*, Operations Research 14 (1966); written here for a uniform
tree with the same costs at every node. -/
def branchAndBound (cs : List ℕ) : ℕ → ℕ → ℕ∞ → ℕ × ℕ∞
  | 0, g, U => if U ≤ g then (0, U) else (1, g)
  | k + 1, g, U => if U ≤ g then (0, U) else
      cs.foldl (fun r c => let p := branchAndBound cs k (g + c) r.2; (r.1 + p.1, p.2)) (1, U)

/-! ### Unfolding -/

variable {cs : List ℕ}

-- One step of the loop over the children of a visited node of cost `g` with `k + 1` levels.
private def step (cs : List ℕ) (k g : ℕ) (r : ℕ × ℕ∞) (c : ℕ) : ℕ × ℕ∞ :=
  ((branchAndBound cs k (g + c) r.2).1 + r.1, (branchAndBound cs k (g + c) r.2).2)

private theorem step_fst (cs : List ℕ) (k g : ℕ) (r : ℕ × ℕ∞) (c : ℕ) :
    (step cs k g r c).1 = r.1 + (branchAndBound cs k (g + c) r.2).1 := by
  simp [step, add_comm]

private theorem step_snd (cs : List ℕ) (k g : ℕ) (r : ℕ × ℕ∞) (c : ℕ) :
    (step cs k g r c).2 = (branchAndBound cs k (g + c) r.2).2 := rfl

-- A node whose cost is not below the incumbent is not visited.
private theorem branchAndBound_of_le (cs : List ℕ) {k g : ℕ} {U : ℕ∞} (h : U ≤ g) :
    branchAndBound cs k g U = (0, U) := by
  cases k <;> simp [branchAndBound, h]

private theorem branchAndBound_succ_of_lt (cs : List ℕ) {k g : ℕ} {U : ℕ∞} (h : (g : ℕ∞) < U) :
    branchAndBound cs (k + 1) g U = cs.foldl (step cs k g) (1, U) := by
  rw [branchAndBound]
  simp only [not_le.2 h, ↓reduceIte]
  congr 1
  funext r c
  simp [step, add_comm]

private theorem branchAndBound_zero_of_lt (cs : List ℕ) {g : ℕ} {U : ℕ∞} (h : (g : ℕ∞) < U) :
    branchAndBound cs 0 g U = (1, (g : ℕ∞)) := by
  simp [branchAndBound, not_le.2 h]

private theorem foldl_of_eq_cons {α β : Type*} (f : α → β → α) {l : List β} {c : β}
    {l' : List β} (h : l = c :: l') (r : α) : l.foldl f r = l'.foldl f (f r c) := by
  subst h
  rfl

-- The loop only adds visited nodes.
private theorem le_foldl_fst (cs : List ℕ) (k g : ℕ) :
    ∀ (l : List ℕ) (r : ℕ × ℕ∞), r.1 ≤ (l.foldl (step cs k g) r).1
  | [], _ => le_rfl
  | c :: l, r => by
    rw [List.foldl_cons]
    refine le_trans ?_ (le_foldl_fst cs k g l _)
    rw [step_fst]
    exact Nat.le_add_right _ _

-- Once the incumbent is at most `g`, no child of a node of cost `g` is visited.
private theorem foldl_of_le (cs : List ℕ) (k g : ℕ) :
    ∀ (l : List ℕ) (r : ℕ × ℕ∞), r.2 ≤ g → l.foldl (step cs k g) r = r
  | [], _, _ => rfl
  | c :: l, r, h => by
    have hle : r.2 ≤ ((g + c : ℕ) : ℕ∞) := h.trans (by exact_mod_cast Nat.le_add_right g c)
    have hs : step cs k g r c = r := by
      rw [step, branchAndBound_of_le cs hle]
      simp
    rw [List.foldl_cons, hs]
    exact foldl_of_le cs k g l r h

/-! ### The incumbent -/

-- The incumbent left by the loop over a list of children.
private theorem foldl_snd_bounds {cs : List ℕ} {k : ℕ}
    (hk : ∀ (g : ℕ) (U : ℕ∞), (branchAndBound cs k g U).2 = min U g) (g : ℕ) :
    ∀ (l : List ℕ) (r : ℕ × ℕ∞), min r.2 g ≤ (l.foldl (step cs k g) r).2 ∧
      (l.foldl (step cs k g) r).2 ≤ r.2 ∧
      ∀ c ∈ l, (l.foldl (step cs k g) r).2 ≤ ((g + c : ℕ) : ℕ∞)
  | [], r => by simp
  | c :: l, r => by
    obtain ⟨h1, h2, h3⟩ := foldl_snd_bounds hk g l (step cs k g r c)
    have e : (step cs k g r c).2 = min r.2 ((g + c : ℕ) : ℕ∞) := by rw [step_snd, hk]
    have hgc : (g : ℕ∞) ≤ ((g + c : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_right g c
    rw [e] at h1 h2
    rw [List.foldl_cons]
    refine ⟨le_trans ?_ h1, h2.trans (min_le_left _ _), fun c' hc' => ?_⟩
    · exact le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans hgc)) (min_le_right _ _)
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h2.trans (min_le_right _ _)
      · exact h3 c' hc'

-- With a child of cost `0`, the search of a subtree leaves the incumbent `min U g`.
private theorem branchAndBound_snd (h0 : 0 ∈ cs) :
    ∀ (k g : ℕ) (U : ℕ∞), (branchAndBound cs k g U).2 = min U g
  | 0, g, U => by
    by_cases h : U ≤ g
    · rw [branchAndBound_of_le cs h, min_eq_left h]
    · rw [branchAndBound_zero_of_lt cs (not_le.1 h), min_eq_right (not_le.1 h).le]
  | k + 1, g, U => by
    by_cases h : U ≤ g
    · rw [branchAndBound_of_le cs h, min_eq_left h]
    · have hlt := not_le.1 h
      rw [branchAndBound_succ_of_lt cs hlt, min_eq_right hlt.le]
      obtain ⟨h1, -, h3⟩ := foldl_snd_bounds (branchAndBound_snd h0 k) g cs (1, U)
      have h4 := h3 0 h0
      rw [add_zero] at h4
      exact le_antisymm h4 (by simpa [min_eq_right hlt.le] using h1)

/-! ### The lower bound -/

private theorem le_branchAndBound_fst (h0 : 0 ∈ cs) :
    ∀ (k g : ℕ) (U : ℕ∞), (g : ℕ∞) < U → k + 1 ≤ (branchAndBound cs k g U).1
  | 0, g, U, h => by rw [branchAndBound_zero_of_lt cs h]
  | k + 1, g, U, h => by
    have key : ∀ (l : List ℕ) (r : ℕ × ℕ∞), 0 ∈ l → (g : ℕ∞) < r.2 →
        r.1 + (k + 1) ≤ (l.foldl (step cs k g) r).1 := by
      intro l
      induction l with
      | nil => intro r h0 _; simp at h0
      | cons c l ih =>
        intro r hl hr
        rw [List.foldl_cons]
        by_cases hc : ((g + c : ℕ) : ℕ∞) < r.2
        · refine le_trans ?_ (le_foldl_fst cs k g l _)
          rw [step_fst]
          exact Nat.add_le_add_left (le_branchAndBound_fst h0 k (g + c) r.2 hc) _
        · have hs : step cs k g r c = r := by
            rw [step, branchAndBound_of_le cs (not_lt.1 hc)]
            simp
          have hc0 : c ≠ 0 := by
            rintro rfl
            exact hc (by simpa using hr)
          rw [hs]
          exact ih r ((List.mem_cons.1 hl).resolve_left (Ne.symm hc0)) hr
    rw [branchAndBound_succ_of_lt cs h]
    simpa [add_comm] using key cs (1, U) h0 h

/-! ### The upper bounds -/

-- The loop over the children of a node of cost `g` from a finite incumbent `v ≥ g`.
private theorem foldl_fst_le (h0 : 0 ∈ cs) {k : ℕ}
    (hk : ∀ g u : ℕ, g < u → (branchAndBound cs k g u).1 + k * g ≤ 1 + k * u) (g : ℕ) :
    ∀ (l : List ℕ) (n v : ℕ), g ≤ v → ∃ w : ℕ, (l.foldl (step cs k g) (n, v)).2 = w ∧ g ≤ w ∧
      (l.foldl (step cs k g) (n, v)).1 + (k + 1) * w ≤ n + (k + 1) * v
  | [], n, v, hv => ⟨v, rfl, hv, le_rfl⟩
  | c :: l, n, v, hv => by
    rw [List.foldl_cons]
    by_cases hc : g + c < v
    · have hm := hk (g + c) v hc
      have hs : step cs k g (n, v) c =
          (n + (branchAndBound cs k (g + c) v).1, ((g + c : ℕ) : ℕ∞)) := by
        ext
        · rw [step_fst]
        · rw [step_snd, branchAndBound_snd h0]
          exact min_eq_right (by change ((g + c : ℕ) : ℕ∞) ≤ (v : ℕ∞); exact_mod_cast hc.le)
      rw [hs]
      obtain ⟨w, hw, hgw, hle⟩ := foldl_fst_le h0 hk g l _ (g + c) (Nat.le_add_right g c)
      refine ⟨w, hw, hgw, ?_⟩
      have e1 : (k + 1) * (g + c) = k * (g + c) + (g + c) := by ring
      have e2 : (k + 1) * v = k * v + v := by ring
      linarith
    · have hs : step cs k g (n, v) c = (n, (v : ℕ∞)) := by
        rw [step, branchAndBound_of_le cs
          (by change (v : ℕ∞) ≤ ((g + c : ℕ) : ℕ∞); exact_mod_cast not_lt.1 hc)]
        simp
      rw [hs]
      exact foldl_fst_le h0 hk g l n v hv

-- From a finite incumbent `u > g`, at most `1 + (u - g) k` nodes are visited.
private theorem branchAndBound_fst_le (h0 : 0 ∈ cs) :
    ∀ k g u : ℕ, g < u → (branchAndBound cs k g u).1 + k * g ≤ 1 + k * u
  | 0, g, u, h => by
    rw [branchAndBound_zero_of_lt cs (by exact_mod_cast h)]
    simp
  | k + 1, g, u, h => by
    rw [branchAndBound_succ_of_lt cs (by exact_mod_cast h)]
    obtain ⟨w, -, hgw, hle⟩ := foldl_fst_le h0 (branchAndBound_fst_le h0 k) g cs 1 u h.le
    have := Nat.mul_le_mul_left (k + 1) hgw
    linarith

-- From the incumbent `∞`, at most `(k + 1)(C k + 2) / 2` nodes are visited.
private theorem two_mul_branchAndBound_fst_le (h0 : 0 ∈ cs) {C : ℕ} (hC : ∀ c ∈ cs, c ≤ C) :
    ∀ k g : ℕ, 2 * (branchAndBound cs k g ⊤).1 ≤ (k + 1) * (C * k + 2)
  | 0, g => by
    rw [branchAndBound_zero_of_lt cs (ENat.natCast_lt_top g)]
    simp
  | k + 1, g => by
    obtain ⟨c₁, l, hcs⟩ : ∃ c₁ l, cs = c₁ :: l := by
      cases cs with
      | nil => simp at h0
      | cons c₁ l => exact ⟨c₁, l, rfl⟩
    have hc₁ : c₁ ≤ C := hC c₁ (by rw [hcs]; exact List.mem_cons_self)
    rw [branchAndBound_succ_of_lt cs (ENat.natCast_lt_top g), foldl_of_eq_cons _ hcs]
    have hs : step cs k g (1, ⊤) c₁ =
        (1 + (branchAndBound cs k (g + c₁) ⊤).1, ((g + c₁ : ℕ) : ℕ∞)) := by
      ext
      · rw [step_fst]
      · rw [step_snd, branchAndBound_snd h0, min_eq_right le_top]
    rw [hs]
    obtain ⟨w, -, hgw, hle⟩ := foldl_fst_le h0 (branchAndBound_fst_le h0 k) g l
      (1 + (branchAndBound cs k (g + c₁) ⊤).1) (g + c₁) (Nat.le_add_right g c₁)
    have ih := two_mul_branchAndBound_fst_le h0 hC k (g + c₁)
    have h1 := Nat.mul_le_mul_left (k + 1) hgw
    have h2 := Nat.mul_le_mul_left (k + 1) hc₁
    have e1 : (k + 1) * (g + c₁) = (k + 1) * g + (k + 1) * c₁ := by ring
    have e2 : (k + 1 + 1) * (C * (k + 1) + 2) = 2 + (k + 1) * (C * k + 2) + 2 * ((k + 1) * C) := by
      ring
    linarith

/-! ### Visited nodes of the whole tree -/

/-- **Depth-first branch and bound on a uniform tree of depth $d$ whose child costs are natural
numbers at most $C$, one of them $0$, finds the cost $0$ and visits between $d + 1$ and
$(d + 1)(Cd + 2)/2$ nodes, in every order of the children.** Let $c_1, \dots, c_m$ be natural
numbers with $c_i = 0$ for some $i$ and $c_i \le C$ for every $i$. In the tree of depth $d$ in which
every inner node has $m$ children, the $i$-th reached by an edge of cost $c_i$, depth-first branch
and bound tries the children in the order of the list and, starting from the incumbent $\infty$,
visits a node exactly when its cost (the sum of the costs of the edges from the root) is strictly
below the incumbent; a visited leaf sets the incumbent to its cost. Then the search ends with the
incumbent $0$, and the number $N$ of visited nodes satisfies $d + 1 \le N$ and
$2N \le (d + 1)(Cd + 2)$.

Source: derived here. -/
theorem branchAndBound_bounds {cs : List ℕ} (h0 : 0 ∈ cs) {C : ℕ} (hC : ∀ c ∈ cs, c ≤ C)
    (d : ℕ) :
    (branchAndBound cs d 0 ⊤).2 = 0 ∧ d + 1 ≤ (branchAndBound cs d 0 ⊤).1 ∧
      2 * (branchAndBound cs d 0 ⊤).1 ≤ (d + 1) * (C * d + 2) := by
  refine ⟨?_, le_branchAndBound_fst h0 d 0 ⊤ (ENat.natCast_lt_top 0),
    two_mul_branchAndBound_fst_le h0 hC d 0⟩
  rw [branchAndBound_snd h0, min_eq_right le_top]
  rfl

-- With the cheapest child first, a visited subtree of `k` levels has `k + 1` visited nodes.
private theorem branchAndBound_zero_cons_aux (cs : List ℕ) :
    ∀ (k g : ℕ) (U : ℕ∞), (g : ℕ∞) < U → (branchAndBound (0 :: cs) k g U).1 = k + 1
  | 0, g, U, h => by rw [branchAndBound_zero_of_lt _ h]
  | k + 1, g, U, h => by
    rw [branchAndBound_succ_of_lt _ h, foldl_of_eq_cons _ rfl]
    have hs : step (0 :: cs) k g (1, U) 0 = (1 + (k + 1), (g : ℕ∞)) := by
      ext
      · rw [step_fst, add_zero, branchAndBound_zero_cons_aux cs k g U h]
      · rw [step_snd, branchAndBound_snd List.mem_cons_self, min_eq_right (by simpa using h.le)]
        rfl
    rw [hs, foldl_of_le _ k g cs _ le_rfl]
    ring

/-- **Depth-first branch and bound on a uniform tree that tries a child of cost $0$ first visits
$d + 1$ nodes.** Let $c_2, \dots, c_m$ be natural numbers. In the tree of depth $d$ in which every
inner node has $m$ children reached by edges of costs $0, c_2, \dots, c_m$, depth-first branch
and bound tries the children in this order and, starting from the incumbent $\infty$, visits a
node exactly when its cost (the sum of the costs of the edges from the root) is strictly below the
incumbent; a visited leaf sets the incumbent to its cost. Then it visits exactly $d + 1$ nodes.

Source: derived here. -/
theorem branchAndBound_zero_cons (cs : List ℕ) (d : ℕ) :
    (branchAndBound (0 :: cs) d 0 ⊤).1 = d + 1 :=
  branchAndBound_zero_cons_aux cs d 0 ⊤ (ENat.natCast_lt_top 0)

-- With a child of cost `0` and the incumbent `g + 1`, only the path of cost `0` is visited.
private theorem branchAndBound_add_one (h0 : 0 ∈ cs) (k g : ℕ) :
    (branchAndBound cs k g (g + 1 : ℕ)).1 = k + 1 := by
  have h1 := le_branchAndBound_fst h0 k g (g + 1 : ℕ) (by exact_mod_cast Nat.lt_succ_self g)
  have h2 := branchAndBound_fst_le h0 k g (g + 1) (Nat.lt_succ_self g)
  have e : k * (g + 1) = k * g + k := by ring
  omega

-- The loop over the children of costs `m - 1, …, 0` from the incumbent `g + m`.
private theorem foldl_range_reverse (h0 : 0 ∈ cs) (k g : ℕ) :
    ∀ (m n : ℕ), (List.range m).reverse.foldl (step cs k g) (n, (g + m : ℕ)) =
      (n + m * (k + 1), (g : ℕ∞))
  | 0, n => by simp
  | m + 1, n => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hs : step cs k g (n, ((g + (m + 1) : ℕ) : ℕ∞)) m =
        (n + (k + 1), ((g + m : ℕ) : ℕ∞)) := by
      ext
      · rw [step_fst, show g + (m + 1) = g + m + 1 by ring, branchAndBound_add_one h0]
      · rw [step_snd, branchAndBound_snd h0]
        exact min_eq_right (by
          change ((g + m : ℕ) : ℕ∞) ≤ ((g + (m + 1) : ℕ) : ℕ∞)
          exact_mod_cast (by omega))
    rw [hs, foldl_range_reverse h0 k g m]
    ext
    · simp only
      ring
    · rfl

/-- **Depth-first branch and bound on a uniform tree that tries the children of costs
$C, C - 1, \dots, 0$ in this order visits $(d + 1)(Cd + 2)/2$ nodes.** Let $C$ be a natural
number. In the tree of depth $d$ in which every inner node has $C + 1$ children reached by edges
of costs $C, C - 1, \dots, 0$, depth-first branch and bound tries the children in this order and,
starting from the incumbent $\infty$, visits a node exactly when its cost (the sum of the costs of
the edges from the root) is strictly below the incumbent; a visited leaf sets the incumbent to its
cost. Then the number $N$ of visited nodes satisfies $2N = (d + 1)(Cd + 2)$.

Source: derived here. -/
theorem branchAndBound_range_reverse (C d : ℕ) :
    2 * (branchAndBound (List.range (C + 1)).reverse d 0 ⊤).1 = (d + 1) * (C * d + 2) := by
  have h0 : 0 ∈ (List.range (C + 1)).reverse := by simp
  have hcs : (List.range (C + 1)).reverse = C :: (List.range C).reverse := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
  suffices h : ∀ k g : ℕ,
      2 * (branchAndBound (List.range (C + 1)).reverse k g ⊤).1 = (k + 1) * (C * k + 2) from h d 0
  intro k
  induction k with
  | zero => intro g; rw [branchAndBound_zero_of_lt _ (ENat.natCast_lt_top g)]; simp
  | succ k ih =>
    intro g
    rw [branchAndBound_succ_of_lt _ (ENat.natCast_lt_top g), foldl_of_eq_cons _ hcs]
    have hs : step (List.range (C + 1)).reverse k g (1, ⊤) C =
        (1 + (branchAndBound (List.range (C + 1)).reverse k (g + C) ⊤).1,
          ((g + C : ℕ) : ℕ∞)) := by
      ext
      · rw [step_fst]
      · rw [step_snd, branchAndBound_snd h0, min_eq_right le_top]
    rw [hs, foldl_range_reverse h0 k g C]
    have := ih (g + C)
    simp only
    nlinarith [this]

end Cslib.Planning.DepthFirstBranchAndBound
