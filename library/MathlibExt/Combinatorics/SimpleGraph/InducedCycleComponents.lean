/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced cycles and the components outside a closed neighborhood

This module characterizes the simple graphs without induced cycles of length at least four by the
components of the graph outside the closed neighborhood of each vertex.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- `f` visits `a = f 0, f 1, …, f n = c` along edges of `G`, and every inner vertex is neither
-- `b` nor a neighbor of `b`.
private structure Route (G : SimpleGraph V) (b a c : V) (n : ℕ) (f : ℕ → V) : Prop where
  first : f 0 = a
  last : f n = c
  adj : ∀ i < n, G.Adj (f i) (f (i + 1))
  away : ∀ i, 0 < i → i < n → f i ≠ b ∧ ¬ G.Adj b (f i)

-- Jumping from position `i` straight to position `j` along an edge shortens a route.
private theorem Route.jump {b a c : V} {m : ℕ} {w : ℕ → V} (hw : Route G b a c m w) {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (hadj : G.Adj (w i) (w j)) :
    Route G b a c (m - (j - i) + 1) fun t => if t ≤ i then w t else w (t + (j - i - 1)) := by
  obtain ⟨h0, hm, hstep, hin⟩ := hw
  refine ⟨by simpa using h0, ?_, ?_, ?_⟩
  · rw [ite_eq_right (show ¬ (m - (j - i) + 1 ≤ i) by omega),
      show m - (j - i) + 1 + (j - i - 1) = m by omega]
    exact hm
  · intro t ht
    by_cases hti : t < i
    · rw [ite_eq_left (show t ≤ i by omega), ite_eq_left (show t + 1 ≤ i by omega)]
      exact hstep t (by omega)
    · by_cases hte : t = i
      · subst hte
        rw [ite_eq_left (show t ≤ t from le_rfl), ite_eq_right (show ¬ (t + 1 ≤ t) by omega),
          show t + 1 + (j - t - 1) = j by omega]
        exact hadj
      · rw [ite_eq_right (show ¬ (t ≤ i) by omega), ite_eq_right (show ¬ (t + 1 ≤ i) by omega),
          show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hstep _ (by omega)
  · intro t ht0 htm
    by_cases hti : t ≤ i
    · rw [ite_eq_left hti]
      exact hin t ht0 (by omega)
    · rw [ite_eq_right hti]
      exact hin _ (by omega) (by omega)

-- Cutting out the loop between two equal positions shortens a route.
private theorem Route.cut {b a c : V} {m : ℕ} {w : ℕ → V} (hw : Route G b a c m w) {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (heq : w i = w j) :
    Route G b a c (m - (j - i)) fun t => if t ≤ i then w t else w (t + (j - i)) := by
  obtain ⟨h0, hm, hstep, hin⟩ := hw
  refine ⟨by simpa using h0, ?_, ?_, ?_⟩
  · by_cases hmj : m = j
    · subst hmj
      rw [ite_eq_left (show m - (m - i) ≤ i by omega), show m - (m - i) = i by omega, heq]
      exact hm
    · rw [ite_eq_right (show ¬ (m - (j - i) ≤ i) by omega), show m - (j - i) + (j - i) = m by omega]
      exact hm
  · intro t ht
    by_cases hti : t < i
    · rw [ite_eq_left (show t ≤ i by omega), ite_eq_left (show t + 1 ≤ i by omega)]
      exact hstep t (by omega)
    · by_cases hte : t = i
      · subst hte
        rw [ite_eq_left (show t ≤ t from le_rfl), ite_eq_right (show ¬ (t + 1 ≤ t) by omega),
          show t + 1 + (j - t) = j + 1 by omega, heq]
        exact hstep j (by omega)
      · rw [ite_eq_right (show ¬ (t ≤ i) by omega), ite_eq_right (show ¬ (t + 1 ≤ i) by omega),
          show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hstep _ (by omega)
  · intro t ht0 htm
    by_cases hti : t ≤ i
    · rw [ite_eq_left hti]
      exact hin t ht0 (by omega)
    · rw [ite_eq_right hti]
      exact hin _ (by omega) (by omega)

-- In `Fin (n + 2)`, `u - v = 1` when `u` follows `v`, or `u = 0` and `v` is last.
private theorem sub_eq_one_iff {n : ℕ} (u v : Fin (n + 2)) :
    u - v = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = n + 1) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [Fin.ext_iff, Fin.val_sub, Fin.val_one]
  rcases le_or_gt v.val u.val with h | h
  · rw [show n + 2 - v.val + u.val = (u.val - v.val) + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

-- Shortest routes close induced cycles: if `a` and `c` are distinct non-adjacent
-- neighbors of `b` joined by a route whose inner vertices avoid `b` and its neighbors, then `G`
-- contains an induced cycle with at least four vertices.
private theorem exists_cycleGraph_isIndContained_of_route {b a c : V} (hba : G.Adj b a)
    (hbc : G.Adj b c) (hac : ¬ G.Adj a c) (hne : a ≠ c) {L : ℕ} {w₀ : ℕ → V}
    (hw₀ : Route G b a c L w₀) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  classical
  have hex : ∃ m, ∃ w, Route G b a c m w := ⟨L, w₀, hw₀⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm_def
  have hmin : ∀ m' < m, ∀ w', ¬ Route G b a c m' w' := fun m' hm' w' hr =>
    Nat.find_min hex hm' ⟨w', hr⟩
  -- Distinct positions carry distinct vertices, and only consecutive ones are adjacent.
  have hinj : ∀ i j, i < j → j ≤ m → w i ≠ w j := fun i j hij hjm heq =>
    hmin _ (by omega) _ (hw.cut hij hjm heq)
  have hfar : ∀ i j, i + 2 ≤ j → j ≤ m → ¬ G.Adj (w i) (w j) := fun i j hij hjm hadj =>
    hmin _ (by omega) _ (hw.jump (by omega) hjm hadj)
  obtain ⟨h0, hm, hstep, hin⟩ := hw
  have hm2 : 2 ≤ m := by
    by_contra hlt
    rcases (by omega : m = 0 ∨ m = 1) with h | h
    · exact hne (by rw [← h0, ← hm, h])
    · exact hac (by simpa [h0, ← h, hm] using hstep 0 (by omega))
  -- The vertices of the route are not `b`, and only its ends are adjacent to `b`.
  have hnb : ∀ t ≤ m, w t ≠ b := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h
    · rw [h0]
      exact hba.ne.symm
    · rcases Nat.lt_or_ge t m with h' | h'
      · exact (hin t h h').1
      · rw [show t = m by omega, hm]
        exact hbc.ne.symm
  have hadjb : ∀ t ≤ m, (G.Adj (w t) b ↔ t = 0 ∨ t = m) := by
    intro t ht
    constructor
    · intro h
      by_contra hne'
      exact (hin t (by omega) (by omega)).2 h.symm
    · rintro (rfl | rfl)
      · rw [h0]
        exact hba.symm
      · rw [hm]
        exact hbc.symm
  have hadjw : ∀ i ≤ m, ∀ j ≤ m, (G.Adj (w i) (w j) ↔ i = j + 1 ∨ j = i + 1) := by
    intro i hi j hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hij
      · by_contra hc
        exact hfar i j (by omega) hj h
      · exact absurd h G.irrefl
      · by_contra hc
        exact hfar j i (by omega) hi h.symm
    · rintro (rfl | rfl)
      · exact (hstep j (by omega)).symm
      · exact hstep i (by omega)
  -- The cycle `w 0, …, w m, b`.
  let f : Fin (m + 2) → V := fun i => if (i : ℕ) ≤ m then w i else b
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    simp only [f] at hij
    split_ifs at hij with h1 h2 h2
    · apply Fin.ext
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact hinj _ _ h h2 hij
      · exact hinj _ _ h h1 hij.symm
    · exact absurd hij (hnb _ h1)
    · exact absurd hij.symm (hnb _ h2)
    · exact Fin.ext (by omega)
  have hf_adj : ∀ i j : Fin (m + 2), G.Adj (f i) (f j) ↔ (cycleGraph (m + 2)).Adj i j := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [cycleGraph_adj, sub_eq_one_iff, sub_eq_one_iff]
    simp only [f]
    split_ifs with h1 h2 h2
    · rw [hadjw _ h1 _ h2]
      omega
    · rw [hadjb _ h1]
      omega
    · rw [G.adj_comm, hadjb _ h2]
      omega
    · simp only [SimpleGraph.irrefl, false_iff]
      omega
  exact ⟨m + 2, by omega, ⟨⟨⟨f, hf_inj⟩, fun {i j} => hf_adj i j⟩⟩⟩

-- Components of `G - N[b]` meeting two non-adjacent neighbors: if `a` and `c` are distinct
-- non-adjacent neighbors of `b`, and some vertices `x` and `y` outside `b` and its neighbors,
-- adjacent to `a` and to `c` respectively, lie in one component of the graph induced on the
-- vertices outside `b` and its neighbors, then `G` contains an induced cycle with at least four
-- vertices.
private theorem exists_cycleGraph_isIndContained_of_reachable {b a c : V} (hba : G.Adj b a)
    (hbc : G.Adj b c) (hac : ¬ G.Adj a c) (hne : a ≠ c)
    {x y : {v | v ≠ b ∧ ¬ G.Adj b v}} (hax : G.Adj a x) (hcy : G.Adj c y)
    (hxy : (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  obtain ⟨q⟩ := hxy
  let n := q.length
  let w : ℕ → V := fun t => if t = 0 then a else if t ≤ n + 1 then (q.getVert (t - 1) : V) else c
  refine exists_cycleGraph_isIndContained_of_route hba hbc hac hne (L := n + 2) (w₀ := w)
    ⟨by simp [w], by simp [w], ?_, ?_⟩
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simpa [w] using hax
    · by_cases htn : t = n + 1
      · subst htn
        simp only [w, show n + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 0 by omega, le_refl,
          show ¬ n + 1 + 1 ≤ n + 1 by omega, Nat.add_sub_cancel, ↓reduceIte]
        rw [show n = q.length from rfl, SimpleGraph.Walk.getVert_length]
        exact hcy.symm
      · simp only [w, show t ≠ 0 by omega, show t + 1 ≠ 0 by omega,
          show t ≤ n + 1 by omega, show t + 1 ≤ n + 1 by omega, ↓reduceIte,
          show t + 1 - 1 = (t - 1) + 1 by omega]
        exact q.adj_getVert_succ (by omega)
  · intro t ht0 htn
    simp only [w, show t ≠ 0 by omega, show t ≤ n + 1 by omega, ↓reduceIte]
    exact (q.getVert (t - 1)).2

-- An induced cycle with at least four vertices gives a vertex `b`, two distinct non-adjacent
-- neighbors `a` and `c` of `b`, and neighbors of `a` and of `c` joined around the cycle outside
-- `b` and its neighbors.
private theorem exists_reachable_of_isIndContained {k : ℕ} (hk : 4 ≤ k)
    (h : (cycleGraph k).IsIndContained G) :
    ∃ b a c, G.Adj b a ∧ G.Adj b c ∧ ¬ G.Adj a c ∧ a ≠ c ∧
      ∃ x y : {v | v ≠ b ∧ ¬ G.Adj b v}, G.Adj a x ∧ G.Adj c y ∧
        (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y := by
  obtain ⟨f⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 + 2 := ⟨k - 4, by omega⟩
  let p : ℕ → Fin (m + 2 + 2) := fun i => ⟨i % (m + 2 + 2), Nat.mod_lt _ (by omega)⟩
  have hp {i : ℕ} (hi : i < m + 2 + 2) : (p i).val = i := Nat.mod_eq_of_lt hi
  have adj {i j : ℕ} (hi : i < m + 2 + 2) (hj : j < m + 2 + 2) :
      G.Adj (f (p i)) (f (p j)) ↔
        (i = j + 1 ∨ (i = 0 ∧ j = m + 2 + 1)) ∨ (j = i + 1 ∨ (j = 0 ∧ i = m + 2 + 1)) := by
    rw [f.map_adj_iff, cycleGraph_adj, sub_eq_one_iff, sub_eq_one_iff, hp hi, hp hj]
  have ne {i j : ℕ} (hi : i < m + 2 + 2) (hj : j < m + 2 + 2) (hij : i ≠ j) :
      f (p i) ≠ f (p j) := fun h =>
    hij (by simpa [hp hi, hp hj] using congrArg Fin.val (f.injective h))
  have mem {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ m + 2) :
      f (p j) ∈ {v | v ≠ f (p 0) ∧ ¬ G.Adj (f (p 0)) v} :=
    ⟨ne (by omega) (by omega) (by omega), fun h => by
      rw [adj (by omega) (by omega)] at h
      omega⟩
  -- The vertices at positions `2, …, j` are joined outside `f (p 0)` and its neighbors.
  have reach : ∀ j (h2 : 2 ≤ j) (hj : j ≤ m + 2),
      (G.induce {v | v ≠ f (p 0) ∧ ¬ G.Adj (f (p 0)) v}).Reachable
        ⟨f (p 2), mem le_rfl (by omega)⟩ ⟨f (p j), mem h2 hj⟩ := by
    intro j h2
    induction j, h2 using Nat.le_induction with
    | base => exact fun _ => Reachable.refl _
    | succ j h2 ih =>
      intro hj
      refine (ih (by omega)).trans (Adj.reachable ?_)
      change G.Adj (f (p j)) (f (p (j + 1)))
      rw [adj (by omega) (by omega)]
      omega
  refine ⟨f (p 0), f (p 1), f (p (m + 2 + 1)), ?_, ?_, ?_,
    ne (by omega) (by omega) (by omega), ⟨f (p 2), mem le_rfl (by omega)⟩,
    ⟨f (p (m + 2)), mem (by omega) le_rfl⟩, ?_, ?_, reach _ (by omega) le_rfl⟩
  · rw [adj (by omega) (by omega)]
    omega
  · rw [adj (by omega) (by omega)]
    omega
  · rw [adj (by omega) (by omega)]
    omega
  · change G.Adj (f (p 1)) (f (p 2))
    rw [adj (by omega) (by omega)]
    omega
  · change G.Adj (f (p (m + 2 + 1))) (f (p (m + 2)))
    rw [adj (by omega) (by omega)]
    omega

/-- **Induced cycles of length at least four and the components outside a closed
neighborhood.** Let $G$ be a simple graph with vertex set $V$, finite or infinite. For a vertex
$b$, write $N[b]$ for the set made of $b$ and its neighbors, and $G - N[b]$ for the subgraph of
$G$ induced on $V \setminus N[b]$. For $k \ge 3$, write $C_k$ for the cycle with vertices
$0, 1, \dots, k - 1$, in which $i$ and $j$ are adjacent exactly when $j \equiv i \pm 1 \pmod k$.
Then the following are equivalent:

1. for every $k \ge 4$, the cycle $C_k$ is not an induced subgraph of $G$, that is, there is no
   injective map $f$ from the vertices of $C_k$ to $V$ such that $f(i)$ and $f(j)$ are adjacent in
   $G$ exactly when $i$ and $j$ are adjacent in $C_k$;

2. for every vertex $b$ and all distinct non-adjacent neighbors $a$ and $c$ of $b$, no connected
   component of $G - N[b]$ contains both a neighbor of $a$ and a neighbor of $c$: whenever
   $x, y \in V \setminus N[b]$ with $x$ adjacent to $a$ and $y$ adjacent to $c$, there is no walk
   from $x$ to $y$ in $G - N[b]$.

Condition 2 holds vacuously when no vertex has two distinct non-adjacent neighbors, for instance
when $G$ is complete; it also covers $x = y$, which rules out a common neighbor of $a$ and $c$
outside $N[b]$.

Source: derived here. -/
theorem forall_not_isIndContained_cycleGraph_iff (G : SimpleGraph V) :
    (∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G) ↔
      ∀ ⦃b a c : V⦄, G.Adj b a → G.Adj b c → ¬ G.Adj a c → a ≠ c →
        ∀ ⦃x y : {v | v ≠ b ∧ ¬ G.Adj b v}⦄, G.Adj a x → G.Adj c y →
          ¬ (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y := by
  constructor
  · intro hG b a c hba hbc hac hne x y hax hcy hxy
    obtain ⟨k, hk, hind⟩ :=
      exists_cycleGraph_isIndContained_of_reachable hba hbc hac hne hax hcy hxy
    exact hG k hk hind
  · intro h k hk hind
    obtain ⟨b, a, c, hba, hbc, hac, hne, x, y, hax, hcy, hxy⟩ :=
      exists_reachable_of_isIndContained hk hind
    exact h hba hbc hac hne hax hcy hxy

end SimpleGraph
