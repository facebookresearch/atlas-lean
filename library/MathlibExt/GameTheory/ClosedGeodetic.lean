/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Lattice.Nat
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic

/-!
# Closed geodetic play on paths and cycles

A position records the selected vertices, not the covered vertices. Distances are graph
distances. A move is forbidden if *some* shortest path between selected endpoints contains it;
newly covered points do not become endpoints. The last player to move wins.

Source: Antoine Dailly, Harmender Gahlawat and Zin Mar Myint, [*The Closed Geodetic Game: algorithms and strategies*](https://arxiv.org/abs/2409.20505v3), v3, August 4, 2026, §§1 and 4, Theorems 14 and 17 and Proposition 15. A shorter version appeared at IWOCA 2025.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ClosedGeodetic

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- **A move avoids the closed intervals of all selected pairs.**
For a simple undirected graph $G$, a finite selected set $S$ and vertex $x$, one may
select $x$ iff it is unselected and no two members of $S$ have a shortest path through $x$.
The equality of distances is tested within one component, including when shortest paths tie.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §§1.1–1.2 (one-step geodetic closure and move rule). -/
def Legal (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, G.Reachable a x → G.Reachable x b →
    G.dist a x + G.dist x b ≠ G.dist a b

/-- **Normal-play nimber of a selected set.**
On a finite simple undirected graph with selected set $S$, take the least natural
number not attained by adding one legal vertex. A board with no legal move has value zero.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §§1.2–1.3 (moves and Sprague–Grundy values). -/
noncomputable def nimber [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  sInf {j | ∀ x (_h : Legal G S x), nimber G (insert x S) ≠ j}
termination_by Fintype.card V - S.card
decreasing_by
  have h := card_insert_of_notMem _h.1
  have := card_le_univ (insert x S); omega

private lemma calc_mex [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : ℕ)
    (avoid : ∀ x, Legal G S x → nimber G (insert x S) ≠ v)
    (reach : ∀ k < v, ∃ x, Legal G S x ∧ nimber G (insert x S) = k) : nimber G S = v := by
  rw [nimber.eq_def]
  refine le_antisymm (Nat.sInf_le avoid) (le_csInf ⟨v, avoid⟩ (fun m hm => ?_))
  by_contra! h
  obtain ⟨x, hx, e⟩ := reach m h
  exact hm x hx e

private lemma terminal [Fintype V] (G : SimpleGraph V) (S : Finset V) (h : ∀ x, ¬ Legal G S x) :
    nimber G S = 0 := calc_mex _ _ _ (fun x hx => (h x hx).elim) (by simp)

-- A distance certificate: adjacent values change by at most one, and a descending walk
-- to the base vertex realizes the lower bound.
private lemma certify {W : Type*} (G : SimpleGraph W) (a : W) (f : W → ℕ) (ha : f a = 0)
    (hz : ∀ x, f x = 0 → x = a) (lip : ∀ {x y}, G.Adj x y → f y ≤ f x + 1)
    (down : ∀ x, 0 < f x → ∃ y, G.Adj y x ∧ f y + 1 = f x) (b : W) : G.dist a b = f b := by
  have build (k x) (h : f x = k) : ∃ p : G.Walk a x, p.length = k := by
    induction k generalizing x with
    | zero => obtain rfl := hz x h; exact ⟨.nil, rfl⟩
    | succ k ih =>
      obtain ⟨y, hy, e⟩ := down x (by omega)
      obtain ⟨p, hp⟩ := ih y (by omega)
      exact ⟨p.concat hy, by rw [Walk.length_concat, hp]⟩
  have bound {x y : W} (p : G.Walk x y) : f y ≤ f x + p.length := by
    induction p with
    | nil => simp
    | cons e p ih => have := lip e; rw [Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := build _ b rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm ((dist_le p).trans_eq hp) (by simpa [ha, hq] using bound q)

private abbrev line (a b : ℕ) := (a - b) + (b - a)

private lemma path_dist {n : ℕ} (a b : Fin n) : (pathGraph n).dist a b = line a.val b.val := by
  apply certify _ a (fun x => line a.val x.val) (by simp [line])
  · intro x h; apply Fin.ext; dsimp [line] at h; omega
  · intro x y h; have := pathGraph_adj.mp h; dsimp [line]; omega
  · intro x h
    have ha := a.isLt; have hx := x.isLt
    dsimp [line] at h
    by_cases e : x.val < a.val
    · refine ⟨⟨x.val + 1, by omega⟩, pathGraph_adj.mpr (Or.inr rfl), ?_⟩; dsimp [line]; omega
    · refine ⟨⟨x.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inl (by dsimp; omega)), ?_⟩
      dsimp [line]; omega

private lemma path_legal {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
    (hs : ∀ i ∈ S, a ≤ i ∧ i ≤ b) (x : Fin n) : Legal (pathGraph n) S x ↔ x < a ∨ b < x := by
  constructor
  · intro h; have h' := h.2 a ha b hb (preconnected_pathGraph n _ _) (preconnected_pathGraph n _ _)
    simp only [path_dist, line] at h'; change x.val < a.val ∨ b.val < x.val; omega
  · intro h
    exact ⟨fun hx => by have := hs x hx; grind, fun i hi j hj _ _ => by
      have h1 := hs i hi; have h2 := hs j hj
      simp only [path_dist, line]; rcases h with h | h <;> omega⟩

private lemma xor_rule (l r : ℕ) {k : ℕ} (hk : k < l ^^^ r) :
    (∃ j < l, j ^^^ r = k) ∨ (∃ j < r, l ^^^ j = k) := by
  rcases Nat.lt_xor_cases hk with h | h
  · exact Or.inl ⟨_, h, Nat.xor_xor_cancel_right ..⟩
  · exact Or.inr ⟨_, h, by rw [Nat.xor_comm k l, Nat.xor_xor_cancel_left]⟩

/-- **The two outside lengths give the nimber of any nonempty path position.**
In a finite path on $n$ vertices numbered from zero, let $a,b$ be selected vertices such that
all selected vertices lie between $a$ and $b$, inclusive. The full value is the bitwise xor
of $a$ and $n-1-b$. In particular the formula applies after a single selection ($a=b$).

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, proof of Theorem 17 (outside moves); the explicit xor formula is proved here. -/
theorem path_position {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
    (hs : ∀ i ∈ S, a ≤ i ∧ i ≤ b) : nimber (pathGraph n) S = a.val ^^^ (n - 1 - b.val) := by
  have ab := (hs b hb).1
  let r := n - 1 - b.val
  have left (x : Fin n) (h : x < a) : nimber (pathGraph n) (insert x S) = x.val ^^^ r := by
    apply path_position _ x b (mem_insert_self ..) (mem_insert_of_mem hb)
    intro i hi; rcases mem_insert.mp hi with rfl | hi
    · exact ⟨le_rfl, h.le.trans ab⟩
    · exact ⟨h.le.trans (hs i hi).1, (hs i hi).2⟩
  have right (x : Fin n) (h : b < x) :
      nimber (pathGraph n) (insert x S) = a.val ^^^ (n - 1 - x.val) := by
    apply path_position _ a x (mem_insert_of_mem ha) (mem_insert_self ..)
    intro i hi; rcases mem_insert.mp hi with rfl | hi
    · exact ⟨ab.trans h.le, le_rfl⟩
    · exact ⟨(hs i hi).1, (hs i hi).2.trans h.le⟩
  apply calc_mex
  · intro x hx
    rcases (path_legal S a b ha hb hs x).mp hx with h | h
    · rw [left x h]; exact fun eq => h.ne (Fin.ext (Nat.xor_left_inj.mp eq))
    · rw [right x h]; intro eq; have := Nat.xor_right_inj.mp eq; have := x.isLt; omega
  · intro k hk
    rcases xor_rule _ _ hk with ⟨j, hj, eq⟩ | ⟨j, hj, eq⟩
    · let x : Fin n := ⟨j, hj.trans a.isLt⟩
      exact ⟨x, (path_legal S a b ha hb hs x).mpr (Or.inl hj), (left x hj).trans eq⟩
    · let x : Fin n := ⟨n - 1 - j, by have := b.isLt; omega⟩
      have hx : b < x := by change b.val < n - 1 - j; omega
      exact ⟨x, (path_legal S a b ha hb hs x).mpr (Or.inr hx), (right x hx).trans
        (by simpa [x, show n - 1 - (n - 1 - j) = j by omega] using eq)⟩
termination_by a.val + (n - 1 - b.val)
decreasing_by all_goals decreasing_tactic

/-- **An unplayed path has nimber equal to the parity of its order.**
Start normal play on a path of any positive order $n$ with no vertices selected. Under the
closed-geodesic move rule the Sprague–Grundy value is $n\bmod 2$.

Source: Antoine Dailly, Harmender Gahlawat and Zin Mar Myint, [*The Closed Geodetic Game: algorithms and strategies*](https://arxiv.org/abs/2409.20505v3), v3, August 4, 2026, §4, Theorem 17. -/
theorem path_nimber (n : ℕ) (hn : 0 < n) : nimber (pathGraph n) ∅ = n % 2 := by
  have single (x : Fin n) : nimber (pathGraph n) (insert x ∅) = x.val ^^^ (n - 1 - x.val) :=
    path_position _ x x (by simp) (by simp) (by simp)
  apply calc_mex
  · intro x _ eq; rw [single] at eq
    have h := Nat.xor_mod_two_eq (m := x.val) (n := n - 1 - x.val)
    rw [eq] at h; have := x.isLt; omega
  · intro k hk
    let x : Fin n := ⟨n / 2, by omega⟩
    refine ⟨x, by simp [Legal], ?_⟩
    rw [single, show n - 1 - x.val = x.val by dsimp [x]; omega, Nat.xor_self]; omega

/-- **Clockwise separation in cyclic coordinates.**
For labels $a,b$ modulo a positive order $n$, count the forward steps from $a$ to $b$ in the
range from zero through $n-1$. This counts an oriented arc, not necessarily a shortest path.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, proof of Proposition 15 (cyclic coordinates); the separation function is used here. -/
abbrev cw {n : ℕ} (a b : Fin n) := (b - a).val
private abbrev circle (n a b : ℕ) := min (line a b) (n - line a b)

private lemma offset {n : ℕ} (a b : Fin n) : cw a b =
    if a.val ≤ b.val then b.val - a.val else n + b.val - a.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)

private lemma shift {n : ℕ} [NeZero n] (o a b : Fin n) : cw a b =
    if cw o a ≤ cw o b then cw o b - cw o a else n + cw o b - cw o a := by
  have e : b - a = (b - o) - (a - o) := by abel
  exact (congrArg Fin.val e).trans (offset (a - o) (b - o))

private lemma cyc_adj {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : (cycleGraph n).Adj a b ↔
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n) := by
  rw [cycleGraph_adj']; change cw b a = 1 ∨ cw a b = 1 ↔ _
  rw [offset, offset]; have := a.isLt; have := b.isLt; split_ifs <;> omega

private lemma cyc_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (b : Fin n) :
    (cycleGraph n).dist 0 b = min b.val (n - b.val) := by
  apply certify (cycleGraph n) (0 : Fin n) (fun x => min x.val (n - x.val)) (by simp)
  · intro x h; apply Fin.ext; change x.val = 0; have := x.isLt; omega
  · intro x y h; have e := (cyc_adj hn x y).mp h; have := x.isLt; have := y.isLt; omega
  · intro x hx
    have h := x.isLt
    change 0 < min x.val (n - x.val) at hx
    by_cases e : 2 * x.val ≤ n
    · let y : Fin n := ⟨x.val - 1, by omega⟩
      refine ⟨y, (cyc_adj hn y x).mpr (Or.inl (by dsimp [y]; omega)), ?_⟩; dsimp [y]; omega
    · by_cases endpt : x.val + 1 = n
      · refine ⟨0, (cyc_adj hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, endpt⟩))), ?_⟩; simp; omega
      · let y : Fin n := ⟨x.val + 1, by omega⟩
        exact ⟨y, (cyc_adj hn y x).mpr (Or.inr (Or.inl rfl)), by dsimp [y]; omega⟩

private lemma chart {n : ℕ} [NeZero n] (hn : 3 ≤ n) (o a b : Fin n) :
    (cycleGraph n).dist a b = circle n (cw o a) (cw o b) := by
  let rot : cycleGraph n ≃g cycleGraph n := {
    toEquiv := Equiv.subRight a
    map_rel_iff' := by
      intro i j; simp only [cycleGraph_adj', Equiv.subRight_apply]
      rw [show i - a - (j - a) = i - j by abel, show j - a - (i - a) = j - i by abel] }
  have hd := (rot.dist_eq a b).symm
  change (cycleGraph n).dist a b = (cycleGraph n).dist (a - a) (b - a) at hd
  rw [sub_self, cyc_zero hn] at hd
  change (cycleGraph n).dist a b = min (cw a b) (n - cw a b) at hd
  rw [hd, shift o]; dsimp [circle, line]
  have := (a - o).isLt; have := (b - o).isLt; split_ifs <;> omega

private lemma direct {n i j x : ℕ} (hi : i ≤ x) (hj : x ≤ j) (h : 2 * (j - i) ≤ n) :
    circle n i x + circle n x j = circle n i j := by dsimp [circle, line]; omega

private lemma around {n i j x : ℕ} (hij : i ≤ j) (hj : j < n) (hx : x < n)
    (h : n ≤ 2 * (j - i)) (ho : x ≤ i ∨ j ≤ x) :
    circle n i x + circle n x j = circle n i j := by dsimp [circle, line]; omega

private lemma outside {n d i j x : ℕ} (hi : i ≤ d) (hj : j ≤ d) (hs : 2 * d < n)
    (he : d < x) (hx : x < n) : circle n i x + circle n x j ≠ circle n i j := by
  dsimp [circle, line]; omega

private lemma arc_legal {n : ℕ} [NeZero n] (hn : 3 ≤ n) {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hshort : 2 * cw a b < n) (hs : ∀ i ∈ S, cw a i ≤ cw a b)
    (x : Fin n) : Legal (cycleGraph n) S x ↔ cw a b < cw a x := by
  have hzero : cw a a = 0 := by simp [cw]
  constructor
  · intro h; have he := h.2 a ha b hb (preconnected_cycleGraph _ _) (preconnected_cycleGraph _ _)
    simp only [chart hn a, hzero] at he
    by_contra! hle; exact he (direct (Nat.zero_le _) hle (by omega))
  · intro h
    refine ⟨fun hx => h.not_ge (hs x hx), fun i hi j hj _ _ => ?_⟩
    rw [chart hn a, chart hn a, chart hn a]
    exact outside (hs i hi) (hs j hj) hshort h (x - a).isLt

-- Under these hypotheses no vertex is left uncovered, so no move is legal.
/-- **Three short gaps give a cycle position of nimber zero.**
In a finite simple cycle of order $n\ge3$, suppose the selected set contains $a,b,x$, with
clockwise offsets $d$ and $e$ of $b$ and $x$ from $a$. If $d\le n/2$, $e\ge n/2$, and
$e-d\le n/2$, then the position has nimber zero.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, Theorem 14 and Proposition 15 (terminal replies); the three-gap criterion is proved here. -/
theorem cycle_filled {n : ℕ} [NeZero n] (hn : 3 ≤ n) {S : Finset (Fin n)} {a b x : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (h1 : 2 * cw a b ≤ n)
    (h3 : 2 * (cw a x - cw a b) ≤ n) (h4 : n ≤ 2 * cw a x) : nimber (cycleGraph n) S = 0 := by
  apply terminal; intro z hz
  have hzero : cw a a = 0 := by simp [cw]
  have no (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) :=
    hz.2 i hi j hj (preconnected_cycleGraph _ _) (preconnected_cycleGraph _ _)
  simp only [chart hn a] at no
  by_cases h : cw a z ≤ cw a b
  · have := no a b ha hb; rw [hzero] at this; exact this (direct (Nat.zero_le _) h (by omega))
  · by_cases h' : cw a z ≤ cw a x
    · exact no b x hb hx (direct (by omega) h' h3)
    · have := no a x ha hx; rw [hzero] at this
      exact this (around (Nat.zero_le _) (x - a).isLt (z - a).isLt (by omega) (Or.inr (by omega)))

-- Every legal extension of a short arc either enlarges a short arc (possibly across zero),
-- or makes the three selected endpoint intervals cover the cycle.
private lemma classify {n : ℕ} [NeZero n] (hn : 3 ≤ n) {S : Finset (Fin n)} {a b x : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hd : 2 * cw a b < n) (hs : ∀ i ∈ S, cw a i ≤ cw a b)
    (hx : cw a b < cw a x) :
    (∃ u ∈ insert x S, ∃ v ∈ insert x S, cw a b < cw u v ∧ 2 * cw u v < n ∧
      ∀ i ∈ insert x S, cw u i ≤ cw u v) ∨
      (nimber (cycleGraph n) (insert x S) = 0 ∧ (0 < cw a b ∨ n % 2 = 0)) := by
  by_cases forward : 2 * cw a x < n
  · refine Or.inl ⟨a, mem_insert_of_mem ha, x, mem_insert_self .., hx, forward, ?_⟩
    intro i hi; rcases mem_insert.mp hi with rfl | hi
    · rfl
    · exact (hs i hi).trans hx.le
  have width : cw x b = n + cw a b - cw a x := by rw [shift a x b, ite_eq_right hx.not_ge]
  have hbound : cw a x < n := (x - a).isLt
  by_cases back : 2 * cw x b < n
  · refine Or.inl ⟨x, mem_insert_self .., b, mem_insert_of_mem hb, by omega, back, ?_⟩
    intro i hi; rcases mem_insert.mp hi with rfl | hi
    · simp [cw]
    · have h := hs i hi; rw [shift a x i, ite_eq_right (by omega), width]; omega
  · exact Or.inr ⟨cycle_filled hn (mem_insert_of_mem ha) (mem_insert_of_mem hb) (mem_insert_self ..)
      hd.le (by omega) (by omega), by omega⟩

/-- **A selected short arc has one heap's worth of extensions.**
On the simple cycle of order $n\ge3$, let selected endpoints $a,b$ span a clockwise arc of
length $d<n/2$ containing every selected vertex. If $d>0$ or $n$ is even, the position has
nimber $\lceil n/2\rceil-d$. The coincident-endpoint case for odd cycles is separate.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, Proposition 15 and proof (one- and two-vertex positions); the short-arc formulation for arbitrary selected sets is proved here. -/
theorem cycle_arc {n : ℕ} [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hd : 2 * cw a b < n) (hs : ∀ i ∈ S, cw a i ≤ cw a b)
    (hcase : 0 < cw a b ∨ n % 2 = 0) : nimber (cycleGraph n) S = (n + 1) / 2 - cw a b := by
  have descend (x u v : Fin n) (hu : u ∈ insert x S) (hv : v ∈ insert x S)
      (hlt : cw a b < cw u v) (hshort : 2 * cw u v < n) (hS : ∀ i ∈ insert x S, cw u i ≤ cw u v) :=
    cycle_arc hn (insert x S) u v hu hv hshort hS (Or.inl (by omega))
  apply calc_mex
  · intro x he
    obtain ⟨u, hu, v, hv, hlt, hshort, hS⟩ | ⟨hz, _⟩ :=
      classify hn ha hb hd hs ((arc_legal hn ha hb hd hs x).mp he)
    · rw [descend x u v hu hv hlt hshort hS]; omega
    · rw [hz]; omega
  · intro k hk
    let j := (n + 1) / 2 - k
    let x : Fin n := (⟨j, by dsimp [j]; omega⟩ : Fin n) + a
    have hX : cw a x = j := by simp [cw, x]
    have hj : cw a b < cw a x := by rw [hX]; dsimp [j]; omega
    refine ⟨x, (arc_legal hn ha hb hd hs x).mpr hj, ?_⟩
    by_cases zero : k = 0
    · subst k
      apply cycle_filled hn (mem_insert_of_mem ha) (mem_insert_of_mem hb) (mem_insert_self ..) hd.le
      · rw [hX]; dsimp [j]; omega
      · rw [hX]; dsimp [j]; omega
    · have short : 2 * cw a x < n := by rw [hX]; dsimp [j]; omega
      have extl := descend x a x (mem_insert_of_mem ha) (mem_insert_self ..) hj short (by
        intro i hi; rcases mem_insert.mp hi with rfl | hi
        · rfl
        · exact (hs i hi).trans hj.le)
      change nimber _ _ = (n + 1) / 2 - cw a x at extl
      rw [extl, hX]; dsimp [j]; omega
termination_by n - cw a b
decreasing_by have h : cw u v < n := (v - u).isLt; omega

-- The two equally short paths between antipodal vertices cover every vertex, so no move is left.
/-- **An antipodal selected pair gives a cycle position of nimber zero.**
In a simple cycle of order $n\ge3$, if two selected vertices are exactly half a turn apart
(the clockwise offset of one from the other is $n/2$), then the position has nimber zero.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, Theorem 14 and Proposition 15 (even cycles). -/
theorem antipodal {n : ℕ} [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n)) {a x : Fin n}
    (ha : a ∈ S) (hx : x ∈ S) (h : 2 * cw a x = n) : nimber (cycleGraph n) S = 0 := by
  have z : cw a a = 0 := by simp [cw]
  apply cycle_filled hn ha ha hx <;> omega

/-- **Two distinct selections give a heap determined by their graph distance.**
For the normal closed geodetic game on a simple cycle of order $n\ge3$ with exactly two
distinct selected vertices $a,b$, the nimber is $\lceil n/2\rceil-\mathrm{dist}(a,b)$.
This includes pairs across coordinate zero and, for even $n$, antipodal pairs of value zero.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, Proposition 15 and proof (two-vertex values, including its even-cycle calculation). -/
theorem cycle_pair {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) (hne : a ≠ b) :
    nimber (cycleGraph n) {a, b} = (n + 1) / 2 - (cycleGraph n).dist a b := by
  have positive {u v : Fin n} (ne : u ≠ v) : 0 < cw u v := by
    by_contra! hz
    have eq : v - u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hz)
    exact ne (sub_eq_zero.mp eq).symm
  have dpos := positive hne
  have dlt : cw a b < n := (b - a).isLt
  have zero (u : Fin n) : cw u u = 0 := by simp [cw]
  have rev : cw b a = n - cw a b := by rw [shift a b a, zero, ite_eq_right (by omega), Nat.add_zero]
  have dist : (cycleGraph n).dist a b = min (cw a b) (cw b a) := by
    rw [chart hn a, zero, rev]; simp [circle, line]
  have small {u v : Fin n} (ne : u ≠ v) (hs : 2 * cw u v < n) :
      nimber (cycleGraph n) {u,v} = (n + 1) / 2 - cw u v := by
    apply cycle_arc hn _ u v (by simp) (by simp) hs _ (Or.inl (positive ne))
    simp
  rw [dist]
  by_cases hd : 2 * cw a b < n
  · rw [small hne hd]; omega
  · by_cases he : 2 * cw b a < n
    · rw [pair_comm a b, small hne.symm he]; omega
    · rw [antipodal hn _ (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self b)) (by omega)]
      omega

/-- **One selected vertex distinguishes odd cycles from even cycles.**
For a simple cycle of order $n\ge3$ and any single selected vertex, the position has value
$n/2$ for even $n$ and zero for odd $n$, under normal closed-geodetic play.

Source: Dailly, Gahlawat and Myint, [*The Closed Geodetic Game*](https://arxiv.org/abs/2409.20505v3), August 4, 2026, §4, Proposition 15. -/
theorem cycle_singleton {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    nimber (cycleGraph n) {a} = if n % 2 = 0 then n / 2 else 0 := by
  have z : cw a a = 0 := by simp [cw]
  have small : 2 * cw a a < n := by omega
  have hs : ∀ i ∈ ({a} : Finset _), cw a i ≤ cw a a := by simp
  split_ifs with h
  · have eq := cycle_arc hn {a} a a (by simp) (by simp) small hs (Or.inr h)
    change nimber _ _ = (n + 1) / 2 - cw a a at eq
    rw [eq, z]; omega
  · apply calc_mex
    · intro x he
      have hx := (arc_legal hn (mem_singleton_self a) (mem_singleton_self a) small hs x).mp he
      rcases classify hn (mem_singleton_self a) (mem_singleton_self a) small hs hx with
        ⟨u, hu, v, hv, hlt, hd, bounds⟩ | ⟨_, alt⟩
      · rw [cycle_arc hn _ u v hu hv hd bounds (Or.inl (by omega))]; omega
      · omega
    · simp

/-- **An unplayed cycle has nimber equal to the parity of its order.**
For a simple undirected cycle on $n\ge3$ vertices, with no selections at the start and last
move winning, the closed geodetic game has Sprague–Grundy value $n\bmod 2$.

Source: Antoine Dailly, Harmender Gahlawat and Zin Mar Myint, [*The Closed Geodetic Game: algorithms and strategies*](https://arxiv.org/abs/2409.20505v3), v3, August 4, 2026, §4, Theorem 14 (here standard simple cycles). -/
theorem cycle_nimber (n : ℕ) (hn : 3 ≤ n) : nimber (cycleGraph n) ∅ = n % 2 := by
  let _ : NeZero n := ⟨by omega⟩
  apply calc_mex
  · intro x _; rw [insert_empty_eq, cycle_singleton hn]; split_ifs <;> omega
  · intro k hk
    refine ⟨0, by simp [Legal], ?_⟩
    rw [insert_empty_eq, cycle_singleton hn]; split_ifs <;> omega

end MathlibExt.GameTheory.ClosedGeodetic
