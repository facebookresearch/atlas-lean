/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PathConsistency
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for path consistency of edge-weighted graphs

Concrete checks of every definition of `MathlibExt.Combinatorics.SimpleGraph.PathConsistency` on
the complete graph on three vertices with lengths $d_0$, which is $5$ on $\{0, 1\}$ and $1$ on
every other pair, so that $\{0, 1, 2\}$ is a violated triangle.
-/

@[expose] public section

open MathlibExt.Combinatorics.SimpleGraph.PathConsistency SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.PathConsistency

/-- Lengths on the unordered pairs of `Fin 3`: $5$ on $\{0, 1\}$ and $1$ on every other pair. -/
def d₀ : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 1 then 5 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm]⟩

/-- Rewards on the unordered pairs of `Fin 3`: $3$ on $\{0, 1\}$ and $1$ on every other pair. -/
def r₀ : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 1 then 3 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm]⟩

/-- The complete graph on `Fin 3`. -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤

/-- The path $0 - 2 - 1$ of the complete graph on `Fin 3`. -/
def p₀₂₁ : K3.Walk 0 1 :=
  .cons (by decide : K3.Adj 0 2) (.cons (by decide : K3.Adj 2 1) .nil)

/-- The edge $\{0, 1\}$ as a walk of the complete graph on `Fin 3`. -/
def p₀₁ : K3.Walk 0 1 :=
  .cons (by decide : K3.Adj 0 1) .nil

theorem p₀₂₁_isPath : p₀₂₁.IsPath := by
  rw [Walk.isPath_def]
  decide

theorem d₀_nonneg (e : Sym2 (Fin 3)) : 0 ≤ d₀ e := by
  induction e using Sym2.ind with
  | mk a b => simp only [d₀, Sym2.lift_mk]; split_ifs <;> norm_num

theorem walkLength_cons' {V : Type*} {G : SimpleGraph V} (d : Sym2 V → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkLength d (Walk.cons h p) = d s(u, v) + walkLength d p := by
  simp [walkLength]

theorem walkLength_nonneg' {V : Type*} {G : _root_.SimpleGraph V} {d : Sym2 V → ℝ}
    (hd : ∀ e, 0 ≤ d e) {u v : V} (p : G.Walk u v) : 0 ≤ walkLength d p := by
  induction p with
  | nil => simp [walkLength]
  | @cons x y z h p ih =>
    simp only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons] at ih ⊢
    linarith [hd s(x, y)]

/-! ### `walkLength` -/

/-- The path $0 - 2 - 1$ has weighted length $1 + 1 = 2$. -/
example : walkLength d₀ p₀₂₁ = 2 := by
  simp only [walkLength, p₀₂₁, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk]
  norm_num

/-- The edge $\{0, 1\}$ has weighted length $5$. -/
example : walkLength d₀ p₀₁ = 5 := by
  simp only [walkLength, p₀₁, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk]
  norm_num

/-! ### `IsConsistentEdge` -/

/-- The edge $\{0, 1\}$ of length $5$ is not $2$-consistent: the path $0 - 2 - 1$ has length
$2$. -/
example : ¬ IsConsistentEdge K3 d₀ 2 0 1 := by
  intro h
  have := h p₀₂₁ p₀₂₁_isPath (by decide)
  simp only [walkLength, p₀₂₁, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk] at this
  norm_num at this

/-- Every edge is $1$-consistent: the only path with at most one edge is the edge itself. -/
example : IsConsistentEdge K3 d₀ 1 0 1 := by
  suffices h : ∀ u v (p : K3.Walk u v), u ≠ v → p.length ≤ 1 → d₀ s(u, v) ≤ walkLength d₀ p from
    fun p _ hk => h 0 1 p (by decide) hk
  intro u v p huv hk
  cases p with
  | nil => exact absurd rfl huv
  | cons h q =>
    cases q with
    | nil => simp [walkLength]
    | cons h' q' =>
      simp only [Walk.length_cons] at hk
      omega

/-- The edge $\{0, 2\}$ of length $1$ is $2$-consistent in the complete graph. -/
example : IsConsistentEdge K3 d₀ 2 0 2 := by
  suffices h : ∀ u v (p : K3.Walk u v), u ≠ v → d₀ s(u, v) = 1 → d₀ s(u, v) ≤ walkLength d₀ p from
    fun p _ _ => h 0 2 p (by decide) (by simp [d₀])
  intro u v p huv h1
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ x _ h q =>
    rw [h1, walkLength_cons']
    have hx : 1 ≤ d₀ s(u, x) := by
      simp only [d₀, Sym2.lift_mk]
      split_ifs <;> norm_num
    linarith [walkLength_nonneg' d₀_nonneg q]

/-! ### `IsPathConsistent` -/

/-- The complete graph with lengths $d_0$ is not $2$-consistent. -/
example : ¬ IsPathConsistent K3 d₀ 2 := by
  intro h
  have := h (by decide : K3.Adj 0 1) p₀₂₁ p₀₂₁_isPath (by decide)
  simp only [walkLength, p₀₂₁, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk] at this
  norm_num at this

/-- The path graph $0 - 2 - 1$. -/
def P3 : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 2), s(2, 1)}

theorem P3_adj {u v : Fin 3} (h : P3.Adj u v) : d₀ s(u, v) = 1 := by
  rw [P3, fromEdgeSet_adj] at h
  obtain ⟨h, -⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [d₀]

/-- The path graph $0 - 2 - 1$ with lengths $d_0$ is $k$-consistent for every $k$: its edges have
length $1$ and every path between distinct vertices starts with an edge. -/
example (k : ℕ) : IsPathConsistent P3 d₀ k := by
  intro u v huv p _ _
  cases p with
  | nil => exact absurd huv P3.irrefl
  | @cons _ x _ h q =>
    rw [walkLength_cons', P3_adj huv, P3_adj h]
    linarith [walkLength_nonneg' d₀_nonneg q]

/-- With lengths $5$ on $\{0, 1\}$, the complete graph is $1$-consistent. -/
example : IsPathConsistent K3 d₀ 1 := by
  intro u v huv p _ hk
  cases p with
  | nil => exact absurd huv K3.irrefl
  | cons h q =>
    cases q with
    | nil => simp [walkLength]
    | cons h' q' =>
      simp only [Walk.length_cons] at hk
      omega

/-! ### `IsConsistentEdgeSet` and `IsMaxRewardConsistent` -/

/-- The edge set $\{\{0, 1\}, \{0, 2\}\}$. -/
def T₁ : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}

/-- The edge set $\{\{0, 2\}, \{2, 1\}\}$. -/
def T₂ : Finset (Sym2 (Fin 3)) := {s(0, 2), s(2, 1)}

/-- The edge set of the whole triangle. -/
def T₃ : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2), s(2, 1)}

theorem T₁_consistent : IsConsistentEdgeSet K3 d₀ 2 T₁ := by
  refine ⟨?_, isPathConsistent_two_iff.mpr fun u v w huv huw hwv => ?_⟩
  · intro e he
    simp only [T₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> simp
  · simp only [T₁, fromEdgeSet_adj, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff] at huv huw hwv
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

theorem T₂_consistent : IsConsistentEdgeSet K3 d₀ 2 T₂ := by
  refine ⟨?_, isPathConsistent_two_iff.mpr fun u v w huv huw hwv => ?_⟩
  · intro e he
    simp only [T₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> simp
  · simp only [T₂, fromEdgeSet_adj, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff] at huv huw hwv
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

theorem T₃_not_consistent : ¬ IsConsistentEdgeSet K3 d₀ 2 T₃ := by
  rintro ⟨-, h⟩
  have a01 : (fromEdgeSet (T₃ : Set (Sym2 (Fin 3)))).Adj 0 1 := by
    simp [T₃, fromEdgeSet_adj]
  have a02 : (fromEdgeSet (T₃ : Set (Sym2 (Fin 3)))).Adj 0 2 := by
    simp [T₃, fromEdgeSet_adj]
  have a21 : (fromEdgeSet (T₃ : Set (Sym2 (Fin 3)))).Adj 2 1 := by
    simp [T₃, fromEdgeSet_adj]
  have hp : (Walk.cons a02 (Walk.cons a21 Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp
  have := h a01 _ hp (by simp)
  simp only [walkLength, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, d₀, Sym2.lift_mk] at this
  norm_num at this

/-- The edge set $T_2$ is $2$-consistent in the complete graph. -/
example : IsConsistentEdgeSet K3 d₀ 2 T₂ := T₂_consistent

/-- The whole triangle is not a $2$-consistent edge set. -/
example : ¬ IsConsistentEdgeSet K3 d₀ 2 T₃ := T₃_not_consistent

/-- A set containing a non-edge is not a consistent edge set, even when its graph is consistent. -/
example : ¬ IsConsistentEdgeSet (⊥ : SimpleGraph (Fin 3)) d₀ 2 {s(0, 2)} := by
  rintro ⟨h, -⟩
  have := h (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  simp at this

theorem edgeFinset_K3 : K3.edgeFinset = T₃ := by
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [mem_edgeFinset, mem_edgeSet, top_adj, T₃, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> simp

theorem sum_r₀_le_four (T : Finset (Sym2 (Fin 3))) (hT : IsConsistentEdgeSet K3 d₀ 2 T) :
    ∑ e ∈ T, r₀ e ≤ 4 := by
  have hsub : T ⊆ T₃ := by
    intro e he
    rw [← edgeFinset_K3, mem_edgeFinset]
    exact hT.1 (Finset.mem_coe.mpr he)
  have hne : T ≠ T₃ := fun h => T₃_not_consistent (h ▸ hT)
  obtain ⟨e, he3, heT⟩ : ∃ e ∈ T₃, e ∉ T := by
    by_contra hall
    push Not at hall
    exact hne (Finset.Subset.antisymm hsub hall)
  have hsum : ∑ e ∈ T₃, r₀ e = 5 := by
    simp only [T₃, r₀]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
    norm_num
  have hge : 1 ≤ ∑ x ∈ T₃ \ T, r₀ x := by
    have h1 : 1 ≤ r₀ e := by
      induction e using Sym2.ind with
      | mk a b => simp only [r₀, Sym2.lift_mk]; split_ifs <;> norm_num
    refine h1.trans (Finset.single_le_sum (f := r₀) (fun x _ => ?_)
      (Finset.mem_sdiff.mpr ⟨he3, heT⟩))
    induction x using Sym2.ind with
    | mk a b => simp only [r₀, Sym2.lift_mk]; split_ifs <;> norm_num
  have := Finset.sum_sdiff hsub (f := r₀)
  linarith

theorem sum_r₀_T₁ : ∑ e ∈ T₁, r₀ e = 4 := by
  simp only [T₁, r₀]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  norm_num

theorem sum_r₀_T₂ : ∑ e ∈ T₂, r₀ e = 2 := by
  simp only [T₂, r₀]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  norm_num

/-- With reward $3$ on $\{0, 1\}$, the edge set $T_1$ of reward $4$ is optimal. -/
example : IsMaxRewardConsistent K3 d₀ r₀ 2 T₁ :=
  ⟨T₁_consistent, fun T hT => sum_r₀_T₁ ▸ sum_r₀_le_four T hT⟩

/-- The consistent edge set $T_2$ of reward $2$ is not optimal for the same rewards. -/
example : ¬ IsMaxRewardConsistent K3 d₀ r₀ 2 T₂ := by
  rintro ⟨-, h⟩
  have := h T₁ T₁_consistent
  rw [sum_r₀_T₁, sum_r₀_T₂] at this
  norm_num at this

/-! ### `IsViolatedTriangle` -/

/-- The triangle $\{0, 1, 2\}$ is violated: $d_0(\{0, 2\}) + d_0(\{2, 1\}) = 2 < 5$. -/
example : IsViolatedTriangle K3 d₀ {0, 1, 2} :=
  ⟨0, 1, 2, rfl, by decide, by decide, by decide, by simp [d₀]; norm_num⟩

/-- With all lengths equal to $1$, no triangle is violated. -/
example : ¬ IsViolatedTriangle K3 (fun _ => 1) {0, 1, 2} := by
  rintro ⟨u, v, w, -, -, -, -, h⟩
  norm_num at h

/-- Lengths on the unordered pairs of `Fin 3`: $2$ on $\{0, 1\}$ and $1$ on every other pair. -/
def d₂ : Sym2 (Fin 3) → ℝ :=
  Sym2.lift ⟨fun a b => if a.val + b.val = 1 then 2 else 1, fun a b => by
    dsimp only
    rw [Nat.add_comm]⟩

/-- Equality in the triangle inequality is no violation: with lengths $2, 1, 1$ the triangle
satisfies $d(\{0, 2\}) + d(\{2, 1\}) = d(\{0, 1\})$ and is not violated. -/
example : ¬ IsViolatedTriangle K3 d₂ {0, 1, 2} := by
  rintro ⟨u, v, w, -, huv, huw, hwv, h⟩
  have := K3.ne_of_adj huv
  have := K3.ne_of_adj huw
  have := K3.ne_of_adj hwv
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [d₂] <;> norm_num at h

/-- The path graph $0 - 2 - 1$ has no violated triangle. -/
example : ¬ IsViolatedTriangle P3 d₀ {0, 1, 2} := by
  rintro ⟨u, v, w, -, huv, huw, hwv, -⟩
  simp only [P3, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff] at huv huw hwv
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- A set of two vertices is not a violated triangle. -/
example : ¬ IsViolatedTriangle K3 d₀ {0, 1} := by
  rintro ⟨u, v, w, h, huv, huw, hwv, -⟩
  have hu : u ∈ ({0, 1} : Finset (Fin 3)) := by rw [h]; simp
  have hv : v ∈ ({0, 1} : Finset (Fin 3)) := by rw [h]; simp
  have hw : w ∈ ({0, 1} : Finset (Fin 3)) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp_all

/-! ### `apexJoin` and `apexWeight` -/

/-- Two old vertices are adjacent in the apex join when they are adjacent in the graph. -/
example : (apexJoin (⊤ : SimpleGraph (Fin 2))).Adj (some 0) (some 1) := by
  change (⊤ : SimpleGraph (Fin 2)).Adj 0 1
  decide

/-- Two old vertices that are not adjacent in the graph are not adjacent in the apex join. -/
example : ¬ (apexJoin (⊥ : SimpleGraph (Fin 2))).Adj (some 0) (some 1) := by
  change ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1
  simp

/-- The new vertex is adjacent to every old vertex, even in the apex join of the empty graph. -/
example : (apexJoin (⊥ : SimpleGraph (Fin 2))).Adj none (some 1) ∧
    (apexJoin (⊥ : SimpleGraph (Fin 2))).Adj (some 0) none :=
  ⟨trivial, trivial⟩

/-- The new vertex is not adjacent to itself, and an old vertex is not adjacent to itself. -/
example : ¬ (apexJoin (⊤ : SimpleGraph (Fin 2))).Adj none none ∧
    ¬ (apexJoin (⊤ : SimpleGraph (Fin 2))).Adj (some 0) (some 0) := by
  refine ⟨id, ?_⟩
  change ¬ (⊤ : SimpleGraph (Fin 2)).Adj 0 0
  simp

/-- The apex weight is $c$ on old pairs, a diagonal pair included, and $1$ on new pairs in either
order. -/
example : apexWeight 3 s(some (0 : Fin 2), some 1) = 3 ∧
    apexWeight 7 s(some (0 : Fin 2), some 0) = 7 ∧
    apexWeight 7 s(none, some (1 : Fin 2)) = 1 ∧ apexWeight 7 s(some (1 : Fin 2), none) = 1 := by
  simp [apexWeight]

end MathlibExtTest.Combinatorics.SimpleGraph.PathConsistency
