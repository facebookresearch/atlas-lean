/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A transient hyperbolic graph without transient subtrees

A dyadic graph with restricted depths at designated columns gives a bounded-degree
counterexample to Benjamini's question on transient subtrees of hyperbolic graphs.
Ascending to a common level gives a distance estimate that implies the four-point
inequality. Transport along parallel routes has bounded energy. In any subtree, the
paths to a separating column give finitely supported functions of arbitrarily
small Dirichlet energy. These bounds control the weighted sums over closed walks.

## References

* I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture notes), Open problem 1.62.
* J. Carmesin, B. Federici and A. Georgakopoulos, A Liouville hyperbolic souvlaki,
  Electron. J. Probab. 22 (2017), no. 36, 1–19, arXiv:1603.06712, Theorem 6.1.


## Attribution
UnsolvedMath record UM-10000008 (`AMR-099-0008`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open scoped ENNReal Topology

@[expose] public section

namespace MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008Wanted

/-- The degree of `v`: the cardinality of its neighbour set (finite for bounded-degree graphs). -/
noncomputable def vertexDegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- The weighted return sum of `G` at `o` after `n` steps: the sum over closed walks of length `n`
at `o` of `∏ 1 / deg` over the vertices the walk leaves, where `deg` is the `ncard` of the
neighbour set (`0` for an infinite one) and `0⁻¹ = ∞` in `ENNReal`. It is the `n`-step return
probability of simple random walk when every vertex has finitely many neighbours and at least one;
otherwise it need not be: at the centre of an infinite star the two-step value is `∞`, and at an
isolated vertex the value is `1` at `n = 0` and `0` afterwards. -/
noncomputable def returnProb {V : Type*} (G : SimpleGraph V) (o : V) (n : ℕ) : ENNReal :=
  ∑' w : {w : G.Walk o o // w.length = n},
    (w.1.support.dropLast.map fun v => ((vertexDegree G v : ENNReal))⁻¹).prod

/-- `G` is infinite and, at some vertex `o`, the weighted return sums have a finite total,
`∑ₙ returnProb G o n ≠ ⊤`. When every vertex has finitely many neighbours and at least one, this
total is the expected number of visits of simple random walk from `o` to `o`, time `0` included, so
the predicate says that the walk started at `o` is transient. Without that condition the reading
fails: the infinite graph with no edges satisfies the definition (its total is `1`). Finite graphs
are excluded: on a one-vertex graph the walk sum would count no returns after time `0`, although
the walk never leaves its vertex. -/
def IsTransient {V : Type*} (G : SimpleGraph V) : Prop :=
  Infinite V ∧ ∃ o : V, ∑' n, returnProb G o n ≠ ⊤

/-- `G` has bounded degree. -/
def HasBoundedDegree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : ℕ, ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ D

/-- The Gromov product `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2` for the graph metric. -/
noncomputable def gromovProduct {V : Type*} (G : SimpleGraph V) (x y w : V) : ℝ :=
  ((G.dist x w : ℝ) + G.dist y w - G.dist x y) / 2

/-- `G` is Gromov hyperbolic (four-point condition for the graph metric). -/
def IsGromovHyperbolic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℝ, ∀ x y z w : V,
    min (gromovProduct G x y w) (gromovProduct G y z w) - δ ≤ gromovProduct G x z w

/-- **Benjamini's question on transient subtrees, bounded-degree version.**

The statement that every connected simple graph $G$ (on a vertex set of any cardinality) of bounded
degree that is Gromov hyperbolic for its graph distance (some $\delta$ with $(x \mid z)_w \ge
\min\{(x \mid y)_w, (y \mid z)_w\} - \delta$ for all vertices, where $(x \mid y)_w = \tfrac12(d(x,
w) + d(y, w) - d(x, y))$) and transient (infinite, with $\sum_n p_n(o, o) < \infty$ for some vertex
$o$, $p_n(o, o)$ the sum over closed walks of length $n$ at $o$ of the products of $1/\deg$ over the
vertices left) has a subgraph that is a tree and is itself transient for its own degrees. Stated
here as a proposition; its resolution: [A transient hyperbolic graph without transient
subtrees](transient-hyperbolic-has-transient-subtr-2.md).

Benjamini asks the question without the degree bound, as stated by Carmesin, Federici and
Georgakopoulos: “it is natural to ask for conditions on a transient graph that would imply a
transient subtree. In this spirit, Benjamini [4, Open Problem 1.62] asks whether hyperbolicity is
such a condition.” (2017, §1, p. 1). Their counterexample (Theorem 6.1) has bounded degree, so it
answers both versions negatively.

Source: I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture notes), Open problem 1.62,
as stated in J. Carmesin, B. Federici and A. Georgakopoulos (2017), §1, p. 1.

Source: J. Carmesin, B. Federici and A. Georgakopoulos, “A Liouville hyperbolic souvlaki”,
Electron. J. Probab. 22 (2017), no. 36, doi:10.1214/17-EJP44: §1, p. 1 (Benjamini's question) and
Theorem 6.1 (the negative answer). -/
def transientHyperbolicHasTransientSubtree : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → HasBoundedDegree G → IsGromovHyperbolic G →
    IsTransient G → ∃ H : G.Subgraph, H.coe.IsTree ∧ IsTransient H.coe

-- At level n, the horizontal coordinate is measured in units of 2⁻ⁿ.
-- Each vertical parent merges four branch labels and two horizontal positions.
private structure GridVertex (cap : ℕ → ℕ) where
  level : ℕ
  column : ℕ
  branch : ℕ
  branch_lt : branch < 4 ^ level
  level_le : level ≤ cap (column / 2 ^ level)

namespace GridVertex

variable {cap : ℕ → ℕ}

private lemma ext_coord {u v : GridVertex cap} (hl : u.level = v.level)
    (hx : u.column = v.column) (hb : u.branch = v.branch) : u = v := by
  cases u
  cases v
  simp_all

private def rootLine (cap : ℕ → ℕ) (x : ℕ) : GridVertex cap :=
  ⟨0, x, 0, by decide, Nat.zero_le _⟩

private def base (v : GridVertex cap) : ℕ := v.column / 2 ^ v.level

private lemma branch_quot_lt (v : GridVertex cap) {k : ℕ} (hk : k ≤ v.level) :
    v.branch / 4 ^ (v.level - k) < 4 ^ k := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  rw [← pow_add, Nat.add_sub_of_le hk]
  exact v.branch_lt

private def ancestor (v : GridVertex cap) (k : ℕ) : GridVertex cap :=
  if hk : k ≤ v.level then
    ⟨k, v.column / 2 ^ (v.level - k), v.branch / 4 ^ (v.level - k),
      branch_quot_lt v hk, by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.sub_add_cancel hk]
        exact hk.trans v.level_le⟩
  else v

private lemma ancestor_level (v : GridVertex cap) {k : ℕ} (hk : k ≤ v.level) :
    (v.ancestor k).level = k := by
  simp [ancestor, hk]

private lemma ancestor_column (v : GridVertex cap) {k : ℕ} (hk : k ≤ v.level) :
    (v.ancestor k).column = v.column / 2 ^ (v.level - k) := by
  simp [ancestor, hk]

private lemma ancestor_branch (v : GridVertex cap) {k : ℕ} (hk : k ≤ v.level) :
    (v.ancestor k).branch = v.branch / 4 ^ (v.level - k) := by
  simp [ancestor, hk]

private lemma ancestor_self (v : GridVertex cap) : v.ancestor v.level = v := by
  apply ext_coord
  · exact ancestor_level v le_rfl
  · simp [ancestor_column]
  · simp [ancestor_branch]

private lemma ancestor_ancestor (v : GridVertex cap) {j k : ℕ}
    (hj : j ≤ k) (hk : k ≤ v.level) : (v.ancestor k).ancestor j = v.ancestor j := by
  have h : j ≤ (v.ancestor k).level := by simpa [ancestor_level v hk]
  have hs : v.level - k + (k - j) = v.level - j := by omega
  apply ext_coord
  · rw [ancestor_level _ h, ancestor_level _ (hj.trans hk)]
  · rw [ancestor_column _ h, ancestor_column _ hk, ancestor_column _ (hj.trans hk),
      ancestor_level _ hk, Nat.div_div_eq_div_mul, ← pow_add, hs]
  · rw [ancestor_branch _ h, ancestor_branch _ hk, ancestor_branch _ (hj.trans hk),
      ancestor_level _ hk, Nat.div_div_eq_div_mul, ← pow_add, hs]

private lemma ancestor_zero (v : GridVertex cap) : v.ancestor 0 = rootLine cap v.base := by
  apply ext_coord
  · exact ancestor_level v (Nat.zero_le _)
  · simp [ancestor_column, rootLine, base]
  · simpa [ancestor_branch, rootLine] using
      (Nat.div_eq_of_lt v.branch_lt : v.branch / 4 ^ v.level = 0)

private def Up (u v : GridVertex cap) : Prop :=
  u.level + 1 = v.level ∧ v.column / 2 = u.column ∧ v.branch / 4 = u.branch

private lemma up_ancestor {u v : GridVertex cap} (h : Up u v) :
    v.ancestor u.level = u := by
  obtain ⟨hl, hx, hb⟩ := h
  have hk : u.level ≤ v.level := by omega
  have hd : v.level - u.level = 1 := by omega
  exact ext_coord (ancestor_level _ hk) (by simpa [ancestor_column _ hk, hd] using hx)
    (by simpa [ancestor_branch _ hk, hd] using hb)

private lemma up_of_ancestor (v : GridVertex cap) {k : ℕ} (hk : k + 1 ≤ v.level) :
    Up (v.ancestor k) (v.ancestor (k + 1)) := by
  have h : k ≤ v.level := by omega
  have hd : v.level - (k + 1) + 1 = v.level - k := by omega
  refine ⟨by rw [ancestor_level _ h, ancestor_level _ hk], ?_, ?_⟩
  · rw [ancestor_column _ hk, ancestor_column _ h, Nat.div_div_eq_div_mul,
      ← pow_succ, hd]
  · rw [ancestor_branch _ hk, ancestor_branch _ h, Nat.div_div_eq_div_mul,
      ← pow_succ, hd]

private def gap (a b : ℕ) : ℕ := max a b - min a b

private lemma gap_comm (a b : ℕ) : gap a b = gap b a := by
  simp [gap, max_comm, min_comm]

private lemma gap_triangle (a b c : ℕ) : gap a c ≤ gap a b + gap b c := by
  unfold gap
  omega

private lemma gap_half (a b : ℕ) : gap (a / 2) (b / 2) ≤ (gap a b + 1) / 2 := by
  unfold gap
  omega

private def Along (u v : GridVertex cap) : Prop :=
  u.level = v.level ∧ u.branch = v.branch ∧
    ∀ i, min u.column v.column ≤ i → i ≤ max u.column v.column →
      u.level ≤ cap (i / 2 ^ u.level)

private lemma along_refl (u : GridVertex cap) : Along u u := by
  refine ⟨rfl, rfl, fun i h₁ h₂ ↦ ?_⟩
  have : i = u.column := by omega
  simpa [this] using u.level_le

private lemma along_symm {u v : GridVertex cap} (h : Along u v) : Along v u := by
  obtain ⟨hl, hb, h⟩ := h
  exact ⟨hl.symm, hb.symm, by simpa [← hl, min_comm, max_comm] using h⟩

private lemma along_trans {u v w : GridVertex cap} (h : Along u v) (h' : Along v w) :
    Along u w := by
  obtain ⟨hl, hb, huv⟩ := h
  obtain ⟨hl', hb', hvw⟩ := h'
  refine ⟨hl.trans hl', hb.trans hb', fun i h₁ h₂ ↦ ?_⟩
  by_cases hi : min u.column v.column ≤ i ∧ i ≤ max u.column v.column
  · exact huv i hi.1 hi.2
  · rw [hl]
    exact hvw i (by omega) (by omega)

private lemma along_of_gap_le_one {u v : GridVertex cap} (hl : u.level = v.level)
    (hb : u.branch = v.branch) (hx : gap u.column v.column ≤ 1) : Along u v := by
  refine ⟨hl, hb, fun i h₁ h₂ ↦ ?_⟩
  have hi : i = u.column ∨ i = v.column := by unfold gap at hx; omega
  rcases hi with rfl | rfl
  · exact u.level_le
  · simpa [hl] using v.level_le

private def graph (cap : ℕ → ℕ) : SimpleGraph (GridVertex cap) where
  Adj u v := Up u v ∨ Up v u ∨
    (u.level = v.level ∧ u.branch = v.branch ∧ gap u.column v.column = 1)
  symm := ⟨by
    intro u v h
    rcases h with h | h | ⟨hl, hb, hc⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hl.symm, hb.symm, gap_comm _ _ ▸ hc⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h | ⟨_, _, h⟩
    · exact Nat.succ_ne_self _ h.1
    · exact Nat.succ_ne_self _ h.1
    · simp [gap] at h⟩

private lemma adjacent_up {u v : GridVertex cap} (h : Up u v) : (graph cap).Adj u v := Or.inl h

private lemma adjacent_along {u v : GridVertex cap}
    (h : u.level = v.level) (hb : u.branch = v.branch) (hx : gap u.column v.column = 1) :
    (graph cap).Adj u v :=
  Or.inr (Or.inr ⟨h, hb, hx⟩)

private lemma along_lower {u v : GridVertex cap} (h : Along u v)
    {k : ℕ} (hk : k + 1 = u.level) : Along (u.ancestor k) (v.ancestor k) := by
  have hu : k ≤ u.level := by omega
  have hh := h.1
  have hv : k ≤ v.level := by omega
  have hdu : u.level - k = 1 := by omega
  have hdv : v.level - k = 1 := by omega
  rw [Along, ancestor_level _ hu, ancestor_level _ hv, ancestor_branch _ hu,
    ancestor_branch _ hv, ancestor_column _ hu, ancestor_column _ hv, hdu, hdv, pow_one, pow_one]
  refine ⟨rfl, congrArg (· / 4) h.2.1, fun i h₁ h₂ ↦ ?_⟩
  let j := max (2 * i) (min u.column v.column)
  have hj₁ : min u.column v.column ≤ j := le_max_right _ _
  have hj₂ : j ≤ max u.column v.column := by dsimp [j]; omega
  have hji : j / 2 = i := by dsimp [j]; omega
  have hcap := h.2.2 j hj₁ hj₂
  rw [← hk, pow_succ', ← Nat.div_div_eq_div_mul, hji] at hcap
  exact (Nat.le_succ _).trans hcap

private lemma along_ancestor {u v : GridVertex cap} (h : Along u v) {k : ℕ}
    (hk : k ≤ u.level) : Along (u.ancestor k) (v.ancestor k) := by
  induction hd : u.level - k generalizing k with
  | zero =>
    have hu : k = u.level := by omega
    have hv : k = v.level := hu.trans h.1
    have h₁ : u.ancestor k = u := by rw [hu, ancestor_self]
    have h₂ : v.ancestor k = v := by rw [hv, ancestor_self]
    rwa [h₁, h₂]
  | succ d ih =>
    have hu : k + 1 ≤ u.level := by omega
    have hv : k + 1 ≤ v.level := by have := h.1; omega
    have H := ih hu (by omega)
    have hl : k + 1 = (u.ancestor (k + 1)).level := (ancestor_level _ hu).symm
    simpa only [ancestor_ancestor _ (Nat.le_succ k) hu,
      ancestor_ancestor _ (Nat.le_succ k) hv] using along_lower H hl

private lemma walk_ancestor (v : GridVertex cap) {k : ℕ} (hk : k ≤ v.level) :
    ∃ p : (graph cap).Walk (v.ancestor k) v, p.length = v.level - k := by
  induction hd : v.level - k generalizing k with
  | zero =>
    have h : k = v.level := by omega
    subst k
    rw [ancestor_self]
    exact ⟨.nil, by simp⟩
  | succ d ih =>
    have h : k + 1 ≤ v.level := by omega
    obtain ⟨p, hp⟩ := ih h (by omega)
    exact ⟨.cons (adjacent_up (up_of_ancestor v h)) p, by
      rw [SimpleGraph.Walk.length_cons, hp]⟩

private lemma walk_along_right {u v : GridVertex cap} (h : Along u v)
    (hx : u.column ≤ v.column) :
    ∃ p : (graph cap).Walk u v, p.length = v.column - u.column := by
  induction hd : v.column - u.column generalizing u with
  | zero =>
    have he : u = v := ext_coord h.1 (by omega) h.2.1
    subst v
    exact ⟨.nil, by simp⟩
  | succ d ih =>
    have h₁ : min u.column v.column ≤ u.column + 1 := by omega
    have h₂ : u.column + 1 ≤ max u.column v.column := by omega
    let a : GridVertex cap := ⟨u.level, u.column + 1, u.branch, u.branch_lt,
      h.2.2 _ h₁ h₂⟩
    have ha : a.column = u.column + 1 := rfl
    have hadj : (graph cap).Adj u a := adjacent_along rfl rfl (by unfold gap; omega)
    have hav : Along a v := by
      refine ⟨h.1, h.2.1, fun i hi₁ hi₂ ↦ h.2.2 i ?_ ?_⟩ <;> omega
    obtain ⟨p, hp⟩ := ih hav (by omega) (by omega)
    exact ⟨.cons hadj p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

private lemma walk_along {u v : GridVertex cap} (h : Along u v) :
    ∃ p : (graph cap).Walk u v, p.length = gap u.column v.column := by
  rcases le_total u.column v.column with hx | hx
  · simpa [gap, max_eq_right hx, min_eq_left hx] using walk_along_right h hx
  · obtain ⟨p, hp⟩ := walk_along_right (along_symm h) hx
    exact ⟨p.reverse, by simpa [gap, max_eq_left hx, min_eq_right hx] using hp⟩

private lemma walk_arch {u v : GridVertex cap} {k : ℕ} (hu : k ≤ u.level) (hv : k ≤ v.level)
    (h : Along (u.ancestor k) (v.ancestor k)) :
    ∃ p : (graph cap).Walk u v,
      p.length = (u.level - k) + (v.level - k) +
        gap (u.ancestor k).column (v.ancestor k).column := by
  obtain ⟨p, hp⟩ := walk_ancestor u hu
  obtain ⟨q, hq⟩ := walk_along h
  obtain ⟨r, hr⟩ := walk_ancestor v hv
  exact ⟨p.reverse.append (q.append r), by
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp, hq, hr]
    omega⟩

private lemma connected (cap : ℕ → ℕ) : (graph cap).Connected := by
  have : Nonempty (GridVertex cap) := ⟨rootLine cap 0⟩
  refine ⟨fun u v ↦ ?_⟩
  have h : Along (u.ancestor 0) (v.ancestor 0) := by
    simp only [ancestor_zero]
    exact ⟨rfl, rfl, fun _ _ _ ↦ Nat.zero_le _⟩
  obtain ⟨p, _⟩ := walk_arch (Nat.zero_le _) (Nat.zero_le _) h
  exact ⟨p⟩

private lemma dist_le_arch {u v : GridVertex cap} {k : ℕ} (hu : k ≤ u.level)
    (hv : k ≤ v.level) (h : Along (u.ancestor k) (v.ancestor k)) :
    (graph cap).dist u v ≤ (u.level - k) + (v.level - k) +
      gap (u.ancestor k).column (v.ancestor k).column := by
  obtain ⟨p, hp⟩ := walk_arch hu hv h
  exact hp ▸ SimpleGraph.dist_le p


private lemma gap_ancestor_lower {u v : GridVertex cap} {k : ℕ}
    (hu : k + 1 ≤ u.level) (hv : k + 1 ≤ v.level) :
    gap (u.ancestor k).column (v.ancestor k).column ≤
      (gap (u.ancestor (k + 1)).column (v.ancestor (k + 1)).column + 1) / 2 := by
  rw [← (up_of_ancestor _ hu).2.1, ← (up_of_ancestor _ hv).2.1]
  exact gap_half _ _

private lemma gap_ancestor_le {u v : GridVertex cap} {j k : ℕ} (h : j ≤ k)
    (hu : k ≤ u.level) (hv : k ≤ v.level) :
    gap (u.ancestor j).column (v.ancestor j).column ≤
      gap (u.ancestor k).column (v.ancestor k).column := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have H := gap_ancestor_lower hu hv
    exact (ih (by omega) (by omega)).trans (by omega)

private lemma up_project {u v : GridVertex cap} (h : Up u v) {k : ℕ} (hk : k ≤ u.level) :
    u.ancestor k = v.ancestor k := by
  have hv : u.level ≤ v.level := by have := h.1; omega
  rw [← ancestor_ancestor v hk hv, up_ancestor h]

private lemma arch_le_length {u v : GridVertex cap} (p : (graph cap).Walk u v) :
    ∃ k, k ≤ u.level ∧ k ≤ v.level ∧ Along (u.ancestor k) (v.ancestor k) ∧
      (u.level - k) + (v.level - k) + gap (u.ancestor k).column (v.ancestor k).column ≤
        p.length := by
  induction p with
  | nil =>
    exact ⟨_, le_rfl, le_rfl, along_refl _, by simp [gap]⟩
  | @cons u v w h p ih =>
    obtain ⟨k, hv, hw, hband, hlen⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    change Up u v ∨ Up v u ∨ _ at h
    rcases h with hu | hu | ⟨hl, hb, hx⟩
    · have hlevel := hu.1
      by_cases hk : k ≤ u.level
      · have he := up_project hu hk
        exact ⟨k, hk, hw, by rwa [he], by rw [he]; omega⟩
      · have he : k = u.level + 1 := by omega
        have hv' : u.level ≤ v.level := by omega
        have hw' : u.level ≤ w.level := by omega
        have hlower : u.level ≤ (v.ancestor k).level := by
          rw [ancestor_level _ hv]
          omega
        have hstep := gap_ancestor_lower (u := v) (v := w)
          (k := u.level) (by omega) (by omega)
        rw [← he, up_ancestor hu] at hstep
        have h' := along_ancestor hband hlower
        rw [ancestor_ancestor _ (by omega : u.level ≤ k) hv,
          ancestor_ancestor _ (by omega : u.level ≤ k) hw, up_ancestor hu] at h'
        exact ⟨u.level, le_rfl, hw', by simpa only [ancestor_self] using h', by
          rw [ancestor_self]
          omega⟩
    · have hlevel := hu.1
      have hk : k ≤ u.level := by omega
      have he := up_project hu hv
      exact ⟨k, hk, hw, by rwa [← he], by rw [← he]; omega⟩
    · have hk : k ≤ u.level := by omega
      have h' := along_ancestor (along_of_gap_le_one hl hb hx.le) hk
      have hgap := gap_ancestor_le (u := u) (v := v) hk le_rfl (by omega)
      have hv' : v.ancestor u.level = v := by rw [hl, ancestor_self]
      simp only [ancestor_self, hv', hx] at hgap
      have hgap' := gap_triangle (u.ancestor k).column (v.ancestor k).column
        (w.ancestor k).column
      exact ⟨k, hk, hw, along_trans h' hband, by omega⟩

-- Every walk can be shortened to an ascent, a horizontal interval and a descent.
private lemma dist_eq_arch (u v : GridVertex cap) :
    ∃ k, k ≤ u.level ∧ k ≤ v.level ∧ Along (u.ancestor k) (v.ancestor k) ∧
      (graph cap).dist u v = (u.level - k) + (v.level - k) +
        gap (u.ancestor k).column (v.ancestor k).column := by
  obtain ⟨p, hp⟩ := (connected cap).exists_walk_length_eq_dist u v
  obtain ⟨k, hu, hv, ha, h⟩ := arch_le_length p
  rw [hp] at h
  exact ⟨k, hu, hv, ha, le_antisymm (dist_le_arch hu hv ha) h⟩

private lemma shortest_arch_gap {u v : GridVertex cap} {k : ℕ} (hk : 0 < k)
    (hu : k ≤ u.level) (hv : k ≤ v.level)
    (ha : Along (u.ancestor k) (v.ancestor k))
    (hd : (graph cap).dist u v = (u.level - k) + (v.level - k) +
      gap (u.ancestor k).column (v.ancestor k).column) :
    gap (u.ancestor k).column (v.ancestor k).column ≤ 5 := by
  have hstep : k - 1 + 1 = k := by omega
  have hgap := gap_ancestor_lower (u := u) (v := v) (k := k - 1)
    (by omega) (by omega)
  rw [hstep] at hgap
  have hl := along_ancestor ha (k := k - 1) (by rw [ancestor_level _ hu]; omega)
  rw [ancestor_ancestor _ (Nat.sub_le ..) hu, ancestor_ancestor _ (Nat.sub_le ..) hv] at hl
  have hs := dist_le_arch (by omega) (by omega) hl
  omega

private def ShortArch (u v : GridVertex cap) (k : ℕ) : Prop :=
  k ≤ u.level ∧ k ≤ v.level ∧ Along (u.ancestor k) (v.ancestor k) ∧
    gap (u.ancestor k).column (v.ancestor k).column ≤ 1

open scoped Classical in
private noncomputable def mergeLevel (u v : GridVertex cap) : ℕ :=
  ((Finset.range (min u.level v.level + 1)).filter (ShortArch u v)).sup id

private lemma shortArch_of_mergeLevel_pos {u v : GridVertex cap} (h : 0 < mergeLevel u v) :
    ShortArch u v (mergeLevel u v) := by
  classical
  unfold mergeLevel at h ⊢
  have hne : ((Finset.range (min u.level v.level + 1)).filter (ShortArch u v)).Nonempty := by
    by_contra! h'
    simp only [h', Finset.sup_empty, bot_eq_zero] at h
    exact (Nat.lt_irrefl 0) h
  obtain ⟨k, hk, hEq⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hEq]
  exact (Finset.mem_filter.mp hk).2

private lemma le_mergeLevel {u v : GridVertex cap} {k : ℕ} (h : ShortArch u v k) :
    k ≤ mergeLevel u v := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := h.1; have := h.2.1; omega), h⟩)

private lemma shortArch_symm {u v : GridVertex cap} {k : ℕ} (h : ShortArch u v k) :
    ShortArch v u k :=
  ⟨h.2.1, h.1, along_symm h.2.2.1, by rw [gap_comm]; exact h.2.2.2⟩

private lemma mergeLevel_comm (u v : GridVertex cap) : mergeLevel u v = mergeLevel v u := by
  unfold mergeLevel
  rw [min_comm]
  congr 1
  ext k
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨shortArch_symm, shortArch_symm⟩

private lemma shortArch_lower {u v : GridVertex cap} {j k : ℕ} (hj : j ≤ k)
    (h : ShortArch u v k) : ShortArch u v j := by
  obtain ⟨hu, hv, hband, hgap⟩ := h
  have hs := along_ancestor hband (k := j) (by rwa [ancestor_level _ hu])
  rw [ancestor_ancestor _ hj hu, ancestor_ancestor _ hj hv] at hs
  exact ⟨hj.trans hu, hj.trans hv, hs, (gap_ancestor_le hj hu hv).trans hgap⟩

private lemma shortArch_prev_of_along {u v : GridVertex cap} {k : ℕ}
    (hu : k + 1 ≤ u.level) (hv : k + 1 ≤ v.level)
    (h : Along (u.ancestor (k + 1)) (v.ancestor (k + 1)))
    (hd : gap (u.ancestor (k + 1)).column (v.ancestor (k + 1)).column ≤ 2) :
    ShortArch u v k := by
  have h' := along_lower h (ancestor_level _ hu).symm
  rw [ancestor_ancestor _ (Nat.le_succ _) hu, ancestor_ancestor _ (Nat.le_succ _) hv] at h'
  have hs := gap_ancestor_lower hu hv
  exact ⟨by omega, by omega, h', by omega⟩

private lemma mergeLevel_triangle (u v w : GridVertex cap) :
    min (mergeLevel u v) (mergeLevel v w) ≤ mergeLevel u w + 1 := by
  let k := min (mergeLevel u v) (mergeLevel v w)
  by_cases hk : k = 0
  · omega
  have h₁ : k ≤ mergeLevel u v := min_le_left ..
  have h₂ : k ≤ mergeLevel v w := min_le_right ..
  have hu := shortArch_lower h₁ (shortArch_of_mergeLevel_pos (by omega))
  have hw := shortArch_lower h₂ (shortArch_of_mergeLevel_pos (by omega))
  have hgap := gap_triangle (u.ancestor k).column (v.ancestor k).column (w.ancestor k).column
  have hgap' : gap (u.ancestor k).column (w.ancestor k).column ≤ 2 :=
    hgap.trans (Nat.add_le_add hu.2.2.2 hw.2.2.2)
  have ha := along_trans hu.2.2.1 hw.2.2.1
  have he : k - 1 + 1 = k := by omega
  have hs : ShortArch u w (k - 1) := by
    apply shortArch_prev_of_along <;> rw [he]
    · exact hu.1
    · exact hw.2.1
    · exact ha
    · exact hgap'
  have H := le_mergeLevel hs
  omega

private lemma base_gap_le {u v : GridVertex cap} {k : ℕ} (hu : k ≤ u.level)
    (hv : k ≤ v.level) :
    gap u.base v.base ≤ gap (u.ancestor k).column (v.ancestor k).column := by
  simpa [ancestor_zero, rootLine] using gap_ancestor_le (Nat.zero_le _) hu hv

private noncomputable def similarity (u v : GridVertex cap) : ℕ :=
  min u.base v.base + mergeLevel u v

private lemma similarity_comm (u v : GridVertex cap) : similarity u v = similarity v u := by
  simp [similarity, min_comm, mergeLevel_comm u v]

private lemma base_gap_of_mergeLevel_pos {u v : GridVertex cap} (h : 0 < mergeLevel u v) :
    gap u.base v.base ≤ 1 := by
  obtain ⟨hu, hv, _, hgap⟩ := shortArch_of_mergeLevel_pos h
  exact (base_gap_le hu hv).trans hgap

private lemma similarity_triangle (u v w : GridVertex cap) :
    min (similarity u v) (similarity v w) ≤ similarity u w + 2 := by
  have h := mergeLevel_triangle u v w
  unfold similarity
  by_cases h₁ : mergeLevel u v = 0
  · by_cases h₂ : mergeLevel v w = 0
    · omega
    · have hg := base_gap_of_mergeLevel_pos (show 0 < mergeLevel v w by omega)
      unfold gap at hg
      omega
  · have hg := base_gap_of_mergeLevel_pos (Nat.pos_of_ne_zero h₁)
    unfold gap at hg
    by_cases h₂ : mergeLevel v w = 0
    · omega
    · have hg' := base_gap_of_mergeLevel_pos (Nat.pos_of_ne_zero h₂)
      unfold gap at hg'
      omega

private lemma level_le_mergeLevel_add_three {u v : GridVertex cap} {k : ℕ}
    (hu : k ≤ u.level) (hv : k ≤ v.level) (ha : Along (u.ancestor k) (v.ancestor k))
    (hgap : gap (u.ancestor k).column (v.ancestor k).column ≤ 5) :
    k ≤ mergeLevel u v + 3 := by
  by_cases hk : k ≤ 3
  · omega
  have hstep (i : ℕ) (hi : i + 1 ≤ k) :
      gap (u.ancestor i).column (v.ancestor i).column ≤
        (gap (u.ancestor (i + 1)).column (v.ancestor (i + 1)).column + 1) / 2 :=
    gap_ancestor_lower (hi.trans hu) (hi.trans hv)
  have h₂ := hstep (k - 1) (by omega)
  have h₃ := hstep (k - 2) (by omega)
  have h₄ := hstep (k - 3) (by omega)
  rw [show k - 1 + 1 = k by omega] at h₂
  rw [show k - 2 + 1 = k - 1 by omega] at h₃
  rw [show k - 3 + 1 = k - 2 by omega] at h₄
  have hh : k - 3 ≤ (u.ancestor k).level := by rw [ancestor_level _ hu]; omega
  have h' := along_ancestor ha hh
  rw [ancestor_ancestor _ (Nat.sub_le ..) hu, ancestor_ancestor _ (Nat.sub_le ..) hv] at h'
  have hp := le_mergeLevel (u := u) (v := v) (k := k - 3)
    ⟨by omega, by omega, h', by omega⟩
  omega

private lemma dist_similarity (u v : GridVertex cap) :
    (graph cap).dist u v + 2 * similarity u v ≤ u.level + v.level + u.base + v.base + 1 ∧
    u.level + v.level + u.base + v.base ≤ (graph cap).dist u v + 2 * similarity u v + 6 := by
  unfold similarity
  constructor
  · by_cases h : mergeLevel u v = 0
    · have ha : Along (u.ancestor 0) (v.ancestor 0) := by
        simp only [ancestor_zero]
        exact ⟨rfl, rfl, fun _ _ _ ↦ Nat.zero_le _⟩
      have hs := dist_le_arch (Nat.zero_le _) (Nat.zero_le _) ha
      simp only [ancestor_zero, rootLine, Nat.sub_zero] at hs
      unfold gap at hs
      omega
    · obtain ⟨hu, hv, ha, hgap⟩ := shortArch_of_mergeLevel_pos (by omega : 0 < mergeLevel u v)
      have hs := dist_le_arch hu hv ha
      omega
  · obtain ⟨k, hu, hv, ha, hd⟩ := dist_eq_arch u v
    have hb := base_gap_le hu hv
    have hbase : u.base + v.base = 2 * min u.base v.base + gap u.base v.base := by
      unfold gap
      omega
    by_cases hk : k = 0
    · omega
    · have hgap := shortest_arch_gap (Nat.pos_of_ne_zero hk) hu hv ha hd
      have hlevel := level_le_mergeLevel_add_three hu hv ha hgap
      omega

private lemma similarity_four_point (u v w x : GridVertex cap) :
    min (similarity u v + similarity w x) (similarity u x + similarity v w) ≤
      similarity u w + similarity v x + 4 := by
  have huv := similarity_triangle u v w
  have hux := similarity_triangle u x w
  have hvu := similarity_triangle v u x
  have hvw := similarity_triangle v w x
  have hcomm := similarity_comm (cap := cap)
  rw [hcomm x w] at hux
  rw [hcomm v u] at hvu
  generalize similarity u v = a at *
  generalize similarity v w = b at *
  generalize similarity w x = c at *
  generalize similarity u x = d at *
  generalize similarity u w = e at *
  generalize similarity v x = f at *
  omega

private lemma hyperbolic (cap : ℕ → ℕ) : IsGromovHyperbolic (graph cap) := by
  refine ⟨12, fun x y z w ↦ ?_⟩
  have h := similarity_four_point x y z w
  have xy := dist_similarity x y
  have yz := dist_similarity y z
  have xz := dist_similarity x z
  have xw := dist_similarity x w
  have yw := dist_similarity y w
  have zw := dist_similarity z w
  have hdist : (graph cap).dist x z + (graph cap).dist y w ≤
      max ((graph cap).dist x y + (graph cap).dist z w)
        ((graph cap).dist x w + (graph cap).dist y z) + 22 := by omega
  unfold gromovProduct
  apply sub_le_iff_le_add.mpr
  rcases le_total ((graph cap).dist x y + (graph cap).dist z w)
      ((graph cap).dist x w + (graph cap).dist y z) with hle | hle
  · rw [max_eq_right hle] at hdist
    have hf := (show ((graph cap).dist x z : ℝ) + (graph cap).dist y w ≤
      (graph cap).dist x w + (graph cap).dist y z + 22 by exact_mod_cast hdist)
    exact (min_le_right _ _).trans (by linarith)
  · rw [max_eq_left hle] at hdist
    have hf := (show ((graph cap).dist x z : ℝ) + (graph cap).dist y w ≤
      (graph cap).dist x y + (graph cap).dist z w + 22 by exact_mod_cast hdist)
    exact (min_le_left _ _).trans (by linarith)


private lemma infinite (cap : ℕ → ℕ) : Infinite (GridVertex cap) :=
  Infinite.of_injective (rootLine cap) (fun _ _ h ↦ congrArg GridVertex.column h)

private def neighborCode (v : GridVertex cap) : Fin 3 × Fin 3 × Fin 4 :=
  (⟨v.level % 3, by omega⟩, ⟨v.column % 3, by omega⟩, ⟨v.branch % 4, by omega⟩)

private lemma neighborCode_injOn (u : GridVertex cap) :
    Set.InjOn neighborCode ((graph cap).neighborSet u) := by
  intro v hv w hw h
  have hl := congrArg (fun p : Fin 3 × Fin 3 × Fin 4 ↦ p.1.val) h
  have hx := congrArg (fun p : Fin 3 × Fin 3 × Fin 4 ↦ p.2.1.val) h
  have hb := congrArg (fun p : Fin 3 × Fin 3 × Fin 4 ↦ p.2.2.val) h
  change v.level % 3 = w.level % 3 at hl
  change v.column % 3 = w.column % 3 at hx
  change v.branch % 4 = w.branch % 4 at hb
  change Up u v ∨ Up v u ∨
    (u.level = v.level ∧ u.branch = v.branch ∧ gap u.column v.column = 1) at hv
  change Up u w ∨ Up w u ∨
    (u.level = w.level ∧ u.branch = w.branch ∧ gap u.column w.column = 1) at hw
  unfold Up gap at hv hw
  apply ext_coord <;> omega

private lemma boundedDegree (cap : ℕ → ℕ) : HasBoundedDegree (graph cap) := by
  refine ⟨36, fun v ↦ ?_⟩
  let S : Set (Fin 3 × Fin 3 × Fin 4) := Set.univ
  have hm : Set.MapsTo neighborCode ((graph cap).neighborSet v) S := fun _ _ ↦ trivial
  have hi := neighborCode_injOn v
  refine ⟨(Set.toFinite S).of_injOn hm hi, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn neighborCode hm hi (Set.toFinite S)).trans
    (by norm_num [S, Nat.card_eq_fintype_card])

private lemma base_adj {u v : GridVertex cap} (h : (graph cap).Adj u v) :
    gap u.base v.base ≤ 1 := by
  rcases h with h | h | ⟨hl, hb, hx⟩
  · have hh := h.1
    have hp := congrArg GridVertex.column (up_project h (Nat.zero_le _))
    simp only [ancestor_zero, rootLine] at hp
    simp [gap, hp]
  · have hp := congrArg GridVertex.column (up_project h (Nat.zero_le _))
    simp only [ancestor_zero, rootLine] at hp
    simp [gap, hp]
  · have hab := base_gap_le (u := u) (v := v) (k := u.level) le_rfl hl.le
    have hev : v.ancestor u.level = v := hl ▸ ancestor_self v
    simpa only [ancestor_self, hev, hx] using hab

end GridVertex


namespace WalkEnergy

open Filter Finset

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma degree_eq (x : V) : vertexDegree G x = G.degree x :=
  SimpleGraph.ncard_neighborSet G x

private noncomputable def transition (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ G.neighborFinset x, f y) / vertexDegree G x

open scoped Classical in
private noncomputable def delta (o x : V) : ℝ :=
  if x = o then 1 else 0

private noncomputable def evolve (o : V) : ℕ → V → ℝ
  | 0 => delta o
  | n + 1 => transition (G := G) (evolve o n)

private lemma evolve_nonneg (o : V) (n : ℕ) (x : V) :
    0 ≤ evolve (G := G) o n x := by
  induction n generalizing x with
  | zero =>
    unfold evolve delta
    split <;> norm_num
  | succ n ih =>
    exact div_nonneg (sum_nonneg fun _ _ ↦ ih _) (Nat.cast_nonneg _)

omit [G.LocallyFinite] in
private def consEquiv (x o : V) (n : ℕ) :
    (Σ y : G.neighborSet x, {p : G.Walk y.val o // p.length = n}) ≃
      {p : G.Walk x o // p.length = n + 1} where
  toFun := fun ⟨⟨y, hy⟩, ⟨p, hp⟩⟩ ↦
    let h : G.Adj x y := (G.mem_neighborSet x y).mp hy
    ⟨.cons h p, by rw [SimpleGraph.Walk.length_cons, hp]⟩
  invFun q := by
    obtain ⟨p, hp⟩ := q
    cases p with
    | nil => simp at hp
    | cons h p => exact ⟨⟨_, h⟩, ⟨p, by simpa using hp⟩⟩
  left_inv q := by obtain ⟨⟨y, hy⟩, ⟨p, hp⟩⟩ := q; rfl
  right_inv q := by
    obtain ⟨p, hp⟩ := q
    cases p with
    | nil => simp at hp
    | cons h p => rfl

private noncomputable def weight {x y : V} (p : G.Walk x y) : ENNReal :=
  (p.support.dropLast.map fun v ↦ (vertexDegree G v : ENNReal)⁻¹).prod

omit [G.LocallyFinite] in
private lemma weight_cons {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    weight (.cons h p) = (vertexDegree G x : ENNReal)⁻¹ * weight p := by
  simp [weight, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]

private lemma cast_evolve (hd : ∀ x, 0 < vertexDegree G x) (o : V) (n : ℕ) (x : V) :
    ENNReal.ofReal (evolve (G := G) o n x) =
      ∑' p : {p : G.Walk x o // p.length = n}, weight p.val := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases h : x = o
    · subst x
      let _ : Unique {p : G.Walk o o // p.length = 0} :=
        ⟨⟨.nil, rfl⟩, fun ⟨p, hp⟩ ↦ Subtype.ext ((p.length_eq_zero_iff.mp hp).eq_nil)⟩
      rw [tsum_eq_single ⟨.nil, rfl⟩ (fun q hq ↦ (hq (Subsingleton.elim _ _)).elim)]
      simp [evolve, delta, weight]
    · have : IsEmpty {p : G.Walk x o // p.length = 0} :=
        ⟨fun q ↦ h (q.val.eq_of_length_eq_zero q.property)⟩
      simp [evolve, delta, h]
  | succ n ih =>
    rw [← (consEquiv x o n).tsum_eq, tsum_sigma']
    have hw (y : G.neighborSet x) (p : {p : G.Walk y.val o // p.length = n}) :
        weight ((consEquiv x o n) ⟨y, p⟩).val =
          (vertexDegree G x : ENNReal)⁻¹ * weight p.val := by
      obtain ⟨y, hy⟩ := y
      obtain ⟨p, hp⟩ := p
      exact weight_cons ((G.mem_neighborSet x y).mp hy) p
    simp_rw [hw, ENNReal.tsum_mul_left, ← ih]
    rw [evolve, transition, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd x)),
      ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ evolve_nonneg o n _)]
    rw [← Finset.tsum_subtype]
    congr 1
    let e : (↥(G.neighborFinset x)) ≃ G.neighborSet x :=
      Equiv.subtypeEquivRight fun y ↦ (G.mem_neighborFinset x y).trans
        (G.mem_neighborSet x y).symm
    exact e.tsum_eq (fun y : G.neighborSet x ↦ ENNReal.ofReal (evolve (G := G) o n y))

private noncomputable def green (o : V) (n : ℕ) (x : V) : ℝ :=
  (∑ k ∈ range n, evolve (G := G) o k x) / vertexDegree G o

private lemma green_nonneg (o : V) (n : ℕ) (x : V) :
    0 ≤ green (G := G) o n x :=
  div_nonneg (sum_nonneg fun k _ ↦ evolve_nonneg o k x) (Nat.cast_nonneg _)

-- The Laplacian of the truncated Green function telescopes to its first and last terms.
private lemma laplace_green (hd : ∀ x, 0 < vertexDegree G x) (o : V) (n : ℕ) (x : V) :
    (∑ y ∈ G.neighborFinset x, (green (G := G) o n x - green (G := G) o n y)) =
      (vertexDegree G x : ℝ) / vertexDegree G o * (delta o x - evolve (G := G) o n x) := by
  have hc : ((G.neighborFinset x).card : ℝ) = vertexDegree G x := by
    simp [SimpleGraph.card_neighborFinset_eq_degree, degree_eq]
  have hstep (k : ℕ) : (∑ y ∈ G.neighborFinset x, evolve (G := G) o k y) =
      (vertexDegree G x : ℝ) * evolve (G := G) o (k + 1) x := by
    rw [evolve, transition, mul_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr (hd x)).ne']
  simp only [green, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := G.neighborFinset x)]
  simp_rw [hstep, ← Finset.mul_sum]
  have htel : (∑ k ∈ range n, evolve (G := G) o k x) + evolve (G := G) o n x =
      delta o x + ∑ k ∈ range n, evolve (G := G) o (k + 1) x := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
    exact add_comm _ _
  have heq := eq_sub_of_add_eq htel
  rw [heq]
  ring

private lemma evolve_zero_of_dist (o : V) {n : ℕ} {x : V} (h : n < G.dist x o) :
    evolve (G := G) o n x = 0 := by
  induction n generalizing x with
  | zero =>
    have hn : x ≠ o := by rintro rfl; simp at h
    simp [evolve, delta, hn]
  | succ n ih =>
    rw [evolve, transition, Finset.sum_eq_zero, zero_div]
    intro y hy
    have hadj := (G.mem_neighborFinset x y).mp hy
    have hdist := hadj.diff_dist_adj (u := o)
    rw [SimpleGraph.dist_comm (u := o) (v := x),
      SimpleGraph.dist_comm (u := o) (v := y)] at hdist
    exact ih (by omega)

private lemma green_zero_of_dist (o : V) {n : ℕ} {x : V} (h : n ≤ G.dist x o) :
    green (G := G) o n x = 0 := by
  unfold green
  rw [Finset.sum_eq_zero, zero_div]
  intro k hk
  exact evolve_zero_of_dist o (lt_of_lt_of_le (Finset.mem_range.mp hk) h)

private lemma partialSum_eq (hd : ∀ x, 0 < vertexDegree G x) (o : V) (n : ℕ) :
    ∑ k ∈ range n, returnProb G o k =
      ENNReal.ofReal (green (G := G) o n o * vertexDegree G o) := by
  have hd' : (vertexDegree G o : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd o)).ne'
  simp only [green, div_mul_cancel₀ _ hd', returnProb]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ evolve_nonneg o k o)]
  congr 1
  exact funext fun k ↦ (cast_evolve hd o k o).symm

private lemma returnFinite_iff_bounded (hd : ∀ x, 0 < vertexDegree G x) (o : V) :
    (∑' n, returnProb G o n) ≠ ⊤ ↔ ∃ C : ℝ, ∀ n, green (G := G) o n o ≤ C := by
  constructor
  · intro hf
    refine ⟨(∑' n, returnProb G o n).toReal / vertexDegree G o, fun n ↦ ?_⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr (hd o))).2
    have hs := sum_le_tsum (f := returnProb G o) (range n)
    rw [partialSum_eq hd o n] at hs
    have ht := ENNReal.toReal_mono hf hs
    rwa [ENNReal.toReal_ofReal (mul_nonneg (green_nonneg o n o) (Nat.cast_nonneg _))] at ht
  · rintro ⟨C, hC⟩
    rw [ENNReal.tsum_eq_iSup_nat]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C * vertexDegree G o))
      ENNReal.ofReal_ne_top (iSup_le fun n ↦ ?_)
    rw [partialSum_eq hd o n]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC n) (Nat.cast_nonneg _))

open scoped Classical in
private noncomputable def pairs (G : SimpleGraph V) (s : Finset V) : Finset (V × V) :=
  (s ×ˢ s).filter fun p ↦ G.Adj p.1 p.2

omit [G.LocallyFinite] in
private lemma mem_pairs {s : Finset V} {p : V × V} :
    p ∈ pairs G s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ G.Adj p.1 p.2 := by
  simp [pairs, and_assoc]

omit [G.LocallyFinite] in
private lemma sum_pairs_swap (s : Finset V) (f : V → V → ℝ) :
    ∑ p ∈ pairs G s, f p.2 p.1 = ∑ p ∈ pairs G s, f p.1 p.2 := by
  apply Finset.sum_bij (fun p _ ↦ p.swap)
  · intro p hp
    obtain ⟨ha, hb, h⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨hb, ha, h.symm⟩
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro p hp
    obtain ⟨ha, hb, h⟩ := mem_pairs.mp hp
    exact ⟨p.swap, mem_pairs.mpr ⟨hb, ha, h.symm⟩, Prod.swap_swap _⟩
  · intro p _
    rfl

open scoped Classical in
omit [G.LocallyFinite] in
private lemma sum_pairs_left (s : Finset V) (f : V → V → ℝ) :
    ∑ p ∈ pairs G s, f p.1 p.2 =
      ∑ x ∈ s, ∑ y ∈ s with G.Adj x y, f x y := by
  classical
  simp only [pairs, Finset.sum_filter, Finset.sum_product]

private lemma sum_by_parts (s : Finset V) (f : V → ℝ) (a : V → V → ℝ)
    (ha : ∀ x y, G.Adj x y → a y x = -a x y)
    (hs : ∀ x, f x ≠ 0 → x ∈ s ∧ G.neighborFinset x ⊆ s) :
    (∑ p ∈ pairs G s, (f p.1 - f p.2) * a p.1 p.2) =
      2 * ∑ x ∈ s, f x * ∑ y ∈ G.neighborFinset x, a x y := by
  classical
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hrev := sum_pairs_swap (G := G) s (fun x y ↦ f y * a x y)
  rw [← hrev]
  have hn : ∑ p ∈ pairs G s, f p.1 * a p.2 p.1 =
      -(∑ p ∈ pairs G s, f p.1 * a p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [ha _ _ (mem_pairs.mp hp).2.2, mul_neg]
  rw [hn, sub_neg_eq_add, ← two_mul, sum_pairs_left s (fun x y ↦ f x * a x y)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  by_cases hx : f x = 0
  · simp [hx]
  · congr 1
    have hfilter : {y ∈ s | G.Adj x y} = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨And.right, fun hy ↦ ⟨(hs x hx).2 ((G.mem_neighborFinset x y).mpr hy), hy⟩⟩
    rw [hfilter]

private lemma finite_walk_ball (o : V) (n : ℕ) :
    {x | ∃ p : G.Walk o x, p.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton o).subset
    rintro x ⟨p, hp⟩
    exact (p.eq_of_length_eq_zero (Nat.le_zero.mp hp)).symm
  | succ k ih =>
    apply (ih.union (ih.biUnion fun y _ ↦ (G.neighborSet y).toFinite)).subset
    rintro x ⟨p, hp⟩
    by_cases hlen : p.length ≤ k
    · exact Or.inl ⟨p, hlen⟩
    have hpos : ¬p.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff]; omega
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨p.penultimate, ⟨p.dropLast, ?_⟩,
      p.adj_penultimate hpos⟩)
    simp only [SimpleGraph.Walk.length_dropLast]
    omega

private lemma green_finiteSupport (hc : G.Connected) (o : V) (n : ℕ) :
    (Function.support (green (G := G) o n)).Finite := by
  apply (finite_walk_ball (G := G) o n).subset
  intro x hx
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x o
  refine ⟨p.reverse, ?_⟩
  simp only [SimpleGraph.Walk.length_reverse, hp]
  exact (not_le.mp (fun h ↦ hx (green_zero_of_dist o h))).le

private lemma supportFinset (f : V → ℝ) (hf : (Function.support f).Finite) :
    ∃ s : Finset V, ∀ x, f x ≠ 0 → x ∈ s ∧ G.neighborFinset x ⊆ s := by
  classical
  refine ⟨hf.toFinset ∪ hf.toFinset.biUnion (fun x ↦ G.neighborFinset x), fun x hx ↦ ?_⟩
  have h : x ∈ hf.toFinset := hf.mem_toFinset.mpr hx
  exact ⟨Finset.mem_union_left _ h,
    fun y hy ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, h, hy⟩)⟩

private lemma energy_green_le (hd : ∀ x, 0 < vertexDegree G x) (o : V) (n : ℕ)
    (s : Finset V)
    (hs : ∀ x, green (G := G) o n x ≠ 0 → x ∈ s ∧ G.neighborFinset x ⊆ s) :
    (∑ p ∈ pairs G s, (green (G := G) o n p.1 - green (G := G) o n p.2) ^ 2) ≤
      2 * green (G := G) o n o := by
  classical
  simp_rw [pow_two]
  rw [sum_by_parts s (green (G := G) o n)
    (fun x y ↦ green (G := G) o n x - green (G := G) o n y)
    (fun x y _ ↦ (neg_sub _ _).symm) hs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [laplace_green hd o n, mul_sub, Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ ∑ x ∈ s, green (G := G) o n x *
      ((vertexDegree G x : ℝ) / vertexDegree G o) * evolve (G := G) o n x := by
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (green_nonneg o n x)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (evolve_nonneg o n x)
  simp_rw [← mul_assoc]
  apply (sub_le_self _ hnonneg).trans
  have hd' : (vertexDegree G o : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd o)).ne'
  simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', div_self hd', mul_one]
  split <;> simp_all [green_nonneg]

private lemma degree_pos_of_connected [Infinite V] (hc : G.Connected) (x : V) :
    0 < vertexDegree G x := by
  rw [degree_eq, G.degree_pos_iff_exists_adj]
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hc x y
  cases p with
  | nil => exact (hy rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma evolve_le_along (hd : ∀ x, 0 < vertexDegree G x) (o : V)
    {x y : V} (p : G.Walk x y) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * evolve (G := G) o n y ≤ evolve (G := G) o (n + p.length) x := by
  induction p with
  | nil => exact ⟨1, one_pos, fun _ ↦ by simp⟩
  | @cons x z y hadj p ih =>
    obtain ⟨c, hc, hp⟩ := ih
    have hd' : 0 < (vertexDegree G x : ℝ) := Nat.cast_pos.mpr (hd x)
    refine ⟨c / vertexDegree G x, div_pos hc hd', fun n ↦ ?_⟩
    rw [SimpleGraph.Walk.length_cons, ← Nat.add_assoc, evolve, transition, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd'.le
    exact (hp n).trans (Finset.single_le_sum
      (f := evolve (G := G) o (n + p.length)) (fun j _ ↦ evolve_nonneg o _ j)
      ((G.mem_neighborFinset x z).mpr hadj))

private lemma evolve_tendsto_zero (hc : G.Connected) (hd : ∀ x, 0 < vertexDegree G x)
    (o : V) {C : ℝ} (hC : ∀ n, green (G := G) o n o ≤ C) (x : V) :
    Tendsto (fun n ↦ evolve (G := G) o n x) atTop (𝓝 0) := by
  have hd' : 0 < (vertexDegree G o : ℝ) := Nat.cast_pos.mpr (hd o)
  have hs : Summable (fun n ↦ evolve (G := G) o n o) :=
    summable_of_sum_range_le (fun n ↦ evolve_nonneg o n o)
      (fun n ↦ (div_le_iff₀ hd').1 (hC n))
  obtain ⟨p⟩ := hc o x
  obtain ⟨c, hpos, hp⟩ := evolve_le_along hd o p
  have hlim := hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat p.length)
  have hl : Tendsto (fun n ↦ evolve (G := G) o (n + p.length) o / c) atTop (𝓝 (0 / c)) :=
    hlim.div_const c
  rw [zero_div] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n ↦ evolve_nonneg o n x) (fun n ↦ (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hp n))

private lemma recurrent_of_small_energy (hc : G.Connected) (hd : ∀ x, 0 < vertexDegree G x)
    (o : V)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ f : V → ℝ, f o = 1 ∧ (Function.support f).Finite ∧
        ∀ s : Finset V, ∑ p ∈ pairs G s, (f p.1 - f p.2) ^ 2 ≤ ε) :
    ∑' n, returnProb G o n = ⊤ := by
  classical
  by_contra h
  obtain ⟨C, hC⟩ := (returnFinite_iff_bounded hd o).mp h
  have hC₀ := (green_nonneg o 0 o).trans (hC 0)
  let ε := (C + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  obtain ⟨f, hfo, hf, henergy⟩ := hsmall ε hε
  obtain ⟨t, ht⟩ := supportFinset (G := G) f hf
  let L (n : ℕ) : ℝ :=
    ∑ x ∈ t, f x * ((vertexDegree G x : ℝ) / vertexDegree G o) *
      (delta o x - evolve (G := G) o n x)
  have hot : o ∈ t := (ht o (by simp [hfo])).1
  have hd' : (vertexDegree G o : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd o)).ne'
  have hlim : Tendsto L atTop (𝓝 1) := by
    have hpoint (x : V) : Tendsto
        (fun n ↦ f x * ((vertexDegree G x : ℝ) / vertexDegree G o) *
          (delta o x - evolve (G := G) o n x)) atTop
        (𝓝 (f x * ((vertexDegree G x : ℝ) / vertexDegree G o) * (delta o x - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (evolve_tendsto_zero hc hd o hC x))
    have hsum := tendsto_finsetSum t (fun x _ ↦ hpoint x)
    simpa [L, delta, hfo, hd', hot] using hsum
  have hbound (n : ℕ) : (2 * L n) ^ 2 ≤ ε * (2 * C) := by
    obtain ⟨t', ht'⟩ := supportFinset (G := G) _ (green_finiteSupport hc o n)
    let s := t ∪ t'
    let g := green (G := G) o n
    have hs₁ : ∀ x, f x ≠ 0 → x ∈ s ∧ G.neighborFinset x ⊆ s := fun x hx ↦
      ⟨Finset.mem_union_left _ (ht x hx).1, (ht x hx).2.trans Finset.subset_union_left⟩
    have hs₂ : ∀ x, g x ≠ 0 → x ∈ s ∧ G.neighborFinset x ⊆ s := fun x hx ↦
      ⟨Finset.mem_union_right _ (ht' x hx).1, (ht' x hx).2.trans Finset.subset_union_right⟩
    have hparts : (∑ p ∈ pairs G s, (f p.1 - f p.2) * (g p.1 - g p.2)) = 2 * L n := by
      rw [sum_by_parts s f (fun x y ↦ g x - g y) (fun _ _ _ ↦ (neg_sub _ _).symm) hs₁]
      simp_rw [g, laplace_green hd o n, ← mul_assoc]
      unfold L
      congr 1
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro x _ hx
      have hz : f x = 0 := by by_contra! hh; exact hx (ht x hh).1
      simp [hz]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (pairs G s)
      (fun p ↦ f p.1 - f p.2) (fun p ↦ g p.1 - g p.2)
    rw [hparts] at hcs
    exact hcs.trans (mul_le_mul (henergy s)
      ((energy_green_le hd o n s hs₂).trans (by linarith [hC n]))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hε.le)
  have hlim' := ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim).pow 2
  have hb := le_of_tendsto' hlim' hbound
  have hε' : ε * (C + 1) = 1 := inv_mul_cancel₀ (by linarith [show (0 : ℝ) ≤ C from hC₀])
  nlinarith

end WalkEnergy

namespace Separator

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def rootPath (h : G.IsTree) (o v : V) : G.Walk o v :=
  (h.connected.exists_walk_length_eq_dist o v).choose

private lemma rootPath_length (h : G.IsTree) (o v : V) :
    (rootPath h o v).length = G.dist o v :=
  (h.connected.exists_walk_length_eq_dist o v).choose_spec

private lemma rootPath_isPath (h : G.IsTree) (o v : V) :
    (rootPath h o v).IsPath :=
  (rootPath h o v).isPath_of_length_eq_dist (rootPath_length h o v)

private lemma eq_rootPath (h : G.IsTree) {o v : V} (p : G.Walk o v) (hp : p.IsPath) :
    p = rootPath h o v := by
  let _ := h.isAcyclic.subsingleton_path o v
  exact congrArg Subtype.val (Subsingleton.elim ⟨p, hp⟩ ⟨_, rootPath_isPath h o v⟩)

private lemma rootPath_succ (h : G.IsTree) (o : V) {x y : V} (ha : G.Adj x y)
    (hd : G.dist o x + 1 = G.dist o y) :
    rootPath h o y = (rootPath h o x).concat ha := by
  symm
  apply eq_rootPath
  exact Walk.isPath_of_length_eq_dist _ (by rwa [Walk.length_concat, rootPath_length])

private def segment {o v : V} (p : G.Walk o v) (k : ℕ) : V × V :=
  (p.getVert k, p.getVert (k + 1))

private lemma segment_concat {o x y : V} (p : G.Walk o x) (h : G.Adj x y)
    {k : ℕ} (hk : k < p.length) : segment (p.concat h) k = segment p k := by
  simp [segment, Walk.concat_eq_append, Walk.getVert_append',
    hk.le, Nat.succ_le_iff.mpr hk]

private lemma segment_concat_last {o x y : V} (p : G.Walk o x) (h : G.Adj x y) :
    segment (p.concat h) p.length = (x, y) := by
  simp [segment, Walk.concat_eq_append, Walk.getVert_append]

open scoped Classical in
private noncomputable def edgesTo (h : G.IsTree) (o : V) (b : Finset V) (L : ℕ) :
    Finset (V × V) :=
  (b ×ˢ range L).image fun t ↦ segment (rootPath h o t.1) t.2

open scoped Classical in
-- Count the edges in a root path that also belong to a path to the separator.
private noncomputable def usedLevels (h : G.IsTree) (o v : V) (b : Finset V) (L : ℕ) :
    Finset ℕ :=
  (range (min (G.dist o v) L)).filter fun i ↦ segment (rootPath h o v) i ∈ edgesTo h o b L

private noncomputable def voltage (h : G.IsTree) (o v : V) (b : Finset V) (L : ℕ) : ℝ :=
  1 - ((usedLevels h o v b L).card : ℝ) / L

private lemma voltage_root (h : G.IsTree) (o : V) (b : Finset V) (L : ℕ) :
    voltage h o o b L = 1 := by
  simp [voltage, usedLevels]

private lemma voltage_zero_of_meets (h : G.IsTree) (o v : V) (b : Finset V)
    {L : ℕ} (hL : 0 < L) (hfar : ∀ w ∈ b, L ≤ G.dist o w)
    (hmeet : ∃ w ∈ b, w ∈ (rootPath h o v).support) : voltage h o v b L = 0 := by
  classical
  obtain ⟨w, hw, hv⟩ := hmeet
  have hp : (rootPath h o v).takeUntil w hv = rootPath h o w :=
    eq_rootPath h _ ((rootPath_isPath h o v).takeUntil hv)
  have hl := (rootPath h o v).length_takeUntil_le_length hv
  rw [hp, rootPath_length, rootPath_length] at hl
  have hL' := hfar w hw
  have hlevels : usedLevels h o v b L = range L := by
    unfold usedLevels
    rw [min_eq_right (hL'.trans hl), Finset.filter_eq_self]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h₁ : i ≤ ((rootPath h o v).takeUntil w hv).length := by
      rw [hp, rootPath_length]
      omega
    have h₂ : i + 1 ≤ ((rootPath h o v).takeUntil w hv).length := by
      rw [hp, rootPath_length]
      omega
    apply Finset.mem_image.mpr
    refine ⟨(w, i), Finset.mem_product.mpr ⟨hw, hi⟩, ?_⟩
    rw [← hp, segment, segment, (rootPath h o v).getVert_takeUntil hv h₁,
      (rootPath h o v).getVert_takeUntil hv h₂]
  have hd : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  simp [voltage, hlevels, hd]

open scoped Classical in
private lemma usedLevels_adj (h : G.IsTree) (o : V) (b : Finset V) (L : ℕ) {x y : V}
    (ha : G.Adj x y) (hd : G.dist o x + 1 = G.dist o y) :
    usedLevels h o y b L =
      if G.dist o x < L ∧ (x, y) ∈ edgesTo h o b L then
        insert (G.dist o x) (usedLevels h o x b L)
      else usedLevels h o x b L := by
  classical
  have hh := rootPath_succ h o ha hd
  ext i
  by_cases hi : i < G.dist o x
  · have he : segment (rootPath h o y) i = segment (rootPath h o x) i := by
      rw [hh, segment_concat _ ha (by rwa [rootPath_length])]
    have heq : i < min (G.dist o y) L ↔ i < min (G.dist o x) L := by omega
    have hm : i ∈ usedLevels h o y b L ↔ i ∈ usedLevels h o x b L := by
      simp only [usedLevels, Finset.mem_filter, Finset.mem_range, he, heq]
    rw [hm]
    split
    · simp only [Finset.mem_insert, ne_of_lt hi, false_or]
    · rfl
  · by_cases he : i = G.dist o x
    · subst i
      have hb : segment (rootPath h o y) (G.dist o x) = (x, y) := by
        rw [hh, ← rootPath_length h o x, segment_concat_last]
      simp only [usedLevels, Finset.mem_filter, Finset.mem_range, hb]
      split <;> simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] <;> grind
    · simp only [usedLevels, Finset.mem_filter, Finset.mem_range]
      split <;> simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] <;> omega

private lemma voltage_adj (h : G.IsTree) (o : V) (b : Finset V) (L : ℕ) {x y : V}
    (ha : G.Adj x y) (hd : G.dist o x + 1 = G.dist o y) :
    (voltage h o x b L - voltage h o y b L) ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 ∧
      ((x, y) ∉ edgesTo h o b L → voltage h o x b L = voltage h o y b L) := by
  classical
  have hf := usedLevels_adj h o b L ha hd
  unfold voltage
  rw [hf]
  split
  · rename_i hc
    obtain ⟨_, hm⟩ := hc
    have hn : G.dist o x ∉ usedLevels h o x b L := by simp [usedLevels]
    rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [add_div, one_div]
      apply le_of_eq
      congr 1
      ring
    · exact fun hn' ↦ (hn' hm).elim
  · simp

private lemma graphEnergy_voltage (h : G.IsTree) (o : V) (b : Finset V)
    {L : ℕ} (hL : 0 < L) (s : Finset V) :
    ∑ p ∈ WalkEnergy.pairs G s, (voltage h o p.1 b L - voltage h o p.2 b L) ^ 2 ≤
      2 * b.card / (L : ℝ) := by
  classical
  let e := edgesTo h o b L
  let E := e ∪ e.image Prod.swap
  let f := fun p : V × V ↦ (voltage h o p.1 b L - voltage h o p.2 b L) ^ 2
  have hcard : E.card ≤ 2 * (b.card * L) := by
    have he : e.card ≤ b.card * L := Finset.card_image_le.trans_eq (by simp)
    have hs : (e.image Prod.swap).card ≤ e.card := Finset.card_image_le
    have hu := Finset.card_union_le e (e.image Prod.swap)
    change (e ∪ e.image Prod.swap).card ≤ _
    omega
  have hle (p : V × V) (hp : p ∈ WalkEnergy.pairs G s) :
      f p ≤ ((L : ℝ)⁻¹) ^ 2 ∧ (p ∉ E → f p = 0) := by
    obtain ⟨x, y⟩ := p
    have ha := (WalkEnergy.mem_pairs.mp hp).2.2
    rcases h.dist_eq_dist_add_one_of_adj o ha with hd | hd
    · have ht := voltage_adj h o b L ha.symm hd.symm
      have hsq : (voltage h o x b L - voltage h o y b L) ^ 2 =
          (voltage h o y b L - voltage h o x b L) ^ 2 := by ring
      refine ⟨hsq.trans_le ht.1, fun hn ↦ ?_⟩
      simp [f, ht.2 (fun hm ↦ hn (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(y, x), hm, rfl⟩)))]
    · have ht := voltage_adj h o b L ha hd.symm
      exact ⟨ht.1, fun hn ↦ by
        simp [f, ht.2 (fun hm ↦ hn (Finset.mem_union_left _ hm))]⟩
  calc
    ∑ p ∈ WalkEnergy.pairs G s, f p =
        ∑ p ∈ (WalkEnergy.pairs G s).filter (· ∈ E), f p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hn
      exact (hle p hp).2 (fun hh ↦ hn (Finset.mem_filter.mpr ⟨hp, hh⟩))
    _ ≤ ∑ p ∈ (WalkEnergy.pairs G s).filter (· ∈ E), ((L : ℝ)⁻¹) ^ 2 :=
      Finset.sum_le_sum fun p hp ↦ (hle p (Finset.mem_filter.mp hp).1).1
    _ ≤ (2 * (b.card : ℝ) * L) * ((L : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hn : ((WalkEnergy.pairs G s).filter (· ∈ E)).card ≤ E.card :=
        Finset.card_le_card (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      exact_mod_cast hn.trans (by simpa only [Nat.mul_assoc] using hcard)
    _ = 2 * b.card / (L : ℝ) := by
      have hL' : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
      field_simp

private lemma walk_hits {o v : V} (p : G.Walk o v) (a : V → ℕ)
    (ha : ∀ x y, G.Adj x y → a y ≤ a x + 1) {t : ℕ} (ho : a o ≤ t) (hv : t ≤ a v) :
    ∃ w ∈ p.support, a w = t := by
  induction p with
  | nil => exact ⟨_, by simp, le_antisymm ho hv⟩
  | @cons x y z h p ih =>
    by_cases hx : a x = t
    · exact ⟨x, by simp, hx⟩
    have hy := ha x y h
    obtain ⟨w, hw, he⟩ := ih (by omega) hv
    exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

private lemma walk_coord_bound {o v : V} (p : G.Walk o v) (a : V → ℕ)
    (ha : ∀ x y, G.Adj x y → a y ≤ a x + 1) :
    a v ≤ a o + p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hp := ha x y h
    simp only [Walk.length_cons]
    omega

private lemma recurrent_of_coord [G.LocallyFinite] [Infinite V] (h : G.IsTree) (a : V → ℕ)
    (ha : ∀ x y, G.Adj x y → a y ≤ a x + 1)
    (hfinite : ∀ k, {v | a v < k}.Finite) (o : V)
    (hcut : ∀ ε : ℝ, 0 < ε →
      ∃ t : ℕ, a o < t ∧ 2 * (Set.ncard {v | a v = t} : ℝ) / (t - a o : ℕ) ≤ ε) :
    ∑' n, returnProb G o n = ⊤ := by
  classical
  apply WalkEnergy.recurrent_of_small_energy h.connected
    (WalkEnergy.degree_pos_of_connected h.connected) o
  intro ε hε
  obtain ⟨t, ht, hbound⟩ := hcut ε hε
  have hf : {v | a v = t}.Finite := (hfinite (t + 1)).subset fun v hv ↦ by
    change a v = t at hv
    simp [hv]
  let b := hf.toFinset
  let L := t - a o
  have hL : 0 < L := Nat.sub_pos_of_lt ht
  have hfar : ∀ w ∈ b, L ≤ G.dist o w := by
    intro w hw
    have hwo := hf.mem_toFinset.mp hw
    change a w = t at hwo
    have hb := walk_coord_bound (rootPath h o w) a ha
    rw [rootPath_length] at hb
    omega
  refine ⟨fun v ↦ voltage h o v b L, voltage_root h o b L, ?_, fun s ↦ ?_⟩
  · apply (hfinite t).subset
    intro v hv
    by_contra hn
    change ¬a v < t at hn
    obtain ⟨w, hw, hcoord⟩ := walk_hits (rootPath h o v) a ha ht.le (Nat.le_of_not_gt hn)
    exact hv (voltage_zero_of_meets h o v b hL hfar
      ⟨w, hf.mem_toFinset.mpr hcoord, hw⟩)
  · apply (graphEnergy_voltage h o b hL s).trans
    change 2 * (hf.toFinset.card : ℝ) / (L : ℝ) ≤ ε
    simpa only [Set.ncard_eq_toFinset_card _ hf, L] using hbound

end Separator

namespace Transport

open Finset GridVertex

variable {V : Type*} {G : SimpleGraph V}

-- A weighted finite set of edges represents the difference of two averages.
private structure Transfer (G : SimpleGraph V) (S T : (V → ℝ) → ℝ) where
  edges : Finset (V × V)
  weight : V × V → ℝ
  adjacent : ∀ p ∈ edges, G.Adj p.1 p.2
  telescopes : ∀ f, (∑ p ∈ edges, weight p * (f p.1 - f p.2)) = S f - T f

private noncomputable def cost {S T : (V → ℝ) → ℝ} (r : Transfer G S T) : ℝ :=
  ∑ p ∈ r.edges, r.weight p ^ 2

private def emptyTransfer (S : (V → ℝ) → ℝ) : Transfer G S S where
  edges := ∅
  weight := fun _ ↦ 0
  adjacent := by simp
  telescopes := by simp

open scoped Classical in
private noncomputable def join {S T U : (V → ℝ) → ℝ} (r : Transfer G S T)
    (s : Transfer G T U) (h : Disjoint r.edges s.edges) : Transfer G S U where
  edges := r.edges ∪ s.edges
  weight := fun p ↦ if p ∈ r.edges then r.weight p else s.weight p
  adjacent := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (r.adjacent p) (s.adjacent p)
  telescopes := by
    intro f
    rw [Finset.sum_union h]
    have hr : (∑ p ∈ r.edges, (if p ∈ r.edges then r.weight p else s.weight p) *
        (f p.1 - f p.2)) = S f - T f :=
      (Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]).trans (r.telescopes f)
    have hs : (∑ p ∈ s.edges, (if p ∈ r.edges then r.weight p else s.weight p) *
        (f p.1 - f p.2)) = T f - U f :=
      (Finset.sum_congr rfl fun p hp ↦ by
        rw [ite_eq_right (fun hpr ↦ Finset.disjoint_left.mp h hpr hp)]).trans (s.telescopes f)
    rw [hr, hs]
    ring

private lemma cost_join {S T U : (V → ℝ) → ℝ} (r : Transfer G S T) (s : Transfer G T U)
    (h : Disjoint r.edges s.edges) : cost (join r s h) = cost r + cost s := by
  classical
  unfold cost
  change (∑ p ∈ r.edges ∪ s.edges, (if p ∈ r.edges then r.weight p else s.weight p) ^ 2) = _
  rw [Finset.sum_union h]
  congr 1
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_right (fun hpr ↦ Finset.disjoint_left.mp h hpr hp)]

private noncomputable def reverse {S T : (V → ℝ) → ℝ} (r : Transfer G S T) :
    Transfer G T S where
  edges := r.edges
  weight := fun p ↦ -r.weight p
  adjacent := r.adjacent
  telescopes := by
    intro f
    simp_rw [neg_mul, Finset.sum_neg_distrib, r.telescopes, neg_sub]

private lemma cost_reverse {S T : (V → ℝ) → ℝ} (r : Transfer G S T) :
    cost (reverse r) = cost r := by
  simp [cost, reverse]

private def vertex {cap : ℕ → ℕ} (n j : ℕ) (h : n ≤ cap (j / 2 ^ n)) (c : Fin (4 ^ n)) :
    GridVertex cap := ⟨n, j, c, c.isLt, h⟩

private lemma scaled_div (a n : ℕ) : (a * 2 ^ n) / 2 ^ n = a :=
  Nat.mul_div_cancel _ (by positivity)

private lemma scaled_between {a b n j : ℕ} (h₁ : a * 2 ^ n ≤ j) (h₂ : j ≤ b * 2 ^ n) :
    a ≤ j / 2 ^ n ∧ j / 2 ^ n ≤ b := by
  constructor
  · simpa only [scaled_div] using Nat.div_le_div_right (c := 2 ^ n) h₁
  · simpa only [scaled_div] using Nat.div_le_div_right (c := 2 ^ n) h₂

private noncomputable def columnMean {cap : ℕ → ℕ} (n j : ℕ) (h : n ≤ cap (j / 2 ^ n))
    (f : GridVertex cap → ℝ) : ℝ :=
  (∑ c : Fin (4 ^ n), f (vertex n j h c)) / (4 : ℝ) ^ n

private noncomputable def mean {cap : ℕ → ℕ} (x n : ℕ) (h : n ≤ cap x) :
    (GridVertex cap → ℝ) → ℝ :=
  columnMean n (x * 2 ^ n) (by rwa [scaled_div])

private lemma mean_zero {cap : ℕ → ℕ} (x : ℕ) (f : GridVertex cap → ℝ) :
    mean x 0 (Nat.zero_le (cap x)) f = f (rootLine cap x) := by
  unfold mean columnMean
  simp [vertex, rootLine]

private lemma mean_zero_off_support {cap : ℕ → ℕ} (x n : ℕ) (h : n ≤ cap x)
    (f : GridVertex cap → ℝ) (hf : ∀ v, v.base = x → f v = 0) : mean x n h f = 0 := by
  unfold mean columnMean
  rw [Finset.sum_eq_zero, zero_div]
  intro c _
  exact hf _ (scaled_div x n)

private lemma interval_sum_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih => rw [Finset.sum_Ico_succ_top h, ih]; ring

private lemma horizontalColumnCap {cap : ℕ → ℕ} {a b n j : ℕ}
    (h : ∀ x, a ≤ x → x ≤ b → n ≤ cap x) (h₁ : a * 2 ^ n ≤ j)
    (h₂ : j ≤ b * 2 ^ n) :
    n ≤ cap (j / 2 ^ n) :=
  h _ (scaled_between h₁ h₂).1 (scaled_between h₁ h₂).2

open scoped Classical in
private noncomputable def horizontal {cap : ℕ → ℕ} {a b n : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → n ≤ cap x) :
    Transfer (graph cap) (mean a n (h a le_rfl hab)) (mean b n (h b hab le_rfl)) := by
  let A := a * 2 ^ n
  let B := b * 2 ^ n
  let I := Finset.Ico A B
  let pair (j : I) (c : Fin (4 ^ n)) : GridVertex cap × GridVertex cap :=
    let hj := Finset.mem_Ico.mp j.property
    (vertex n j.val (horizontalColumnCap h hj.1 hj.2.le) c,
     vertex n (j.val + 1) (horizontalColumnCap h (by omega) (by omega)) c)
  let emb : (I × Fin (4 ^ n)) ↪ GridVertex cap × GridVertex cap :=
    ⟨fun q ↦ pair q.1 q.2, by
      intro x y hxy
      apply Prod.ext
      · apply Subtype.ext
        have hh := congrArg (fun p : GridVertex cap × GridVertex cap ↦ p.1.column) hxy
        change x.1.val = y.1.val at hh
        exact hh
      · apply Fin.ext
        have hh := congrArg (fun p : GridVertex cap × GridVertex cap ↦ p.1.branch) hxy
        change x.2.val = y.2.val at hh
        exact hh⟩
  refine ⟨Finset.univ.map emb, fun _ ↦ ((4 : ℝ) ^ n)⁻¹, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨j, c⟩, _, rfl⟩ := Finset.mem_map.mp hp
    exact adjacent_along rfl rfl (by change gap j.val (j.val + 1) = 1; unfold gap; omega)
  · intro f
    rw [Finset.sum_map, Fintype.sum_prod_type]
    let F (c : Fin (4 ^ n)) (j : ℕ) :=
      if hj : A ≤ j ∧ j ≤ B then f (vertex n j (horizontalColumnCap h hj.1 hj.2) c) else 0
    have hAB : A ≤ B := Nat.mul_le_mul_right _ hab
    have hrow (c : Fin (4 ^ n)) :
        ∑ j : I, (f ((pair j c).1) - f ((pair j c).2)) =
          f (vertex n A (horizontalColumnCap h le_rfl hAB) c) -
            f (vertex n B (horizontalColumnCap h hAB le_rfl) c) := by
      calc
        ∑ j : I, (f ((pair j c).1) - f ((pair j c).2)) =
            ∑ j : I, (F c j.val - F c (j.val + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hj := Finset.mem_Ico.mp j.property
          simp [pair, F, hj.1, hj.2.le, show A ≤ j.val + 1 by omega,
            show j.val + 1 ≤ B by omega]
        _ = F c A - F c B := by
          exact (Finset.sum_finset_coe (fun j ↦ F c j - F c (j + 1)) I).trans
            (interval_sum_diff (F c) hAB)
        _ = _ := by simp [F, hAB]
    change (∑ j : I, ∑ c : Fin (4 ^ n), ((4 : ℝ) ^ n)⁻¹ *
      (f (pair j c).1 - f (pair j c).2)) = _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow]
    rw [Finset.sum_sub_distrib, mul_sub]
    simp only [mean, columnMean, div_eq_inv_mul, A, B]

private lemma horizontal_edges {cap : ℕ → ℕ} {a b n : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → n ≤ cap x) {p : GridVertex cap × GridVertex cap}
    (hp : p ∈ (horizontal hab h).edges) :
    p.1.level = p.2.level ∧ a ≤ p.1.base ∧ p.1.base < b := by
  classical
  unfold horizontal at hp
  obtain ⟨⟨j, c⟩, _, rfl⟩ := Finset.mem_map.mp hp
  have hj := Finset.mem_Ico.mp j.property
  refine ⟨rfl, (scaled_between hj.1 hj.2.le).1, ?_⟩
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 hj.2

private lemma horizontal_cost {cap : ℕ → ℕ} {a b n : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → n ≤ cap x) :
    cost (horizontal hab h) = ((b - a : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
  classical
  dsimp only [cost, horizontal]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Nat.card_Ico, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  have he : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [he, div_pow, one_pow, one_div]
  field_simp


private def branchEquiv (n : ℕ) : Fin (4 ^ n) × Fin 4 ≃ Fin (4 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 4 n).symm)

private lemma branchEquiv_val (n : ℕ) (b : Fin (4 ^ n)) (j : Fin 4) :
    (branchEquiv n (b, j)).val = j.val + 4 * b.val := by
  simp [branchEquiv, finProdFinEquiv]

private def columnVertex {cap : ℕ → ℕ} (x n : ℕ) (h : n ≤ cap x) (c : Fin (4 ^ n)) :
    GridVertex cap :=
  vertex n (x * 2 ^ n) (by rwa [scaled_div]) c

private lemma verticalPair_adj {cap : ℕ → ℕ} (x n : ℕ) (h : n + 1 ≤ cap x)
    (b : Fin (4 ^ n)) (j : Fin 4) :
    (graph cap).Adj (columnVertex x n (Nat.le_of_succ_le h) b)
      (columnVertex x (n + 1) h (branchEquiv n (b, j))) := by
  apply adjacent_up
  refine ⟨rfl, ?_, ?_⟩
  · change x * 2 ^ (n + 1) / 2 = x * 2 ^ n
    rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  · change (branchEquiv n (b, j)).val / 4 = b.val
    rw [branchEquiv_val]
    have := j.isLt
    omega

private noncomputable def verticalStep {cap : ℕ → ℕ} (x n : ℕ) (hn : n + 1 ≤ cap x) :
    Transfer (graph cap) (mean x n (Nat.le_of_succ_le hn)) (mean x (n + 1) hn) := by
  let pair (a : Fin (4 ^ n) × Fin 4) :=
    (columnVertex x n (Nat.le_of_succ_le hn) a.1, columnVertex x (n + 1) hn (branchEquiv n a))
  let emb : (Fin (4 ^ n) × Fin 4) ↪ GridVertex cap × GridVertex cap :=
    ⟨pair, by
      intro a b h
      apply (branchEquiv n).injective
      apply Fin.ext
      have he := congrArg (fun p : GridVertex cap × GridVertex cap ↦ p.2.branch) h
      change (branchEquiv n a).val = (branchEquiv n b).val at he
      exact he⟩
  refine ⟨Finset.univ.map emb, fun _ ↦ ((4 : ℝ) ^ (n + 1))⁻¹, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨b, j⟩, _, rfl⟩ := Finset.mem_map.mp hp
    exact verticalPair_adj x n hn b j
  · intro f
    rw [Finset.sum_map]
    change (∑ a : Fin (4 ^ n) × Fin 4, ((4 : ℝ) ^ (n + 1))⁻¹ *
      (f (pair a).1 - f (pair a).2)) = _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    have hpar : (∑ a : Fin (4 ^ n) × Fin 4, f (pair a).1) =
        4 * ∑ b : Fin (4 ^ n), f (columnVertex x n (Nat.le_of_succ_le hn) b) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [pair, nsmul_eq_mul]
    have hchild : (∑ a : Fin (4 ^ n) × Fin 4, f (pair a).2) =
        ∑ c : Fin (4 ^ (n + 1)), f (columnVertex x (n + 1) hn c) :=
      (branchEquiv n).sum_comp (fun c ↦ f (columnVertex x (n + 1) hn c))
    rw [hpar, hchild]
    simp only [mean, columnMean, div_eq_inv_mul]
    change ((4 : ℝ) ^ (n + 1))⁻¹ * (4 * _) - ((4 : ℝ) ^ (n + 1))⁻¹ * _ =
      ((4 : ℝ) ^ n)⁻¹ * _ - ((4 : ℝ) ^ (n + 1))⁻¹ * _
    have hcoef : ((4 : ℝ) ^ (n + 1))⁻¹ * 4 = ((4 : ℝ) ^ n)⁻¹ := by
      have hnz : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
    rw [← mul_assoc, hcoef]
    rfl

private lemma verticalStep_edges {cap : ℕ → ℕ} (x n : ℕ) (h : n + 1 ≤ cap x)
    {p : GridVertex cap × GridVertex cap} (hp : p ∈ (verticalStep x n h).edges) :
    p.1.level = n ∧ p.2.level = n + 1 ∧ p.1.base = x := by
  unfold verticalStep at hp
  obtain ⟨⟨b, j⟩, _, rfl⟩ := Finset.mem_map.mp hp
  exact ⟨rfl, rfl, scaled_div x n⟩

private lemma verticalStep_cost {cap : ℕ → ℕ} (x n : ℕ) (h : n + 1 ≤ cap x) :
    cost (verticalStep x n h) = ((4 : ℝ) ^ (n + 1))⁻¹ := by
  dsimp only [cost, verticalStep]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ]
  have hnz : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  exact (pow_succ (4 : ℝ) n).symm

private lemma vertical {cap : ℕ → ℕ} (x : ℕ) {n m : ℕ} (hnm : n ≤ m) (h : m ≤ cap x) :
    ∃ r : Transfer (graph cap) (mean x n (hnm.trans h)) (mean x m h),
      (∀ p ∈ r.edges, p.1.level < p.2.level ∧ p.2.level ≤ m ∧ p.1.base = x) ∧
      cost r ≤ ((4 : ℝ) ^ n)⁻¹ - ((4 : ℝ) ^ m)⁻¹ := by
  classical
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨emptyTransfer _, by simp [emptyTransfer], by simp [cost, emptyTransfer]⟩
  | succ m hm ih =>
    obtain ⟨r, hr, hcr⟩ := ih ((Nat.le_succ _).trans h)
    let t := verticalStep x m h
    have hdisj : Disjoint r.edges t.edges := by
      apply Finset.disjoint_left.mpr
      intro p hp hpt
      have h₁ := (hr p hp).2.1
      have h₂ := (verticalStep_edges x m h hpt).2.1
      omega
    refine ⟨join r t hdisj, fun p hp ↦ ?_, ?_⟩
    · change p ∈ r.edges ∪ t.edges at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ⟨(hr p hp).1, (hr p hp).2.1.trans (Nat.le_succ _), (hr p hp).2.2⟩
      · obtain ⟨h₁, h₂, h₃⟩ := verticalStep_edges x m h hp
        exact ⟨by omega, by omega, h₃⟩
    · rw [cost_join, verticalStep_cost]
      have hinc : ((4 : ℝ) ^ (m + 1))⁻¹ =
          ((4 : ℝ) ^ m)⁻¹ / 4 := by rw [pow_succ, mul_inv_rev]; ring
      have hn : 0 ≤ ((4 : ℝ) ^ m)⁻¹ := by positivity
      rw [hinc]
      linarith

private lemma lower_bound_from_transfer {cap : ℕ → ℕ} {S T : (GridVertex cap → ℝ) → ℝ}
    (r : Transfer (graph cap) S T) (f : GridVertex cap → ℝ) (s : Finset (GridVertex cap))
    (hs : ∀ p ∈ r.edges, p.1 ∈ s ∧ p.2 ∈ s) :
    (S f - T f) ^ 2 ≤
      cost r * (∑ p ∈ WalkEnergy.pairs (graph cap) s, (f p.1 - f p.2) ^ 2) := by
  have hsubset : r.edges ⊆ WalkEnergy.pairs (graph cap) s := fun p hp ↦
    WalkEnergy.mem_pairs.mpr ⟨(hs p hp).1, (hs p hp).2, r.adjacent p hp⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq r.edges r.weight (fun p ↦ f p.1 - f p.2)
  rw [r.telescopes f] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ ↦ sq_nonneg (f p.1 - f p.2)))
    (Finset.sum_nonneg fun p _ ↦ sq_nonneg (r.weight p)))


private def track {cap : ℕ → ℕ} (p : GridVertex cap × GridVertex cap) : ℕ :=
  2 * p.1.base + if p.1.level = p.2.level then 1 else 0

private def InTrack {cap : ℕ → ℕ} {S T : (GridVertex cap → ℝ) → ℝ}
    (r : Transfer (graph cap) S T) (a b : ℕ) : Prop :=
  ∀ p ∈ r.edges, a ≤ track p ∧ track p < b

private lemma horizontal_track {cap : ℕ → ℕ} {a b n : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → n ≤ cap x) : InTrack (horizontal hab h) (2 * a + 1) (2 * b) := by
  intro p hp
  obtain ⟨hl, ha, hb⟩ := horizontal_edges hab h hp
  simp only [track, hl, ite_true]
  omega

private lemma join_track {cap : ℕ → ℕ} {S T U : (GridVertex cap → ℝ) → ℝ}
    {r : Transfer (graph cap) S T} {s : Transfer (graph cap) T U} {a b c d : ℕ}
    (hr : InTrack r a b) (hs : InTrack s b c) (h₀ : d ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ t : Transfer (graph cap) S U, InTrack t d c ∧ cost t = cost r + cost s := by
  classical
  have hdisj : Disjoint r.edges s.edges := Finset.disjoint_left.mpr fun p hp hps ↦
    (not_le_of_gt (hr p hp).2) (hs p hps).1
  refine ⟨join r s hdisj, ?_, cost_join _ _ _⟩
  intro p hp
  change p ∈ r.edges ∪ s.edges at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact ⟨h₀.trans (hr p hp).1, (hr p hp).2.trans_le hbc⟩
  · exact ⟨(h₀.trans hab).trans (hs p hp).1, (hs p hp).2⟩

end Transport

namespace Counterexample

open GridVertex Transport Finset

private def cut (i : ℕ) : ℕ := 32 ^ i - 1

private def blockIndex (x : ℕ) : ℕ := Nat.log 32 (x + 1)

private def depthCap (x : ℕ) : ℕ :=
  if x = cut (blockIndex x) then blockIndex x else 6 * (blockIndex x + 1)

private lemma cut_succ (i : ℕ) : cut i + 1 = 32 ^ i := by
  unfold cut
  have : 0 < (32 : ℕ) ^ i := by positivity
  omega

private lemma cut_space (i : ℕ) : cut i + 3 ≤ cut (i + 1) := by
  have h₁ := cut_succ i
  have h₂ := cut_succ (i + 1)
  rw [pow_succ] at h₂
  omega

private lemma index_eq_of_between {i x : ℕ} (h₁ : cut i ≤ x) (h₂ : x < cut (i + 1)) :
    blockIndex x = i := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← cut_succ i]
    omega
  · rw [← cut_succ (i + 1)]
    omega

private lemma cap_cut (i : ℕ) : depthCap (cut i) = i := by
  have hi := index_eq_of_between (i := i) le_rfl (by have := cut_space i; omega)
  simp [depthCap, hi]

private lemma cap_interior {i x : ℕ} (h₁ : cut i < x) (h₂ : x < cut (i + 1)) :
    depthCap x = 6 * (i + 1) := by
  simp [depthCap, index_eq_of_between h₁.le h₂, h₁.ne']

private lemma cut_le_base_power (i : ℕ) : i ≤ cut i := by
  have h := Nat.lt_pow_self (a := 32) (n := i) (by decide : 1 < 32)
  rw [← cut_succ i] at h
  omega

private abbrev Vertex := GridVertex depthCap

private abbrev graph' := graph depthCap

private noncomputable def cutMean (n : ℕ) : (Vertex → ℝ) → ℝ :=
  mean (cut n) n (cap_cut n).ge

-- Transport goes right, down, across the deepest row, up, then right to the next cut.
private lemma one_block (i : ℕ) :
    ∃ r : Transfer graph' (cutMean i) (cutMean (i + 1)),
      InTrack r (2 * cut i) (2 * cut (i + 1)) ∧ cost r ≤ 5 * (1 / 2 : ℝ) ^ i := by
  let a := cut i
  let b := cut (i + 1)
  let x := a + 1
  let y := b - 1
  let m := 6 * (i + 1)
  have hab : a + 3 ≤ b := cut_space i
  have hleft : ∀ k, a ≤ k → k ≤ x → i ≤ depthCap k := by
    intro k hk hk'
    by_cases ha : k = a
    · simp [ha, a, cap_cut]
    · rw [cap_interior (i := i) (by omega) (by omega)]
      omega
  have hmid : ∀ k, x ≤ k → k ≤ y → m ≤ depthCap k := by
    intro k hk hk'
    rw [cap_interior (i := i) (by omega) (by omega)]
  have hright : ∀ k, y ≤ k → k ≤ b → i + 1 ≤ depthCap k := by
    intro k hk hk'
    by_cases hb : k = b
    · simp [hb, b, cap_cut]
    · rw [cap_interior (i := i) (by omega) (by omega)]
      omega
  let r₁ := horizontal (a := a) (b := x) (n := i) (by omega) hleft
  obtain ⟨r₂, hr₂, hc₂⟩ := vertical x (n := i) (m := m) (by dsimp [m]; omega)
    (hmid x le_rfl (by omega))
  let r₃ := horizontal (a := x) (b := y) (n := m) (by omega) hmid
  obtain ⟨r₄, hr₄, hc₄⟩ := vertical y (n := i + 1) (m := m) (by dsimp [m]; omega)
    (hmid y (by omega) le_rfl)
  let r₅ := horizontal (a := y) (b := b) (n := i + 1) (by omega) hright
  have h₁ : InTrack r₁ (2 * a + 1) (2 * x) := horizontal_track _ hleft
  have h₂ : InTrack r₂ (2 * x) (2 * x + 1) := by
    intro p hp
    obtain ⟨hl, _, hx⟩ := hr₂ p hp
    simp [track, hl.ne, hx]
  have h₃ : InTrack r₃ (2 * x + 1) (2 * y) := horizontal_track _ hmid
  have h₄ : InTrack (reverse r₄) (2 * y) (2 * y + 1) := by
    intro p hp
    have hp' : p ∈ r₄.edges := hp
    obtain ⟨hl, _, hy⟩ := hr₄ p hp'
    simp [track, hl.ne, hy]
  have h₅ : InTrack r₅ (2 * y + 1) (2 * b) := horizontal_track _ hright
  obtain ⟨s₂, hs₂, hcs₂⟩ := join_track h₁ h₂ (d := 2 * a) (by omega) (by omega) (by omega)
  obtain ⟨s₃, hs₃, hcs₃⟩ := join_track hs₂ h₃ le_rfl (by omega) (by omega)
  obtain ⟨s₄, hs₄, hcs₄⟩ := join_track hs₃ h₄ le_rfl (by omega) (by omega)
  obtain ⟨s₅, hs₅, hcs₅⟩ := join_track hs₄ h₅ le_rfl (by omega) (by omega)
  have htotal : cost s₅ ≤ 5 * (1 / 2 : ℝ) ^ i := by
    rw [hcs₅, hcs₄, hcs₃, hcs₂, cost_reverse]
    dsimp only [r₁, r₃, r₅]
    rw [horizontal_cost, horizontal_cost, horizontal_cost]
    have hL : x - a = 1 := by omega
    have hR : b - y = 1 := by omega
    rw [hL, hR, Nat.cast_one, one_mul, one_mul]
    have hM : ((y - x : ℕ) : ℝ) * (1 / 2 : ℝ)^m ≤ (1 / 2 : ℝ)^(i + 1) := by
      have hb := cut_succ (i + 1)
      have hlen : y - x ≤ 32 ^ (i + 1) := by omega
      have hlen' : ((y - x : ℕ) : ℝ) ≤ (32 : ℝ) ^ (i + 1) := by exact_mod_cast hlen
      apply (mul_le_mul_of_nonneg_right hlen' (by positivity)).trans
      dsimp only [m]
      rw [pow_mul, ← mul_pow]
      norm_num
    have hstep : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ i := by
      rw [pow_succ]
      have : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
      linarith
    have h4 (j : ℕ) : ((4 : ℝ) ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
      rw [← inv_pow, one_div]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hnonneg : 0 ≤ ((4 : ℝ) ^ m)⁻¹ := by positivity
    linarith [h4 i, h4 (i + 1)]
  exact ⟨s₅, hs₅, htotal⟩

private lemma through_blocks (n : ℕ) :
    ∃ r : Transfer graph' (cutMean 0) (cutMean n),
      InTrack r 0 (2 * cut n) ∧ cost r ≤ 5 * ∑ i ∈ range n, (1 / 2 : ℝ) ^ i := by
  induction n with
  | zero => exact ⟨emptyTransfer _, by simp [InTrack, emptyTransfer],
      by simp [cost, emptyTransfer]⟩
  | succ n ih =>
    obtain ⟨r, hr, hcr⟩ := ih
    obtain ⟨s, hs, hcs⟩ := one_block n
    obtain ⟨t, ht, hct⟩ := join_track hr hs le_rfl (Nat.zero_le _)
      (by have := cut_space n; omega)
    exact ⟨t, ht, by rw [hct, Finset.sum_range_succ, mul_add]; exact add_le_add hcr hcs⟩

private lemma cut_dist (v : Vertex) : v.base ≤ graph'.dist v (rootLine depthCap 0) := by
  obtain ⟨p, hp⟩ := (connected depthCap).exists_walk_length_eq_dist (rootLine depthCap 0) v
  have h := Separator.walk_coord_bound p GridVertex.base fun x y h ↦ by
    have hb := base_adj h
    unfold gap at hb
    omega
  rwa [hp, SimpleGraph.dist_comm, show (rootLine depthCap 0).base = 0 by decide, zero_add] at h

private lemma graph_transient : IsTransient graph' := by
  classical
  let _ : Infinite Vertex := GridVertex.infinite depthCap
  let _ : graph'.LocallyFinite := fun v ↦ ((boundedDegree depthCap).choose_spec v).1.fintype
  let o := rootLine depthCap 0
  have hc := connected depthCap
  have hd : ∀ x, 0 < vertexDegree graph' x := WalkEnergy.degree_pos_of_connected hc
  refine ⟨inferInstance, o, (WalkEnergy.returnFinite_iff_bounded hd o).2 ⟨20, fun n ↦ ?_⟩⟩
  let f := WalkEnergy.green (G := graph') o n
  obtain ⟨t, ht⟩ := WalkEnergy.supportFinset (G := graph') f
    (WalkEnergy.green_finiteSupport hc o n)
  obtain ⟨r, _, hcr⟩ := through_blocks n
  let s := (t ∪ r.edges.image Prod.fst) ∪ r.edges.image Prod.snd
  have hs : ∀ x, f x ≠ 0 → x ∈ s ∧ graph'.neighborFinset x ⊆ s := by
    intro x hx
    obtain ⟨hm, hn⟩ := ht x hx
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hm),
      fun y hy ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (hn hy))⟩
  have h := lower_bound_from_transfer r f s fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  have hzero : cutMean n f = 0 := by
    apply mean_zero_off_support
    intro v hv
    have hv' := cut_dist v
    rw [hv] at hv'
    exact WalkEnergy.green_zero_of_dist o ((cut_le_base_power n).trans hv')
  have hroot : cutMean 0 f = f o := mean_zero 0 f
  rw [hroot, hzero, sub_zero] at h
  have hsum : (∑ i ∈ range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) n
    have hn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hc' : cost r ≤ 10 := by linarith
  have he := WalkEnergy.energy_green_le hd o n s hs
  have hsq := h.trans (mul_le_mul hc' he (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 10))
  have hnonneg : 0 ≤ f o := WalkEnergy.green_nonneg o n o
  change f o ≤ 20
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (lt_trans (by norm_num) hh)]

private lemma finite_initial (N : ℕ) : {v : Vertex | v.base < N}.Finite := by
  let d := (range N).sup depthCap
  have hlevel (v : {v : Vertex // v.base < N}) : v.val.level ≤ d :=
    v.val.level_le.trans (Finset.le_sup (Finset.mem_range.mpr v.property))
  have hcol (v : {v : Vertex // v.base < N}) : v.val.column < N * 2 ^ d := by
    apply lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).1 v.property)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hlevel v))
  have hbranch (v : {v : Vertex // v.base < N}) : v.val.branch < 4 ^ d :=
    v.val.branch_lt.trans_le (Nat.pow_le_pow_right (by decide) (hlevel v))
  let f (v : {v : Vertex // v.base < N}) : Fin (d + 1) × Fin (N * 2 ^ d) × Fin (4 ^ d) :=
    (⟨v.val.level, Nat.lt_succ_of_le (hlevel v)⟩, ⟨v.val.column, hcol v⟩,
      ⟨v.val.branch, hbranch v⟩)
  let _ : Finite {v : Vertex // v.base < N} := Finite.of_injective f (by
    intro u v he
    apply Subtype.ext
    apply ext_coord
    · exact congrArg (fun p : Fin (d + 1) × Fin (N * 2 ^ d) × Fin (4 ^ d) ↦ p.1.val) he
    · exact congrArg (fun p : Fin (d + 1) × Fin (N * 2 ^ d) × Fin (4 ^ d) ↦ p.2.1.val) he
    · exact congrArg (fun p : Fin (d + 1) × Fin (N * 2 ^ d) × Fin (4 ^ d) ↦ p.2.2.val) he)
  exact Set.toFinite _

private lemma two_pow_ge_succ (n : ℕ) : n + 1 ≤ 2 ^ n :=
  Nat.lt_pow_self (by decide)

private lemma cut_card_bound (n : ℕ) :
    Set.ncard {v : Vertex | v.base = cut n} ≤ 16 ^ n := by
  have hl (v : Vertex) (hv : v.base = cut n) : v.level ≤ n := by
    have h := v.level_le
    change v.level ≤ depthCap v.base at h
    simpa [hv, cap_cut] using h
  let f (v : Vertex) : Fin (2 ^ n) × Fin (2 ^ n) × Fin (4 ^ n) :=
    (⟨v.level % 2 ^ n, Nat.mod_lt _ (by positivity)⟩,
     ⟨v.column % 2 ^ n, Nat.mod_lt _ (by positivity)⟩,
     ⟨v.branch % 4 ^ n, Nat.mod_lt _ (by positivity)⟩)
  have hi : Set.InjOn f {v : Vertex | v.base = cut n} := by
    intro v hv w hw h
    have h₁ := congrArg (fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (4 ^ n) ↦ p.1.val) h
    have h₂ := congrArg (fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (4 ^ n) ↦ p.2.1.val) h
    have h₃ := congrArg (fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (4 ^ n) ↦ p.2.2.val) h
    have hvl := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hl v hv)) (two_pow_ge_succ n)
    have hwl := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hl w hw)) (two_pow_ge_succ n)
    change v.level % 2 ^ n = w.level % 2 ^ n at h₁
    rw [Nat.mod_eq_of_lt hvl, Nat.mod_eq_of_lt hwl] at h₁
    have hvc := Nat.mod_lt v.column (by positivity : 0 < 2 ^ v.level)
    have hwc := Nat.mod_lt w.column (by positivity : 0 < 2 ^ w.level)
    have hpow : 2 ^ v.level ∣ 2 ^ n := pow_dvd_pow _ (hl v hv)
    change v.column % 2 ^ n = w.column % 2 ^ n at h₂
    have hmod := congrArg (· % 2 ^ v.level) h₂
    rw [Nat.mod_mod_of_dvd _ hpow, Nat.mod_mod_of_dvd _ hpow] at hmod
    change v.column / 2 ^ v.level = cut n at hv
    change w.column / 2 ^ w.level = cut n at hw
    have hcol : v.column = w.column := by
      have h₄ := Nat.mod_add_div v.column (2 ^ v.level)
      have h₅ := Nat.mod_add_div w.column (2 ^ v.level)
      rw [← h₁] at hw
      rw [hmod, hv] at h₄
      rw [hw] at h₅
      exact h₄.symm.trans h₅
    have hvb := v.branch_lt.trans_le (Nat.pow_le_pow_right (by decide) (hl v hv))
    have hwb := w.branch_lt.trans_le (Nat.pow_le_pow_right (by decide) (hl w hw))
    change v.branch % 4 ^ n = w.branch % 4 ^ n at h₃
    rw [Nat.mod_eq_of_lt hvb, Nat.mod_eq_of_lt hwb] at h₃
    exact ext_coord h₁ hcol h₃
  have h := Set.ncard_le_ncard_of_injOn f (t := Set.univ) (fun _ _ ↦ trivial) hi
    (Set.toFinite _)
  refine h.trans ?_
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    ← mul_pow]
  norm_num

private lemma cut_ratio (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, q < cut n ∧ (2 : ℝ) * (16 : ℝ) ^ n / ((cut n - q : ℕ) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * (q + 1) : ℝ) (4 / ε))
  have hA : (2 * (q + 1) : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hB : 4 / ε < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn₁ : 2 * (q + 1) < n := by exact_mod_cast hA
  have hn₂ : n ≤ (32 : ℕ) ^ n := (Nat.lt_pow_self (by decide)).le
  have hq : q < cut n := by have := cut_succ n; omega
  have hD : (32 : ℝ)^n ≤ 2 * ((cut n - q : ℕ) : ℝ) := by
    have hNat : (32 : ℕ)^n ≤ 2 * (cut n - q) := by have := cut_succ n; omega
    exact_mod_cast hNat
  refine ⟨n, hq, (div_le_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq))).2 ?_⟩
  have hpow : (n : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast (Nat.le_succ n).trans (two_pow_ge_succ n)
  have hC := (div_lt_iff₀ hε).1 (hB.trans_le hpow)
  have hp : 0 ≤ (16 : ℝ)^n := by positivity
  have hprod : (16 : ℝ)^n * (2 : ℝ)^n = (32 : ℝ)^n := by rw [← mul_pow]; norm_num
  nlinarith [mul_le_mul_of_nonneg_left hC.le hp, mul_le_mul_of_nonneg_left hD hε.le]

private lemma no_transient_subtree (H : graph'.Subgraph) (hH : H.coe.IsTree) :
    ¬ IsTransient H.coe := by
  classical
  rintro ⟨hinf, o, ho⟩
  let _ : Infinite H.verts := hinf
  let _ : H.coe.LocallyFinite := fun v ↦
    let f (x : H.coe.neighborSet v) : graph'.neighborSet v.val :=
      ⟨x.val.val, H.coe_adj_sub v x.val x.property⟩
    let _ : Fintype (graph'.neighborSet v.val) :=
      ((boundedDegree depthCap).choose_spec v.val).1.fintype
    Fintype.ofInjective f (by
      intro x y h
      have he := congrArg (fun p : graph'.neighborSet v.val ↦ p.val) h
      change x.val.val = y.val.val at he
      exact Subtype.ext (Subtype.ext he))
  let a : H.verts → ℕ := fun v ↦ v.val.base
  have ha : ∀ x y, H.coe.Adj x y → a y ≤ a x + 1 := by
    intro x y h
    have hb := base_adj (H.coe_adj_sub x y h)
    change gap (a x) (a y) ≤ 1 at hb
    unfold gap at hb
    omega
  have hfinite (k : ℕ) : {v | a v < k}.Finite :=
    (finite_initial k).preimage (Subtype.val_injective.injOn)
  apply ho (Separator.recurrent_of_coord hH a ha hfinite o fun ε hε ↦ ?_)
  obtain ⟨n, hq, hr⟩ := cut_ratio (a o) ε hε
  refine ⟨cut n, hq, ?_⟩
  have hf : {v : Vertex | v.base = cut n}.Finite :=
    (finite_initial (cut n + 1)).subset fun v hv ↦ by change v.base = cut n at hv; simp [hv]
  have hm := Set.ncard_le_ncard_of_injOn Subtype.val
    (s := {v | a v = cut n}) (t := {v : Vertex | v.base = cut n})
    (fun _ hv ↦ hv) Subtype.val_injective.injOn hf
  have hm' : (Set.ncard {v | a v = cut n} : ℝ) ≤ (16 : ℝ)^n := by
    exact_mod_cast hm.trans (cut_card_bound n)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by norm_num))
    (Nat.cast_nonneg _)).trans hr

end Counterexample

/--
Resolved false: Carmesin, Federici and Georgakopoulos constructed a bounded-degree, transient,
Gromov-hyperbolic (even Liouville) graph every subtree of which is recurrent, answering Benjamini's
question in the negative. Source: I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture
notes), Open problem 1.62; resolution: J. Carmesin, B. Federici and A. Georgakopoulos, A Liouville
hyperbolic souvlaki, Electron. J. Probab. 22 (2017), no. 36, 1-19, doi:10.1214/17-EJP44,
arXiv:1603.06712, Theorem 6.1 (arXiv numbering): the graph Ψ̄ is a bounded degree transient
Gromov-hyperbolic graph that does not contain a transient subtree; Introduction: "Benjamini [Open
Problem 1.62] asks whether hyperbolicity is such a condition. We answer this in the negative",
https://arxiv.org/abs/1603.06712.
-/
public theorem transientHyperbolicHasTransientSubtree_refuted :
    ¬ transientHyperbolicHasTransientSubtree := by
  intro h
  obtain ⟨H, ht, hr⟩ := h Counterexample.Vertex Counterexample.graph'
    (GridVertex.connected _) (GridVertex.boundedDegree _) (GridVertex.hyperbolic _)
    Counterexample.graph_transient
  exact Counterexample.no_transient_subtree H ht hr

end MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008Wanted
