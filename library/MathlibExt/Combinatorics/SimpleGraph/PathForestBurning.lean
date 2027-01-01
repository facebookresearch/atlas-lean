/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burning a disjoint union of finite paths

Extended distance excludes the other components from a ball, including at radius zero.
The ordinary burning budget has radii `k-1,...,0`; the more general covering result takes
arbitrary nonnegative radii indexed by a finite type. Each assigned ball pays for a
consecutive interval. At square order the absence of slack forces unique coverage. On nonempty
path forests with positive path orders, the Boolean recurrence and the closed two-path formula
both characterize the same legal process.
-/

namespace SimpleGraph.PathBurning

open Finset
variable {I J V : Type*}

/-- **Path forest with specified component orders.** A vertex names its path and a position
on it. Only consecutive positions on the same path are adjacent. The order of a path
counts vertices, not edges.

Source: T. S. Tan and W. C. Teh, [*A note on graph burning of path forests*, §1, p. 2](https://arxiv.org/pdf/2312.10914v3#page=2). -/
@[expose] public def forest (n : I → ℕ) : SimpleGraph (Σ i, Fin (n i)) where
  Adj x y := x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by simp⟩

/-- **Adjacency decision on a path forest.** Compare the component names and check for
consecutive positions; no search for a walk is required.

Source: Tan and Teh, [§1, p. 2](https://arxiv.org/pdf/2312.10914v3#page=2), for the disjoint-path model. -/
public instance decidableAdj [DecidableEq I] (n : I → ℕ) : DecidableRel (forest n).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)))

/-- **Covering by a given family of radius budgets.** One center is chosen for each
budget and every vertex is within the assigned radius of at least one center. Centers
are not required to be distinct. On different components the distance is infinite.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, (1), Theorem 2 and Corollary 3,
p. 3](https://arxiv.org/pdf/1507.06524v1#page=3), distinguish a legal sequence of sources from a
covering sequence that certifies an upper bound. Bonato and Lidbetter, [§2, (1) and Lemma 1, pp.
3–4](https://arxiv.org/pdf/1707.09968v1#page=3), give the order and component lower bounds and a
cover formulation with radii bounded by the remaining times. Here the radii are arbitrary. -/
public def Coverable (G : SimpleGraph V) (r : J → ℕ) : Prop :=
  ∃ c : J → V, ∀ x, ∃ j, G.edist (c j) x ≤ (r j : ℕ∞)

/-- **Burnable in at most a given number of rounds.** Use one center for each round,
with radius $k-1-j$ for round $j$ numbered from zero. This is the closed-neighborhood
cover characterization, not a requirement that a redundant ignition be legal.
On a nonempty graph this is equivalent to legal burning in at most $k$ rounds. On the null graph
the exact-center condition holds only for $k=0$: there is nowhere to put a center at positive
budget, although the empty legal history has already covered the graph.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, (1), Theorem 2 and Corollary 3,
p. 3](https://arxiv.org/pdf/1507.06524v1#page=3), distinguish a legal sequence of sources from a
covering sequence that certifies an upper bound. Bonato and Lidbetter, [§2, (1) and Lemma 1, pp.
3–4](https://arxiv.org/pdf/1707.09968v1#page=3), give the order and component lower bounds and a
cover formulation with radii bounded by the remaining times. -/
@[expose] public def BurnableIn (G : SimpleGraph V) (k : ℕ) : Prop :=
  Coverable G (fun j : Fin k => k - 1 - j.val)

private lemma path_up (n : ℕ) (x y : Fin n) (le : x.val ≤ y.val) :
    (pathGraph n).edist x y ≤ ((y.val - x.val : ℕ) : ℕ∞) := by
  induction d : y.val - x.val generalizing y with
  | zero => have eq : x = y := Fin.ext (by omega); subst y; simp
  | succ d ih =>
    let z : Fin n := ⟨y.val - 1, by have h := y.isLt; omega⟩
    have step : (pathGraph n).Adj z y := pathGraph_adj.mpr (.inl (by dsimp [z]; omega))
    have h := ih z (by dsimp [z]; omega) (by dsimp [z]; omega)
    calc _ ≤ (pathGraph n).edist x z + (pathGraph n).edist z y := SimpleGraph.edist_triangle
         _ ≤ _ := by rw [edist_eq_one_iff_adj.mpr step]; simpa using add_le_add h (le_refl (1 : ℕ∞))

private lemma path_range (n : ℕ) (x y : Fin n) (r : ℕ)
    (lo : x.val ≤ y.val + r) (hi : y.val ≤ x.val + r) :
    (pathGraph n).edist x y ≤ (r : ℕ∞) := by
  rcases le_total x.val y.val with h | h
  · exact (path_up n x y h).trans (ENat.natCast_le_natCast.mpr (by omega))
  · rw [edist_comm]; exact (path_up n y x h).trans (ENat.natCast_le_natCast.mpr (by omega))

private def inPath (n : I → ℕ) (i : I) : pathGraph (n i) ↪g forest n where
  toFun := fun x => (⟨i, x⟩ : Σ j, Fin (n j))
  inj' := fun _ _ h => by simpa using h
  map_rel_iff' := by
    intro u v
    exact (and_iff_right (rfl : i = i)).trans pathGraph_adj.symm

private lemma extent (n : I → ℕ) {x y : Σ i, Fin (n i)} (p : (forest n).Walk x y) :
    x.1 = y.1 ∧ x.2.val ≤ y.2.val + p.length ∧ y.2.val ≤ x.2.val + p.length := by
  induction p with
  | nil => simp
  | @cons x z y edge tail ih =>
    rw [Walk.length_cons]; obtain ⟨idx, step⟩ := edge
    exact ⟨idx.trans ih.1, by rcases step with h | h <;> omega,
      by rcases step with h | h <;> omega⟩

/-- **Balls in a path forest are clipped intervals.** A vertex is in the radius-$r$ ball
at another vertex exactly when the path indices agree and their position difference
is at most $r$ in both directions. This includes singletons and arbitrary endpoints.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, Theorem 10, p.
7](https://arxiv.org/pdf/1507.06524v1#page=7), use the fact that a path ball of radius $r$
covers at most $2r+1$ vertices and construct a matching cover. The clipped-interval statement
here also records equality of component labels. -/
public theorem ball_iff (n : I → ℕ) (x y : Σ i, Fin (n i)) (r : ℕ) :
    (forest n).edist x y ≤ (r : ℕ∞) ↔
    x.1 = y.1 ∧ x.2.val ≤ y.2.val + r ∧ y.2.val ≤ x.2.val + r := by
  constructor
  · intro h
    obtain ⟨p, len⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) h)
    have bd := ENat.natCast_le_natCast.mp (len.trans_le h); obtain ⟨eq, le, ge⟩ := extent n p
    exact ⟨eq, by omega, by omega⟩
  · rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩; rintro ⟨h, le, ge⟩
    change i = j at h; subst j
    exact ((inPath n i).toHom.edist_le a b).trans (path_range _ a b r le ge)

private lemma place (n : ℕ) (pos : 0 < n) (r : J → ℕ) (S : Finset J) :
    ∃ c : J → Fin n, ∀ x : Fin n, x.val < ∑ j ∈ S, (2 * r j + 1) →
      ∃ j ∈ S, (c j).val ≤ x.val + r j ∧ x.val ≤ (c j).val + r j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, pos⟩, by simp⟩
  | @insert j S fresh ih =>
    obtain ⟨old, ok⟩ := ih; let used := ∑ h ∈ S, (2 * r h + 1)
    let next : Fin n :=
      ⟨min (used + r j) (n - 1), by have := min_le_right (used + r j) (n - 1); omega⟩
    refine ⟨Function.update old j next, fun x hx => ?_⟩
    by_cases earlier : x.val < used
    · obtain ⟨h, mem, lo, hi⟩ := ok x earlier; have ne : h ≠ j := fun e => fresh (e ▸ mem)
      exact ⟨h, mem_insert_of_mem mem, by simpa [Function.update_of_ne ne] using lo,
        by simpa [Function.update_of_ne ne] using hi⟩
    · refine ⟨j, mem_insert_self .., ?_⟩; rw [Function.update_self]
      rw [sum_insert fresh] at hx; change x.val < 2 * r j + 1 + used at hx
      have xn := x.isLt; dsimp [next]; omega

section Allocation
variable [Fintype J] [DecidableEq I]

/-- **Radius allocation criterion for path forests.** A family of balls covers a disjoint
union of positive-order paths exactly when each radius can be assigned to one path so
that the total assigned capacity $2r+1$ on each path is at least its order. Unused
capacity on one path cannot cover another path. Radii may repeat and may be zero.

Source: Bonato, Janssen and Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15
and Theorem 16, pp. 12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd
capacity to a component of a maximal path forest and test containment. The numbering is that of
the three-author preprint. Bonato and Kamali, [Lemmas 10–11, pp.
12–13](https://arxiv.org/pdf/1811.04449v2#page=12), assign fires to paths in a bin-covering
approximation with different capacities and round conventions. Tan and Teh, [*A note on graph
burning of path forests*, pp. 2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique
coverage, exact odd-capacity partitions at square order, and a recursion on the largest
capacity. The equivalence here applies to any finite family of radii, including repeated and
zero radii. -/
public theorem coverable_iff (n : I → ℕ) (pos : ∀ i, 0 < n i) (r : J → ℕ) :
    Coverable (forest n) r ↔ ∃ a : J → I, ∀ i, n i ≤ ∑ j, if a j = i then 2 * r j + 1 else 0 := by
  classical
  constructor
  · rintro ⟨c, covers⟩; refine ⟨fun j => (c j).1, fun i => ?_⟩
    let slots := univ.filter (fun j => (c j).1 = i)
    let seg (j : J) := Ico ((c j).2.val - r j) ((c j).2.val + r j + 1)
    have sub : range (n i) ⊆ slots.biUnion seg := by
      intro x hx; obtain ⟨j, dist⟩ := covers ⟨i, ⟨x, mem_range.mp hx⟩⟩
      obtain ⟨eq, lo, hi⟩ := (ball_iff ..).mp dist
      refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, eq⟩, ?_⟩
      change (c j).2.val ≤ x + r j at lo; change x ≤ (c j).2.val + r j at hi
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have bound (j : J) : (seg j).card ≤ 2 * r j + 1 := by simp only [seg, Nat.card_Ico]; omega
    calc n i = (range (n i)).card := (card_range _).symm
         _ ≤ _ := card_le_card sub
         _ ≤ _ := card_biUnion_le
         _ ≤ ∑ j ∈ slots, (2 * r j + 1) := sum_le_sum (fun j _ => bound j)
         _ = _ := by simp [slots, sum_filter]
  · rintro ⟨a, budget⟩
    have pack (i : I) := place (n i) (pos i) r (univ.filter (fun j => a j = i))
    choose center ok using pack
    refine ⟨fun j => ⟨a j, center (a j) j⟩, ?_⟩
    rintro ⟨i, x⟩
    obtain ⟨j, mem, lo, hi⟩ := ok i x (by rw [sum_filter]; exact x.isLt.trans_le (budget i))
    have eq : a j = i := (mem_filter.mp mem).2; subst i
    exact ⟨j, (ball_iff ..).mpr ⟨rfl, lo, hi⟩⟩

end Allocation

private lemma reverse_time (G : SimpleGraph V) (k : ℕ) :
    BurnableIn G k ↔ Coverable G (fun j : Fin k => j.val) := by
  constructor
  · rintro ⟨c, h⟩; refine ⟨fun j => c j.rev, fun x => ?_⟩; obtain ⟨j, b⟩ := h x
    have ar : j.rev.val = k - 1 - j.val := by rw [Fin.val_rev]; omega
    exact ⟨j.rev, by simpa only [Fin.rev_rev, ar] using b⟩
  · rintro ⟨c, h⟩; refine ⟨fun j => c j.rev, fun x => ?_⟩; obtain ⟨j, b⟩ := h x
    refine ⟨j.rev, ?_⟩; have ar : k - 1 - j.rev.val = j.val := by rw [Fin.val_rev]; omega
    simpa only [Fin.rev_rev, ar] using b

/-- **Odd capacities allocated to one path.** A map from the radii $0,\dots,k-1$ to
component names assigns each ball to a single path. This sum is the total number of
positions its assigned balls could cover before overlaps and endpoint clipping.

Source: Bonato, Janssen and Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15
and Theorem 16, pp. 12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd
capacity to a component of a maximal path forest and test containment. The numbering is that of
the three-author preprint. Tan and Teh, [*A note on graph burning of path forests*, pp.
2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique coverage, exact odd-capacity
partitions at square order, and a recursion on the largest capacity. -/
@[expose] public def load [DecidableEq I] {k : ℕ} (a : Fin k → I) (i : I) : ℕ :=
  ∑ j, if a j = i then 2 * j.val + 1 else 0

/-- **Exact burning test for arbitrary path orders.** A forest of positive-order paths
is burnable in at most $k$ rounds exactly when the first $k$ odd positive integers can
be allocated among its components so that each component receives at least its order.
There is no assumption that the total order is a square.
For a nonempty forest this is legal burnability in at most $k$ rounds. With no components both
sides hold only for $k=0$, by the exact-center convention.

Source: Bonato, Janssen and Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15
and Theorem 16, pp. 12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd
capacity to a component of a maximal path forest and test containment. The numbering is that of
the three-author preprint. Tan and Teh, [*A note on graph burning of path forests*, pp.
2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique coverage, exact odd-capacity
partitions at square order, and a recursion on the largest capacity. The inequality allows slack
on any component. -/
public theorem burnable_iff [DecidableEq I] (n : I → ℕ) (pos : ∀ i, 0 < n i) (k : ℕ) :
    BurnableIn (forest n) k ↔ ∃ a : Fin k → I, ∀ i, n i ≤ load a i :=
  (reverse_time _ _).trans (coverable_iff n pos _)

private lemma capacity (k : ℕ) : (∑ j : Fin k, (2 * j.val + 1)) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
private lemma sum_load [Fintype I] [DecidableEq I] {k : ℕ} (a : Fin k → I) :
    ∑ i, load a i = k ^ 2 := by
  simp only [load]; rw [sum_comm]; simpa using capacity k

/-- **Order and component lower bounds on a burning budget.** If a forest of nonempty
paths burns within $k$ rounds, it has at most $k$ paths and at most $k^2$ vertices.
These two necessary conditions alone need not suffice.

Source: Bonato and Lidbetter, [§2, (1) and Lemma 1, pp.
3–4](https://arxiv.org/pdf/1707.09968v1#page=3), give the order and component lower bounds and a
cover formulation with radii bounded by the remaining times. -/
public theorem budget_bounds [Fintype I] (n : I → ℕ) (pos : ∀ i, 0 < n i) {k : ℕ}
    (h : BurnableIn (forest n) k) : Fintype.card I ≤ k ∧ ∑ i, n i ≤ k ^ 2 := by
  classical
  obtain ⟨a, ok⟩ := (burnable_iff n pos k).mp h
  have onto : Function.Surjective a := by
    intro i; by_contra! bad
    have eq : load a i = 0 := by simp [load, bad]
    have := ok i; have := pos i; omega
  exact ⟨by simpa using Fintype.card_le_of_surjective a onto,
    (sum_le_sum (s := univ) (fun i _ => ok i)).trans_eq (sum_load a)⟩

/-- **Exact partition at square order.** If the component orders sum to $k^2$, burning
in $k$ rounds is equivalent to partitioning the odd capacities into groups summing
exactly to the given orders. Every feasible allocation is tight on every component.

Source: Tan and Teh, [*A note on graph burning of path forests*, pp.
2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique coverage, exact odd-capacity
partitions at square order, and a recursion on the largest capacity. Bonato, Janssen and
Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15 and Theorem 16, pp.
12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd capacity to a
component of a maximal path forest and test containment. The numbering is that of the
three-author preprint. -/
public theorem square_iff [Fintype I] [DecidableEq I] (n : I → ℕ) (pos : ∀ i, 0 < n i)
    (k : ℕ) (square : ∑ i, n i = k ^ 2) :
    BurnableIn (forest n) k ↔ ∃ a : Fin k → I, ∀ i, n i = load a i := by
  rw [burnable_iff n pos]; constructor
  · rintro ⟨a, lo⟩
    exact ⟨a, fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => lo j)).mp
      (square.trans (sum_load a).symm) i (mem_univ i)⟩
  · rintro ⟨a, h⟩; exact ⟨a, fun i => (h i).le⟩

/-- **Burning a single path.** A positive-order path $P_n$ burns within $k$ rounds
exactly when $n\le k^2$, equivalently its minimum budget is $\lceil\sqrt n\rceil$.
The graph here is Mathlib's path graph on `Fin n`.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, Theorem 10, p.
7](https://arxiv.org/pdf/1507.06524v1#page=7), use the fact that a path ball of radius $r$
covers at most $2r+1$ vertices and construct a matching cover. -/
public theorem path_iff (n k : ℕ) (pos : 0 < n) : BurnableIn (pathGraph n) k ↔ n ≤ k ^ 2 := by
  let e : pathGraph n ≃g forest (fun _ : Unit => n) := {
    toEquiv := { toFun := fun x => ⟨(), x⟩, invFun := fun x => x.2,
                 left_inv := fun _ => rfl, right_inv := by rintro ⟨⟨⟩, x⟩; rfl }
    map_rel_iff' := (inPath (fun _ : Unit => n) ()).map_rel_iff }
  have iso : BurnableIn (pathGraph n) k ↔ BurnableIn (forest (fun _ : Unit => n)) k := by
    constructor
    · rintro ⟨c, h⟩; refine ⟨fun j => e (c j), fun x => ?_⟩
      obtain ⟨j, b⟩ := h (e.symm x)
      exact ⟨j, by simpa using (e.edist_eq (c j) (e.symm x)).le.trans b⟩
    · rintro ⟨c, h⟩; refine ⟨fun j => e.symm (c j), fun x => ?_⟩
      obtain ⟨j, b⟩ := h (e x); exact ⟨j, by simpa using (e.symm.edist_eq (c j) (e x)).le.trans b⟩
  rw [iso, burnable_iff _ (fun _ => pos)]; constructor
  · rintro ⟨a, h⟩; simpa [load, capacity] using h ()
  · intro h; exact ⟨fun _ => (), fun _ => by simpa [load, capacity] using h⟩

private lemma load_last [DecidableEq I] {k : ℕ} (a : Fin (k + 1) → I) (i : I) :
    load a i = load (fun j : Fin k => a j.castSucc) i +
      if a (Fin.last k) = i then 2 * k + 1 else 0 := by
  simp only [load, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- **Decision procedure on residual path orders.** Assign the largest remaining odd
capacity to one component, subtract it with truncation at zero, and recurse on smaller
capacities. At zero rounds accept exactly the all-zero demand. This finite search tests
allocations, not center locations. No complexity guarantee is asserted.

Source: Bonato, Janssen and Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15
and Theorem 16, pp. 12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd
capacity to a component of a maximal path forest and test containment. The numbering is that of
the three-author preprint. Tan and Teh, [*A note on graph burning of path forests*, pp.
2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique coverage, exact odd-capacity
partitions at square order, and a recursion on the largest capacity. This decision procedure
works backwards by truncated subtraction; no running-time bound is asserted. -/
@[expose] public def check [Fintype I] [DecidableEq I] : ℕ → (I → ℕ) → Bool
  | 0, n => decide (∀ i, n i = 0)
  | k + 1, n => decide (∃ i, check k (Function.update n i (n i - (2 * k + 1))) = true)

private lemma check_iff [Fintype I] [DecidableEq I] (n : I → ℕ) (k : ℕ) :
    check k n = true ↔ ∃ a : Fin k → I, ∀ i, n i ≤ load a i := by
  induction k generalizing n with
  | zero => simp [check, load]
  | succ k ih =>
    simp only [check, decide_eq_true_eq]; constructor
    · rintro ⟨i, h⟩; obtain ⟨a, ok⟩ := (ih _).mp h; refine ⟨Fin.lastCases i a, fun t => ?_⟩
      rw [load_last]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      change n t ≤ load a t + (if i = t then 2 * k + 1 else 0)
      have le := ok t; by_cases e : t = i
      · subst t; rw [Function.update_self] at le; simp; omega
      · rw [Function.update_of_ne e] at le; simpa [Ne.symm e] using le
    · rintro ⟨a, ok⟩; let i := a (Fin.last k)
      refine ⟨i, (ih _).mpr ⟨fun j => a j.castSucc, fun t => ?_⟩⟩
      have le := ok t; rw [load_last] at le; by_cases e : t = i
      · subst t; rw [Function.update_self]; change _ ≤ _; simp [i] at le ⊢; omega
      · rw [Function.update_of_ne e]; simpa [i, show a (Fin.last k) ≠ t from Ne.symm e] using le

/-- **Correctness of the burning decision procedure.** For positive component orders,
the Boolean allocation test accepts if and only if the actual path forest is burnable
within the given number of rounds, measured by the extended-distance cover condition.
When the forest is nonempty, acceptance is equivalent to a legal history of at most $k$ rounds.
With no components it accepts exactly at zero rounds.

Source: Bonato, Janssen and Roshanbin, [*Burning a Graph Is Hard*, arXiv v1, §4, Algorithm 15
and Theorem 16, pp. 12–13](https://arxiv.org/pdf/1511.06774v1#page=12), assign the largest odd
capacity to a component of a maximal path forest and test containment. The numbering is that of
the three-author preprint. Bonato and Kamali, [Lemmas 10–11, pp.
12–13](https://arxiv.org/pdf/1811.04449v2#page=12), assign fires to paths in a bin-covering
approximation with different capacities and round conventions. Here the backward recurrence is
verified against the exact metric cover condition. -/
public theorem check_spec [Fintype I] [DecidableEq I] (n : I → ℕ) (pos : ∀ i, 0 < n i) (k : ℕ) :
    check k n = true ↔ BurnableIn (forest n) k := (check_iff n k).trans (burnable_iff n pos k).symm

private def Attain (k s : ℕ) : Prop := ∃ a : Fin k → Bool, load a true = s
private instance (k s : ℕ) : Decidable (Attain k s) :=
  inferInstanceAs (Decidable (∃ a : Fin k → Bool, load a true = s))
private lemma attain_le {k s : ℕ} (h : Attain k s) : s ≤ k ^ 2 := by
  obtain ⟨a, rfl⟩ := h; rw [← capacity]; apply sum_le_sum
  intro j _; split_ifs <;> omega
private lemma attain_succ (k z : ℕ) :
    Attain (k + 1) z ↔ Attain k z ∨ ∃ t, Attain k t ∧ z = t + (2 * k + 1) := by
  constructor
  · rintro ⟨a, sz⟩; rw [load_last] at sz; cases e : a (Fin.last k) with
    | false => exact Or.inl ⟨_, by simpa [e] using sz⟩
    | true => exact Or.inr ⟨_, ⟨_, rfl⟩, by simpa [e] using sz.symm⟩
  · rintro (⟨a, rfl⟩ | ⟨t, ⟨a, rfl⟩, rfl⟩)
    · exact ⟨Fin.lastCases false a, by rw [load_last]; simp⟩
    · exact ⟨Fin.lastCases true a, by rw [load_last]; simp⟩

-- For two paths, the subset sums miss exactly two and its complementary sum.
private lemma attainable (k : ℕ) (ge : 2 ≤ k) (s : ℕ) :
    Attain k s ↔ s ≤ k ^ 2 ∧ s ≠ 2 ∧ s + 2 ≠ k ^ 2 := by
  have base (k : ℕ)
      (h : ∀ s : Fin (k ^ 2 + 1), Attain k s ↔ s.val ≠ 2 ∧ s.val + 2 ≠ k ^ 2) (s : ℕ) :
      Attain k s ↔ s ≤ k ^ 2 ∧ s ≠ 2 ∧ s + 2 ≠ k ^ 2 := by
    by_cases le : s ≤ k ^ 2
    · simpa [le] using h ⟨s, Nat.lt_succ_of_le le⟩
    · exact iff_of_false (fun a => le (attain_le a)) (fun a => le a.1)
  have step (k : ℕ) (hk : 4 ≤ k)
      (ih : ∀ s, Attain k s ↔ s ≤ k ^ 2 ∧ s ≠ 2 ∧ s + 2 ≠ k ^ 2) (s : ℕ) :
      Attain (k + 1) s ↔ s ≤ (k + 1) ^ 2 ∧ s ≠ 2 ∧ s + 2 ≠ (k + 1) ^ 2 := by
    have high : 2 * k + 5 < k ^ 2 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk; ring_nf; omega
    rw [attain_succ]; simp only [ih]; have sz : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    rw [sz]; constructor
    · rintro (old | ⟨t, old, rfl⟩) <;> omega
    · rintro ⟨le, notTwo, notC⟩; by_cases ok : s ≤ k ^ 2 ∧ s + 2 ≠ k ^ 2
      · exact Or.inl ⟨ok.1, notTwo, ok.2⟩
      · exact Or.inr ⟨s - (2 * k + 1), by omega, by omega⟩
  match k with
  | 0 | 1 => omega
  | 2 => exact base 2 (by decide +kernel) s
  | 3 => exact base 3 (by decide +kernel) s
  | x + 4 =>
    induction x generalizing s with
    | zero => exact base 4 (by decide +kernel) s
    | succ x ih => exact step (x + 4) (by omega) (fun s => ih s (by omega)) s

private lemma two_iff_exists (a b k : ℕ) (pa : 0 < a) (pb : 0 < b) :
    BurnableIn (forest (fun i : Bool => if i then a else b)) k ↔
      ∃ s, Attain k s ∧ a ≤ s ∧ b + s ≤ k ^ 2 := by
  have pos : ∀ i : Bool, 0 < (if i then a else b) := by rintro (_ | _) <;> assumption
  rw [burnable_iff _ pos]; constructor
  · rintro ⟨f, h⟩; refine ⟨_, ⟨f, rfl⟩, h true, ?_⟩
    have total := sum_load f; rw [Fintype.sum_bool] at total; have lo := h false; dsimp at lo; omega
  · rintro ⟨s, ⟨f, rfl⟩, lo, hi⟩; refine ⟨f, ?_⟩; rintro (_ | _)
    · have total := sum_load f; rw [Fintype.sum_bool] at total; dsimp; omega
    · exact lo

/-- **Two-path burning, including the exceptional pair.** For $k\ge2$, two positive-order
paths of orders $a,b$ can burn within $k$ rounds exactly when $a+b\le k^2$ and, if
equality holds, neither order is two. In particular the sole obstruction at square order
is the unordered pair $2,k^2-2$; it disappears when there is slack.

Source: Tan and Teh, [*Graph burning: Tight bounds on the burning numbers of path forests and
spiders*, Lemma 3.1, p. 9](https://arxiv.org/pdf/1910.04399v1#page=9), establish the two-path
exception for orders at most the square, including slack. -/
public theorem two_paths (a b k : ℕ) (pa : 0 < a) (pb : 0 < b) (ge : 2 ≤ k) :
    BurnableIn (forest (fun i : Bool => if i then a else b)) k ↔
      a + b ≤ k ^ 2 ∧ (a + b = k ^ 2 → a ≠ 2 ∧ b ≠ 2) := by
  rw [two_iff_exists a b k pa pb]; simp only [attainable k ge]
  constructor
  · rintro ⟨s, ⟨bd, notTwo, notC⟩, lo, hi⟩; omega
  · rintro ⟨le, exc⟩
    by_cases fit : a ≠ 2 ∧ a + 2 ≠ k ^ 2
    · exact ⟨a, by omega⟩
    · have gap : k ^ 2 = 4 ∨ 9 ≤ k ^ 2 := by
        rcases ge.eq_or_lt with e | lt
        · subst k; decide
        · exact .inr (by simpa [pow_two] using Nat.mul_self_le_mul_self (show 3 ≤ k by omega))
      exact ⟨a + 1, by omega⟩

/-- **Burned set after a sequence of rounds.** Record the newest ignition at the head of
the list. At each round fire at the chosen vertex and at the neighbors of every vertex
burned in a previous round; previously burned vertices remain burned. The empty history
burns nothing.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, pp. 2–3 and
(1)](https://arxiv.org/pdf/1507.06524v1#page=2), for the round convention and the
closed-neighborhood description. -/
@[expose] public def burned (G : SimpleGraph V) : List V → Set V
  | [] => ∅
  | x :: l => {v | v = x ∨ v ∈ burned G l ∨ ∃ u ∈ burned G l, G.Adj u v}

/-- **Legal ignition history.** At each round the chosen vertex must not have burned in
an earlier round. Vertices reached by spread in the same round are eligible at the time
of choice. The list stores the most recent round first.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, pp. 2–3 and
(1)](https://arxiv.org/pdf/1507.06524v1#page=2), for the round convention and the
closed-neighborhood description. -/
@[expose] public def Legal (G : SimpleGraph V) : List V → Prop
  | [] => True
  | x :: l => Legal G l ∧ x ∉ burned G l

private lemma split_dist (G : SimpleGraph V) {x y : V} (r : ℕ) :
    G.edist x y ≤ ((r + 1 : ℕ) : ℕ∞) ↔ G.edist x y ≤ (r : ℕ∞) ∨
      ∃ z, G.Adj z y ∧ G.edist x z ≤ (r : ℕ∞) := by
  constructor
  · intro h; obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
    have bound := ENat.natCast_le_natCast.mp (hp.trans_le h)
    by_cases trivialWalk : p.Nil
    · left; have e := trivialWalk.eq; subst y; simp
    · right; refine ⟨p.penultimate, p.adj_penultimate trivialWalk, p.dropLast.edist_le.trans ?_⟩
      apply ENat.natCast_le_natCast.mpr
      have eq := Walk.length_dropLast_add_one trivialWalk
      omega
  · rintro (h | ⟨z, adj, h⟩)
    · exact h.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ _))
    · apply (G.edist_triangle (v := z)).trans; rw [edist_eq_one_iff_adj.mpr adj, Nat.cast_add_one]
      exact add_le_add h le_rfl

/-- **Radius description of the dynamic process.** A vertex burns after the recorded
rounds if and only if one of their sources reaches it within its remaining time.
This equality of burned sets also holds for histories with redundant ignitions.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, pp. 2–3 and
(1)](https://arxiv.org/pdf/1507.06524v1#page=2), for the round convention and the
closed-neighborhood description. -/
public theorem mem_burned (G : SimpleGraph V) (l : List V) (y : V) : y ∈ burned G l ↔
    ∃ j : Fin l.length, G.edist (l.get j) y ≤ (j.val : ℕ∞) := by
  induction l generalizing y with
  | nil => simp [burned]
  | cons x l ih =>
    constructor
    · rintro (rfl | old | ⟨z, old, adj⟩)
      · exact ⟨0, by simp⟩
      · obtain ⟨j, h⟩ := (ih y).mp old; exact ⟨j.succ, (split_dist G j.val).mpr (.inl h)⟩
      · obtain ⟨j, h⟩ := (ih z).mp old; exact ⟨j.succ, (split_dist G j.val).mpr (.inr ⟨z, adj, h⟩)⟩
    · rintro ⟨j, h⟩; cases j using Fin.cases with
      | zero => have eq : x = y := edist_eq_zero_iff.mp (le_bot_iff.mp h); exact .inl eq.symm
      | succ j =>
        rcases (split_dist G j.val).mp h with old | ⟨z, adj, old⟩
        · exact .inr (.inl ((ih y).mpr ⟨j, old⟩))
        · exact .inr (.inr ⟨z, (ih z).mpr ⟨j, old⟩, adj⟩)

private lemma repair (G : SimpleGraph V) (l : List V) : ∃ u : List V, Legal G u ∧
    u.length ≤ l.length ∧
      (burned G u = Set.univ ∨ (u.length = l.length ∧ burned G l ⊆ burned G u)) := by
  classical
  induction l with
  | nil => exact ⟨[], trivial, le_rfl, .inr ⟨rfl, Set.Subset.rfl⟩⟩
  | cons x l ih =>
    obtain ⟨u, leg, sz, done | ⟨len, sub⟩⟩ := ih
    · exact ⟨u, leg, sz.trans (Nat.le_succ _), .inl done⟩
    by_cases all : burned G u = Set.univ
    · exact ⟨u, leg, sz.trans (Nat.le_succ _), .inl all⟩
    have fresh : ∃ v, v ∉ burned G u := by simpa [Set.eq_univ_iff_forall] using all
    -- A redundant source can be moved: its vertex is already in the old fire.
    by_cases used : x ∈ burned G u
    · obtain ⟨v, hv⟩ := fresh; refine ⟨v::u, ⟨leg, hv⟩, by simp [len], .inr ⟨by simp [len], ?_⟩⟩
      rintro y (rfl | old | ⟨z, old, adj⟩)
      · exact .inr (.inl used)
      · exact .inr (.inl (sub old))
      · exact .inr (.inr ⟨z, sub old, adj⟩)
    · refine ⟨x::u, ⟨leg, used⟩, by simp [len], .inr ⟨by simp [len], ?_⟩⟩
      rintro y (rfl | old | ⟨z, old, adj⟩)
      · exact .inl rfl
      · exact .inr (.inl (sub old))
      · exact .inr (.inr ⟨z, sub old, adj⟩)

/-- **A cover budget is equivalent to legal burning in at most that many rounds.** On a
nonempty graph a covering sequence can be repaired to ignite only previously unburned
vertices, or stop early when all vertices are burned. Conversely a successful legal
history of at most $k$ rounds certifies the $k$-round cover budget. No finiteness or
connectivity assumption on the graph is needed.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, (1), Theorem 2 and Corollary 3,
p. 3](https://arxiv.org/pdf/1507.06524v1#page=3), distinguish a legal sequence of sources from a
covering sequence that certifies an upper bound. Bonato and Lidbetter, [§2, (1) and Lemma 1, pp.
3–4](https://arxiv.org/pdf/1707.09968v1#page=3), give the order and component lower bounds and a
cover formulation with radii bounded by the remaining times. The repair here is proved for
arbitrary nonempty graphs and may stop early. -/
public theorem legal_iff [Nonempty V] (G : SimpleGraph V) (k : ℕ) : BurnableIn G k ↔
    ∃ l : List V, Legal G l ∧ l.length ≤ k ∧ burned G l = Set.univ := by
  classical
  rw [reverse_time]; constructor
  · rintro ⟨c, h⟩; let l := List.ofFn c
    have endset : burned G l = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr; intro y; obtain ⟨j, b⟩ := h y
      exact (mem_burned G l y).mpr ⟨⟨j.val, by simp [l]⟩,
        by simpa [l, List.get_ofFn] using b⟩
    obtain ⟨u, leg, sz, done | ⟨_, sub⟩⟩ := repair G l
    · exact ⟨u, leg, by simpa [l] using sz, done⟩
    · exact ⟨u, leg, by simpa [l] using sz, Set.eq_univ_of_univ_subset (endset ▸ sub)⟩
  · rintro ⟨l, _, len, done⟩
    let c (j : Fin k) := if h : j.val < l.length then l.get ⟨j.val, h⟩ else Classical.arbitrary V
    refine ⟨c, fun y => ?_⟩
    obtain ⟨j, b⟩ := (mem_burned G l y).mp (done ▸ Set.mem_univ _)
    exact ⟨⟨j.val, j.isLt.trans_le len⟩, by simpa [c, j.isLt] using b⟩

/-- **Minimum round count for two paths.** Let the paths have positive orders $a$ and $b$, and
put $N=a+b$. Let $m$ be the ceiling of $\sqrt N$, computed as $1+\lfloor\sqrt{N-1}\rfloor$.
The optimum is $m+1$ exactly when $N=m^2$ and one path has order two; otherwise it is
$m$. The result is a least feasible budget, not just an upper bound.

Source: Tan and Teh, [*Graph burning: Tight bounds on the burning numbers of path forests and
spiders*, Lemma 3.1, p. 9](https://arxiv.org/pdf/1910.04399v1#page=9), establish the two-path
exception for orders at most the square, including slack. The minimum follows by combining this
criterion with the total-capacity lower bound. -/
public theorem least_two_paths (a b : ℕ) (pa : 0 < a) (pb : 0 < b) :
    let m := (a + b - 1).sqrt + 1
    IsLeast {k | BurnableIn (forest (fun i : Bool => if i then a else b)) k}
      (if a + b = m ^ 2 ∧ (a = 2 ∨ b = 2) then m + 1 else m) := by
  intro m
  have ceiling (k : ℕ) : m ≤ k ↔ a + b ≤ k ^ 2 := by
    change (a + b - 1).sqrt + 1 ≤ k ↔ _; rw [Nat.succ_le_iff, Nat.sqrt_lt']; omega
  have small : 2 ≤ m := by
    have low : 1 ^ 2 ≤ a + b - 1 := by norm_num; omega
    have h := Nat.le_sqrt'.mpr low; change 2 ≤ (a + b - 1).sqrt + 1; omega
  have bound := (ceiling m).mp le_rfl
  have cap {k} (h : BurnableIn (forest (fun i : Bool => if i then a else b)) k) : m ≤ k := by
    obtain ⟨s, _, lo, hi⟩ := (two_iff_exists a b k pa pb).mp h; exact (ceiling k).mpr (by omega)
  by_cases exc : a + b = m ^ 2 ∧ (a = 2 ∨ b = 2)
  · rw [ite_eq_left exc]; refine ⟨(two_paths a b (m + 1) pa pb (by omega)).mpr ?_, ?_⟩
    · have strict : a + b < (m + 1) ^ 2 := by rw [exc.1]; nlinarith
      exact ⟨strict.le, fun h => (strict.ne h).elim⟩
    · intro k h; have low := cap h; by_contra! bad; have eq : k = m := by omega
      subst k; have impossible := ((two_paths a b m pa pb small).mp h).2 exc.1; tauto
  · rw [ite_eq_right exc]
    exact ⟨(two_paths a b m pa pb small).mpr ⟨bound, by tauto⟩, fun _ h => cap h⟩

/-- **Finite simulation of burning rounds.** On an explicitly finite graph, iterate a
one-edge spread and add the current source. Membership in this computed set is exactly
membership in the dynamic burned set, even for a redundant history.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, pp. 2–3 and
(1)](https://arxiv.org/pdf/1507.06524v1#page=2), for the round convention and the
closed-neighborhood description. The finite simulator and its correctness are formulated here. -/
@[expose] public def simulate [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Finset V
  | [] => ∅
  | x :: l => let s := simulate G l; insert x (s ∪ s.biUnion (fun y => G.neighborFinset y))

/-- **Correctness of finite fire propagation.** The finite simulator computes the same
set as the round-by-round burning dynamics, with the newest source first in the list.

Source: Bonato, Janssen and Roshanbin, [*How to Burn a Graph*, pp. 2–3 and
(1)](https://arxiv.org/pdf/1507.06524v1#page=2), for the round convention and the
closed-neighborhood description. The finite simulator and its correctness are formulated here. -/
public theorem mem_simulate [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (v : V) : v ∈ simulate G l ↔ v ∈ burned G l := by
  induction l generalizing v with
  | nil => simp [simulate, burned]
  | cons x l ih =>
    simp only [simulate, mem_insert, mem_union, mem_biUnion, mem_neighborFinset, ih]; rfl

private def hits (n : I → ℕ) (x y : Σ i, Fin (n i)) (r : ℕ) : Prop :=
  x.1 = y.1 ∧ x.2.val ≤ y.2.val + r ∧ y.2.val ≤ x.2.val + r
private instance [DecidableEq I] (n : I → ℕ) (x y : Σ i, Fin (n i)) (r : ℕ) :
    Decidable (hits n x y r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma ball_card [Fintype I] [DecidableEq I] (n : I → ℕ) (x : Σ i, Fin (n i)) (r : ℕ) :
    (univ.filter (fun y => hits n x y r)).card ≤ 2 * r + 1 := by
  let S := Ico (x.2.val - r) (x.2.val + r + 1)
  have h : (univ.filter (fun y => hits n x y r)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun y : Σ i, Fin (n i) => y.2.val)
    · intro y hy; obtain ⟨_, a, b⟩ := (mem_filter.mp hy).2
      apply mem_Ico.mpr; change x.2.val - r ≤ y.2.val ∧ y.2.val < x.2.val + r + 1
      exact ⟨by omega, by omega⟩
    · rintro ⟨i, u⟩ hu ⟨j, v⟩ hv eq
      have hi := (mem_filter.mp hu).2.1; have hj := (mem_filter.mp hv).2.1
      change x.1 = i at hi; change x.1 = j at hj; subst i; subst j
      exact congrArg (Sigma.mk x.1) (Fin.ext eq)
  have sz : S.card ≤ 2 * r + 1 := by simp only [S, Nat.card_Ico]; omega
  exact h.trans sz

private lemma filterCount {U : Type*} [Fintype U] (f : U → Prop) [DecidablePred f] :
      (univ.filter f).card = ∑ u, (if f u then 1 else 0) := (Finset.sum_boole (R := ℕ) f univ).symm

/-- **Rigidity when all ball capacity is needed.** In a finite path forest of order $k^2$,
any covering family indexed by radii $0,\dots,k-1$ has pairwise nonoverlapping balls.
Each vertex has exactly one source, and the radius-$j$ ball contains exactly $2j+1$
vertices. Thus neither overlap nor truncation at a path endpoint is possible.

Source: Tan and Teh, [*A note on graph burning of path forests*, pp.
2–3](https://arxiv.org/pdf/2312.10914v3#page=2), give unique coverage, exact odd-capacity
partitions at square order, and a recursion on the largest capacity. The statement concerns
every actual covering family, not merely the existence of an exact allocation. -/
public theorem saturated_centers [Fintype I] (n : I → ℕ) (k : ℕ) (square : ∑ i, n i = k ^ 2)
    (c : Fin k → Σ i, Fin (n i)) (covers : ∀ x, ∃ j, (forest n).edist (c j) x ≤ (j.val : ℕ∞)) :
    (∀ x, ∃! j : Fin k, (forest n).edist (c j) x ≤ (j.val : ℕ∞)) ∧
    ∀ j : Fin k, Nat.card {x // (forest n).edist (c j) x ≤ (j.val : ℕ∞)} = 2 * j.val + 1 := by
  classical
  let B (j : Fin k) := univ.filter (fun x => hits n (c j) x j.val)
  let A (x : Σ i, Fin (n i)) := univ.filter (fun j : Fin k => hits n (c j) x j.val)
  have low (x) : 1 ≤ (A x).card := by
    obtain ⟨j, h⟩ := covers x
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (ball_iff ..).mp h⟩⟩
  have high (j) : (B j).card ≤ 2 * j.val + 1 := ball_card n (c j) j.val
  have exchange : (∑ x, (A x).card) = ∑ j, (B j).card := by
    simp only [A, B, filterCount]; rw [sum_comm]
  have sumLow : (∑ _x : Σ i, Fin (n i), (1 : ℕ)) ≤ ∑ x, (A x).card := sum_le_sum (fun x _ => low x)
  have sumHigh : (∑ j, (B j).card) ≤ k ^ 2 :=
    (sum_le_sum (s := univ) (fun j _ => high j)).trans_eq (capacity k)
  have count : (∑ _x : Σ i, Fin (n i), (1 : ℕ)) = k ^ 2 := by simp [Fintype.card_sigma, square]
  constructor
  · intro x; have one : (A x).card = 1 := by
      by_contra bad
      have strict := sum_lt_sum (s := univ) (fun x _ => low x)
        ⟨x, mem_univ _, lt_of_le_of_ne (low x) (Ne.symm bad)⟩
      omega
    obtain ⟨j, hj, uniq⟩ := card_eq_one_iff_existsUnique.mp one
    exact ⟨j, (ball_iff ..).mpr (mem_filter.mp hj).2, fun l hl =>
      uniq l (mem_filter.mpr ⟨mem_univ _, (ball_iff ..).mp hl⟩)⟩
  · intro j; have eq : (B j).card = 2 * j.val + 1 := by
      by_contra bad
      have strict := sum_lt_sum (s := univ) (fun j _ => high j)
        ⟨j, mem_univ _, lt_of_le_of_ne (high j) bad⟩
      rw [capacity] at strict; omega
    let e : {x // (forest n).edist (c j) x ≤ (j.val : ℕ∞)} ≃ ↥(B j) :=
      Equiv.subtypeEquivRight (fun x => (ball_iff n (c j) x j.val).trans
        (show hits n (c j) x j.val ↔ x ∈ B j from
          ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩))
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, eq]

end SimpleGraph.PathBurning
