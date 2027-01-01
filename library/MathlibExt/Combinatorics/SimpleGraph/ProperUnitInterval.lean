/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Roberts' theorem: proper interval graphs are unit interval graphs

An umbrella order prohibits an edge over three ordered vertices unless it forces both
shorter edges. From such an order we place rational starts one by one. An old neighbor
supplies an upper bound on the new start; an old nonneighbor supplies a lower bound
one unit beyond its own start. The umbrella condition leaves strict room between them. This
yields a strict rational model, even from a
proper real model that initially has endpoint contacts or identical intervals.

For the induced-claw characterization, consider a strict inversion of the two endpoint
orders. Either one pair of endpoints can be exchanged without changing the graph, or
there are witnesses on both sides, giving an induced claw. Each exchange increases a
finite-choice objective. At its maximum the two endpoint lists can be sorted together.
-/
namespace SimpleGraph.ProperUnitInterval
open Finset Function Set
variable {V : Type*} {n : ℕ}

/-- **Closed interval model on the original vertices.** Every interval is nonempty.
For distinct vertices, adjacency means actual intersection, including endpoint contact.

Source: Rutter, Strash, Stumpf and Vollmer, [*Simultaneous Representation of Proper and Unit Interval Graphs*, §2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public structure Model (G : SimpleGraph V) where
  /-- Left endpoint. -/
  left : V → ℝ
  /-- Right endpoint. -/
  right : V → ℝ
  /-- Nonempty intervals, allowing a point. -/
  ordered : ∀ v, left v ≤ right v
  /-- Intersection represents graph edges between different labels. -/
  edge : ∀ {u v}, u ≠ v → (G.Adj u v ↔ ((Icc (left u) (right u)) ∩ Icc (left v) (right v)).Nonempty)

/-- **Properness is inclusion-theoretic.** No closed interval is a strict subset
of another. Identical intervals on different true twins are allowed.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
@[expose] public def Model.Proper {G : SimpleGraph V} (M : Model G) := ∀ u v, ¬ Icc (M.left u)
    (M.right u) ⊂ Icc (M.left v) (M.right v)

/-- **Proper interval graph.** The intervals need not initially be equidistant,
equal in length, or supplied in any particular order.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
@[expose] public def IsProper (G : SimpleGraph V) := ∃ M : Model G, M.Proper

/-- **Unit interval graph.** A closed interval of length exactly one represents
each label; endpoints are real, and edges are ordinary intersections.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
@[expose] public def IsUnit (G : SimpleGraph V) := ∃ M : Model G, ∀ v, M.right v = M.left v + 1

/-- **Umbrella order of the given labeled graph.** Whenever the endpoints of an
increasing triple are adjacent, both shorter pairs are edges as well.

Source: Rutter et al., [§2.2, Prop. 2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4), fine enumeration by consecutive closed neighborhoods; its equivalent triple formulation is proved here. -/
@[expose] public def Umbrella (G : SimpleGraph V) (e : Fin n ≃ V) := ∀ i j k :
    Fin n, i < j → j < k → G.Adj (e i) (e k) → G.Adj (e i) (e j) ∧ G.Adj (e j) (e k)

/-- **Existence of an umbrella order.** The order is witnessed by a bijection
from positions, so vertices with the same neighborhood remain distinct.

Source: Rutter et al., [§2.2, Prop. 2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
@[expose] public def Orderable (G : SimpleGraph V) := ∃ n, ∃ e : Fin n ≃ V, Umbrella G e
private lemma intersect {l r a b : ℝ} (lr : l ≤ r) (ab : a ≤ b) :
    ((Icc l r) ∩ Icc a b).Nonempty ↔ l ≤ b ∧ a ≤ r := by
  constructor
  · rintro ⟨p, ⟨lp, pr⟩, ap, pb⟩; exact ⟨lp.trans pb, ap.trans pr⟩
  · rintro ⟨lb, ar⟩; exact ⟨max l a, ⟨le_max_left .., max_le lr ar⟩, le_max_right .., max_le lb ab⟩
private lemma follows {G : SimpleGraph V} {M : Model G} (h : M.Proper) {x y : V} (xy :
    M.left x ≤ M.left y) : M.right x ≤ M.right y := by
  by_contra! bad; apply h y x; refine ⟨Icc_subset_Icc xy bad.le, ?_⟩
  intro rev; exact bad.not_ge ((Icc_subset_Icc_iff (M.ordered x)).mp rev).2
private lemma aligned {G : SimpleGraph V} (M : Model G) (e : Fin n ≃ V)
    (left : Monotone (M.left ∘ e)) (right : Monotone (M.right ∘ e)) : Umbrella G e := by
  intro i j k ij jk edge
  have cross := ((intersect (M.ordered _) (M.ordered _)).mp ((M.edge edge.ne).mp edge)).2
  refine ⟨(M.edge (e.injective.ne ij.ne)).mpr ?_, (M.edge (e.injective.ne jk.ne)).mpr ?_⟩
  · exact (intersect (M.ordered _) (M.ordered _)).mpr
      ⟨(left ij.le).trans (M.ordered _), (left jk.le).trans cross⟩
  · exact (intersect (M.ordered _) (M.ordered _)).mpr
      ⟨(left jk.le).trans (M.ordered _), cross.trans (right ij.le)⟩

/-- **A proper representation of a finite graph yields an umbrella order.** Sort the left
endpoints, resolving ties arbitrarily: noncontainment makes the right endpoints follow the same
weak order, even with identical intervals.

Source: Rutter et al., [§2.2, Prop. 2 and preceding paragraph, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public theorem orderable_of_proper [Finite V] {G : SimpleGraph V} (h : IsProper G) :
    Orderable G := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨M, proper⟩ := h; let e := (Fintype.equivFin V).symm
  let sorted := (Tuple.sort (M.left ∘ e)).trans e
  have left : Monotone (M.left ∘ sorted) := Tuple.monotone_sort (M.left ∘ e)
  exact ⟨_, sorted, aligned M sorted left (fun _ _ le => follows proper (left le))⟩

/-- **Every unit representation is proper.** Containment of equal-length closed
intervals forces both endpoints to coincide, rather than giving strict containment.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public theorem proper_of_unit {G : SimpleGraph V} (h : IsUnit G) : IsProper G := by
  obtain ⟨M, unit⟩ := h; refine ⟨M, ?_⟩; intro u v strict
  obtain ⟨left, right⟩ := (Icc_subset_Icc_iff (M.ordered u)).mp strict.1
  rw [unit u, unit v] at right; have eq : M.left u = M.left v := by linarith
  apply strict.2; rw [unit u, unit v, eq]

private abbrev Table := ℕ → ℕ → Bool
private def PrefixOrder (A : Table) (n : ℕ) :=
    ∀ i j k, i < j → j < k → k < n → A i k = true → A i j = true ∧ A j k = true
private def Accurate (A : Table) (n : ℕ) (p : ℕ → ℚ) :=
    (∀ i < n, 0 < p i) ∧ ∀ i j, i < j → j < n → p i < p j ∧ (A i j = true → p j < p i + 1) ∧
      (A i j = false → p i + 1 < p j)
/-- **Lower bound for the next start.** It must exceed the start of every old
neighbor and the right endpoint of every old nonneighbor. Zero anchors the empty case.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this bound is derived here. -/
@[expose] public def lower (A : ℕ → ℕ → Bool) (p : ℕ → ℚ) (k : ℕ) := (insert 0
    ((range k).image fun i => if A i k then p i else p i + 1)).max' (insert_nonempty ..)
/-- **Upper bounds supplied by earlier neighbors.** Each contributes the right
endpoint of its unit interval; the next start must lie strictly below all of them.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this bound is derived here. -/
@[expose] public def near (A : ℕ → ℕ → Bool) (p : ℕ → ℚ) (k : ℕ) :=
    ((range k).filter fun i => A i k).image fun i => p i + 1
/-- **Place one new unit interval.** For an umbrella order and a positive, increasing, strict unit
realization of the earlier prefix (otherwise the raw recursion need not satisfy the bounds), take
a rational midpoint in the admissible window, or advance past all earlier intervals if the new
vertex has no earlier neighbor.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this placement rule is derived here. -/
@[expose] public def place (A : ℕ → ℕ → Bool) (p : ℕ → ℚ) (k : ℕ) : ℚ :=
  let l := lower A p k; let U := near A p k
  if h : U.Nonempty then (l + U.min' h)/2 else l + 1

/-- **Rational placement for an umbrella order.** For an umbrella order (otherwise the raw
recursion need not satisfy the bounds), append the vertex at position
`k` above every existing start and every nonneighbor's right endpoint. If an earlier
neighbor exists, choose the midpoint below the smallest such neighbor's right
endpoint; otherwise take a full step above the lower bound. Positions beyond the
processed prefix have no meaning.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the strict rational placement below is derived directly here. -/
@[expose] public def starts (A : ℕ → ℕ → Bool) : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | k + 1 => let p := starts A k; fun i => if i = k then place A p k else p i
private lemma old (A : Table) {k i : ℕ} (hi : i < k) : starts A (k + 1) i = starts A k i := by
  simp [starts, hi.ne]
private lemma new (A : Table) (k : ℕ) : starts A (k + 1) k = place A (starts A k) k := by
  simp [starts]
private lemma above_zero (A : Table) (p : ℕ → ℚ) (k : ℕ) : 0 ≤ lower A p k := le_max' _ _
    (mem_insert_self ..)
private lemma lb (A : Table) (p : ℕ → ℚ) {k i : ℕ} (ik : i < k) :
    (if A i k then p i else p i + 1) ≤ lower A p k := by
  unfold lower; apply le_max'; exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr ik, rfl⟩)
private lemma below_high {A : Table} {k : ℕ} {p : ℕ → ℚ} (ord : PrefixOrder A (k + 1)) (acc :
    Accurate A k p) (u : ℚ) (um : u ∈ near A p k) : lower A p k < u := by
  obtain ⟨j, jm, rfl⟩ := mem_image.mp um
  obtain ⟨jr, adj⟩ := mem_filter.mp jm; have jk := mem_range.mp jr; change A j k = true at adj
  apply (max'_lt_iff ..).mpr; intro v vm; rcases mem_insert.mp vm with rfl | vm
  · have pos := acc.1 j jk; linarith
  · obtain ⟨i, im, rfl⟩ := mem_image.mp vm; have ik := mem_range.mp im; cases e : A i k
    · change p i + 1 < p j + 1; have ij : i < j := by
        apply lt_of_not_ge; intro ji; rcases ji.eq_or_lt with eq | lt
        · exact (by rw [eq] at adj; simp [e] at adj : False)
        · have clash := (ord j i k lt ik (Nat.lt_succ_self k) adj).2; simp [e] at clash
      have lt := (acc.2 i j ij jk).1; linarith
    · change p i < p j + 1; rcases lt_trichotomy i j with ij | eq | ji
      · have lt := (acc.2 i j ij jk).1; linarith
      · subst j; linarith
      · exact (acc.2 j i ji ik).2.1 ((ord j i k ji ik (Nat.lt_succ_self k) adj).1)
private lemma placed {A : Table} {k : ℕ} {p : ℕ → ℚ} (ord : PrefixOrder A (k + 1)) (acc :
    Accurate A k p) :
    lower A p k < place A p k ∧ ∀ u ∈ near A p k, place A p k < u := by
  unfold place; dsimp only; split
  · rename_i ne; have gap := below_high ord acc _ (min'_mem _ ne); constructor
    · linarith
    · intro u um; have le := min'_le _ u um; linarith
  · rename_i no; exact ⟨by linarith, fun u um => (no ⟨u, um⟩).elim⟩
private lemma accurate (A : Table) (k : ℕ) (ord : PrefixOrder A k) : Accurate A k (starts A k) := by
  induction k with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have prev := ih (fun i j t ij jt tk => ord i j t ij jt (Nat.lt_succ_of_lt tk))
    have gap := placed ord prev
    refine ⟨?_, ?_⟩
    · intro i hi; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ik | rfl
      · rw [old A ik]; exact prev.1 i ik
      · rw [new]; exact lt_of_le_of_lt (above_zero ..) gap.1
    · intro i j ij jk; have ik : i < k := by omega
      rw [old A ik]; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jk) with jlt | eq
      · rw [old A jlt]; exact prev.2 i j ij jlt
      · subst j; rw [new]; have low := (lb A (starts A k) ik).trans_lt gap.1
        cases e : A i k
        · simp only [e, Bool.false_eq_true, ↓reduceIte] at low
          exact ⟨by linarith, fun bad => (by cases bad), fun _ => low⟩
        · simp only [e, ↓reduceIte] at low
          exact ⟨low, fun _ => gap.2 _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr ik, e⟩,
            rfl⟩), fun bad => (by cases bad)⟩


/-- **Adjacency table of a supplied vertex order.** Entries outside the finite
range are false; placement reads only pairs inside the processed prefix.

Source: Rutter et al., [§2.2, Prop. 2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this encoding is derived here. -/
@[expose] public def table (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) (i j : ℕ) :
    Bool :=
  if hi : i < n then if hj : j < n then decide (G.Adj (e ⟨i, hi⟩) (e ⟨j, hj⟩)) else false else false
private lemma table_eq (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) (i j : Fin n) :
    table G e i j = decide (G.Adj (e i) (e j)) := by
  simp [table, i.isLt, j.isLt]
private lemma table_order {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) : PrefixOrder (table G e) n := by
  intro i j k ij jk kn ed
  let x : Fin n := ⟨i, by omega⟩; let y : Fin n := ⟨j, by omega⟩; let z : Fin n := ⟨k, kn⟩
  change table G e x z = true at ed; rw [table_eq, decide_eq_true_eq] at ed
  have t := h x y z ij jk ed; change table G e x y = true ∧ table G e y z = true
  simpa only [table_eq, decide_eq_true_eq] using t

/-- **Computed rational left endpoint of a labeled vertex.** Its position is
looked up in the given order. This definition chooses no representation noncomputably.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the explicit construction is derived here. -/
@[expose] public def coordinate (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) (v :
    V) := starts (table G e) n (e.symm v)

/-- **Strict margins in the constructed unit model.** Starts strictly increase
along a prescribed umbrella order. An earlier neighbor's right endpoint lies strictly
after the later start; an earlier nonneighbor's right endpoint lies strictly before it.
There are no ambiguous equalities, even at twin vertices and component boundaries.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the rational strict-margin form is proved here. -/
public theorem coordinate_spec {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) {i j : Fin n} (ij : i < j) :
    let p := coordinate G e
    p (e i) < p (e j) ∧ (G.Adj (e i) (e j) → p (e j) < p (e i) + 1) ∧ (¬G.Adj (e i) (e j) →
      p (e i) + 1 < p (e j)) := by
  have ok := (accurate _ _ (table_order h)).2 i j ij j.isLt
  simpa [coordinate, table_eq] using ok

/-- **Strict rational unit representation.** Vertices receive distinct rational
starts. Edge distances are strictly less than one and nonedge distances strictly
more than one, rather than relying on touching closed intervals.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this stronger rational normalization is derived here. -/
@[expose] public def StrictUnit (G : SimpleGraph V) (p : V → ℚ) := Injective p ∧ ∀ u v, u ≠ v →
    (G.Adj u v → abs (p u - p v) < 1) ∧ (¬G.Adj u v → 1 < abs (p u - p v))

/-- **The placement realizes the original labels at unit distance threshold.**
For an umbrella order the graph, not merely a subgraph or an isomorphic copy, is recovered by
checking the distances of the returned rational starts.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); strictness and the algorithm are derived here. -/
public theorem strict_coordinate {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) : StrictUnit G (coordinate G e) := by
  let p := coordinate G e
  have pair {u v : V} (lt : e.symm u < e.symm v) : p u < p v ∧ (G.Adj u v → p v < p u + 1) ∧
    (¬G.Adj u v → p u + 1 < p v) := by
    simpa [p] using coordinate_spec h lt
  have dist {u v : V} (lt : e.symm u < e.symm v) : (G.Adj u v → abs (p u - p v) < 1) ∧
    (¬G.Adj u v → 1 < abs (p u - p v)) := by
    obtain ⟨inc, edge, gap⟩ := pair lt; rw [abs_of_neg (sub_neg.mpr inc)]; constructor <;> intro a
    · have := edge a; linarith
    · have := gap a; linarith
  constructor
  · intro u v eq; by_contra ne; rcases lt_or_gt_of_ne (e.symm.injective.ne ne) with lt | lt
    · exact (pair lt).1.ne eq
    · exact (pair lt).1.ne eq.symm
  · intro u v ne; rcases lt_or_gt_of_ne (e.symm.injective.ne ne) with lt | lt
    · exact dist lt
    · simpa only [abs_sub_comm (p v) (p u), G.adj_comm v u] using dist lt
private lemma actual_unit {G : SimpleGraph V} {p : V → ℚ} (h : StrictUnit G p) : IsUnit G := by
  let M : Model G := {
    left := fun v => (p v : ℝ)
    right := fun v => (p v : ℝ) + 1
    ordered := by intro v; linarith
    edge := by
      intro u v ne; rw [intersect (by linarith) (by linarith)]
      have s := h.2 u v ne; constructor
      · intro e; obtain ⟨a, b⟩ := abs_lt.mp (s.1 e)
        have r : p u ≤ p v + 1 ∧ p v ≤ p u + 1 := ⟨by linarith, by linarith⟩; exact_mod_cast r
      · rintro ⟨a, b⟩; by_contra no
        have a' : p u ≤ p v + 1 := by exact_mod_cast a
        have b' : p v ≤ p u + 1 := by exact_mod_cast b
        exact (s.2 no).not_ge (abs_le.mpr ⟨by linarith, by linarith⟩) }
  exact ⟨M, fun _ => rfl⟩

/-- **Roberts' proper–unit interval equivalence.** A finite simple graph has a
proper closed interval model exactly when it has a closed unit interval model.
The two models need not share endpoints. This is a single-graph theorem, not a
simultaneous representation theorem for several graphs.

Source: F. S. Roberts, *Indifference graphs* (not read; unverified); Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public theorem roberts [Finite V] (G : SimpleGraph V) : IsProper G ↔ IsUnit G := by
  classical
  refine ⟨?_, proper_of_unit⟩; intro proper; obtain ⟨n, e, h⟩ := orderable_of_proper proper
  exact actual_unit (strict_coordinate h)

/-- **Recognition by an umbrella order.** For a finite graph the order condition is equivalent to
geometric representability by closed unit intervals, including the empty graph. It is not the
weaker condition that just one of the two shorter edges is present.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public theorem unit_iff_orderable [Finite V] (G : SimpleGraph V) : IsUnit G ↔ Orderable G := by
  classical
  exact ⟨fun h => orderable_of_proper (proper_of_unit h), fun ⟨_, _, h⟩ => actual_unit
    (strict_coordinate h)⟩

/-- **Rational normalization without endpoint contacts.** Allowing arbitrary real
starts in a closed unit model gives no additional finite graphs beyond strict rational
unit models with distinct starts.

Source: Rutter et al., [§2.2, Prop. 1, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the strict rational refinement is derived here. -/
public theorem unit_iff_strict [Finite V] (G : SimpleGraph V) : IsUnit G ↔ ∃ p, StrictUnit G p := by
  classical
  constructor
  · intro h; obtain ⟨_, e, ord⟩ := (unit_iff_orderable G).mp h; exact ⟨_, strict_coordinate ord⟩
  · rintro ⟨p, h⟩; exact actual_unit h

/-- **Consecutive closed neighborhoods in a vertex order.** A middle vertex
between any two members of a closed neighborhood must itself belong to that same
neighborhood. The vertex is included in its own closed neighborhood.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4), fine enumeration. -/
@[expose] public def Fine (G : SimpleGraph V) (e : Fin n ≃ V) := ∀ x i j k :
    Fin n, i < j → j < k → (e i = e x ∨ G.Adj (e x) (e i)) → (e k = e x ∨ G.Adj (e x) (e k)) →
      (e j = e x ∨ G.Adj (e x) (e j))

/-- **Fine enumeration equals the umbrella condition.** This relates the
closed-neighborhood formulation to the ordered-edge certificate used by placement.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4). -/
public theorem fine_iff (G : SimpleGraph V) (e : Fin n ≃ V) : Fine G e ↔ Umbrella G e := by
  constructor
  · intro fine i j k ij jk edge
    have a := fine i i j k ij jk (.inl rfl) (.inr edge)
    have b := fine k i j k ij jk (.inr edge.symm) (.inl rfl)
    exact ⟨a.resolve_left (e.injective.ne ij.ne.symm), (b.resolve_left (e.injective.ne jk.ne)).symm⟩
  · intro ord x i j k ij jk a b; rcases lt_trichotomy x j with xj | rfl | jx
    · right
      have edge := b.resolve_left (e.injective.ne (xj.trans jk).ne.symm)
      exact (ord x j k xj jk edge).1
    · exact Or.inl rfl
    · right
      have edge := a.resolve_left (e.injective.ne (ij.trans jx).ne)
      exact (ord i j x ij jx edge.symm).2.symm


/-- **Canonical right boundary in a labeled order.** Store the last closed
neighbor of each vertex, counting the position itself. In an umbrella order there
are no holes between a vertex and this boundary.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4), consecutive closed neighborhoods; this one-sided encoding is derived here. -/
@[expose] public def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) (i :
    Fin n) : Fin n :=
  (insert i (univ.filter fun j => G.Adj (e i) (e j))).max' (insert_nonempty ..)
private lemma extensive (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) (i : Fin n) :
    i ≤ boundary G e i := le_max' _ _ (mem_insert_self ..)
private lemma before {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} {i j : Fin n}
    (adj : G.Adj (e i) (e j)) : j ≤ boundary G e i := by
  unfold boundary; apply le_max'; exact Finset.mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, adj⟩)
private lemma endpoint {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} {i : Fin n}
    (non : boundary G e i ≠ i) : G.Adj (e i) (e (boundary G e i)) := by
  have m : boundary G e i ∈ insert i (univ.filter fun j => G.Adj (e i) (e j)) := max'_mem ..
  exact (mem_filter.mp ((mem_insert.mp m).resolve_left non)).2

/-- **Edges read from the right boundary.** In an umbrella order, for a later position only the
earlier vertex's boundary needs to be consulted. Every intervening vertex belongs to the same
clique interval between adjacent endpoints.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the endpoint test follows from consecutivity. -/
public theorem edge_iff_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) {i j : Fin n} (ij : i < j) : G.Adj (e i) (e j) ↔ j ≤ boundary G e i := by
  refine ⟨before, ?_⟩; intro le; have endEdge := endpoint (ij.trans_le le).ne.symm
  rcases le.eq_or_lt with eq | lt
  · simpa [eq] using endEdge
  · exact (h i j _ ij lt endEdge).1

/-- **Monotonicity of the rightmost neighbor.** An umbrella order has a
nondecreasing extensive right boundary, not just an independent threshold in each row.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4), consecutive closed neighborhoods and compatible endpoints. -/
public theorem boundary_monotone {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) : Monotone (boundary G e) := by
  intro i j ij; rcases ij.eq_or_lt with eq | lt; · rw [eq]
  by_cases cut : boundary G e i ≤ j; · exact cut.trans (extensive G e j)
  have jlt := lt_of_not_ge cut; exact before ((h i j _ lt jlt (endpoint (lt.trans jlt).ne.symm)).2)

/-- **Decode a monotone-boundary graph.** For two increasing positions use the
right boundary of the first; reversing the endpoints gives the other orientation.
The strict comparison of positions excludes loops.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the explicit boundary encoding is derived here. -/
@[expose] public def fromBoundary (r : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj i j := i < j ∧ j ≤ r i ∨ j < i ∧ i ≤ r j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun p => p.1.false) (fun p => p.1.false)⟩
private lemma forward {r : Fin n → Fin n} {i j : Fin n} (lt : i < j) :
    (fromBoundary r).Adj i j ↔ j ≤ r i := by
  change (_ ∧ _) ∨ (_ ∧ _) ↔ _; simp [lt, lt.not_gt]

/-- **A monotone boundary gives an umbrella order.** Thus every monotone
extensive endpoint sequence produces a graph with an explicit rational unit model;
the graph reconstructed from an ordered unit graph has the same labels.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this converse is derived from the fine-enumeration criterion. -/
public theorem umbrella_fromBoundary {r : Fin n → Fin n} (m : Monotone r) : Umbrella
    (fromBoundary r) (Equiv.refl _) := by
  intro i j k ij jk edge; have le := (forward (ij.trans jk)).mp edge
  exact ⟨(forward ij).mpr (jk.le.trans le), (forward jk).mpr (le.trans (m ij.le))⟩

/-- **Lossless encoding on positions.** Pulling the original graph back along an umbrella order
gives exactly the graph decoded from its right boundaries.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); boundary round trip derived here. -/
public theorem decode_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) : fromBoundary (boundary G e) = G.comap e := by
  ext i j; rcases lt_trichotomy i j with lt | rfl | gt
  · exact (forward lt).trans (edge_iff_boundary h lt).symm
  · simp
  · rw [(fromBoundary _).adj_comm i j, (G.comap e).adj_comm i j]
    exact (forward gt).trans (edge_iff_boundary h gt).symm

/-- **The boundary of a decoded extensive sequence is the original sequence.**
There is no slack in this combinatorial encoding; distinct monotone extensive
sequences on the same positions represent distinct ordered graphs.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); boundary round trip derived here. -/
public theorem boundary_decode (r : Fin n → Fin n) [DecidableRel (fromBoundary r).Adj] (ex :
    ∀ i, i ≤ r i) : boundary (fromBoundary r) (Equiv.refl _) = r := by
  funext i; apply le_antisymm
  · unfold boundary; apply max'_le; intro j jm; rcases mem_insert.mp jm with rfl | jm
    · exact ex _
    · have h := (mem_filter.mp jm).2; change (j > i ∧ j ≤ r i ∨ j < i ∧ i ≤ r j) at h
      exact h.elim (fun a => a.2) (fun a => a.1.le.trans (ex _))
  · rcases (ex i).eq_or_lt with eq | lt
    · rw [← eq]; apply extensive
    · exact before ((forward lt).mpr le_rfl)

/-- **Exact forbidden triples in a proposed order.** Each returned increasing
triple has a long edge and at least one of its required shorter edges missing.
This checks an order, not just whether the graph admits some other order.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); negative ordered certificates are derived here. -/
@[expose] public def violations (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) :
    Finset (Fin n × Fin n × Fin n) := univ.filter fun (i, j, k) => i < j ∧ j < k ∧
      G.Adj (e i) (e k) ∧ ¬(G.Adj (e i) (e j) ∧ G.Adj (e j) (e k))

/-- **The obstruction check is exact.** Its result is empty if and only if the
given order satisfies the umbrella property.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); executable certificate derived here. -/
public theorem empty_iff {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} :
    violations G e = ∅ ↔ Umbrella G e := by
  constructor
  · intro eq i j k ij jk edge
    by_contra no
    have m : (i, j, k) ∈ violations G e := mem_filter.mpr ⟨mem_univ _, ij, jk, edge, no⟩
    rw [eq] at m; exact notMem_empty _ m
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨i, j, k⟩ m
    obtain ⟨_, ij, jk, edge, no⟩ := mem_filter.mp m; exact no (h i j k ij jk edge)

/-- **Checked construction for a particular order.** A successful result is the
rational coordinate function on the input vertex type. Failure means the order is
bad, not that the graph is nonrepresentable.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the order checker and witness are derived here. -/
@[expose] public def realize? (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V) : Option
    (V → ℚ) := if violations G e = ∅ then some (coordinate G e) else none

/-- **A returned coordinate function certifies actual representability.** Every
success gives the strict unit model; failure occurs precisely for a violated order.

Source: Rutter et al., [§2.2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); checked witness specification derived here. -/
public theorem realize?_spec {G : SimpleGraph V} [DecidableRel G.Adj] (e : Fin n ≃ V) :
    (realize? G e = none ↔ ¬Umbrella G e) ∧ ∀ p, realize? G e = some p → StrictUnit G p := by
  unfold realize?; split
  · rename_i good
    have h := empty_iff.mp good
    exact ⟨by simp [h], fun _ hp => Option.some.inj hp ▸ strict_coordinate h⟩
  · rename_i bad; exact ⟨by simp [mt empty_iff.mpr bad], fun _ hp => by cases hp⟩


private lemma comparisons {G : SimpleGraph V} (M : Model G) {u v : V} (ne : u ≠ v) :
    G.Adj u v ↔ M.left u ≤ M.right v ∧ M.left v ≤ M.right u :=
      (M.edge ne).trans (intersect (M.ordered _) (M.ordered _))
private lemma sep {G : SimpleGraph V} (M : Model G) {a b : V} (gap : M.right a < M.left b) :
    a ≠ b ∧ ¬ G.Adj a b := by
  have ne : a ≠ b := by rintro rfl; exact gap.not_ge (M.ordered _)
  exact ⟨ne, fun adj => gap.not_ge ((comparisons M ne).mp adj).2⟩
private lemma same_side {G : SimpleGraph V} {e : Fin n ≃ V} (h : Umbrella G e) {c a b : V} (ne :
    a ≠ b) (ca : G.Adj c a) (cb : G.Adj c b) (side : e.symm a < e.symm c ↔
      e.symm b < e.symm c) : G.Adj a b := by
  have straight {x y z : V} (xy : e.symm x < e.symm y) (yz : e.symm y < e.symm z)
    (xz : G.Adj x z) : G.Adj x y ∧ G.Adj y z := by
    simpa using h _ _ _ xy yz (by simpa using xz)
  have aux {x y : V} (xy : e.symm x < e.symm y) (cx : G.Adj c x) (cy : G.Adj c y)
    (s : e.symm x < e.symm c ↔ e.symm y < e.symm c) : G.Adj x y := by
    by_cases xc : e.symm x < e.symm c
    · exact (straight xy (s.mp xc) cx.symm).1
    · exact (straight (lt_of_le_of_ne (le_of_not_gt xc) (e.symm.injective.ne cx.ne)) xy cy).2
  rcases lt_or_gt_of_ne (e.symm.injective.ne ne) with ab | ba
  · exact aux ab ca cb side
  · exact (aux ba cb ca side.symm).symm
private lemma nofork_order {G : SimpleGraph V} (h : Orderable G) : G.IsClawFree := by
  rintro ⟨c, a, b, d, _, _, _, ab, ad, bd, ca, cb, cd, nab, nad, nbd⟩; obtain ⟨_, e, ord⟩ := h
  have opposite {x y : V} (ne : x ≠ y) (cx : G.Adj c x) (cy : G.Adj c y)
    (no : ¬G.Adj x y) : ¬(e.symm x < e.symm c ↔ e.symm y < e.symm c) :=
      fun eq => no (same_side ord ne cx cy eq)
  have h₁ := opposite ab ca cb nab
  have h₂ := opposite ad ca cd nad; have h₃ := opposite bd cb cd nbd
  by_cases a' : e.symm a < e.symm c <;> by_cases b' : e.symm b < e.symm c <;> by_cases d' : e.symm
    d < e.symm c <;> simp_all
private lemma free_side {G : SimpleGraph V} (M : Model G) (cf : G.IsClawFree) {x y : V} (l :
    M.left x < M.left y) (r : M.right y < M.right x) :
    (∀ v, M.left x ≤ M.right v → M.left y ≤ M.right v) ∨ (∀ v, M.left v ≤ M.right x → M.left v ≤
      M.right y) := by
  by_contra! no
  -- Witness intervals on opposite sides of the inner interval miss each other
  -- as well: together with the inner interval they are the three leaves.
  obtain ⟨⟨a, xa, ay⟩, d, dx, yd⟩ := no
  have yself := M.ordered y; have aself := M.ordered a; have dself := M.ordered d
  have ab := sep M ay; have bd := sep M yd; have ad := sep M (ay.trans_le (yself.trans yd.le))
  have xa' : x ≠ a := by rintro rfl; linarith
  have xy' : x ≠ y := by rintro rfl; exact l.false
  have xd' : x ≠ d := by rintro rfl; linarith
  exact cf ⟨x, a, y, d, xa', xy', xd', ab.1, ad.1, bd.1, (comparisons M xa').mpr ⟨xa,
    by linarith⟩, (comparisons M xy').mpr ⟨by linarith, by linarith⟩, (comparisons M xd').mpr
      ⟨by linarith, dx⟩, ab.2, ad.2, bd.2⟩
private lemma swap_larger [Fintype V] {x y : V} (ne : x ≠ y) (f g : V → ℝ) (fx :
    ∀ i, i ≠ x → i ≠ y → g i = f i) (big : f x + f y < g x + g y) : ∑ i, f i < ∑ i, g i := by
  classical
  let s := (univ.erase x).erase y
  have decomp (a : V → ℝ) : ∑ i, a i = (∑ i ∈ s, a i) + a y + a x := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨ne.symm, mem_univ y⟩),
      Finset.sum_erase_add _ _ (mem_univ x)]
  have eq : ∑ i ∈ s, g i = ∑ i ∈ s, f i := Finset.sum_congr rfl (fun i m => fx i (mem_erase.mp
    (mem_erase.mp m).2).1 (mem_erase.mp m).1)
  rw [decomp f, decomp g, eq]; linarith
private lemma uncross {G : SimpleGraph V} [Finite V] (N : Model G) (cf : G.IsClawFree) : ∃ M :
    Model G, ∀ x y, M.left x < M.left y → M.right x ≤ M.right y := by
  classical
  let _ := Fintype.ofFinite V
  let L (z : (V → V) × (V → V)) := N.left ∘ z.1
  let R (z : (V → V) × (V → V)) := N.right ∘ z.2
  -- Limit all endpoint choices to values already present in the given model.
  let P := Finset.univ.filter fun z => ∀ i j, L z i ≤ R z j ↔ N.left i ≤ N.right j
  let score (z : (V → V) × (V → V)) := ∑ i, L z i * R z i
  obtain ⟨z, zm, maxi⟩ := P.exists_max_image score ⟨(id, id), mem_filter.mpr ⟨mem_univ _,
    fun _ _ => Iff.rfl⟩⟩
  have keep := (mem_filter.mp zm).2
  let M : Model G := {
    left := L z
    right := R z
    ordered := fun v => (keep v v).mpr (N.ordered v)
    edge := fun {u v} ne => (comparisons N ne).trans (((keep u v).symm.and (keep v u).symm).trans
      (intersect ((keep u u).mpr (N.ordered _)) ((keep v v).mpr (N.ordered _))).symm) }
  refine ⟨M, ?_⟩; intro x y left; by_contra! right
  have ne : x ≠ y := by rintro rfl; exact left.false
  have gain := mul_pos (sub_pos.mpr left) (sub_pos.mpr right)
  change 0 < (L z y - L z x) * (R z x - R z y) at gain
  change L z x < L z y at left; change R z y < R z x at right
  let sw := Equiv.swap x y
  -- A clean side has identical comparisons against every opposite endpoint.
  -- Exchanging that pair keeps the entire incidence table and raises the score.
  rcases free_side M cf left right with lo | hi
  · let q : (V → V) × (V → V) := (z.1 ∘ sw, z.2)
    have keep' (i j : V) : L q i ≤ R q j ↔ N.left i ≤ N.right j := by
      change L z (sw i) ≤ R z j ↔ _; rw [← keep i j]
      by_cases a : i = x; · subst i; rw [show sw x = y from
        Equiv.swap_apply_left ..]; exact ⟨left.le.trans, lo j⟩
      by_cases b : i = y; · subst i; rw [show sw y = x from
        Equiv.swap_apply_right ..]; exact ⟨lo j, left.le.trans⟩
      rw [show sw i = i from Equiv.swap_apply_of_ne_of_ne a b]
    apply (maxi q (mem_filter.mpr ⟨mem_univ _, keep'⟩)).not_gt
    apply swap_larger ne (fun i => L z i * R z i) (fun i => L z (sw i) * R z i)
    · intro i a b; rw [show sw i = i from Equiv.swap_apply_of_ne_of_ne a b]
    · rw [show sw x = y from Equiv.swap_apply_left .., show sw y = x from Equiv.swap_apply_right ..]
      nlinarith only [gain]
  · let q : (V → V) × (V → V) := (z.1, z.2 ∘ sw)
    have keep' (i j : V) : L q i ≤ R q j ↔ N.left i ≤ N.right j := by
      change L z i ≤ R z (sw j) ↔ _; rw [← keep i j]
      by_cases a : j = x; · subst j; rw [show sw x = y from
        Equiv.swap_apply_left ..]; exact ⟨fun t => t.trans right.le, hi i⟩
      by_cases b : j = y; · subst j; rw [show sw y = x from
        Equiv.swap_apply_right ..]; exact ⟨hi i, fun t => t.trans right.le⟩
      rw [show sw j = j from Equiv.swap_apply_of_ne_of_ne a b]
    apply (maxi q (mem_filter.mpr ⟨mem_univ _, keep'⟩)).not_gt
    apply swap_larger ne (fun i => L z i * R z i) (fun i => L z i * R z (sw i))
    · intro i a b; rw [show sw i = i from Equiv.swap_apply_of_ne_of_ne a b]
    · rw [show sw x = y from Equiv.swap_apply_left .., show sw y = x from Equiv.swap_apply_right ..]
      nlinarith only [gain]
private lemma order_of_uncrossed [Finite V] {G : SimpleGraph V} (M : Model G) (h :
    ∀ x y, M.left x < M.left y → M.right x ≤ M.right y) : Orderable G := by
  classical
  let _ := Fintype.ofFinite V
  let key (v : V) := M.left v + M.right v
  let f := (Fintype.equivFin V).symm; let e := (Tuple.sort (key ∘ f)).trans f
  have sorted : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ f)
  have both {i j} (ij : i ≤ j) : M.left (e i) ≤ M.left (e j) ∧ M.right (e i) ≤ M.right (e j) := by
    have s := sorted ij; change M.left (e i) + M.right (e i) ≤ M.left (e j) + M.right (e j) at s
    constructor
    · by_contra! no; have := h _ _ no; linarith
    · by_contra! no
      have nlt : ¬M.left (e i) < M.left (e j) := fun lt => no.not_ge (h _ _ lt); linarith
  exact ⟨_, e, aligned M e (fun _ _ le => (both le).1) (fun _ _ le => (both le).2)⟩

/-- **Roberts' forbidden-claw characterization.** A finite graph is unit interval
exactly when it has an ordinary interval model and contains no induced three-leaf
star. The nontrivial direction uncrosses deeply nested intervals by swapping a pair
of left or right endpoints without changing any intersections. A finite maximum of
the sum of the products of corresponding endpoints forbids any remaining inversion.

Source: F. S. Roberts, *Indifference graphs* (not read; unverified); Ardévol Martínez et al., [*Generalizing Roberts' characterization of unit interval graphs*, §1, p. 2](https://arxiv.org/pdf/2404.17872v1#page=2). -/
public theorem unit_iff_interval_clawFree [Finite V] (G : SimpleGraph V) : IsUnit G ↔ Nonempty
    (Model G) ∧ G.IsClawFree := by
  classical
  constructor
  · intro h; exact ⟨⟨h.choose⟩, nofork_order ((unit_iff_orderable G).mp h)⟩
  · rintro ⟨⟨M⟩, cf⟩
    obtain ⟨N, sorted⟩ := uncross M cf
    exact (unit_iff_orderable G).mpr (order_of_uncrossed N sorted)


/-- **In an umbrella order, no edge crosses a cut precisely at a fixed point of the boundary.**
Thus the compact profile also detects component breaks, not merely edges within a connected
example. At a nonfinal position that is not a break, the next position is adjacent to it.

Source: Rutter et al., [§2.2, fine enumerations, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this cut criterion follows from the umbrella ordering. -/
public theorem cut_iff {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin n ≃ V} (h :
    Umbrella G e) (i : Fin n) :
    (∀ a b : Fin n, a ≤ i → i < b → ¬G.Adj (e a) (e b)) ↔ boundary G e i = i := by
  constructor
  · intro no
    by_contra ne; exact no i _ le_rfl (lt_of_le_of_ne (extensive G e i) (Ne.symm ne)) (endpoint ne)
  · intro fixed a b ai ib edge; have le := (edge_iff_boundary h (ai.trans_lt ib)).mp edge
    exact ib.not_ge (le.trans ((boundary_monotone h ai).trans_eq fixed))

/-- **All valid orders relative to any base labeling.** Exhaustively try
permutations of the supplied finite labels, keeping only those with no violated
triple. This finite reference recognizer is not a linear-time recognition algorithm.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); this exhaustive certificate enumeration follows from the characterization. -/
@[expose] public def orders (G : SimpleGraph V) [DecidableRel G.Adj] (labels : Fin n ≃ V) :=
  (permsOfFinset (Finset.univ : Finset (Fin n))).filter fun p => violations G (p.trans labels) = ∅

/-- **Exact order certificates.** Every accepted permutation and only such a
permutation gives an umbrella order; composing with the base labeling recovers the
original vertices, with no canonical tie order forced on twins.

Source: Rutter et al., [§2.2, Prop. 2(i), p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); exhaustive enumeration specification derived here. -/
public theorem mem_orders {G : SimpleGraph V} [DecidableRel G.Adj] (labels : Fin n ≃ V) (p :
    Equiv.Perm (Fin n)) : p ∈ orders G labels ↔ Umbrella G (p.trans labels) := by
  simp [orders, mem_perms_of_finset_iff, empty_iff]

/-- **Unordered recognition with both positive and negative answers.** A
nonempty list of certificates means the graph admits a geometric unit representation;
an empty family rules out every closed unit model, not just the first order tried.

Source: Rutter et al., [§2.2, Props. 1–2, p. 4](https://arxiv.org/pdf/1908.08882v1#page=4); the checked finite recognizer is derived here. -/
public theorem orders_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj] (labels :
    Fin n ≃ V) : (orders G labels).Nonempty ↔ IsUnit G := by
  classical
  let _ := Fintype.ofEquiv _ labels; rw [unit_iff_orderable]; constructor
  · rintro ⟨p, pm⟩; exact ⟨n, p.trans labels, (mem_orders labels p).mp pm⟩
  · rintro ⟨m, e, ord⟩; have eq : m = n := by simpa using Fintype.card_congr (e.trans labels.symm)
    subst m; let p := e.trans labels.symm; refine ⟨p, (mem_orders labels p).mpr ?_⟩
    have id : p.trans labels = e := Equiv.ext (fun i => labels.apply_symm_apply _)
    rw [id]; exact ord

end SimpleGraph.ProperUnitInterval
