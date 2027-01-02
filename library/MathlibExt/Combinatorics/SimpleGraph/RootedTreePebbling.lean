/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCubePebblingThresholdBounds
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Sharp pebbling thresholds on rooted trees

A pebbling move is legal in either direction. For the upper bound it suffices to move
inward, but the lower bound must exclude *all* moves, including those directed outward.

`number_tree` states Chung’s path-partition formula for an arbitrary finite Mathlib tree.
`fromParent`, `optimal`, `lengthList` and `capacity` give finite computations from parent
pointers. `exact_size` and `number_eq` also handle more than one pebble at the target.
-/
namespace SimpleGraph.TreePebbling
open Finset Function Relation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Parent data for a finite rooted tree.** On a finite vertex type, `Frame.isTree` shows
that the parent edges form a tree. Without finiteness the local rules do not guarantee that all
vertices reach the root. The parent edge at each nonroot vertex goes to
strictly greater height. At positive height some child attains height one less. These are
heights above descendant leaves, not distances from the target root.

Source: Bunde, Chambers, Cranston, Milans and West, [*Pebbling and Optimal Pebbling in Graphs*, §2, pp. 4–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for trees oriented toward the target; the height representation is derived here. -/
public structure Frame (V : Type*) where
  /-- **Pebbling target.** All demands concern this vertex.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  root : V
  /-- **Parent toward the target.** On a finite vertex type, at a nonroot vertex this is the
  next vertex on the way to the target.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  parent : V → V
  /-- **Subtree height.** The maximum number of edges down to a descendant leaf.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  height : V → ℕ
  /-- **Root convention.** The root is a fixed point of the parent table, with no associated
  parent edge.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  fixed : parent root = root
  /-- **Height growth toward the root.** Every actual parent step strictly increases the height.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  climb : ∀ x, x ≠ root → height x < height (parent x)
  /-- **Attained descendant height.** At positive height a child realizes the longest continuation.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  heavy : ∀ v, 0 < height v → ∃ x, x ≠ root ∧ parent x = v ∧ height x + 1 = height v

/-- **Underlying undirected parent graph.** Every nonroot vertex and its parent are adjacent
in both directions. The loop of the parent function at the root is not a graph edge.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the edges used by pebbling moves. -/
@[expose] public def Frame.graph (T : Frame V) : SimpleGraph V where
  Adj x y := (x ≠ T.root ∧ T.parent x = y) ∨ (y ≠ T.root ∧ T.parent y = x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x h; rcases h with ⟨ne, eq⟩ | ⟨ne, eq⟩ <;>
                     exact (lt_irrefl _ (eq ▸ T.climb x ne))⟩

private def pile (v : V) (k : ℕ) : V → ℕ := fun x => if x = v then k else 0

/-- **One legal pebbling move.** Remove two pebbles from a source that has them and place one
on a neighbor: a pebbling step in which every edge costs two.

Source: Bunde et al., [§1, pp. 1–2](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=1). -/
public abbrev Move (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop :=
  MetaMathlibExt.PebblingStep G (fun _ => 2)

/-- **Deliverability at a specified root.** Some finite sequence of legal moves, possibly
empty, leaves at least `k` pebbles on the target. There is no orientation restriction.

Source: Bunde et al., [§1, pp. 1–3](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=2), for rooted and multiple pebbling. -/
public def CanDeliver (G : SimpleGraph V) (r : V) (D : V → ℕ) (k : ℕ) : Prop :=
  ∃ E, ReflTransGen (Move G) D E ∧ k ≤ E r

private def value (f D : V → ℕ) := ∑ v, f v * D v
private lemma val_add (f D : V → ℕ) (v : V) (k : ℕ) :
    value f (D + pile v k) = value f D + f v * k := by
  simp [value, pile, Nat.mul_add, sum_add_distrib, mul_ite]
omit [Fintype V] in
private lemma split (D : V → ℕ) {v : V} {k : ℕ} (hk : k ≤ D v) : ∃ B, D = B + pile v k := by
  refine ⟨fun x => D x - pile v k x, ?_⟩; funext x; by_cases h : x = v
  · subst x; simp [pile, Nat.sub_add_cancel hk]
  · simp [pile, h]

-- A move with the common background distribution split off, in both directions.
omit [Fintype V] in
private lemma move_eq (B : V → ℕ) {x y : V} (ne : x ≠ y) :
    update (update (B + pile x 2) x ((B + pile x 2) x - 2)) y ((B + pile x 2) y + 1) =
      B + pile y 1 := by
  funext v; by_cases vx : v = x <;> by_cases vy : v = y <;> simp_all [pile]
omit [Fintype V] in
private lemma move_transfer {G : SimpleGraph V} (B : V → ℕ) {x y : V} (edge : G.Adj x y) :
    Move G (B + pile x 2) (B + pile y 1) :=
  ⟨x, y, edge, two_pos, by simp [pile], (move_eq B edge.ne).symm⟩
omit [Fintype V] in
private lemma move_split {G : SimpleGraph V} {D E : V → ℕ} (m : Move G D E) :
    ∃ B x y, G.Adj x y ∧ D = B + pile x 2 ∧ E = B + pile y 1 := by
  obtain ⟨x, y, adj, -, two, eq⟩ := m; obtain ⟨B, rfl⟩ := split D two
  exact ⟨B, x, y, adj, rfl, eq.trans (move_eq B adj.ne)⟩

/-- **Number of pebbles in a distribution.** Each vertex contributes its full pile, with
no distance-dependent weighting.

Source: Bunde et al., [§1, pp. 1–2](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=1). -/
@[expose] public def mass (D : V → ℕ) := ∑ v, D v
private lemma mass_add (D : V → ℕ) (v : V) (k : ℕ) : mass (D + pile v k) = mass D + k := by
  simpa [value, mass] using val_add (fun _ => 1) D v k
private def wt (T : Frame V) (v : V) := 2 ^ T.height v

/-- **Tree waste sum.** Sum `2^height` over nonroot vertices, one term per parent edge.
This is the largest mass that can fail to deliver one pebble to the root.

Source: Bunde et al., [§2, Theorem 2.1, pp. 5–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the path-length threshold; its height form is derived here. -/
@[expose] public def waste (T : Frame V) := ∑ v ∈ univ.erase T.root, 2 ^ T.height v

private def baseline (T : Frame V) (q : ℕ) : V → ℕ := fun v => if v = T.root then q else 1
private lemma baseline_value (T : Frame V) (q : ℕ) :
    value (wt T) (baseline T q) = waste T + wt T T.root * q := by
  rw [value, ← sum_erase_add _ _ (mem_univ T.root)]; unfold waste
  congr 1
  · apply sum_congr rfl; intro v hv; simp [baseline, (mem_erase.mp hv).1, wt]
  · simp [baseline]

private lemma settle (T : Frame V) (D : V → ℕ) : ∃ E, ReflTransGen (Move T.graph) D E ∧
    value (wt T) D ≤ value (wt T) E ∧ ∀ v, v ≠ T.root → E v ≤ 1 := by
  by_cases h : ∀ v, v ≠ T.root → D v ≤ 1
  · exact ⟨D,.refl, le_rfl, h⟩
  push Not at h; obtain ⟨v, ne, two⟩ := h
  obtain ⟨B, eq⟩ := split D (by omega : 2 ≤ D v)
  let D' := B + pile (T.parent v) 1
  have dec : mass D' < mass D := by simp only [D', eq, mass_add]; omega
  obtain ⟨E, path, le, normal⟩ := settle T D'
  refine ⟨E, path.head (eq ▸ move_transfer B (Or.inl ⟨ne, rfl⟩ : T.graph.Adj v (T.parent v))),
    le_trans ?_ le, normal⟩
  rw [eq, val_add]; change _ ≤ value _ (B + _); rw [val_add]; simp only [mul_one, wt]
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (T.climb v ne : T.height v + 1 ≤ _)
  rw [pow_succ] at hpow; omega
termination_by mass D

/-- **Inward moves suffice above the weight bound.** If the mass exceeds the waste plus
the cost of `q` pebbles at the root, inward transfers can deliver `q+1`. The cost of an
extra root pebble is two to the height of the tree.

Source: Bunde et al., [§2, Theorem 2.1, pp. 5–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the weight argument; the multiple-target version is derived here. -/
public theorem enough (T : Frame V) (D : V → ℕ) (q : ℕ)
    (large : waste T + 2 ^ T.height T.root * q < mass D) : CanDeliver T.graph T.root D (q + 1) := by
  obtain ⟨E, path, le, norm⟩ := settle T D; refine ⟨E, path, ?_⟩
  by_contra! small
  have dom (v) : E v ≤ baseline T q v := by by_cases eq : v = T.root <;> simp_all [baseline]
  have upper : value (wt T) E ≤ value (wt T) (baseline T q) := sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (dom v)
  have lower : mass D ≤ value (wt T) D := sum_le_sum fun v _ =>
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  exact large.not_ge (lower.trans (le.trans (upper.trans_eq (baseline_value T q))))

private def incoming (T : Frame V) (b : V → ℕ) (v : V) :=
  ∑ x ∈ univ.filter (fun x => x ≠ T.root ∧ T.parent x = v), b x
private lemma incoming_add (T : Frame V) (b : V → ℕ) {x : V} (ne : x ≠ T.root) (v : V) :
    incoming T (b + pile x 1) v = incoming T b v + (if v = T.parent x then 1 else 0) := by
  simp [incoming, pile, sum_add_distrib, ne, eq_comm]
-- The integer b(v) bounds the number of pebbles the edge above v can contribute. A
-- residual pebble at v cannot cross by itself. At the root the budget is q instead.
private def bound (T : Frame V) (q : ℕ) (D b : V → ℕ) :=
  ∀ v, D v + incoming T b v ≤ if v = T.root then q else 2 * b v + 1

private lemma expand (T : Frame V) (q : ℕ) (B b : V → ℕ) {x : V} (ne : x ≠ T.root) :
    bound T q (B + pile (T.parent x) 1) b ↔ bound T q (B + pile x 2) (b + pile x 1) := by
  have diff : T.parent x ≠ x := fun h => Nat.lt_irrefl _ (h ▸ T.climb x ne)
  unfold bound; apply forall_congr'; intro v
  rw [incoming_add T b ne]; simp only [Pi.add_apply, pile]
  by_cases a : v = x <;> by_cases c : v = T.parent x <;> by_cases r : v = T.root <;>
    simp_all <;> omega

private lemma bound_move (T : Frame V) {q : ℕ} {D E : V → ℕ} (m : Move T.graph D E)
    (h : ∃ b, bound T q D b) : ∃ b, bound T q E b := by
  obtain ⟨b, cert⟩ := h; obtain ⟨B, x, y, adj, rfl, rfl⟩ := move_split m; clear m
  rcases adj with ⟨ne, rfl⟩ | ⟨ne, rfl⟩
  · have pos : 1 ≤ b x := by
      have := cert x; simp [pile, ne] at this; omega
    obtain ⟨b', eq⟩ := split b pos
    exact ⟨b', (expand T q B b' ne).mpr (eq ▸ cert)⟩
  · refine ⟨b + pile y 1, ?_⟩; intro v
    have h := cert v; rw [incoming_add T b ne]; simp only [Pi.add_apply, pile] at *
    by_cases a : v = y <;> by_cases c : v = T.parent y <;> by_cases r : v = T.root <;>
      simp_all <;> omega

private lemma obstruct (T : Frame V) {q : ℕ} {D b : V → ℕ} (c : bound T q D b) :
    ¬CanDeliver T.graph T.root D (q + 1) := by
  rintro ⟨E, path, large⟩
  have out : ∃ a, bound T q E a := by
    clear large; induction path with
    | refl => exact ⟨b, c⟩
    | tail _ m ih => exact bound_move T m ih
  obtain ⟨a, ha⟩ := out; have hh := ha T.root; simp at hh; omega

private def energy (T : Frame V) (D : V → ℕ) := value (fun x => wt T x * T.height x) D
-- Reverse a rootward transfer at a height-maximizing child. This preserves weight
-- and the obstruction but strictly decreases the height-weighted energy.
private lemma stretch (T : Frame V) (q : ℕ) (D b : V → ℕ) (c : bound T q D b) :
    ∃ E a, bound T q E a ∧ value (wt T) E = value (wt T) D ∧ ∀ v, E v = 0 ∨ T.height v = 0 := by
  by_cases done : ∀ v, D v = 0 ∨ T.height v = 0
  · exact ⟨D, b, c, rfl, done⟩
  push Not at done; obtain ⟨v, live, hi⟩ := done
  obtain ⟨x, ne, px, hx⟩ := T.heavy v (Nat.pos_of_ne_zero hi)
  have w : wt T v = wt T x * 2 := by simp only [wt, ← hx, pow_succ]
  obtain ⟨B, eq⟩ := split D (by omega : 1 ≤ D v)
  let D' := B + pile x 2
  have c' : bound T q D' (b + pile x 1) := (expand T q B b ne).mp (px ▸ eq ▸ c)
  have dec : energy T D' < energy T D := by
    simp only [energy, D', eq, val_add, w, mul_one,← hx, Nat.mul_add]
    have hp : 0 < wt T x := Nat.pow_pos (by decide); nlinarith
  obtain ⟨E, a, cert, ev, fin⟩ := stretch T q D' (b + pile x 1) c'
  exact ⟨E, a, cert, by rw [ev, eq]; simp [D', val_add, w], fin⟩
termination_by energy T D

/-- **Sharp obstruction with leaf-supported pebbles.** There is a distribution of the full
waste plus `q` times the cost of an extra root pebble that cannot deliver `q+1`, even with
outward moves. The witness is supported on vertices of height zero
(including the root for a singleton).

Source: Bunde et al., [§2, Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the sharp obstruction. The transfer certificate and multiple-target form are derived here. -/
public theorem extremal (T : Frame V) (q : ℕ) : ∃ D : V → ℕ,
    mass D = waste T + 2 ^ T.height T.root * q ∧ ¬CanDeliver T.graph T.root D (q + 1) ∧
      ∀ v, D v = 0 ∨ T.height v = 0 := by
  have init : bound T q (baseline T q) 0 := by intro v; simp [baseline, incoming]
  obtain ⟨E, b, c, ev, fin⟩ := stretch T q _ _ init
  refine ⟨E, ?_, obstruct T c, fin⟩
  calc mass E = value (wt T) E := sum_congr rfl fun v _ => by
          rcases fin v with z | z <;> simp [wt, z]
       _ = _ := ev.trans (baseline_value T q)

/-- **Exact rooted pebbling threshold in height form.** All distributions of at least `n`
pebbles deliver `q+1` to the root exactly when `n` exceeds the waste plus the indicated
multiple of the longest root-path cost. This includes the singleton tree.

Source: Bunde et al., [§2, Theorem 2.1, pp. 5–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for one pebble; the multiple-target threshold is derived here. -/
public theorem sharp (T : Frame V) (n q : ℕ) :
    (∀ D : V → ℕ, n ≤ mass D → CanDeliver T.graph T.root D (q + 1)) ↔
      waste T + 2 ^ T.height T.root * q < n := by
  constructor
  · intro all; by_contra! small; obtain ⟨D, size, no, _⟩ := extremal T q
    exact no (all D (size ▸ small))
  · intro lt D large; exact enough T D q (lt.trans_le large)

/-- **Directed path partition by edge continuations.** The nonroot vertex `v` names the
edge from `v` to its parent. Its predecessor is the last child edge on the same path, if
there is one. At a vertex at most one incoming edge continues onto its outgoing edge;
all other incoming paths end there. Cutting every continuation is allowed.

Source: Bunde et al., [§2, definition before Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
public structure Partition {V : Type*} (T : Frame V) where
  /-- **Preceding edge of a path.** A chosen child edge continues onto the outgoing edge; none
  starts a new path.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  prev : V → Option V
  /-- **No edge beyond the root.** Every path arriving at the target ends there.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  stop : prev T.root = none
  /-- **Validity of a continuation.** Its predecessor must be a nonroot child with the prescribed
  parent.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the target-oriented tree and its path partitions. -/
  child : ∀ {v x}, prev v = some x → x ≠ T.root ∧ T.parent x = v

omit [Fintype V] [DecidableEq V] in
private lemma desc {T : Frame V} (P : Partition T) {v x} (e : P.prev v = some x) :
    T.height x < T.height v := (P.child e).2 ▸ T.climb x (P.child e).1

/-- **Backward chain at a parent edge.** For a nonroot vertex, traverse the path backward from
its parent edge, naming each edge by its child. At the root this auxiliary list is `[root]`,
not a parent edge: `Partition.ends` excludes it.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for rootward path partitions. -/
@[expose] public def Partition.chain {T : Frame V} (P : Partition T) (v : V) : List V :=
  match _h : P.prev v with
  | none => [v]
  | some x => v :: P.chain x
termination_by T.height v
decreasing_by apply desc P; assumption

omit [Fintype V] [DecidableEq V] in
private lemma chain_head {T : Frame V} (P : Partition T) (v : V) : (P.chain v).head? = some v := by
  rw [Partition.chain]; split <;> rfl
omit [Fintype V] [DecidableEq V] in
private lemma chain_pos {T : Frame V} (P : Partition T) (v : V) : 0 < (P.chain v).length := by
  rw [Partition.chain]; split <;> simp

omit [Fintype V] [DecidableEq V] in
/-- **Consecutive path edges meet in the right direction.** The backward edge list follows
parent edges in reverse; thus reading it forward toward the root is a directed path.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
public theorem Partition.chain_valid {T : Frame V} (P : Partition T) (v : V) :
    (P.chain v).IsChain (fun y x => x ≠ T.root ∧ T.parent x = y) := by
  rw [Partition.chain]; split
  · exact .singleton _
  case h_2 x h =>
    apply (P.chain_valid x).cons; rw [chain_head]; intro y hy
    have eq : y = x := (Option.mem_some_iff.mp hy).symm; subst y; exact P.child h
termination_by T.height v
decreasing_by apply desc P; assumption

/-- **Final edges of the partition.** A nonroot edge ends its path precisely if the edge
above it has not chosen it as predecessor. The root itself is not an edge.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
@[expose] public def Partition.ends {T : Frame V} (P : Partition T) : Finset V :=
  (univ.erase T.root).filter fun x => P.prev (T.parent x) ≠ some x

-- Summing a recurrence over all edges cancels every edge that is used as a predecessor
-- exactly once. The remaining terms are precisely the final edges of paths.
private lemma telescope {T : Frame V} (P : Partition T) (f g : V → ℕ)
    (rec : ∀ v, f v = g v + (P.prev v).elim 0 f) :
    ∑ v ∈ P.ends, f v = ∑ v ∈ univ.erase T.root, g v := by
  classical
  let E := univ.erase T.root
  have pred (v : V) : (P.prev v).elim 0 f = ∑ x ∈ E, if P.prev v = some x then f x else 0 := by
    cases eq : P.prev v with
    | none => simp
    | some x => simp [E, (P.child eq).1]
  have fiber (x : V) (hx : x ∈ E) : (∑ v ∈ E, if P.prev v = some x then f x else 0) =
      if P.prev (T.parent x) = some x then f x else 0 := by
    by_cases used : P.prev (T.parent x) = some x
    · rw [ite_eq_left used, sum_eq_single (T.parent x), ite_eq_left used]
      · intro y _ ne; exact ite_eq_right fun eq => ne (P.child eq).2.symm
      · intro out; have notroot : T.parent x ≠ T.root := by intro h; simp [h, P.stop] at used
        exact (out (mem_erase.mpr ⟨notroot, mem_univ _⟩)).elim
    · rw [ite_eq_right used]; apply sum_eq_zero; intro v _; apply ite_eq_right; intro eq
      exact used ((P.child eq).2 ▸ eq)
  have same : (∑ v ∈ E, f v) = (∑ v ∈ E, g v) +
      ∑ x ∈ E, if P.prev (T.parent x) = some x then f x else 0 := calc
    _ = ∑ v ∈ E, (g v + (P.prev v).elim 0 f) := sum_congr rfl fun v _ => rec v
    _ = _ := by simp_rw [pred]; rw [sum_add_distrib, sum_comm (s := E) (t := E)]
                congr 1; exact sum_congr rfl fiber
  have both : (∑ v ∈ P.ends, f v) + (∑ x ∈ E, if P.prev (T.parent x) = some x then f x else 0) =
      ∑ v ∈ E, f v := by
    rw [Partition.ends, sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases u : P.prev (T.parent v) = some v <;> simp [u]
  exact Nat.add_right_cancel (both.trans same)

/-- **Each edge occurs exactly once.** Across all final paths a nonroot edge has total
multiplicity one, and the root has multiplicity zero. Together with `chain_valid` this
makes the continuation data a partition of the actual directed edges.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for path partitions of the edge set. -/
public theorem Partition.edge_count {T : Frame V} (P : Partition T) (x : V) :
    ∑ v ∈ P.ends, (P.chain v).count x = if x = T.root then 0 else 1 := by
  have h := telescope P (fun v => (P.chain v).count x) (fun v => if v = x then 1 else 0) (by
    intro v; rw [Partition.chain]; split <;> rename_i h <;> simp [h, List.count_cons, Nat.add_comm])
  simpa [eq_comm] using h

private lemma scan {T : Frame V} (P : Partition T) (F d : ℕ → ℕ) (zero : F 0 = 0)
    (step : ∀ k, F (k + 1) = d k + F k) :
    (∑ v ∈ P.ends, F (P.chain v).length) = ∑ v ∈ univ.erase T.root, d ((P.chain v).length - 1) := by
  apply telescope; intro v; rw [Partition.chain]; split <;> rename_i h <;> simp [h, step, zero]

/-- **Descending path-length list.** Count edges, not vertices, then sort the lengths of
all terminating paths in nonincreasing order. The singleton tree gives the empty list.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
public noncomputable def Partition.lengths {T : Frame V} (P : Partition T) : List ℕ :=
  (P.ends.toList.map fun v => (P.chain v).length).mergeSort (· ≥ ·)

private lemma lengths_sum {T : Frame V} (P : Partition T) (F : ℕ → ℕ) :
    (P.lengths.map F).sum = ∑ v ∈ P.ends, F (P.chain v).length := by
  rw [Partition.lengths, ((List.mergeSort_perm ..).map F).sum_eq, List.map_map, sum_map_toList]; rfl
omit [Fintype V] [DecidableEq V] in
private lemma length_bound {T : Frame V} (P : Partition T) (v : V) :
    (P.chain v).length ≤ T.height v + 1 := by
  rw [Partition.chain]; split
  · simp
  case h_2 x h => have := length_bound P x; have := desc P h; simp only [List.length_cons]; omega
termination_by T.height v
decreasing_by apply desc P; assumption

/-- **Height-maximizing continuation.** At every positive-height nonroot vertex the
preceding path uses a child of height exactly one less. No tie-breaking rule is required.

Source: Bunde et al., [§2, Theorems 2.1–2.3, pp. 5–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for optimal path lengths; the local height criterion is derived here. -/
@[expose] public def Partition.Heavy {T : Frame V} (P : Partition T) : Prop :=
  ∀ v, v ≠ T.root → 0 < T.height v → ∃ x, P.prev v = some x ∧ T.height x + 1 = T.height v

private noncomputable def greedy (T : Frame V) : Partition T := by
  classical
  let p (v : V) := if h : v ≠ T.root ∧ 0 < T.height v then some (T.heavy v h.2).choose else none
  refine ⟨p, by simp [p], ?_⟩; intro v x eq; dsimp only [p] at eq; split at eq
  case isTrue h => cases eq; exact ⟨(T.heavy v h.2).choose_spec.1, (T.heavy v h.2).choose_spec.2.1⟩
  case isFalse => contradiction
omit [Fintype V] in
private lemma greedy_heavy (T : Frame V) : (greedy T).Heavy := by
  intro v ne hi; exact ⟨_, by simp [greedy, ne, hi], (T.heavy v hi).choose_spec.2.2⟩
omit [Fintype V] [DecidableEq V] in
private lemma heavy_len {T : Frame V} {P : Partition T} (H : P.Heavy) (v : V) (ne : v ≠ T.root) :
    (P.chain v).length = T.height v + 1 := by
  by_cases hi : 0 < T.height v
  · obtain ⟨x, h, eq⟩ := H v ne hi
    rw [Partition.chain]; split
    · rename_i e; simp_all
    case h_2 y e => have same : x = y := Option.some.inj (h.symm.trans e); subst y
                    rw [List.length_cons, heavy_len H x (P.child h).1, eq]
  · have := chain_pos P v; have := length_bound P v; omega
termination_by T.height v
decreasing_by apply desc P; assumption

private def excess (L : List ℕ) (t : ℕ) : ℕ := (L.map fun n => n - t).sum
private lemma excess_zero (L : List ℕ) (t : ℕ) (small : ∀ x ∈ L, x ≤ t) : excess L t = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [excess, List.map_cons, List.sum_cons] at *
                    rw [Nat.sub_eq_zero_of_le (small x (by simp)), zero_add]
                    exact ih (fun z hz => small z (by simp [hz]))

private lemma lex_dom (A B : List ℕ) (positive : ∀ x ∈ A, 0 < x) (sorted : B.Pairwise (· ≥ ·))
    (dom : ∀ t, excess A t ≤ excess B t) : A = B ∨ List.Lex (· < ·) A B := by
  induction A generalizing B with
  | nil => cases B with | nil => exact Or.inl rfl | cons => exact Or.inr .nil
  | cons a A ih =>
    cases B with
    | nil => have h := dom 0; have pos := positive a (by simp); simp [excess] at h; omega
    | cons b B =>
      have ord := List.pairwise_cons.mp sorted
      rcases lt_trichotomy a b with lt | rfl | gt
      · exact Or.inr (.rel lt)
      · have sub (t) : excess A t ≤ excess B t := by
          have := dom t
          simpa only [excess, List.map_cons, List.sum_cons, Nat.add_le_add_iff_left] using this
        rcases ih B (fun x hx => positive x (by simp [hx])) ord.2 sub with eq | lt
        · exact Or.inl (congrArg (List.cons a) eq)
        · exact Or.inr (.cons lt)
      · have z := excess_zero (b :: B) b (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                                             · exact le_rfl
                                             · exact ord.1 x hx)
        have h := dom b; rw [z] at h; simp only [excess, List.map_cons, List.sum_cons] at h; omega

private lemma excess_ends {T : Frame V} (P : Partition T) (t : ℕ) :
    excess P.lengths t = ∑ v ∈ univ.erase T.root, if t ≤ (P.chain v).length - 1 then 1 else 0 := by
  rw [excess, lengths_sum]
  apply scan P (fun n => n - t) (fun n => if t ≤ n then 1 else 0) (by simp)
  intro n; split <;> omega

/-- **Lexicographically maximum path partition.** Compare the actual path lengths in
descending order. This is stronger than just maximizing the length of one path.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), definition of an `r`-optimal partition. -/
@[expose] public def Partition.Maximum {T : Frame V} (P : Partition T) : Prop :=
  ∀ Q : Partition T, Q.lengths = P.lengths ∨ List.Lex (· < ·) Q.lengths P.lengths

/-- **Heavy continuations give maximum paths.** At every truncation level `t`, the sum
of the positive parts of `length−t` is at least as large as for any competing decomposition.
This dominance implies maximality in the descending lexicographic order.

Source: Bunde et al., [§2, pp. 5–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for optimal partitions; the proof by truncation is derived here. -/
public theorem Partition.maximum_of_heavy {T : Frame V} {P : Partition T} (H : P.Heavy) :
    P.Maximum := by
  intro Q; apply lex_dom
  · intro x hx
    have mem := (List.mergeSort_perm _ _).mem_iff.mp (show x ∈ List.mergeSort _ _ from hx)
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem; exact chain_pos Q v
  · exact List.pairwise_mergeSort' _ _
  · intro t; rw [excess_ends, excess_ends]; apply sum_le_sum; intro v hv
    rw [heavy_len H v (mem_erase.mp hv).1]; have le := length_bound Q v; split <;> split <;> omega

/-- **Existence of a maximum path partition.** The maximum is attained, even when several
children can continue a path equally far. All such optimal partitions have the same length list.

Source: Bunde et al., [§2, pp. 5–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
public theorem exists_maximum (T : Frame V) : ∃ P : Partition T, P.Maximum :=
  ⟨greedy T, Partition.maximum_of_heavy (greedy_heavy T)⟩

/-- **Exponential contribution of maximum path lengths.** For every maximum partition, the
sum of `2^length−1` is exactly the height waste. The value is independent of tie choices.

Source: Bunde et al., [§2, Theorem 2.1, pp. 5–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), crediting Chung and Moews. -/
public theorem path_cost {T : Frame V} {P : Partition T} (M : P.Maximum) :
    (P.lengths.map (fun n => 2 ^ n - 1)).sum = waste T := by
  let Q := greedy T; have H : Q.Heavy := greedy_heavy T
  have eq : P.lengths = Q.lengths := by
    rcases (Partition.maximum_of_heavy H P) with e | lt; · exact e
    rcases M Q with e | gt; · exact e.symm
    exact (asymm lt gt).elim
  rw [eq, lengths_sum, scan Q (fun n => 2 ^ n - 1) (fun n => 2 ^ n) (by simp) (by
    intro k; rw [pow_succ]; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega)]
  exact sum_congr rfl fun v hv => by rw [heavy_len H v (mem_erase.mp hv).1, Nat.add_sub_cancel]

/-- **Chung's rooted tree pebbling theorem.** For every lexicographically maximum rootward
path partition, the least universally sufficient mass is one plus the sum of `2^length−1`.
The proof of necessity uses a legal-move obstruction one pebble below the threshold.

Source: Bunde et al., [§2, Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), attributed there to F. R. K. Chung and D. Moews. -/
public theorem chung {T : Frame V} {P : Partition T} (M : P.Maximum) (n : ℕ) :
    (∀ D : V → ℕ, n ≤ mass D → CanDeliver T.graph T.root D 1) ↔
      1 + (P.lengths.map (fun k => 2 ^ k - 1)).sum ≤ n := by
  rw [path_cost M, Nat.add_comm 1]; simpa using sharp T n 0

/-- **Children of a vertex in a parent table.** Select precisely the nonroot vertices whose
parent is the given vertex; the designated root is never its own child.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the tree oriented toward the target. -/
@[expose] public def children (r : V) (p : V → V) (v : V) := univ.filter (fun x => x ≠ r ∧ p x = v)
private def room (d : V → ℕ) (v : V) := univ.sup d - d v
omit [DecidableEq V] in
private lemma room_lt (d : V → ℕ) {x y : V} (le : d y < d x) : room d x < room d y := by
  have := Finset.le_sup (s := univ) (f := d) (mem_univ x); unfold room; omega

/-- **Computing the subtree heights of a parent table.** The supplied natural depth need
only decrease strictly toward the target. At a vertex take the maximum of one plus the
child heights, or zero if there are no children.

Source: Bunde et al., [§2, pp. 6–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=6), for distances used in optimal path construction; this recurrence is derived here. -/
@[expose] public def heightOf (r : V) (p : V → V) (d : V → ℕ) (lower : ∀ x, x ≠ r → d (p x) < d x)
    (v : V) : ℕ := (children r p v).attach.sup (fun x => heightOf r p d lower x.val + 1)
termination_by univ.sup d - d v
decreasing_by
  have h := (mem_filter.mp x.prop).2; apply room_lt d
  exact (congrArg d h.2).symm.trans_lt (lower x.val h.1)

/-- **Building a frame from parent pointers.** A finite parent table with a fixed root and
a strictly decreasing level on all other parent steps suffices. The computed heights certify
both the upper bound and a sharp example, without guessing a path partition.

Source: Bunde et al., [§2, pp. 4–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for oriented rooted trees; this construction is derived here. -/
@[expose] public def fromParent (r : V) (p : V → V) (d : V → ℕ) (fix : p r = r)
    (lower : ∀ x, x ≠ r → d (p x) < d x) : Frame V where
  root := r
  parent := p
  height := heightOf r p d lower
  fixed := fix
  climb x ne := by
    have mem : x ∈ children r p (p x) := mem_filter.mpr ⟨mem_univ _, ne, rfl⟩
    conv_rhs => rw [heightOf]
    exact le_sup (f := fun y : ↥(children r p (p x)) => heightOf r p d lower y.val + 1)
      (mem_attach _ ⟨x, mem⟩)
  heavy v hi := by
    let s := (children r p v).attach
    rw [heightOf] at hi ⊢
    have ne : s.Nonempty := by
      by_contra! e
      change 0 < s.sup _ at hi; rw [e, sup_empty] at hi; exact (Nat.lt_irrefl 0 hi)
    obtain ⟨x, _, eq⟩ := exists_mem_eq_sup s ne (fun x => heightOf r p d lower x.val + 1)
    exact ⟨x.val, (mem_filter.mp x.prop).2.1, (mem_filter.mp x.prop).2.2, eq.symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma towards {G : SimpleGraph V} (tree : G.IsTree) {r x : V} (ne : x ≠ r) :
    ∃! y, G.Adj x y ∧ G.dist y r < G.dist x r := by
  obtain ⟨p, path, len⟩ := tree.connected.exists_path_of_dist x r
  have nn := p.not_nil_of_ne ne
  refine ⟨p.snd, ⟨p.adj_snd nn, ?_⟩, ?_⟩
  · have := p.length_tail_add_one nn; have := G.dist_le p.tail; omega
  · rintro y ⟨e, near⟩; apply tree.isAcyclic.eq_snd_of_adj_start path e; by_contra out
    have ext := (Walk.cons_isPath_iff e.symm p).mpr ⟨path, out⟩
    obtain ⟨u, hu, l⟩ := tree.connected.exists_path_of_dist y r
    have eq := (tree.existsUnique_path y r).unique ext hu
    have size := congrArg Walk.length eq; rw [Walk.length_cons, len, l] at size; omega

private noncomputable def par {G : SimpleGraph V} (tree : G.IsTree) (r x : V) : V :=
  if h : x = r then r else (towards tree h).exists.choose
omit [Fintype V] in
private lemma par_spec {G : SimpleGraph V} (tree : G.IsTree) {r x : V} (ne : x ≠ r) :
    G.Adj x (par tree r x) ∧ G.dist (par tree r x) r < G.dist x r := by
  rw [par, dite_eq_right ne]; exact (towards tree ne).exists.choose_spec

/-- **Rooting an arbitrary finite Mathlib tree.** Use the unique neighbor closer to the
target along the shortest path as parent. No parent table or path-optimality hypothesis
needs to be supplied by the user of the tree theorem.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), orientation of tree edges toward the root. -/
public noncomputable def rootAt {G : SimpleGraph V} (tree : G.IsTree) (r : V) : Frame V :=
  fromParent r (par tree r) (fun x => G.dist x r) (by simp [par])
    (fun _ ne => (par_spec tree ne).2)

/-- **Rooting preserves the original tree edges.** The undirected graph used by the moves
is exactly the supplied graph, not an orientation-dependent subgraph. In particular lower
bound examples must resist moves against the rootward orientation too.

Source: Bunde et al., [§2, pp. 4–5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5). -/
public theorem graph_rootAt {G : SimpleGraph V} (tree : G.IsTree) (r : V) :
    (rootAt tree r).graph = G := by
  ext x y; change ((x ≠ r ∧ par tree r x = y) ∨ (y ≠ r ∧ par tree r y = x)) ↔ _
  constructor
  · rintro (⟨ne, rfl⟩ | ⟨ne, rfl⟩)
    · exact (par_spec tree ne).1
    · exact (par_spec tree ne).1.symm
  · intro e
    have step {u v : V} (a : G.Adj u v) (lt : G.dist v r < G.dist u r) :
        u ≠ r ∧ par tree r u = v := by
      have ne : u ≠ r := by rintro rfl; simp at lt
      exact ⟨ne, (towards tree ne).unique (par_spec tree ne) ⟨a, lt⟩⟩
    have diff := tree.dist_ne_of_adj r e
    have a : G.dist r x = G.dist x r := G.dist_comm; have b : G.dist r y = G.dist y r := G.dist_comm
    rw [a, b] at diff; rcases lt_or_gt_of_ne diff with lt | gt
    · exact Or.inr (step e.symm lt)
    · exact Or.inl (step e gt)

/-- **Rooted pebbling number on a finite simple tree.** Given only a Mathlib tree and its
target, every maximum rootward path partition gives the same sharp threshold. The graph in
the deliverability condition is the original undirected tree.

Source: Bunde et al., [Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), crediting Chung and Moews. -/
public theorem tree_formula {G : SimpleGraph V} (tree : G.IsTree) (r : V)
    {P : Partition (rootAt tree r)} (M : P.Maximum) (n : ℕ) :
    (∀ D : V → ℕ, n ≤ mass D → CanDeliver G r D 1) ↔
      1 + (P.lengths.map (fun k => 2 ^ k - 1)).sum ≤ n := by
  have h := chung M n; rw [graph_rootAt] at h; exact h

private lemma alternative (T : Frame V) (D : V → ℕ) (q : ℕ) :
    CanDeliver T.graph T.root D (q + 1) ∨ ∃ b, bound T q D b := by
  by_cases can : q + 1 ≤ D T.root
  · exact Or.inl ⟨D,.refl, can⟩
  by_cases stable : ∀ v, v ≠ T.root → D v ≤ 1
  · refine Or.inr ⟨0, ?_⟩; intro v; simp only [incoming, Pi.zero_apply, sum_const_zero, add_zero]
    by_cases eq : v = T.root <;> simp_all
  push Not at stable; obtain ⟨v, ne, two⟩ := stable; obtain ⟨B, eq⟩ := split D (by omega : 2 ≤ D v)
  let D' := B + pile (T.parent v) 1
  have dec : mass D' < mass D := by simp only [D', eq, mass_add]; omega
  rcases alternative T D' q with ⟨E, path, ok⟩ | ⟨b, c⟩
  · have adj : T.graph.Adj v (T.parent v) := Or.inl ⟨ne, rfl⟩
    exact Or.inl ⟨E, path.head (eq ▸ move_transfer B adj), ok⟩
  · exact Or.inr ⟨b + pile v 1, eq ▸ (expand T q B b ne).mp c⟩
termination_by mass D

/-- **Deliverable capacity of a subtree.** Take its current root pile and add half of each
child's deliverable capacity, rounding each child's contribution down independently.
Evaluating at the target computes how many pebbles can be delivered from this distribution.

Source: Bunde et al., [§2, pp. 4–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for rootward pebbling; this per-distribution recurrence and verifier are derived here. -/
@[expose] public def capacity (T : Frame V) (D : V → ℕ) (v : V) : ℕ :=
  D v + ∑ x ∈ (children T.root T.parent v).attach, capacity T D x.val / 2
termination_by T.height v
decreasing_by
  have h := (mem_filter.mp x.prop).2
  exact (T.climb x.val h.1).trans_eq (congrArg T.height h.2)

private lemma incoming_capacity (T : Frame V) (D : V → ℕ) (v : V) :
    D v + incoming T (fun x => capacity T D x / 2) v = capacity T D v := by
  conv_rhs => rw [capacity]
  rw [sum_attach (f := fun x => capacity T D x / 2)]; rfl
private lemma cap_bound (T : Frame V) {D b : V → ℕ} {q : ℕ} (c : bound T q D b) (v : V) :
    capacity T D v ≤ if v = T.root then q else 2 * b v + 1 := by
  rw [← incoming_capacity]; refine (Nat.add_le_add_left ?_ _).trans (c v)
  unfold incoming; apply sum_le_sum; intro x hx
  have h := (mem_filter.mp hx).2; have cap := cap_bound T c x; rw [ite_eq_right h.1] at cap; omega
termination_by T.height v
decreasing_by exact (T.climb x h.1).trans_eq (congrArg T.height h.2)

/-- **Exact capacity test for an individual distribution.** A target demand is reachable
by undirected legal moves exactly when it is at most the recursive root capacity. Thus one
can check particular obstructing configurations as well as the universal threshold.

Source: Bunde et al., [§2, pp. 4–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for orienting pebbling on trees; the equivalence with the integer certificate is derived here. -/
public theorem capacity_spec (T : Frame V) (D : V → ℕ) (k : ℕ) :
    CanDeliver T.graph T.root D k ↔ k ≤ capacity T D T.root := by
  cases k with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨D,.refl, Nat.zero_le _⟩⟩
  | succ q =>
    constructor
    · intro yes; by_contra! small; apply obstruct T (b := fun x => capacity T D x / 2) _ yes
      intro v; rw [incoming_capacity]; by_cases eq : v = T.root <;> simp_all; omega
    · intro large; rcases alternative T D q with yes | ⟨b, c⟩; · exact yes
      have := cap_bound T c T.root; simp at this; omega

omit [DecidableEq V] in
private lemma thin (D : V → ℕ) (n : ℕ) (le : n ≤ mass D) :
    ∃ E : V → ℕ, mass E = n ∧ ∀ x, E x ≤ D x := by
  classical
  by_cases eq : n = mass D
  · exact ⟨D, eq.symm, fun _ => le_rfl⟩
  have pos : ∃ x, 0 < D x := by
    by_contra! empty; have all (x : V) : D x = 0 := by have := empty x; omega
    have z : mass D = 0 := by simp [mass, all]
    omega
  obtain ⟨x, live⟩ := pos; obtain ⟨B, sum⟩ := split D live
  have size := congrArg mass sum; rw [mass_add] at size
  have dec : mass B < mass D := by omega
  obtain ⟨E, w, sub⟩ := thin B n (by omega)
  exact ⟨E, w, fun x => (sub x).trans (sum ▸ Nat.le_add_right ..)⟩
termination_by mass D

private lemma capacity_mono (T : Frame V) {D E : V → ℕ} (sub : ∀ x, D x ≤ E x) (v : V) :
    capacity T D v ≤ capacity T E v := by
  rw [← incoming_capacity T D v, ← incoming_capacity T E v]; apply Nat.add_le_add (sub v)
  apply sum_le_sum; intro x hx; have h := (mem_filter.mp hx).2
  exact Nat.div_le_div_right (capacity_mono T sub x)
termination_by T.height v
decreasing_by exact (T.climb x h.1).trans_eq (congrArg T.height h.2)

/-- **Exact-size threshold for multiple root pebbles.** The guarantee for all distributions
of exactly `n` pebbles has the same sharp threshold as for distributions of at least `n`.
Below the threshold an obstructed distribution can be thinned to any smaller mass.

Source: Bunde et al., [§1, pp. 1–2 and Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for fixed-size rooted solvability; the multiple-pebble form is derived here. -/
public theorem exact_size (T : Frame V) (n q : ℕ) :
    (∀ D : V → ℕ, mass D = n → CanDeliver T.graph T.root D (q + 1)) ↔
      waste T + 2 ^ T.height T.root * q < n := by
  constructor
  · intro all; apply (sharp T n q).mp; intro D large; obtain ⟨E, size, sub⟩ := thin D n large
    apply (capacity_spec ..).mpr
    exact ((capacity_spec ..).mp (all E size)).trans (capacity_mono T sub _)
  · intro large D eq; exact enough T D q (eq ▸ large)

/-- **Rooted pebbling number.** Take the least natural mass for which every placement of
exactly that mass delivers the requested demand. The tree theorem supplies a finite minimum;
on a disconnected graph the set of sufficient masses can be empty, with `sInf ∅ = 0` in ℕ.

Source: Bunde et al., [§1, pp. 1–2](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=2), for the rooted multiple-pebbling number. -/
public noncomputable def number (G : SimpleGraph V) (r : V) (k : ℕ) : ℕ :=
  sInf {n | ∀ D : V → ℕ, mass D = n → CanDeliver G r D k}

/-- **Value of the rooted multiple-pebbling number.** The first pebble costs one plus the
path-partition waste; every additional required pebble costs two to the full root height.
The statement concerns the minimum for all placements, not optimal placement of a given pile.

Source: Bunde et al., [§2, Theorem 2.1, pp. 5–6](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for a single pebble; the multiple-demand formula is derived here. -/
public theorem number_eq {T : Frame V} {P : Partition T} (M : P.Maximum) (q : ℕ) :
    number T.graph T.root (q + 1) =
      (P.lengths.map (fun k => 2 ^ k - 1)).sum + 2 ^ T.height T.root * q + 1 := by
  rw [number, path_cost M]; apply le_antisymm
  · exact Nat.sInf_le ((exact_size T _ q).mpr (Nat.lt_succ_self _))
  · apply le_csInf; · exact ⟨_, (exact_size T _ q).mpr (Nat.lt_succ_self _)⟩
    intro n hn; exact (exact_size T n q).mp hn

/-- **Chung's number for a Mathlib tree and target.** Compute the universal one-pebble
minimum as one plus the sum of `2^length−1` over any maximum path partition at the target.

Source: Bunde et al., [Theorem 2.1, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), crediting Chung and Moews. -/
public theorem number_tree {G : SimpleGraph V} (tree : G.IsTree) (r : V)
    {P : Partition (rootAt tree r)} (M : P.Maximum) :
    number G r 1 = (P.lengths.map (fun k => 2 ^ k - 1)).sum + 1 := by
  have e := number_eq M 0; rw [graph_rootAt] at e
  simpa only [show (rootAt tree r).root = r from rfl, Nat.mul_zero, Nat.add_zero] using e

/-- **Multiple-pebble threshold at the root of a Mathlib tree.** With positive demand `q+1`,
the extra cost beyond the first pebble is `q` times two to the subtree height of the root.

Source: Bunde et al., [§1 and Theorem 2.1](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for multiple demand and the one-pebble formula; this is `number_eq` on the given tree. -/
public theorem number_tree_many {G : SimpleGraph V} (tree : G.IsTree) (r : V)
    {P : Partition (rootAt tree r)} (M : P.Maximum) (q : ℕ) :
    number G r (q + 1) = (P.lengths.map (fun k => 2 ^ k - 1)).sum +
      2 ^ (rootAt tree r).height r * q + 1 := by
  have e := number_eq M q; rw [graph_rootAt] at e; exact e

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- **Constructing a maximum path partition.** With a linear order to break ties, choose
the least height-maximizing child at each eligible edge. The vertex ordering affects the
paths but not the descending list of lengths or the pebbling number.

Source: Bunde et al., [§2, pp. 5–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for finding optimal paths; the finite tie-breaking implementation is derived here. -/
@[expose] public def optimal (T : Frame W) : Partition T := by
  let S (v : W) := univ.filter fun x => x ≠ T.root ∧ T.parent x = v ∧ T.height x + 1 = T.height v
  let p (v : W) := if h : v ≠ T.root ∧ (S v).Nonempty then some ((S v).min' h.2) else none
  refine ⟨p, by simp [p], ?_⟩
  intro v x eq; dsimp only [p] at eq; split at eq
  case isTrue h => cases eq; have spec := (mem_filter.mp ((S v).min'_mem h.2)).2
                   exact ⟨spec.1, spec.2.1⟩
  case isFalse => contradiction

/-- **Correctness of the maximum partition construction.** The computed partition is
lexicographically maximum among all directed edge path partitions, not just locally long.

Source: Bunde et al., [§2, pp. 5–7](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5); the local height test is justified by the truncation proof. -/
public theorem optimal_spec (T : Frame W) : (optimal T).Maximum := by
  apply Partition.maximum_of_heavy; intro v ne hi
  let S := univ.filter fun x => x ≠ T.root ∧ T.parent x = v ∧ T.height x + 1 = T.height v
  have non : S.Nonempty := by
    obtain ⟨x, h⟩ := T.heavy v hi; exact ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  refine ⟨S.min' non, ?_, (mem_filter.mp (S.min'_mem non)).2.2.2⟩
  change (if h : v ≠ T.root ∧ S.Nonempty then some (S.min' h.2) else none) = _
  simp [ne, non]

/-- **Executable descending path lengths.** Enumerate the terminal edges in vertex order,
read off their chain lengths, and sort by length. Equal lengths of different paths are
retained, rather than deduplicated as a set of lengths.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for the nonincreasing length list. -/
@[expose] public def lengthList {T : Frame W} (P : Partition T) : List ℕ :=
  ((P.ends.sort (· ≤ ·)).map fun v => (P.chain v).length).mergeSort (· ≥ ·)

/-- **Length enumeration agrees with the mathematical list.** The initial order on the
vertices does not change the result of sorting the lengths in descending order.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5); this finite enumeration is derived here. -/
public theorem lengthList_spec {T : Frame W} (P : Partition T) : lengthList P = P.lengths := by
  unfold lengthList Partition.lengths
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_mergeSort' ..)
    (List.pairwise_mergeSort' ..)
  exact (List.mergeSort_perm ..).trans (((P.ends.sort_perm_toList (· ≤ ·)).map _).trans
    (List.mergeSort_perm ..).symm)

omit [Fintype V] [DecidableEq V] in
private lemma to_root [Finite V] (T : Frame V) (v : V) : T.graph.Reachable v T.root := by
  classical
  by_cases eq : v = T.root
  · subst v; exact .refl _
  · have e : T.graph.Adj v (T.parent v) := Or.inl ⟨eq, rfl⟩
    exact e.reachable.trans (to_root T (T.parent v))
termination_by @room V (Fintype.ofFinite V) T.height v
decreasing_by exact @room_lt V (Fintype.ofFinite V) T.height _ _ (T.climb v eq)

omit [Fintype V] [DecidableEq V] in
/-- **The parent graph is a tree.** On a finite vertex type, every framed vertex reaches the
root, and the parent edge map bijects nonroot vertices with undirected edges. Thus the
computable input format also certifies Mathlib's tree predicate.

Source: Bunde et al., [§2, p. 5](https://faculty.knox.edu/dbunde/pubs/pebbling.pdf#page=5), for orienting all edges toward the root; the representation certificate is derived here. -/
public theorem Frame.isTree [Finite V] (T : Frame V) : T.graph.IsTree := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Nonempty V := ⟨T.root⟩
  let f (x : {x : V // x ≠ T.root}) : T.graph.edgeSet :=
    ⟨s(x.val, T.parent x.val), Or.inl ⟨x.prop, rfl⟩⟩
  have inj : Injective f := by
    intro x y eq; rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with h | h
    · exact Subtype.ext h.1
    · have xlt := T.climb x.val x.prop; have ylt := T.climb y.val y.prop
      rw [h.2] at xlt; rw [← h.1] at ylt; omega
  have sur : Surjective f := by
    rintro ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf u v =>
      rcases he with ⟨ne, edge⟩ | ⟨ne, edge⟩
      · exact ⟨⟨u, ne⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨rfl, edge⟩))⟩
      · exact ⟨⟨v, ne⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, edge⟩))⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun x y => (to_root T x).trans (to_root T y).symm⟩, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.card_eq_fintype_card]
  have eq : univ.filter (fun x => x ≠ T.root) = univ.erase T.root := by ext; simp
  rw [eq]; exact card_erase_add_one (mem_univ _)

end SimpleGraph.TreePebbling
