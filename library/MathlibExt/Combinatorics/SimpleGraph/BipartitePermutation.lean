/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Bipartite permutation graphs and strong orderings

An inversion of two endpoint orders is a crossing between the corresponding segments. For a
bipartite graph, a strong ordering instead orders the two *parts* separately. Crossed edges
then complete a rectangle in the adjacency matrix. These are different pairs of orders;
the construction below turns the latter into the former, including for isolated vertices.
-/
namespace SimpleGraph.BipartitePermutation
open Finset Function
variable {L R V : Type*}

/-- **Graph of a biadjacency relation.** The two parts have disjoint vertex labels. The
only edges are the specified left-right pairs; neither part contains internal edges.

Source: Derbisz, [*A polynomial kernel for vertex deletion into bipartite permutation graphs*,
arXiv:2111.14005v2 (2024), §2.1, pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2), fixed
bipartition. -/
@[expose] public def graph (r : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y => r x y
    | .inr y, .inl x => r x y
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- **Strong ordering of a bipartite graph.** Injective numerical ranks give strict linear
orders on the two parts. If two edges cross in those orders, both other corners of the
rectangle must also be edges. Isolated vertices impose no edge conditions.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [§2.1,
Theorem 2, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2). -/
@[expose] public def Strong (r : L → R → Prop) (l : L → ℕ) (q : R → ℕ) :=
    Injective l ∧ Injective q ∧ ∀ a b x y, l a < l b → q x < q y → r a y → r b x → r a x ∧ r b y

/-- **Inversion of two endpoint orders.** Distinct segments cross when their left-to-right
order on one boundary line is reversed on the other.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1),
permutation-segment model. -/
@[expose] public def Inverted {A : Type*} [LT A] (s t : V → A) (x y : V) :=
    s x < s y ∧ t y < t x ∨ s y < s x ∧ t x < t y

/-- **A permutation diagram with distinct endpoints on each line.** The intersection
rule is imposed on every pair of vertices, including pairs belonging to the same part.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1),
the permutation graph of two endpoint orders. -/
@[expose] public def Diagram {A : Type*} [LT A] (G : SimpleGraph V) (s t : V → A) :=
    Injective s ∧ Injective t ∧ ∀ x y, G.Adj x y ↔ Inverted s t x y

private lemma inverted_comm {A : Type*} [LT A] (s t : V → A) (x y : V) :
    Inverted s t x y ↔ Inverted s t y x := or_comm

private lemma concord {s t : L ⊕ R → ℕ} {r : L → R → Prop} (h : Diagram (graph r) s t) {x y :
    L ⊕ R} (notEdge : ¬(graph r).Adj x y) (ord : s x < s y) : t x < t y := by
  have no := mt (h.2.2 x y).mpr notEdge
  have ne : t x ≠ t y := fun e => ord.ne (congrArg s (h.2.1 e)); unfold Inverted at no; omega

/-- **Recover a strong ordering from a permutation diagram.** Restrict the first endpoint
order to the two parts. Segments of the same part do not cross, so their order on the other
line agrees. Two crossed edges in the restricted orders force the other two intersections.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [Theorem 2,
pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2). -/
public theorem strong_of_diagram {r : L → R → Prop} {s t : L ⊕ R → ℕ} (h : Diagram
    (graph r) s t) : Strong r (s ∘ Sum.inl) (s ∘ Sum.inr) := by
  refine ⟨h.1.comp Sum.inl_injective, h.1.comp Sum.inr_injective, ?_⟩
  intro a b x y ab xy ay bx
  change s (.inl a) < s (.inl b) at ab; change s (.inr x) < s (.inr y) at xy
  have ab' := concord h (show ¬(graph r).Adj (.inl a) (.inl b) from id) ab
  have xy' := concord h (show ¬(graph r).Adj (.inr x) (.inr y) from id) xy
  have p := (h.2.2 (.inl a) (.inr y)).mp ay; have q := (h.2.2 (.inl b) (.inr x)).mp bx
  constructor
  · apply (h.2.2 (.inl a) (.inr x)).mpr; unfold Inverted at *; omega
  · apply (h.2.2 (.inl b) (.inr y)).mpr; unfold Inverted at *; omega

variable [Fintype R]

private def row (r : L → R → Prop) [DecidableRel r] (q : R → ℕ) (a : L) := (univ.filter
    (r a)).image q

private lemma in_row {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} {a : L} {j : ℕ} :
    j ∈ row r q a ↔ ∃ y, r a y ∧ q y = j := by
  simp [row]

private lemma row_live {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} {a : L} :
    (row r q a).Nonempty ↔ ∃ y, r a y := by
  simp [row, Finset.Nonempty]

/-- **Extreme neighbor ranks in a row.** A nonempty row returns its minimum and maximum
right ranks. The empty row is separate, not an artificial interval covering a vertex.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, pp. 2–3, and Fig.
2](https://arxiv.org/pdf/2111.14005v2#page=3); see also the leftmost and rightmost neighbors on p.
7. -/
@[expose] public def bounds (r : L → R → Prop) [DecidableRel r] (q : R → ℕ) (a : L) : Option
    (ℕ × ℕ) := let F := (univ.filter (r a)).image q
if h : F.Nonempty then some (F.min' h, F.max' h) else none

private lemma extrema {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} {a : L} {i j : ℕ} (h :
    bounds r q a = some (i, j)) : (∃ y, r a y ∧ q y = i) ∧ (∃ z, r a z ∧ q z = j) ∧ ∀ y, r a y →
      i ≤ q y ∧ q y ≤ j := by
  let F := row r q a
  change (if m : F.Nonempty then some (F.min' m, F.max' m) else none) = _ at h; split at h
  · rename_i m
    cases h
    refine ⟨in_row.mp (F.min'_mem m), in_row.mp (F.max'_mem m), ?_⟩
    intro y edge
    have mem : q y ∈ F := in_row.mpr ⟨y, edge, rfl⟩; exact ⟨F.min'_le _ mem, F.le_max' _ mem⟩
  · contradiction

private lemma none_iff {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} {a : L} :
    bounds r q a = none ↔ ∀ y, ¬r a y := by
  let F := row r q a
  change (if m : F.Nonempty then some (F.min' m, F.max' m) else none) = none ↔ _
  split <;> rename_i h
  · obtain ⟨y, edge⟩ := row_live.mp h
    constructor
    · intro impossible; cases impossible
    · intro no; exact (no y edge).elim
  · simp only [true_iff]; exact not_exists.mp (mt row_live.mpr h)

/-- **Row intervals are convex on the active opposite part.** For a nonempty row and a
nonisolated right vertex, lying between the first and last neighbors is equivalent to
adjacency. This active-vertex condition matters for arbitrary placements of isolated columns.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2),
adjacency property of strong orders; isolates handled separately. -/
public theorem between_iff {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) {a : L} {y : R} (live : ∃ b, r b y) {i j : ℕ} (h : bounds r q a =
      some (i, j)) : r a y ↔ i ≤ q y ∧ q y ≤ j := by
  obtain ⟨⟨u, au, ui⟩, ⟨v, av, vj⟩, all⟩ := extrema h; refine ⟨all y, ?_⟩
  rintro ⟨lo, hi⟩; obtain ⟨b, by'⟩ := live; rcases lt_trichotomy (l a) (l b) with ab | ab | ba
  · rcases hi.lt_or_eq with lt | eq; · exact (s.2.2 a b y v ab (lt.trans_eq vj.symm) av by').1
    exact (s.2.1 (eq.trans vj.symm)) ▸ av
  · exact (s.1 ab) ▸ by'
  · rcases lo.lt_or_eq with lt | eq; · exact (s.2.2 b a u y ba (ui.trans_lt lt) by' au).2
    exact (s.2.1 (ui.trans eq)) ▸ au

/-- **Monotone left and right boundaries.** Among nonempty rows, moving forward in a
strong order never moves either extreme neighbor to the left. Ties and identical rows
are allowed; no strict monotonicity of the extremes is asserted.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [§2.1, pp.
2–3](https://arxiv.org/pdf/2111.14005v2#page=2), adjacency and enclosure of neighborhoods. -/
public theorem bounds_mono {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) {a b : L} (ab : l a < l b) {i j k m : ℕ} (ha : bounds r q a =
      some (i, j)) (hb : bounds r q b = some (k, m)) : i ≤ k ∧ j ≤ m := by
  obtain ⟨⟨u, au, ui⟩, ⟨v, av, vj⟩, left⟩ := extrema ha
  obtain ⟨⟨w, bw, wk⟩, ⟨z, bz, zm⟩, right⟩ := extrema hb
  constructor
  · by_contra! h
    have ed := (s.2.2 a b w u ab (wk.trans_lt (h.trans_eq ui.symm)) au bw).1
    have le := (left w ed).1; omega
  · by_contra! h
    have ed := (s.2.2 a b z v ab (zm.trans_lt (h.trans_eq vj.symm)) av bz).2
    have le := (right v ed).2; omega

-- Compress a lexicographic endpoint key by counting its strict predecessors. The resulting
-- grid uses at most one position per vertex, regardless of gaps in the supplied part ranks.

private def precedes (s t : ℕ × ℕ) := s.1 < t.1 ∨ s.1 = t.1 ∧ s.2 < t.2

private instance decPrecedes (s t : ℕ × ℕ) : Decidable (precedes s t) := by
  unfold precedes; infer_instance

private def number [Fintype V] (f : V → ℕ × ℕ) (x : V) := (univ.filter (fun w => precedes (f w)
    (f x))).card

private lemma number_lt [Fintype V] (f : V → ℕ × ℕ) {x y : V} :
    number f x < number f y ↔ precedes (f x) (f y) := by
  have inc (a b : V) (h : precedes (f a) (f b)) : number f a < number f b := by
    apply card_lt_card; apply lt_of_le_of_ne
    · intro z m
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩; have e := (mem_filter.mp m).2; unfold precedes at *; omega
    · intro eq
      have m : a ∈ univ.filter (fun z => precedes (f z) (f b)) := mem_filter.mpr ⟨mem_univ a, h⟩
      rw [← eq] at m; have e := (mem_filter.mp m).2; simp [precedes] at e
  refine ⟨?_, inc x y⟩; intro lt; by_contra no; by_cases eq : f x = f y
  · have same : number f x = number f y := by simp only [number, eq]
    omega
  · have rev : precedes (f y) (f x) := by
      by_contra rev
      exact eq (Prod.ext (by unfold precedes at *; omega) (by unfold precedes at *; omega))
    exact (inc y x rev).not_gt lt

private lemma number_inj [Fintype V] {f : V → ℕ × ℕ} (inj : Injective f) : Injective (number f) :=
    by
  intro a b eq
  apply inj
  have no := mt (number_lt f).mpr (show ¬number f a < number f b by omega)
  have nor := mt (number_lt f).mpr (show ¬number f b < number f a by omega)
  apply Prod.ext <;> unfold precedes at * <;> omega

private lemma number_bound [Fintype V] (f : V → ℕ × ℕ) (x : V) : number f x < Fintype.card V := by
  rw [← card_univ]
  apply card_lt_card
  apply lt_of_le_of_ne (filter_subset ..)
  intro eq
  have xm := mem_univ x
  rw [← eq] at xm; exact (by simpa [precedes] using (mem_filter.mp xm).2 : False)

variable [Fintype L]
/-- **Endpoint key of the constructed diagram.** Isolated rows and columns form the first two
groups on both lines, with ties broken by their side ranks. An active column of rank `v` has
slot `3v+3`. A row with extreme neighbor ranks `i,j` uses slot `3i+2` on the first line and
`3j+4` on the second. The left rank breaks ties among rows.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, Theorem 2 and Fig. 2, pp.
2–3](https://arxiv.org/pdf/2111.14005v2#page=3); integral realization derived here. -/
@[expose] public def key (r : L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) (second :
    Bool) : L ⊕ R → ℕ × ℕ
  | .inl a =>
    let slot := match bounds r q a with
      | none => 0
      | some (i, j) => if second then 3 * j + 4 else 3 * i + 2
    (slot, l a)
  | .inr y => (if ∃ a, r a y then 3 * q y + 3 else 1, q y)

/-- **Integer endpoint coordinates.** Count the vertices with strictly smaller keys on the
selected line. The result is below the number of vertices. Injective side ranks give distinct
keys and hence dense coordinates; unchecked ranks can coincide and leave gaps. A strong
ordering also ensures that the two constructed lines realize the graph.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1 and §2.1, pp.
1–3](https://arxiv.org/pdf/2111.14005v2#page=2), endpoint order representation; finite coordinate
construction. -/
@[expose] public def endpoint (r : L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ)
    (second : Bool) (x : L ⊕ R) := (univ.filter (fun y => (key r l q second y).1 <
      (key r l q second x).1 ∨ (key r l q second y).1 = (key r l q second x).1 ∧
        (key r l q second y).2 < (key r l q second x).2)).card

private lemma pos_lt (r : L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) (b : Bool)
    (x y : L ⊕ R) : endpoint r l q b x < endpoint r l q b y ↔
      precedes (key r l q b x) (key r l q b y) := number_lt ..

private lemma separate (r : L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) (b : Bool)
    (a : L) (y : R) : (key r l q b (.inl a)).1 ≠ (key r l q b (.inr y)).1 := by
  cases h : bounds r q a with
  | none =>
    by_cases v : ∃ x, r x y <;> simp [key, h, v]
  | some p =>
    rcases p with ⟨i, j⟩; cases b <;> by_cases v : ∃ x, r x y <;> simp [key, h, v] <;> omega

private lemma key_inj {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) (b : Bool) : Injective (key r l q b) := by
  intro x y eq; cases x <;> cases y
  · exact congrArg Sum.inl (s.1 (congrArg Prod.snd eq))
  · exact (separate r l q b _ _ (congrArg Prod.fst eq)).elim
  · exact (separate r l q b _ _ (congrArg Prod.fst eq.symm)).elim
  · exact congrArg Sum.inr (s.2.1 (congrArg Prod.snd eq))

private lemma row_forward {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) (a b : L) : ¬ Inverted (endpoint r l q false) (endpoint r l q true) (.inl a)
      (.inl b) := by
  unfold Inverted; simp only [pos_lt, precedes, key]; cases ha : bounds r q a with
  | none => cases hb : bounds r q b <;> simp; omega
  | some u =>
    rcases u with ⟨i, j⟩; cases hb : bounds r q b with
    | none => simp
    | some v =>
      rcases v with ⟨k, m⟩; by_cases eq : a = b
      · subst b; rw [ha] at hb; cases hb; simp
      · rcases lt_or_gt_of_ne (fun e => eq (s.1 e)) with lt | gt
        · have bd := bounds_mono s lt ha hb; simp; omega
        · have bd := bounds_mono s gt hb ha; simp; omega

private lemma cross_iff {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) (a : L) (y : R) : r a y ↔ Inverted (endpoint r l q false) (endpoint r l q true)
      (.inl a) (.inr y) := by
  unfold Inverted; simp only [pos_lt, precedes, key]; by_cases live : ∃ b, r b y
  · cases ha : bounds r q a with
    | none =>
      have no := none_iff.mp ha y; simp [live, no]
    | some u =>
      rcases u with ⟨i, j⟩
      have good := between_iff s live ha
      rw [good]
      have ⟨⟨z, az, eq⟩, _, all⟩ := extrema ha; have le := (all z az).2; simp [live]; omega
  · have no : ¬r a y := fun e => live ⟨a, e⟩; cases ha : bounds r q a with
    | none => simp [live, no]
    | some u =>
      rcases u with ⟨i, j⟩; simp [live, no]

/-- **Produce a permutation diagram from a strong ordering.** The endpoint ranks are
injective on the full vertex set, and their inversions are precisely the edges. No
connectedness or nonempty-part hypotheses are needed.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [§2.1,
Theorem 2, pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2), connected case; the construction
includes isolates and disconnected graphs. -/
public theorem diagram_of_strong {r : L → R → Prop} [DecidableRel r] {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) : Diagram (graph r) (endpoint r l q false) (endpoint r l q true) := by
  refine ⟨number_inj (key_inj s false), number_inj (key_inj s true), ?_⟩
  intro x w; cases x with
  | inl a => cases w with
    | inl b => exact ⟨False.elim, fun e => (row_forward s a b e).elim⟩
    | inr y => exact cross_iff s a y
  | inr y => cases w with
    | inl a => exact (cross_iff s a y).trans (inverted_comm ..)
    | inr z => change False ↔ _; unfold Inverted; simp only [pos_lt, key]; simp [precedes]; omega

/-- **Grid bound.** On each line the construction uses positions below `|L|+|R|`, even
if the supplied side ranks are sparse. The bound does not require the ordering to pass
the rectangle test.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1);
compression of the two endpoint orders. -/
public theorem endpoint_lt (r : L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) (b :
    Bool) (x : L ⊕ R) : endpoint r l q b x < Fintype.card L + Fintype.card R := by
  change number _ x < _
  simpa only [Fintype.card_sum] using number_bound (key r l q b) x

/-- **The segment between boundary heights zero and one.** A point at height `h` has
horizontal position `(1−h)u+hv`; both endpoints are included. Intersection below is ordinary
nonempty intersection of these sets of points, not an assumed order-crossing axiom.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1),
segments between parallel lines. -/
@[expose] public def segment (u v : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 =
    (1 - p.2) * u + p.2 * v}

private lemma mix_lt {a b c d h : ℝ} (ac : a < c) (bd : b < d) (p : 0 ≤ h) (m : h ≤ 1) :
    (1 - h) * a + h * b < (1 - h) * c + h * d := by
  rcases p.eq_or_lt with eq | pos; · rw [← eq]; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ac.le (sub_nonneg.mpr m))
    (mul_lt_mul_of_pos_left bd pos)

private lemma cross_points {a b c d : ℝ} (ac : a < c) (db : d < b) :
    (segment a b ∩ segment c d).Nonempty := by
  let h := (c - a)/((c - a) + (b - d)); have den : 0 < (c - a) + (b - d) := by linarith
  have non : 0 ≤ h := div_nonneg (by linarith) den.le
  have le : h ≤ 1 := (div_le_one den).mpr (by linarith)
  exact ⟨((1 - h) * a + h * b, h), ⟨non, le, rfl⟩, ⟨non, le,
    by dsimp [h]; field_simp [den.ne']; ring⟩⟩

/-- **Intersection is exactly a reversal of endpoint order.** For two segments with
distinct endpoints on each boundary line, they meet iff the order of their bottom endpoints
is opposite to the order of their top endpoints.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1),
permutation diagram interpretation. -/
public theorem meet_iff {a b c d : ℝ} (ac : a ≠ c) (bd : b ≠ d) :
    (segment a b ∩ segment c d).Nonempty ↔ a < c ∧ d < b ∨ c < a ∧ b < d := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨lo, hi, h₁⟩, ⟨_, _, h₂⟩⟩
    change x = (1 - h) * a + h * b at h₁; change x = (1 - h) * c + h * d at h₂
    rcases lt_or_gt_of_ne ac with lt | gt <;> rcases lt_or_gt_of_ne bd with l | g
    · exact ((mix_lt lt l lo hi).ne (h₁.symm.trans h₂)).elim
    · exact Or.inl ⟨lt, g⟩
    · exact Or.inr ⟨gt, l⟩
    · exact ((mix_lt gt g lo hi).ne (h₂.symm.trans h₁)).elim
  · rintro (⟨lt, gt⟩ | ⟨gt, lt⟩)
    · exact cross_points lt gt
    · rw [Set.inter_comm]; exact cross_points gt lt

/-- **Permutation-segment representation of a graph.** Assign one real endpoint on each
of two parallel lines to each vertex, with no shared endpoints on either line. Distinct
vertices are adjacent iff their straight segments intersect.

Source: Derbisz, arXiv:2111.14005v2 (2024), [definition, §1, p.
1](https://arxiv.org/pdf/2111.14005v2#page=1). -/
@[expose] public def IsPermutation (G : SimpleGraph V) : Prop := ∃ s t :
    V → ℝ, Injective s ∧ Injective t ∧ ∀ x y, x ≠ y → (G.Adj x y ↔
      (segment (s x) (t x) ∩ segment (s y) (t y)).Nonempty)

/-- **Compress ordered coordinates without changing their comparisons.** Count endpoints
strictly to the left. Equal coordinates stay equal, and on distinct coordinates the result
is an order-preserving rank in the finite inventory.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1–2, pp.
1–2](https://arxiv.org/pdf/2111.14005v2#page=1), boundary orders; finite-rank normalization. -/
@[expose] public def rank {A : Type*} [LinearOrder A] [Fintype V] (f : V → A) (x : V) :=
    (univ.filter (fun y => f y < f x)).card

private lemma rank_lt {A : Type*} [LinearOrder A] [Fintype V] (f : V → A) {x y : V} :
    rank f x < rank f y ↔ f x < f y := by
  have inc (a b : V) (lt : f a < f b) : rank f a < rank f b := by
    apply card_lt_card; apply lt_of_le_of_ne
    · intro z m; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp m).2.trans lt⟩
    · intro eq
      have m : a ∈ univ.filter (fun z => f z < f b) := mem_filter.mpr ⟨mem_univ _, lt⟩
      rw [← eq] at m; exact lt_irrefl _ (mem_filter.mp m).2
  refine ⟨?_, inc x y⟩; intro h; rcases lt_trichotomy (f x) (f y) with lt | eq | gt; · exact lt
  · have same : rank f x = rank f y := by simp only [rank, eq]
    exact (h.ne same).elim
  · exact ((inc y x gt).not_gt h).elim

private lemma rank_inj {A : Type*} [LinearOrder A] [Fintype V] {f : V → A} (h : Injective f) :
    Injective (rank f) := by
  intro x y eq
  apply h
  apply le_antisymm <;> apply le_of_not_gt <;> intro lt <;> have := (rank_lt f).mpr lt <;> omega

/-- **Equivalence of geometric segments and two finite endpoint orders.** Rank compression
turns a real diagram into an integral one. Conversely the two finite ranks can be used as
literal real coordinates, so the crossing rule is not a surrogate representation.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§1, p. 1](https://arxiv.org/pdf/2111.14005v2#page=1),
the segment definition. -/
public theorem permutation_iff_diagram [Finite V] (G : SimpleGraph V) : IsPermutation G ↔ ∃ s t :
    V → ℕ, Diagram G s t := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨s, t, si, ti, edges⟩; refine ⟨rank s, rank t, rank_inj si, rank_inj ti, ?_⟩
    intro x y; by_cases eq : x = y; · subst y; simp [Inverted]
    rw [edges x y eq, meet_iff (si.ne eq) (ti.ne eq)]; simp only [Inverted, rank_lt]
  · rintro ⟨s, t, si, ti, edges⟩; refine ⟨fun v => s v, fun v => t v, ?_, ?_, ?_⟩
    · exact Nat.cast_injective.comp si
    · exact Nat.cast_injective.comp ti
    · intro x y ne; have a : (s x:ℝ) ≠ s y := by exact_mod_cast si.ne ne
      have b : (t x:ℝ) ≠ t y := by exact_mod_cast ti.ne ne
      rw [edges x y, meet_iff a b]; unfold Inverted; norm_cast

omit [Fintype L] [Fintype R] in
/-- **Strong-order characterization of bipartite permutation graphs.** For a finite graph
with specified left and right parts, a representation by segments between two parallel
lines exists iff the two parts admit a strong ordering. Isolated vertices, empty parts and
disconnected graphs are included.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [Theorem 2,
pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2), connected statement. -/
public theorem permutation_iff_strong [Finite L] [Finite R] (r : L → R → Prop) : IsPermutation
    (graph r) ↔ ∃ l : L → ℕ, ∃ q : R → ℕ, Strong r l q := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  rw [permutation_iff_diagram]; constructor
  · rintro ⟨s, t, h⟩; exact ⟨_, _, strong_of_diagram h⟩
  · rintro ⟨l, q, h⟩; exact ⟨_, _, diagram_of_strong h⟩

/-- **Consecutive subset in a vertex order.** Every label strictly between two members
also belongs. Gaps in the numerical ranks do not count as missing vertices.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2),
consecutive neighborhoods. -/
@[expose] public def Consecutive (q : R → ℕ) (p : R → Prop) :=
    ∀ x y z, q x < q y → q y < q z → p x → p z → p y

/-- **Adjacency and enclosure properties in one part.** Each row neighborhood is
consecutive in the right order; when one neighborhood contains another, their difference
is consecutive as well. These tests are on the full right part, including isolates.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [§2.1,
Theorem 2(3), pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2). -/
@[expose] public def OneSided (r : L → R → Prop) (q : R → ℕ) := Injective q ∧
    (∀ a, Consecutive q (r a)) ∧ ∀ a b, (∀ y, r a y → r b y) → Consecutive q (fun y => r b y ∧
      ¬r a y)

omit [Fintype R] in
private lemma hull {q : R → ℕ} (inj : Injective q) {P : R → Prop} (cv : Consecutive q P) {u x v :
    R} (a : q u ≤ q x) (b : q x ≤ q v) (pu : P u) (pv : P v) : P x := by
  rcases a.lt_or_eq with lt | eq
  · rcases b.lt_or_eq with ht | eq
    · exact cv _ _ _ lt ht pu pv
    · exact (inj eq).symm ▸ pv
  · exact inj eq ▸ pu

omit [Fintype L] [Fintype R] in
private lemma reorder [Finite L] [Finite R] {r : L → R → Prop} {l : L → ℕ} {q : R → ℕ} (s :
    Strong r l q) : ∃ q' : R → ℕ, OneSided r q' := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  -- Move isolated columns before the active interval order.
  let f (y : R) : ℕ × ℕ := (if ∃ a, r a y then 1 else 0, q y); let q' := number f
  have inj : Injective q' := number_inj (fun _ _ e => s.2.1 (congrArg Prod.snd e))
  have both {x y : R} (u : ∃ a, r a x) (v : ∃ a, r a y) : q' x < q' y ↔ q x < q y := by
    change number f x < number f y ↔ _; rw [number_lt]; simp [f, precedes, u, v]
  have cv (a : L) : Consecutive q' (r a) := by
    intro x y z xy yz ax az; have xl : ∃ b, r b x := ⟨a, ax⟩; have zl : ∃ b, r b z := ⟨a, az⟩
    have yl : ∃ b, r b y := by
      by_contra no; have h := (number_lt f).mp xy; simp [f, precedes, xl, no] at h
    cases e : bounds r q a with
    | none => exact (none_iff.mp e x ax).elim
    | some ij =>
      rcases ij with ⟨i, j⟩
      obtain ⟨_, _, bd⟩ := extrema e
      exact (between_iff s yl e).mpr ⟨(bd x ax).1.trans ((both xl yl).mp xy).le,
        ((both yl zl).mp yz).le.trans (bd z az).2⟩
  refine ⟨q', inj, cv, ?_⟩
  intro a b _ x y z xy yz hx hz; refine ⟨cv b x y z xy yz hx.1 hz.1, ?_⟩; intro ay
  rcases lt_trichotomy (l a) (l b) with lt | eq | gt
  · exact hx.2 (s.2.2 a b x y lt ((both ⟨_, hx.1⟩ ⟨_, ay⟩).mp xy) ay hx.1).1
  · exact hz.2 (s.1 eq ▸ hz.1)
  · exact hz.2 (s.2.2 b a y z gt ((both ⟨_, ay⟩ ⟨_, hz.1⟩).mp yz) hz.1 ay).2

omit [Fintype L] in
private lemma inside_row {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} (h : OneSided r q) {a :
    L} {i j : ℕ} (bound : bounds r q a = some (i, j)) {y : R} (lo : i ≤ q y) (hi : q y ≤
      j) : r a y := by
    obtain ⟨⟨u, au, rfl⟩, ⟨v, av, rfl⟩, _⟩ := extrema bound; exact hull h.1 (h.2.1 a) lo hi au av

omit [Fintype L] in
private lemma no_nesting {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} (h : OneSided r q)
    {a b : L} {i j k m : ℕ} (ha : bounds r q a = some (i, j)) (hb : bounds r q b =
      some (k, m)) (lt : i < k) : j ≤ m := by
  by_contra! gt
  obtain ⟨⟨u, au, ui⟩, ⟨v, av, vj⟩, _⟩ := extrema ha; obtain ⟨⟨w, bw, wk⟩, _, bd⟩ := extrema hb
  have sub (x : R) (bx : r b x) : r a x := inside_row h ha (lt.le.trans (bd x bx).1)
    ((bd x bx).2.trans gt.le)
  have left : ¬r b u := fun bu => by have le := (bd u bu).1; omega
  have right : ¬r b v := fun bv => by have le := (bd v bv).2; omega
  have mid := (bd w bw).2
  have outside := h.2.2 b a sub u w v (by omega) (by omega) ⟨au, left⟩ ⟨av, right⟩
  exact outside.2 bw

/-- **Build the other side order from interval boundaries.** Sort rows lexicographically
by their first and last neighbor positions, using a supplied injective row rank to break
ties. Empty rows are harmless. Enclosure prevents the last boundary from decreasing when
the first increases strictly.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, Theorem 2(2)–(3), pp.
2–3](https://arxiv.org/pdf/2111.14005v2#page=2), constructive one-sided characterization. -/
@[expose] public def rowOrder (r : L → R → Prop) [DecidableRel r] (q : R → ℕ) (tie : L → ℕ) (a :
    L) :=
  let b (x : L) := (bounds r q x).getD (0, 0)
  let mid (x : L) := (univ.filter (fun y => (b y).2 < (b x).2 ∨ (b y).2 = (b x).2 ∧
    tie y < tie x)).card
  (univ.filter (fun y => (b y).1 < (b a).1 ∨ (b y).1 = (b a).1 ∧ mid y < mid a)).card

/-- **One-sided certificate gives a strong ordering.** Retain the supplied right ranking.
On the left, use an injective tie rank to separate rows with the same interval boundaries;
no other compatibility assumption on the left order is needed.
Rows with equal neighborhoods are still distinct vertices.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [Theorem 2,
pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2). -/
public theorem strong_of_oneSided {r : L → R → Prop} [DecidableRel r] {q : R → ℕ} (h :
    OneSided r q) {tie : L → ℕ} (ti : Injective tie) : Strong r (rowOrder r q tie) q := by
  let b (x : L) := (bounds r q x).getD (0, 0)
  let f (x : L) := ((b x).2, tie x); let g (x : L) := ((b x).1, number f x)
  have fi : Injective (number f) := number_inj (fun _ _ e => ti (congrArg Prod.snd e))
  have gi : Injective (number g) := number_inj (fun _ _ e => fi (congrArg Prod.snd e))
  refine ⟨gi, h.1, ?_⟩; intro a c x y ac xy ay cx
  have extents (a : L) (y : R) (ay : r a y) : ∃ i j, bounds r q a = some (i, j) := by
    cases E : bounds r q a with
    | none => exact (none_iff.mp E y ay).elim
    | some p => exact ⟨_, _, rfl⟩
  obtain ⟨i, j, A⟩ := extents a y ay
  obtain ⟨k, m, C⟩ := extents c x cx
  obtain ⟨_, _, ba⟩ := extrema A
  obtain ⟨_, _, bc⟩ := extrema C; have lohi := ba y ay; have hilo := bc x cx
  have cmp := (number_lt g).mp ac
  change (b a).1 < (b c).1 ∨ (b a).1 = (b c).1 ∧ number f a < number f c at cmp
  simp only [b, A, C, Option.getD_some] at cmp
  -- Enclosure forbids two strictly nested active intervals; ties are sorted by their ends.
  have ends : i ≤ k ∧ j ≤ m := by
    rcases cmp with lt | ⟨eq, lt⟩; · exact ⟨lt.le, no_nesting h A C lt⟩
    have e := (number_lt f).mp lt; simp only [precedes, f, b, A, C, Option.getD_some] at e; omega
  exact ⟨inside_row h A (by omega) (by omega), inside_row h C (by omega) (by omega)⟩

omit [Fintype L] [Fintype R] in
/-- **One-sided characterization of bipartite permutation graphs.** It suffices to order
the right vertices with the adjacency and enclosure properties. Isolated columns can be
moved to the front; thus the statement applies even without connectedness.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [Theorem
2(1)–(3), pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2). -/
public theorem permutation_iff_oneSided [Finite L] [Finite R] (r : L → R → Prop) :
    IsPermutation (graph r) ↔ ∃ q : R → ℕ, OneSided r q := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  rw [permutation_iff_strong]; constructor
  · rintro ⟨l, q, h⟩; exact reorder h
  · rintro ⟨q, h⟩
    let t := Fintype.equivFin L
    exact ⟨_, _, strong_of_oneSided h (tie := fun a => (t a).val)
      (Fin.val_injective.comp t.injective)⟩

/-- **Check a proposed pair of side orders.** Test both injections and the edge rectangle
condition, including both forced edges. Checking one corner alone would be insufficient.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2),
definition of strong ordering. -/
@[expose] public def checkStrong [DecidableEq L] [DecidableEq R] (r :
    L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) : Bool := decide ((∀ a b, l a = l b →
      a = b) ∧ (∀ x y, q x = q y → x = y) ∧ ∀ a b x y, l a < l b → q x < q y → r a y → r b x →
        r a x ∧ r b y)

/-- **Validity of a strong-order certificate.** The Boolean comparison on the actual
labels is true iff the supplied ranks form a strong ordering.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2);
executable test. -/
public theorem checkStrong_iff [DecidableEq L] [DecidableEq R] (r :
    L → R → Prop) [DecidableRel r] (l : L → ℕ) (q : R → ℕ) : checkStrong r l q = true ↔
      Strong r l q := by
  simp [checkStrong, Strong, Injective]

/-- **Check whether a subset is consecutive.** This is the finite between-test on the
right-hand labels; an empty or singleton set passes automatically. This helper does not test
rank injectivity: a constant rank has no strict triples, so every subset passes.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 2](https://arxiv.org/pdf/2111.14005v2#page=2),
adjacency and enclosure properties. -/
@[expose] public def checkRange (q : R → ℕ) (p : R → Prop) [DecidablePred p] : Bool := decide
    (∀ x y z, q x < q y → q y < q z → p x → p z → p y)

/-- **Enumerate the successful orders of just the right part.** An order assigns a
position below the number of right vertices to every right label. Only injective assignments
satisfying adjacency and enclosure survive. This is exhaustive, not a linear-time recognizer.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [Theorem
2(3), pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=3); finite recognition specification. -/
@[expose] public def certificates [DecidableEq R] (r : L → R → Prop) [DecidableRel r] : Finset
    (R → Fin (Fintype.card R)) := univ.filter (fun q => (∀ x y, q x = q y → x = y) ∧
      (∀ a, checkRange (fun i => (q i).val) (r a) = true) ∧ ∀ a b, (∀ u, r a u → r b u) →
        checkRange (fun i => (q i).val) (fun y => r b y ∧ ¬r a y) = true)

/-- **Meaning of each returned order.** Each returned right-rank assignment is a full
one-sided certificate and can be passed to the row-order and segment constructions.

Source: Derbisz, arXiv:2111.14005v2 (2024), [Theorem 2, pp.
2–3](https://arxiv.org/pdf/2111.14005v2#page=2); finite certificate semantics. -/
public theorem mem_certificates [DecidableEq R] (r : L → R → Prop) [DecidableRel r] (q :
    R → Fin (Fintype.card R)) : q ∈ certificates r ↔ OneSided r (fun y => (q y).val) := by
  unfold certificates
  rw [mem_filter]
  simp only [mem_univ, true_and, checkRange, decide_eq_true_eq, OneSided, Consecutive, Injective,
    Fin.val_inj]

private lemma small_rank [Fintype V] (q : V → ℕ) (x : V) : rank q x < Fintype.card V := by
  rw [← card_univ]
  apply card_lt_card
  apply lt_of_le_of_ne (filter_subset ..)
  intro eq; have m := mem_univ x; rw [← eq] at m; exact lt_irrefl _ (mem_filter.mp m).2

/-- **Complete finite recognition by certificates.** A successful right order exists iff
the input graph has a real segment representation. The negative direction exhausts the
finite rankings: compressing any genuine right order preserves every between-comparison.

Source: Derbisz, arXiv:2111.14005v2 (2024), [Theorem 2, pp.
2–3](https://arxiv.org/pdf/2111.14005v2#page=2); exhaustive implementation. -/
public theorem certificates_nonempty_iff [DecidableEq R] (r : L → R → Prop) [DecidableRel r] :
    (certificates r).Nonempty ↔ IsPermutation (graph r) := by
  rw [permutation_iff_oneSided]; constructor
  · rintro ⟨q, mem⟩; exact ⟨_, (mem_certificates r q).mp mem⟩
  · rintro ⟨q, h⟩
    let f (x : R) : Fin (Fintype.card R) := ⟨rank q x, small_rank q x⟩
    refine ⟨f, (mem_certificates r f).mpr ?_⟩
    change OneSided r (rank q)
    exact ⟨rank_inj h.1, fun a x y z xy yz => h.2.1 a x y z ((rank_lt q).mp xy)
      ((rank_lt q).mp yz), fun a b sub x y z xy yz => h.2.2 a b sub x y z ((rank_lt q).mp xy)
        ((rank_lt q).mp yz)⟩

omit [Fintype L] [Fintype R] in
/-- **Transfer along a graph isomorphism.** The vertex labels need not be a disjoint sum.
The relabeling must preserve and reflect adjacency: it takes the specified left-right
relation to exactly the edges of the target graph. A bijection of the vertex sets alone
does not give this equivalence.

Source: J. P. Spinrad, A. Brandstädt and L. Stewart, *Bipartite permutation graphs*, Discrete Appl.
Math. 18(3) (1987), 279–292 (not read; unverified); Derbisz, arXiv:2111.14005v2 (2024), [§2.1,
Theorem 2, pp. 2–3](https://arxiv.org/pdf/2111.14005v2#page=2). -/
public theorem labeled_iff_strong [Finite L] [Finite R] {r : L → R → Prop} {G : SimpleGraph V}
    (e : graph r ≃g G) : IsPermutation G ↔ ∃ l q, Strong r l q := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  rw [← permutation_iff_strong]; constructor
  · rintro ⟨s, t, si, ti, meet⟩
    exact ⟨s ∘ e, t ∘ e, si.comp e.injective, ti.comp e.injective, fun x y ne =>
      (e.map_rel_iff).symm.trans (meet _ _ (e.injective.ne ne))⟩
  · rintro ⟨s, t, si, ti, meet⟩
    exact ⟨s ∘ e.symm, t ∘ e.symm, si.comp e.symm.injective, ti.comp e.symm.injective,
      fun x y ne => (e.symm.map_rel_iff).symm.trans (meet _ _ (e.symm.injective.ne ne))⟩

/-- **Induced subgraphs inherit a permutation diagram.** Restrict endpoints along an
induced graph embedding. Thus any induced obstruction excludes a representation of the
larger graph; a mere edge-preserving homomorphism would not suffice.

Source: Derbisz, arXiv:2111.14005v2 (2024), [§2.1, p. 3 and Fig.
1](https://arxiv.org/pdf/2111.14005v2#page=3), forbidden induced subgraphs. -/
public theorem induced {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) (h :
    IsPermutation H) : IsPermutation G := by
  obtain ⟨s, t, si, ti, meet⟩ := h
  exact ⟨s ∘ e, t ∘ e, si.comp e.injective, ti.comp e.injective,
    fun x y ne => e.map_rel_iff.symm.trans (meet _ _ (e.injective.ne ne))⟩

/-- **Permutation of a single finite grid.** A geometric permutation graph is exactly an
inversion graph of a permutation after labeling its vertices by the first endpoint order.
Both lines use every position once, including in the empty case.

Source: Derbisz, arXiv:2111.14005v2 (2024), [definition in §1, p.
1](https://arxiv.org/pdf/2111.14005v2#page=1), equivalent finite diagram. -/
public theorem permutation_iff_inversion [Fintype V] (G : SimpleGraph V) : IsPermutation G ↔ ∃
    (e : V ≃ Fin (Fintype.card V)) (p : Equiv.Perm (Fin (Fintype.card V))), ∀ x y, G.Adj x y ↔
      Inverted (fun i => e i) (fun i => p (e i)) x y := by
  rw [permutation_iff_diagram]; constructor
  · rintro ⟨s, t, si, ti, ed⟩
    let compress (f : V → ℕ) (inj : Injective f) : V ≃ Fin (Fintype.card V) :=
      Equiv.ofBijective (fun x => ⟨rank f x, small_rank f x⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ e => rank_inj inj
          (congrArg Fin.val e), by simp⟩)
    let a := compress s si
    let b := compress t ti
    refine ⟨a, a.symm.trans b, ?_⟩
    intro x y
    rw [ed]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change Inverted s t x y ↔ Inverted (rank s) (rank t) x y; simp only [Inverted, rank_lt]
  · rintro ⟨a, p, ed⟩
    exact ⟨fun i => (a i).val, fun i => (p (a i)).val, Fin.val_injective.comp a.injective,
      Fin.val_injective.comp (p.injective.comp a.injective), ed⟩

/-- **Cyclic two-neighbor obstruction.** If every right label of a nonempty finite part
has distinct predecessor and successor under a permutation, the graph joining each left
label to itself and its successor cannot have a permutation diagram. In particular one
cyclic permutation of length at least three gives an even hole of length at least six.
The leftmost right vertex would need two distinct immediate successors in its order.

Source: Derbisz, arXiv:2111.14005v2 (2024), [Fig. 1, p.
3](https://arxiv.org/pdf/2111.14005v2#page=3), induced even cycles of length at least six. -/
public theorem cycle_obstruction [Finite V] [Nonempty V] (p : Equiv.Perm V) (two : ∀ x, p
    (p x) ≠ x) : ¬IsPermutation (graph (fun x y : V => y = x ∨ y = p x)) := by
  classical
  let _ := Fintype.ofFinite V
  intro h
  obtain ⟨q, cert⟩ := (permutation_iff_oneSided _).mp h
  obtain ⟨a, _, least⟩ := univ.exists_min_image q univ_nonempty
  let b := p a; let c := p.symm a
  have ne : b ≠ c := fun e => two a ((congrArg p e).trans (p.apply_symm_apply a))
  have ab : a ≠ b := fun e => two a ((congrArg p e.symm).trans e.symm)
  have ac : a ≠ c := fun e => ab ((congrArg p e).trans (p.apply_symm_apply a)).symm
  have lo (x : V) (n : a ≠ x) : q a < q x := lt_of_le_of_ne (least x (mem_univ _)) (fun eq => n
    (cert.1 eq))
  rcases lt_or_gt_of_ne (fun eq => ne (cert.1 eq)) with lt | gt
  · have m := cert.2.1 c a b c (lo b ab) lt (Or.inr (p.apply_symm_apply a).symm) (Or.inl rfl)
    rcases m with eq | eq
    · exact ne eq
    exact ab ((eq.trans (p.apply_symm_apply a)).symm)
  · have m := cert.2.1 a a c b (lo c ac) gt (Or.inl rfl) (Or.inr rfl)
    exact m.elim (fun eq => ac eq.symm) (fun eq => ne eq.symm)

end SimpleGraph.BipartitePermutation
