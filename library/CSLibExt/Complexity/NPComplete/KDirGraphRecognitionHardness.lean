/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ChartOrder
import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Scans
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# SAT reduces to k-DIR GRAPH RECOGNITION for every fixed k ≥ 2

INSTANCE: a finite simple undirected graph.
QUESTION: is it a `k`-DIR graph, that is, the intersection graph of segments in the plane whose
slopes lie among at most `k` real numbers (`IsKDirGraph`)?

Segments of the same slope may overlap, and two vertices may even get the same segment. One of
two equal segments can be lengthened slightly along its line, so distinct segments give the same
class of graphs. Membership in NP is proved in `KDirGraphRecognitionMemNP`.

We reduce from GRID INTERSECTION GRAPH RECOGNITION. Replace every left vertex of the bipartite
graph by a clique of `k - 1` vertices with the same right neighbours. Then replace every vertex
by at least `k + 1` pairwise nonadjacent copies.

A grid drawing gives a drawing with `k` slopes. The copies of a right vertex are parallel, and
the clique of a left vertex follows the old segment in `k - 1` slightly different directions.

Conversely, some two copies of each vertex have the same slope. Two disjoint segments on a line
cannot both meet two other disjoint segments on that line, so the two pairs of copies of adjacent
vertices differ in slope. Hence the clique of a left vertex shows every slope except that of its
right neighbours. For each slope of right vertices fix another slope, and choose in the cliques
of their neighbours the copies that have it. Within each right-slope class, the chosen segments
have only two directions, which a linear map makes horizontal and vertical. Right vertices of
different slopes have no common neighbour, so we can put the resulting grid drawings side by side.

A vertex is named by an incident edge, a colour and a copy number. The colour tells the right end
of the edge from the `k - 1` vertices at its left end. Names use edges because the side sizes are
written in binary and can be exponentially larger than the edge list. Vertices on no edge are
dropped.

Sources for the result:
J. Kratochvíl and J. Matoušek, "NP-hardness results for intersection graphs",
Commentationes Mathematicae Universitatis Carolinae 30 (1989), no. 4, 761-773,
http://dml.cz/dmlcz/106799 (Theorem 1 and Proposition 5);
J. Kratochvíl, "A special planar satisfiability problem and a consequence of its
NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252,
doi:10.1016/0166-218X(94)90143-0 (the case `k = 2`);
J. Kratochvíl and J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial
Theory, Series B 62 (1994), 289-315, doi:10.1006/jctb.1994.1071 (membership in NP);
ISGCI (https://www.graphclasses.org/classes/gc_935.html), problem "Recognition" on 3-DIR
graphs: NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open GridIntersectionGraphRecognition (GridIntersectionGraphRecognitionInstance
  GridIntersectionGraphRecognitionFeasible)

/-! ### The graph -/

private abbrev Edge := ℕ × ℕ

-- An edge with a colour below `k`. Colour zero stands for the right end of the edge, the other
-- colours for the clique that replaces its left end.
private abbrev Tint := Edge × ℕ

-- The adjacent pairs, with the smaller colour first.
private def linked (E : List Edge) (p q : Tint) : Bool :=
  decide (p.2 < q.2) && if p.2 = 0 then decide ((q.1.1, p.1.2) ∈ E) else decide (p.1.1 = q.1.1)

-- The vertices of the new graph. The last component numbers the copies.
private def names (k : ℕ) (E : List Edge) : List (Tint × ℕ) :=
  (E ×ˢ List.range k) ×ˢ List.range (k + 1)

-- The edge and the colour in the name of vertex `x`.
private def tint (k : ℕ) (E : List Edge) (x : ℕ) : Tint := ((names k E).getD x default).1

-- The new graph. Its vertices are the positions in `names k E`.
private def palette (k : ℕ) (E : List Edge) : KDirGraphRecognitionInstance :=
  let n := (names k E).length
  (n, (List.range n ×ˢ List.range n).filter fun p => linked E (tint k E p.1) (tint k E p.2))

variable {k : ℕ} {E : List Edge}

private theorem linked_lt {p q : Tint} (h : linked E p q = true) : p.2 < q.2 :=
  of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).1

private theorem mem_palette {x y : ℕ} : (x, y) ∈ (palette k E).2 ↔
    (x < (palette k E).1 ∧ y < (palette k E).1) ∧ linked E (tint k E x) (tint k E y) = true := by
  simp [palette]

private theorem palette_wellFormed : WellFormed (palette k E) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun ⟨x, y⟩ h => ?_⟩
  obtain ⟨⟨hx, hy⟩, hl⟩ := mem_palette.mp h
  refine ⟨hx, hy, fun e => ?_, fun h' => (linked_lt hl).asymm (linked_lt (mem_palette.mp h').2)⟩
  obtain rfl : x = y := e
  exact (linked_lt hl).false

private theorem adj_iff {x y : Fin (palette k E).1} {p q : Tint} (hx : tint k E x = p)
    (hy : tint k E y = q) :
    (Graph (palette k E)).Adj x y ↔ linked E p q = true ∨ linked E q p = true := by
  change x ≠ y ∧ ((x.val, y.val) ∈ _ ∨ (y.val, x.val) ∈ _) ↔ _
  rw [mem_palette, mem_palette, and_iff_right (And.intro x.isLt y.isLt),
    and_iff_right (And.intro y.isLt x.isLt), hx, hy]
  refine and_iff_right_of_imp ?_
  rintro h rfl
  obtain rfl := hx.symm.trans hy
  exact (linked_lt (h.elim id id)).false

private theorem tint_mem (x : Fin (palette k E).1) :
    (tint k E x).1 ∈ E ∧ (tint k E x).2 < k := by
  rw [tint, List.getD_eq_getElem _ _ x.isLt]
  obtain ⟨h, -⟩ := List.mem_product.mp (List.getElem_mem (l := names k E) x.isLt)
  exact (List.mem_product.mp h).imp_right List.mem_range.mp

/-! ### Segments by their coordinates -/

-- The points of a segment that is not vertical, by abscissa.
private theorem mem_seg {s : ℝ} {a b : ℝ × ℝ} (h : a.1 < b.1)
    (hs : b.2 - a.2 = s * (b.1 - a.1)) (P : ℝ × ℝ) :
    P ∈ SimpleGraph.Segment a b ↔ (a.1 ≤ P.1 ∧ P.1 ≤ b.1) ∧ P.2 - a.2 = s * (P.1 - a.1) := by
  have d : 0 < b.1 - a.1 := sub_pos.mpr h
  constructor
  · rintro ⟨t, h0, h1, e1, e2⟩
    rw [e1, e2, hs]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩
  · rintro ⟨⟨h0, h1⟩, e⟩
    refine ⟨(P.1 - a.1) / (b.1 - a.1), div_nonneg (sub_nonneg.mpr h0) d.le,
      (div_le_one d).mpr (by linarith), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ d.ne']
      ring
    · rw [hs, mul_left_comm, div_mul_cancel₀ _ d.ne', ← e]
      ring

-- The points of a segment that is not horizontal, by ordinate: exchange the axes.
private theorem mem_seg_swap {j : ℝ} {a b : ℝ × ℝ} (h : a.2 < b.2)
    (hj : b.1 - a.1 = j * (b.2 - a.2)) (P : ℝ × ℝ) :
    P ∈ SimpleGraph.Segment a b ↔ (a.2 ≤ P.2 ∧ P.2 ≤ b.2) ∧ P.1 - a.1 = j * (P.2 - a.2) :=
  Iff.trans (exists_congr fun t => by simp only [Prod.fst_swap, Prod.snd_swap]; tauto)
    (mem_seg (a := a.swap) (b := b.swap) h hj P.swap)

/-! ### From a grid drawing to `k` slopes -/

-- Colour zero gets a horizontal segment, colour `j > 0` a segment of slope `1 / j`.
private def Drawn (j : ℕ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ × ℝ, (a.1 < b.1 ∧ b.2 - a.2 = (j : ℝ)⁻¹ * (b.1 - a.1)) ∧ S = SimpleGraph.Segment a b

private theorem drawn_flat {l r c : ℝ} (h : l < r) :
    Drawn 0 {P | (l ≤ P.1 ∧ P.1 ≤ r) ∧ P.2 = c} := by
  refine ⟨(l, c), (r, c), ⟨h, by simp⟩, Set.ext fun P => ?_⟩
  rw [mem_seg (s := 0) h (by simp)]
  simp [sub_eq_zero]

private theorem drawn_steep {j : ℕ} (hj : 0 < j) {l r c o : ℝ} (h : l < r) :
    Drawn j {P | (l ≤ P.2 ∧ P.2 ≤ r) ∧ P.1 = c + j * (P.2 - o)} := by
  have hj : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  refine ⟨(c + j * (l - o), l), (c + j * (r - o), r), ⟨by dsimp only; nlinarith, ?_⟩,
    Set.ext fun P => ?_⟩
  · field_simp
    ring
  · rw [mem_seg_swap (j := j) h (by ring)]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

private theorem of_drawn {n : ℕ} {G : SimpleGraph (Fin n)} {j : Fin n → ℕ} (hj : ∀ x, j x < k)
    {S : Fin n → Set (ℝ × ℝ)} (hS : ∀ x, Drawn (j x) (S x))
    (h : ∀ x y, x ≠ y → (G.Adj x y ↔ (S x ∩ S y).Nonempty)) : IsKDirGraph k G := by
  choose a b hs he using hS
  exact ⟨fun i => (i : ℝ)⁻¹, a, b, fun x => ⟨j x, hj x⟩, hs, fun x y hxy => by
    rw [h x y hxy, he, he]⟩

private theorem exists_scale {d : ℝ} (hd : 0 ≤ d) : ∃ X : ℕ → ℝ,
    (∀ m, 0 ≤ X m) ∧ (∀ {m n}, m ≤ n → X m ≤ X n) ∧ ∀ {m n}, m < n → X m + d ≤ X n := by
  refine ⟨fun m => d * m, fun m => by positivity,
    fun h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hd, fun {m n} h => ?_⟩
  have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  nlinarith

-- We exchange the axes, so right vertices are drawn horizontally. To separate the copies, shift
-- vertex `x` by `x`, which is less than `N`. A left vertex of colour `j` leaves the direction of
-- its old segment by at most `T`. The old coordinates are scaled to make room for both.
private theorem of_grid {a b : ℕ} (hE : ∀ e ∈ E, e.1 < a ∧ e.2 < b)
    (hf : GridIntersectionGraphRecognitionFeasible (a, b, E)) :
    IsKDirGraph k (Graph (palette k E)) := by
  obtain ⟨h, v, oh, ov, dh, dv, cr⟩ := hf
  dsimp only at h v oh ov dh dv cr
  let j (x : Fin (palette k E).1) := (tint k E x).2
  let u (x : Fin (palette k E).1) : Fin a := ⟨(tint k E x).1.1, (hE _ (tint_mem x).1).1⟩
  let w (x : Fin (palette k E).1) : Fin b := ⟨(tint k E x).1.2, (hE _ (tint_mem x).1).2⟩
  let H (x) := h (u x)
  let V (x) := v (w x)
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, (h i).2.2 ≤ R :=
    ⟨Finset.univ.sup fun i => (h i).2.2,
      fun i => Finset.le_sup (f := fun i => (h i).2.2) (Finset.mem_univ i)⟩
  obtain ⟨N, N0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ x : Fin (palette k E).1, 0 ≤ (x : ℝ) ∧ (x : ℝ) < N :=
    ⟨(palette k E).1, by positivity, fun x => ⟨by positivity, by exact_mod_cast x.isLt⟩⟩
  obtain ⟨X, X0, X1, X2⟩ := exists_scale (d := 4 * N) (by positivity)
  obtain ⟨T, T0, tilt⟩ : ∃ T, 0 ≤ T ∧ ∀ x z, X (H x).2.1 - N ≤ z → z ≤ X (H x).2.2 + N →
      |j x * (z - X (H x).2.1)| ≤ T := by
    refine ⟨k * (X R + N), mul_nonneg (by positivity) (add_nonneg (X0 _) N0), fun x z h1 h2 => ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul (by exact_mod_cast (tint_mem x).2.le) ?_ (abs_nonneg _) (by positivity)
    have := X0 (H x).2.1
    have := X0 R
    have := X1 (hR (u x))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨Y, -, Y1, Y2⟩ := exists_scale (d := 2 * T + 2 * N) (by positivity)
  let S (x) : Set (ℝ × ℝ) := if j x = 0
    then {P | (Y (V x).2.1 - T ≤ P.1 ∧ P.1 ≤ Y (V x).2.2 + N + T) ∧ P.2 = X (V x).1 + x}
    else {P | (X (H x).2.1 - N ≤ P.2 ∧ P.2 ≤ X (H x).2.2 + N) ∧
      P.1 = Y (H x).1 + x + j x * (P.2 - X (H x).2.1)}
  have flat (x) (hx : j x = 0) : S x = _ := ite_eq_left hx
  have steep (x) (hx : 0 < j x) : S x = _ := ite_eq_right hx.ne'
  refine of_drawn (j := j) (S := S) (fun x => (tint_mem x).2) (fun x => ?_) fun x z hxz => ?_
  · have := hN x
    rcases Nat.eq_zero_or_pos (j x) with hx | hx
    · rw [flat x hx, hx]
      exact drawn_flat (by linarith [Y1 (ov (w x))])
    · rw [steep x hx]
      exact drawn_steep hx (by linarith [X1 (oh (u x))])
  rw [adj_iff rfl rfl]
  wlog hj : j x ≤ j z generalizing x z
  · rw [or_comm, this z x hxz.symm (by omega), Set.inter_comm]
  rw [or_iff_left fun h => hj.not_gt (linked_lt h)]
  have hne : (x : ℝ) ≠ z := fun e => hxz (Fin.ext (by exact_mod_cast e))
  obtain ⟨x0, x1⟩ := hN x
  obtain ⟨z0, z1⟩ := hN z
  rcases Nat.eq_zero_or_pos (j x) with hx | hx
  · rcases Nat.eq_zero_or_pos (j z) with hz | hz
    -- Two right vertices.
    · refine iff_of_false (fun h => (linked_lt h).ne (hx.trans hz.symm)) ?_
      rw [flat x hx, flat z hz]
      rintro ⟨P, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
      by_cases e : w x = w z
      · rw [show V x = V z from congrArg v e] at h3
        exact hne (by linarith)
      · rcases dv _ _ e with d | d | d
        · rcases lt_or_gt_of_ne d with d | d <;> linarith [X2 d]
        · linarith [Y2 d]
        · linarith [Y2 d]
    -- A right and a left vertex.
    · have L : linked E (tint k E x) (tint k E z) = true ↔ ((u z).val, (w x).val) ∈ E := by
        simp [linked, u, w, show (tint k E x).2 = 0 from hx, show 0 < (tint k E z).2 from hz]
      rw [L, cr, flat x hx, steep z hz]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have h1 := X1 h1
        have h2 := X1 h2
        have h3 := Y1 h3
        have h4 := Y1 h4
        obtain ⟨t1, t2⟩ := abs_le.mp (tilt z (X (V x).1 + x) (by linarith) (by linarith))
        refine ⟨(Y (H z).1 + z + j z * (X (V x).1 + x - X (H z).2.1), X (V x).1 + x),
          ⟨⟨?_, ?_⟩, rfl⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only <;> linarith
      · rintro ⟨P, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
        obtain ⟨t1, t2⟩ := abs_le.mp (tilt z P.2 h4 h5)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! d
        · linarith [X2 d]
        · linarith [X2 d]
        · linarith [Y2 d]
        · linarith [Y2 d]
  -- Two left vertices. Two colours of the same vertex cross near an end of its old segment.
  · have hz := hx.trans_le hj
    have L : linked E (tint k E x) (tint k E z) = true ↔ j x < j z ∧ u x = u z := by
      simp [linked, j, u, show (tint k E x).2 ≠ 0 from hx.ne']
    rw [L, steep x hx, steep z hz]
    constructor
    · rintro ⟨hlt, e⟩
      have hd : (1 : ℝ) ≤ j z - j x := by
        have : (j x : ℝ) + 1 ≤ j z := by exact_mod_cast hlt
        linarith
      have hr := X1 (oh (u z))
      obtain ⟨d, hd⟩ : ∃ d, (x - z : ℝ) = d * (j z - j x) :=
        ⟨_, (div_mul_cancel₀ _ (by linarith)).symm⟩
      have d1 : -N ≤ d := by nlinarith
      have d2 : d ≤ N := by nlinarith
      rw [show H x = H z from congrArg h e]
      refine ⟨(Y (H z).1 + z + j z * d, X (H z).2.1 + d),
        ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> dsimp only <;> linarith
    · rintro ⟨P, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
      by_cases e : u x = u z
      · refine ⟨lt_of_le_of_ne hj fun e' => hne ?_, e⟩
        rw [show H x = H z from congrArg h e, e'] at h3
        linarith
      · exfalso
        obtain ⟨t1, t2⟩ := abs_le.mp (tilt x P.2 h1 h2)
        obtain ⟨t3, t4⟩ := abs_le.mp (tilt z P.2 h4 h5)
        rcases dh _ _ e with d | d | d
        · rcases lt_or_gt_of_ne d with d | d <;> linarith [Y2 d]
        · linarith [X2 d]
        · linarith [X2 d]

/-! ### Grid drawings over linear orders -/

-- Segments are given by their fixed coordinate and their two ends. Two parallel ones are disjoint.
private def Clear {X Y : Type} [LinearOrder X] (s t : Y × X × X) : Prop :=
  s.1 = t.1 → s.2.2 < t.2.1 ∨ t.2.2 < s.2.1

-- A horizontal and a vertical segment meet.
private def Cross {X Y : Type} [LinearOrder X] [LinearOrder Y] (s : Y × X × X) (t : X × Y × Y) :
    Prop :=
  t.1 ∈ Set.Icc s.2.1 s.2.2 ∧ s.1 ∈ Set.Icc t.2.1 t.2.2

private theorem exists_rank {Z X : Type} [Finite Z] [LinearOrder X] (f : Z → X) :
    ∃ r : Z → ℕ, ∀ y z, r y ≤ r z ↔ f y ≤ f z := by
  classical
  cases nonempty_fintype Z
  exact ⟨fun z => RectilinearPlanarity.position (Finset.univ.image f) (f z), fun y z =>
    (RectilinearPlanarity.position_strict (Finset.univ.image f)).le_iff_le (by simp) (by simp)⟩

private theorem of_ordered {X Y : Type} [LinearOrder X] [LinearOrder Y] {a b : ℕ}
    (h : Fin a → Y × X × X) (v : Fin b → X × Y × Y)
    (oh : ∀ i, (h i).2.1 ≤ (h i).2.2) (ov : ∀ i, (v i).2.1 ≤ (v i).2.2)
    (dh : ∀ i i', i ≠ i' → Clear (h i) (h i')) (dv : ∀ i i', i ≠ i' → Clear (v i) (v i'))
    (cr : ∀ i i', (i.val, i'.val) ∈ E ↔ Cross (h i) (v i')) :
    GridIntersectionGraphRecognitionFeasible (a, b, E) := by
  obtain ⟨r, hr⟩ := exists_rank (Sum.elim (fun i => (h i).2.1)
    (Sum.elim (fun i => (h i).2.2) fun i => (v i).1))
  obtain ⟨t, ht⟩ := exists_rank (Sum.elim (fun i => (v i).2.1)
    (Sum.elim (fun i => (v i).2.2) fun i => (h i).1))
  refine ⟨fun i => (t (.inr (.inr i)), r (.inl i), r (.inr (.inl i))),
    fun i => (r (.inr (.inr i)), t (.inl i), t (.inr (.inl i))),
    fun i => (hr _ _).mpr (oh i), fun i => (ht _ _).mpr (ov i),
    fun i i' ne => or_iff_not_imp_left.mpr fun e => ?_,
    fun i i' ne => or_iff_not_imp_left.mpr fun e => ?_, fun i i' => ?_⟩
  · have e := le_antisymm ((ht _ _).mp (not_not.mp e).le) ((ht _ _).mp (not_not.mp e).ge)
    exact (dh i i' ne e).imp (lt_iff_lt_of_le_iff_le (hr _ _)).mpr
      (lt_iff_lt_of_le_iff_le (hr _ _)).mpr
  · have e := le_antisymm ((hr _ _).mp (not_not.mp e).le) ((hr _ _).mp (not_not.mp e).ge)
    exact (dv i i' ne e).imp (lt_iff_lt_of_le_iff_le (ht _ _)).mpr
      (lt_iff_lt_of_le_iff_le (ht _ _)).mpr
  · dsimp only
    rw [cr, hr, hr, ht, ht]
    exact and_assoc

-- Segments in different bands do not meet. A vertex on no edge gets a band of its own.
private theorem of_bands {a b : ℕ} {I : Type} (α β band : I → ℕ) (f g : I → ℝ × ℝ × ℝ)
    (cover : ∀ e ∈ E, ∃ i, (α i, β i) = e) (hk : ∀ i, band i < k)
    (of : ∀ i, (f i).2.1 ≤ (f i).2.2) (og : ∀ i, (g i).2.1 ≤ (g i).2.2)
    (df : ∀ i i', α i ≠ α i' → band i = band i' → Clear (f i) (f i'))
    (dg : ∀ i i', β i ≠ β i' → band i = band i' → Clear (g i) (g i'))
    (cr : ∀ i i', (α i, β i') ∈ E ↔ band i = band i' ∧ Cross (f i) (g i')) :
    GridIntersectionGraphRecognitionFeasible (a, b, E) := by
  have side (γ : I → ℕ) (F : I → ℝ × ℝ × ℝ) (d : ℕ) (oF : ∀ i, (F i).2.1 ≤ (F i).2.2)
      (dF : ∀ i i', γ i ≠ γ i' → band i = band i' → Clear (F i) (F i')) :
      ∃ (t : ℕ → ℕ) (G : ℕ → ℝ × ℝ × ℝ), (∀ u, (G u).2.1 ≤ (G u).2.2) ∧
        (∀ u u', u ≠ u' → t u = t u' → Clear (G u) (G u')) ∧
        ∀ u, (∃ i, γ i = u ∧ t u = band i ∧ G u = F i) ∨
          (∀ i, γ i ≠ u) ∧ t u = k + (2 * u + d) := by
    have pick (u : ℕ) : ∃ (t : ℕ) (z : ℝ × ℝ × ℝ), z.2.1 ≤ z.2.2 ∧
        ((∃ i, γ i = u ∧ t = band i ∧ z = F i) ∨ (∀ i, γ i ≠ u) ∧ t = k + (2 * u + d)) := by
      by_cases h : ∃ i, γ i = u
      · obtain ⟨i, h⟩ := h
        exact ⟨_, _, oF i, .inl ⟨i, h, rfl, rfl⟩⟩
      · exact ⟨_, (0, 0, 0), le_rfl, .inr ⟨not_exists.mp h, rfl⟩⟩
    choose t G oG h using pick
    refine ⟨t, G, oG, fun u u' ne e => ?_, h⟩
    rcases h u with ⟨i, hi, ht, hz⟩ | ⟨-, ht⟩ <;> rcases h u' with ⟨i', hi', ht', hz'⟩ | ⟨-, ht'⟩
    · rw [hz, hz']
      exact dF i i' (by rwa [hi, hi']) (by rw [← ht, ← ht', e])
    · have := hk i
      omega
    · have := hk i'
      omega
    · omega
  obtain ⟨t, F, oF, dF, hF⟩ := side α f 0 of df
  obtain ⟨r, G, oG, dG, hG⟩ := side β g 1 og dg
  refine of_ordered (X := ℕ ×ₗ ℝ) (Y := ℝ)
    (fun u => ((F u).1, toLex (t u, (F u).2.1), toLex (t u, (F u).2.2)))
    (fun w => (toLex (r w, (G w).1), (G w).2.1, (G w).2.2))
    (fun u => Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, oF u⟩)) (fun w => oG w)
    (fun u u' ne e => ?_) (fun w w' ne e => ?_) fun u w => ?_
  · rcases lt_trichotomy (t u) (t u') with h | h | h
    · exact .inl (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
    · exact (dF u u' (Fin.val_ne_of_ne ne) h e).imp
        (fun l => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h, l⟩))
        fun l => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h.symm, l⟩)
    · exact .inr (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  · obtain ⟨h, e⟩ := Prod.mk.inj (toLex_inj.mp e)
    exact dG w w' (Fin.val_ne_of_ne ne) h e
  · have key : (u.val, w.val) ∈ E ↔ t u = r w ∧ Cross (F u) (G w) := by
      rcases hF u with ⟨i, hi, ht, hz⟩ | ⟨hu, ht⟩
      · rcases hG w with ⟨i', hi', hr, hz'⟩ | ⟨hw, hr⟩
        · have := cr i i'
          rwa [hi, hi', ← ht, ← hr, ← hz, ← hz'] at this
        · refine iff_of_false (fun h => ?_) fun h => ?_
          · obtain ⟨i', h⟩ := cover _ h
            exact hw i' (congrArg Prod.snd h)
          · have := hk i
            omega
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · obtain ⟨i, h⟩ := cover _ h
          exact hu i (congrArg Prod.fst h)
        · rcases hG w with ⟨i', -, hr, -⟩ | ⟨-, hr⟩
          · have := hk i'
            omega
          · omega
    rw [key]
    simp only [Cross, Set.mem_Icc, Prod.Lex.toLex_le_toLex]
    constructor
    · rintro ⟨h, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨.inr ⟨h, h1⟩, .inr ⟨h.symm, h2⟩⟩, h3⟩
    · rintro ⟨⟨h1 | ⟨h, h1⟩, h2 | ⟨h', h2⟩⟩, h3⟩
      · omega
      · omega
      · omega
      · exact ⟨h, ⟨h1, h2⟩, h3⟩

/-! ### From `k` slopes to a grid drawing -/

-- The segment over the interval from `l` to `r` on the line of slope `s` through `(0, o)`.
private structure Piece where
  (s o l r : ℝ)
  lt : l < r

namespace Piece

variable {A B A' B' : Piece} {d : ℝ}

-- The two segments have a common point, with abscissa `t`.
private def Meets (A B : Piece) : Prop :=
  ∃ t, (A.l ≤ t ∧ t ≤ A.r) ∧ (B.l ≤ t ∧ t ≤ B.r) ∧ A.s * t + A.o = B.s * t + B.o

private theorem apart (hs : A.s = B.s) (h : ¬A.Meets B) (e : A.o = B.o) :
    A.r < B.l ∨ B.r < A.l := by
  by_contra! hn
  exact h ⟨max A.l B.l, ⟨le_max_left .., max_le A.lt.le hn.1⟩,
    ⟨le_max_right .., max_le hn.2 B.lt.le⟩, by rw [hs, e]⟩

-- Two disjoint intervals cannot both meet two other disjoint intervals.
private theorem slope_ne (hA : A.s = A'.s) (hB : B.s = B'.s) (nA : ¬A.Meets A')
    (nB : ¬B.Meets B') (h₁ : A.Meets B) (h₂ : A.Meets B') (h₃ : A'.Meets B)
    (h₄ : A'.Meets B') : A.s ≠ B.s := by
  intro h
  obtain ⟨t₁, a₁, b₁, e₁⟩ := h₁
  obtain ⟨t₂, a₂, b₂, e₂⟩ := h₂
  obtain ⟨t₃, a₃, b₃, e₃⟩ := h₃
  obtain ⟨t₄, a₄, b₄, -⟩ := h₄
  rw [h] at e₁
  rw [h, hB] at e₂
  rw [← hA, h] at e₃
  rcases apart hA nA (by linarith) with a | a <;>
    rcases apart hB nB (by linarith) with b | b <;> linarith

-- Let `d` be the difference of two slopes. In coordinates along these two directions, a segment
-- of one of the two slopes has a fixed coordinate and two ends: `along` for the first slope and
-- `across` for the second.
private noncomputable def across (A : Piece) (d : ℝ) : ℝ × ℝ × ℝ :=
  (A.o / d, A.o / d - A.r, A.o / d - A.l)

private noncomputable def along (A : Piece) (d : ℝ) : ℝ × ℝ × ℝ :=
  (A.o / d, A.o / d + A.l, A.o / d + A.r)

private theorem clear_across (hs : A.s = B.s) (h : ¬A.Meets B) (hd : d ≠ 0) :
    Clear (A.across d) (B.across d) := by
  intro e
  refine (apart hs h ((div_left_inj₀ hd).mp e)).symm.imp ?_ ?_ <;> intro <;>
    simp only [across] at e ⊢ <;> linarith

private theorem clear_along (hs : A.s = B.s) (h : ¬A.Meets B) (hd : d ≠ 0) :
    Clear (A.along d) (B.along d) := by
  intro e
  refine (apart hs h ((div_left_inj₀ hd).mp e)).imp ?_ ?_ <;> intro <;>
    simp only [along] at e ⊢ <;> linarith

private theorem cross_iff (hd : A.s - B.s ≠ 0) :
    Cross (B.across (A.s - B.s)) (A.along (A.s - B.s)) ↔ A.Meets B := by
  obtain ⟨K, hK⟩ : ∃ K, B.o = K * (A.s - B.s) := ⟨_, (div_mul_cancel₀ _ hd).symm⟩
  obtain ⟨L, hL⟩ : ∃ L, A.o = L * (A.s - B.s) := ⟨_, (div_mul_cancel₀ _ hd).symm⟩
  rw [Cross, across, along, Meets, hK, hL, mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨K - L, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨t, h1, h2, h3⟩
    have h4 : (t + L - K) * (A.s - B.s) = 0 := by linear_combination h3
    have h4 := (mul_eq_zero.mp h4).resolve_right hd
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Piece

private theorem exists_pieces {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsKDirGraph k G) :
    ∃ (s : Fin k → ℝ) (c : Fin n → Fin k) (A : Fin n → Piece), (∀ x, (A x).s = s (c x)) ∧
      ∀ x y, x ≠ y → (G.Adj x y ↔ (A x).Meets (A y)) := by
  obtain ⟨s, a, b, c, hs, hG⟩ := h
  refine ⟨s, c, fun x => ⟨s (c x), (a x).2 - s (c x) * (a x).1, (a x).1, (b x).1, (hs x).1⟩,
    fun _ => rfl, fun x y hxy => (hG x y hxy).trans ⟨?_, ?_⟩⟩
  · rintro ⟨P, hP, hQ⟩
    obtain ⟨h1, h2⟩ := (mem_seg (hs x).1 (hs x).2 P).mp hP
    obtain ⟨h3, h4⟩ := (mem_seg (hs y).1 (hs y).2 P).mp hQ
    exact ⟨P.1, h1, h3, by dsimp only; linarith⟩
  · rintro ⟨t, h1, h2, e⟩
    dsimp only at h1 h2 e
    exact ⟨(t, s (c x) * t + ((a x).2 - s (c x) * (a x).1)),
      (mem_seg (hs x).1 (hs x).2 _).mpr ⟨h1, by dsimp only; ring⟩,
      (mem_seg (hs y).1 (hs y).2 _).mpr ⟨h2, by rw [e]; ring⟩⟩

-- There are more copies than slopes.
private theorem exists_twins (c : Fin (palette k E).1 → Fin k) (e : {e // e ∈ E}) (j : Fin k) :
    ∃ x y : Fin (palette k E).1, x ≠ y ∧ c x = c y ∧
      tint k E x = (e.val, j.val) ∧ tint k E y = (e.val, j.val) := by
  have copy (t : Fin (k + 1)) : ∃ x : Fin (palette k E).1,
      (names k E).getD x default = ((e.val, j.val), t.val) := by
    obtain ⟨x, hx, h⟩ := List.mem_iff_getElem.mp (show ((e.val, j.val), t.val) ∈ names k E by
      simp [names, e.2, Nat.le_of_lt_succ t.isLt])
    exact ⟨⟨x, hx⟩, (List.getD_eq_getElem _ _ hx).trans h⟩
  choose f hf using copy
  obtain ⟨t, t', ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ f) (by simp)
  refine ⟨f t, f t', fun h => ne (Fin.ext ?_), eq, congrArg Prod.fst (hf t),
    congrArg Prod.fst (hf t')⟩
  have := hf t
  rw [h, hf t'] at this
  exact (congrArg Prod.snd this).symm

private theorem to_grid {a b : ℕ} (hk : 2 ≤ k) (hG : IsKDirGraph k (Graph (palette k E))) :
    GridIntersectionGraphRecognitionFeasible (a, b, E) := by
  obtain ⟨s, c, A, hs, hA⟩ := exists_pieces hG
  choose x y hxy hc hx hy using exists_twins (k := k) (E := E) c
  have join {z z' : Fin (palette k E).1} {p p' : Tint} (h : linked E p p' = true)
      (hz : tint k E z = p) (hz' : tint k E z' = p') : (A z).Meets (A z') :=
    have h := (adj_iff hz hz').mpr (.inl h)
    (hA _ _ h.ne).mp h
  have away {z z' : Fin (palette k E).1} {p p' : Tint}
      (h : ¬(linked E p p' = true ∨ linked E p' p = true)) (hz : tint k E z = p)
      (hz' : tint k E z' = p') (hn : z ≠ z') : ¬(A z).Meets (A z') :=
    fun hm => h ((adj_iff hz hz').mp ((hA _ _ hn).mpr hm))
  have loop (p : Tint) : ¬(linked E p p = true ∨ linked E p p = true) :=
    fun h => (linked_lt (h.elim id id)).false
  have other_vertex {e e'} {j j' : Fin k} (h : (e.val, j.val) ≠ (e'.val, j'.val)) :
      x e j ≠ x e' j' := fun hn => h ((hx e j).symm.trans (hn ▸ hx e' j'))
  have diff (e e') (j j' : Fin k) (h : linked E (e.val, j.val) (e'.val, j'.val) = true) :
      s (c (x e j)) ≠ s (c (x e' j')) := by
    rw [← hs, ← hs]
    exact Piece.slope_ne (by rw [hs, hs, hc]) (by rw [hs, hs, hc])
      (away (loop _) (hx e j) (hy e j) (hxy e j)) (away (loop _) (hx e' j') (hy e' j') (hxy e' j'))
      (join h (hx e j) (hx e' j')) (join h (hx e j) (hy e' j')) (join h (hy e j) (hx e' j'))
      (join h (hy e j) (hy e' j'))
  -- The colours of one edge use every slope once.
  have surj (e) : Function.Surjective fun j => c (x e j) := by
    refine Finite.surjective_of_injective fun j j' h => ?_
    by_contra ne
    have self {j j' : Fin k} (l : j < j') : linked E (e.val, j.val) (e.val, j'.val) = true := by
      simp [linked, e.2, l]
    rcases lt_or_gt_of_ne ne with l | l
    · exact diff e e j j' (self l) (congrArg s h)
    · exact diff e e j' j (self l) (congrArg s h.symm)
  -- For each slope of right vertices, select one other slope for the left vertices.
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  choose other other_ne using fun i : Fin k => exists_ne i
  let m (e) := c (x e 0)
  choose r hr using fun e => surj e (other (m e))
  dsimp only at hr
  have r0 (e) : 0 < (r e).val := Fin.pos_iff_ne_zero.mpr fun h => other_ne (m e) (by rw [← hr, h])
  have same (e e') (h : (e.val.1, e'.val.2) ∈ E) : m e = m e' := by
    obtain ⟨j, hj⟩ := surj e (m e')
    by_cases j0 : j = 0
    · rw [← hj, j0]
    · refine absurd (congrArg s hj).symm (diff e' e 0 j ?_)
      simp [linked, Fin.pos_iff_ne_zero.mpr j0, h]
  let d (i : Fin k) := s i - s (other i)
  have d0 (e) : d (m e) ≠ 0 := by
    have := diff e e 0 (r e) (by simp [linked, r0 e, e.2])
    rw [hr] at this
    exact sub_ne_zero.mpr this
  refine of_bands (fun e : {e // e ∈ E} => e.val.1) (fun e => e.val.2) (fun e => (m e).val)
    (fun e => (A (x e (r e))).across (d (m e))) (fun e => (A (x e 0)).along (d (m e)))
    (fun e he => ⟨⟨e, he⟩, rfl⟩) (fun e => (m e).isLt)
    (fun e => sub_le_sub_left (A _).lt.le _) (fun e => add_le_add_right (A _).lt.le _)
    (fun e e' ne h => ?_) (fun e e' ne h => ?_) fun e e' => ?_
  · have h : m e = m e' := Fin.ext h
    rw [h]
    refine Piece.clear_across (by rw [hs, hs, hr, hr, h]) (away ?_ (hx _ _) (hx _ _)
      (other_vertex fun h => ne (congrArg (fun p : Tint => p.1.1) h))) (d0 e')
    simp [linked, (r0 e).ne', (r0 e').ne', ne, Ne.symm ne]
  · have h : m e = m e' := Fin.ext h
    rw [h]
    refine Piece.clear_along (by rw [hs, hs]; exact congrArg s h) (away ?_ (hx _ _) (hx _ _)
      (other_vertex fun h => ne (congrArg (fun p : Tint => p.1.2) h))) (d0 e')
    simp [linked]
  · by_cases h : m e = m e'
    · have hd : d (m e) = (A (x e' 0)).s - (A (x e (r e))).s := by rw [hs, hs, hr, h]
      have h0 := d0 e
      rw [and_iff_right (congrArg Fin.val h), ← h, hd, Piece.cross_iff (hd ▸ h0),
        ← hA _ _ (other_vertex fun h => (r0 e).ne (congrArg Prod.snd h)),
        adj_iff (hx _ _) (hx _ _)]
      simp [linked, r0 e]
    · exact iff_of_false (mt (same e e') h) fun h' => h (Fin.ext h'.1)

/-! ### The reduction -/

private theorem polyLinked {α : Type} [MetaMathlibExt.BitstringEncoding α] {E : α → List Edge}
    {p q : α → Tint} (hE : PolyRaw E) (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => linked (E a) (p a) (q a) := by
  unfold linked
  fun_prop

open TotalColoringRegularBipartite in
private theorem polyPalette (k : ℕ) : PolyRaw (palette k) := by
  have hc : PolyRaw fun E : List Edge => E ×ˢ List.range k := Scan.product .id (.const _)
  have hn : PolyRaw (names k) := Scan.product hc (.const _)
  have hr : PolyRaw fun E => List.range (names k E).length := hn.range_length_comp
  have ht {f : List Edge × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) : PolyRaw fun q => tint k q.1 (f q) := by
    have h : PolyRaw fun q : List Edge × (ℕ × ℕ) => names k q.1 := PolyRaw.fst.comp hn
    exact (h.getD_comp hf default).fst_comp
  have hl : PolyRaw fun q : List Edge × (ℕ × ℕ) =>
      linked q.1 (tint k q.1 q.2.1) (tint k q.1 q.2.2) :=
    polyLinked .fst (ht PolyRaw.snd.fst_comp) (ht PolyRaw.snd.snd_comp)
  have he := PolyRaw.filter_comp
    (p := fun E p => linked E (tint k E p.1) (tint k E p.2)) (Scan.product hr hr) hl
  exact hn.length_comp.pair he

-- Malformed instances are sent to a malformed instance.
private def convert (k : ℕ) (i : GridIntersectionGraphRecognitionInstance) :
    KDirGraphRecognitionInstance :=
  if decide (i.2.2.dedup = i.2.2) && i.2.2.all fun e => decide (e.1 < i.1) && decide (e.2 < i.2.1)
  then palette k i.2.2 else (0, [(0, 0)])

private theorem polyConvert (k : ℕ) : PolyRaw (convert k) :=
  .ite (by fun_prop) (PolyRaw.snd.snd_comp.comp (polyPalette k)) (.const _)

private theorem convert_iff (hk : 2 ≤ k) (i : GridIntersectionGraphRecognitionInstance) :
    (GridIntersectionGraphRecognition.WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i) ↔
      WellFormed (convert k i) ∧ KDirGraphRecognitionFeasible k (convert k i) := by
  obtain ⟨a, b, E⟩ := i
  have hw : GridIntersectionGraphRecognition.WellFormed (a, b, E) ↔
      (decide (E.dedup = E) && E.all fun e => decide (e.1 < a) && decide (e.2 < b)) = true := by
    simp [GridIntersectionGraphRecognition.WellFormed, List.dedup_eq_self]
  rw [convert, hw]
  split_ifs with h
  · rw [and_iff_right h, and_iff_right palette_wellFormed]
    exact ⟨of_grid (hw.mpr h).2, to_grid hk⟩
  · exact iff_of_false (fun h' => h h'.1) fun h' =>
      Nat.not_lt_zero _ (h'.1.2 _ List.mem_cons_self).1

/-- **SAT reduces to k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl and Matoušek (1989), Theorem 1; Kratochvíl
(1994) for `k = 2`; membership in NP: Kratochvíl and Matoušek (1994). -/
public theorem satDec_polyManyOneRed_kDirGraphRecognition (k : ℕ) (hk : 2 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (kDirGraphRecognitionDec k) := by
  open FrameLoop in
  have hd : PolyDecodable GridIntersectionGraphRecognitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hc : PolyCanonical GridIntersectionGraphRecognitionInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  refine .trans
    GridIntersectionGraphRecognition.satDec_polyManyOneRed_gridIntersectionGraphRecognition
    ⟨fun x => bitEncode ((bitDecode (α := GridIntersectionGraphRecognitionInstance) x).elim
      (0, [(0, 0)]) (convert k)),
      (PolyRaw.decodeElim hc hd (polyConvert k) _).comp KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := GridIntersectionGraphRecognitionInstance) x with
  | none =>
    simp [GridIntersectionGraphRecognition.gridIntersectionGraphRecognitionDec,
      kDirGraphRecognitionDec, hx, WellFormed]
  | some i =>
    simp only [GridIntersectionGraphRecognition.gridIntersectionGraphRecognitionDec,
      kDirGraphRecognitionDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convert_iff hk i)

end MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition
