/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOLERANCE GRAPH RECOGNITION is NP-complete

Source:
G. B. Mertzios, I. Sau and S. Zaks, "The recognition of tolerance and bounded tolerance graphs",
SIAM Journal on Computing 40 (2011), 1234-1257, doi:10.1137/090780328 (arXiv:1001.3251;
Section 1: the definition of tolerance graphs used below, and NP-completeness of the recognition
of tolerance and of bounded tolerance graphs, membership in NP citing Hayward and Shamir);
R. B. Hayward and R. Shamir, "A note on tolerance graph recognition", Discrete Applied
Mathematics 143 (2004), 307-311 (membership in NP).
-/
module

public import CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SAT reduces to TOLERANCE GRAPH RECOGNITION

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` a tolerance graph, that is, can every vertex be
given a closed interval of the real line and a positive real tolerance so that two distinct
vertices are adjacent exactly when their intervals intersect in length at least the smaller of
their two tolerances?

This module proves `satDec_polyManyOneRed_toleranceGraphRecognition`: SAT reduces to TOLERANCE
GRAPH RECOGNITION by a polynomial-time many-one reduction. The reduction goes through the
SAT-to-3-COLOR map `Cslib.Complexity.Karp.reduceCol`, including its fixed negative instance on
undecodable bit strings. The definitions and membership in NP are in
`CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

/-! ### Representations in which no tolerance exceeds the length of its interval -/

section Parallelogram

variable {V : Type*} {l r t : V → ℝ}

-- The parallelogram of `u`, with lower side `[l u, r u - t u]` and upper side
-- `[l u + t u, r u]`, lies strictly to the left of that of `v`.
private def Before (l r t : V → ℝ) (u v : V) : Prop :=
  r u - t u < l v ∧ r u < l v + t v

private theorem Before.trans (ht : ∀ v, t v ≤ r v - l v) {u v w : V}
    (h : Before l r t u v) (h' : Before l r t v w) : Before l r t u w := by
  have := ht v
  unfold Before at *
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

-- When no tolerance exceeds the length of its interval, the intervals of two vertices
-- meet in at least the smaller tolerance exactly when neither parallelogram is before the other.
private theorem min_le_overlap_iff {u v : V} (hu : 0 < t u) (hv : 0 < t v)
    (hu' : t u ≤ r u - l u) (hv' : t v ≤ r v - l v) :
    min (t u) (t v) ≤ overlap (l u) (r u) (l v) (r v) ↔
      ¬ Before l r t u v ∧ ¬ Before l r t v u := by
  have h0 : ¬ min (t u) (t v) ≤ 0 := not_le.mpr (lt_min hu hv)
  simp only [overlap, le_max_iff, h0, false_or, Before, not_and_or, not_lt, le_sub_iff_add_le,
    le_min_iff, min_le_iff, ← max_add_add_left, max_le_iff, ← min_add_add_right]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, -⟩
    refine ⟨h1.imp (fun h => ?_) (fun h => ?_), h2.symm.imp (fun h => ?_) (fun h => ?_)⟩ <;>
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨.inl ?_, h1.imp (fun h => ?_) (fun h => ?_)⟩,
      h2.symm.imp (fun h => ?_) (fun h => ?_), .inr ?_⟩ <;> linarith

-- In a graph where no neighborhood lies inside that of a non-neighbor, every tolerance can be
-- cut down to the length of its interval.
private theorem exists_bounded {G : SimpleGraph V} (h : IsToleranceRepresentation G l r t)
    (hn : ∀ u, ∃ w, G.Adj u w)
    (hd : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ ¬ G.Adj v w) :
    ∃ t' : V → ℝ, (∀ v, t' v ≤ r v - l v) ∧ ∀ u v, u ≠ v →
      (G.Adj u v ↔ ¬ Before l r t' u v ∧ ¬ Before l r t' v u) := by
  obtain ⟨hp, ha⟩ := h
  have hlen (u v : V) : overlap (l u) (r u) (l v) (r v) ≤ r u - l u :=
    max_le (sub_nonneg.mpr (hp u).1) (sub_le_sub (min_le_left _ _) (le_max_left _ _))
  have hpos (u : V) : 0 < r u - l u := by
    obtain ⟨w, hw⟩ := hn u
    exact (lt_min (hp u).2 (hp w).2).trans_le (((ha u w hw.ne).mp hw).trans (hlen u w))
  -- A non-neighbor `v` whose interval contains that of `u` is adjacent to every neighbor of `u`
  -- when the tolerance of `u` exceeds the length of its interval.
  have key (u v : V) (huv : u ≠ v) (hadj : ¬ G.Adj u v)
      (h : min (t u) (r u - l u) ≤ overlap (l u) (r u) (l v) (r v)) : False := by
    have hlt := not_le.mp (mt (ha u v huv).mpr hadj)
    have hu := (min_le_iff.mp h).resolve_left (hlt.trans_le (min_le_left _ _)).not_ge
    have hle := (le_max_iff.mp hu).resolve_left (hpos u).not_ge
    obtain ⟨w, hw, hvw⟩ := hd u v huv hadj
    have hwt := (min_le_iff.mp ((ha u w hw.ne).mp hw)).resolve_left
      ((hlen u w).trans_lt (hu.trans_lt (hlt.trans_le (min_le_left _ _)))).not_ge
    refine hvw ((ha v w fun e => hadj (e ▸ hw)).mpr ((min_le_right _ _).trans (hwt.trans ?_)))
    have h1 := min_le_left (r u) (r v)
    have h2 := min_le_right (r u) (r v)
    have h3 := le_max_left (l u) (l v)
    have h4 := le_max_right (l u) (l v)
    exact max_le_max le_rfl (sub_le_sub (min_le_min_right _ (by linarith))
      (max_le_max_right _ (by linarith)))
  refine ⟨fun v => min (t v) (r v - l v), fun v => min_le_right _ _, fun u v huv => ?_⟩
  refine Iff.trans ?_ (min_le_overlap_iff (t := fun v => min (t v) (r v - l v))
    (lt_min (hp u).2 (hpos u)) (lt_min (hp v).2 (hpos v)) (min_le_right _ _) (min_le_right _ _))
  constructor
  · exact fun h => (min_le_min (min_le_left _ _) (min_le_left _ _)).trans ((ha u v huv).mp h)
  · intro h
    by_contra hadj
    rcases min_le_iff.mp h with h | h
    · exact key u v huv hadj h
    · refine key v u huv.symm (fun e => hadj e.symm) ?_
      rwa [overlap, min_comm (r v) (r u), max_comm (l v) (l u)]

-- Let `e` and `f` be neighbors that are not neighbors of `m`. If the vertices of `A` meet `e` but
-- not `f`, those of `B` meet `f` but not `e`, and all of them meet `m`, then all tolerances on `A`
-- are smaller than all tolerances on `B`, or all are larger.
private theorem gadget {l r t : V → ℝ} (ht : ∀ v, t v ≤ r v - l v) {e f m : V} {A B : V → Prop}
    (hef : ¬ Before l r t e f ∧ ¬ Before l r t f e)
    (hem : Before l r t e m ∨ Before l r t m e) (hfm : Before l r t f m ∨ Before l r t m f)
    (hA : ∀ x, A x → (Before l r t x f ∨ Before l r t f x) ∧
      (¬ Before l r t x e ∧ ¬ Before l r t e x) ∧ ¬ Before l r t x m ∧ ¬ Before l r t m x)
    (hB : ∀ x, B x → (Before l r t x e ∨ Before l r t e x) ∧
      (¬ Before l r t x f ∧ ¬ Before l r t f x) ∧ ¬ Before l r t x m ∧ ¬ Before l r t m x) :
    (∀ x y, A x → B y → t x < t y) ∨ ∀ x y, A x → B y → t y < t x := by
  -- Reflecting the line swaps the two orders, so assume that `e` is before `m`.
  wlog he : Before l r t e m generalizing l r
  · have hr (x y : V) : Before (fun v => -r v) (fun v => -l v) t x y ↔ Before l r t y x := by
      simp only [Before]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    refine this (l := fun v => -r v) (r := fun v => -l v) (fun v => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · have := ht v
      linarith
    all_goals simp only [hr]
    · exact hef.symm
    · exact hem.symm
    · exact hfm.symm
    · exact fun x hx => ⟨(hA x hx).1.symm, (hA x hx).2.1.symm, (hA x hx).2.2.symm⟩
    · exact fun x hx => ⟨(hB x hx).1.symm, (hB x hx).2.1.symm, (hB x hx).2.2.symm⟩
    · exact hem.resolve_left he
  have hf : Before l r t f m := hfm.resolve_right fun h => hef.1 (he.trans ht h)
  have hA' (x : V) (hx : A x) : Before l r t f x ∧ ¬ Before l r t e x :=
    ⟨(hA x hx).1.resolve_left fun h => (hA x hx).2.2.1 (h.trans ht hf), (hA x hx).2.1.2⟩
  have hB' (x : V) (hx : B x) : Before l r t e x ∧ ¬ Before l r t f x :=
    ⟨(hB x hx).1.resolve_left fun h => (hB x hx).2.2.1 (h.trans ht he), (hB x hx).2.1.2⟩
  clear hef hem hfm hA hB he hf
  simp only [Before, not_and_or, not_lt] at hA' hB'
  by_cases hc : ∀ y, B y → l y ≤ r f - t f
  · refine .inl fun x y hx hy => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hA' x hx
    obtain ⟨⟨h4, h5⟩, -⟩ := hB' y hy
    have h6 := hc y hy
    rcases h3 with h3 | h3 <;> linarith
  · push Not at hc
    obtain ⟨z, hz, hzf⟩ := hc
    refine .inr fun x y hx hy => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hA' x hx
    obtain ⟨⟨h4, h5⟩, h6⟩ := hB' y hy
    have h7 := (hB' z hz).2
    have h8 := (hB' z hz).1
    rcases h3 with h3 | h3 <;> rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7 <;> linarith

end Parallelogram

/-! ### Graphs of lists of trapezoids -/

-- The lower and the upper side of a trapezoid between two parallel lines.
private abbrev Tile := (ℕ × ℕ) × (ℕ × ℕ)

-- The trapezoid `x` lies strictly to the left of `y`.
private def isLeft (x y : Tile) : Bool := decide (x.1.2 < y.1.1) && decide (x.2.2 < y.2.1)

private def meets (x y : Tile) : Bool := !isLeft x y && !isLeft y x

private theorem meets_iff {x y : Tile} : meets x y = true ↔
    ¬ (x.1.2 < y.1.1 ∧ x.2.2 < y.2.1) ∧ ¬ (y.1.2 < x.1.1 ∧ y.2.2 < x.2.1) := by
  simp only [meets, isLeft, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq]

-- The edges from a trapezoid with its position in the list to the later ones that it meets.
private def row (vs : List Tile) (x : Tile × ℕ) : List (ℕ × ℕ) :=
  vs.zipIdx.flatMap fun y => if decide (x.2 < y.2) && meets x.1 y.1 then [(x.2, y.2)] else []

-- The intersection graph of a list of trapezoids.
private def network (vs : List Tile) : ToleranceGraphRecognitionInstance :=
  (vs.length, vs.zipIdx.flatMap (row vs))

private theorem mem_row {vs : List Tile} {x : Tile × ℕ} {e : ℕ × ℕ} : e ∈ row vs x ↔
    ∃ y ∈ vs.zipIdx, (x.2 < y.2 ∧ meets x.1 y.1 = true) ∧ e = (x.2, y.2) := by
  simp only [row, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton,
    Bool.and_eq_true, decide_eq_true_eq]

private theorem mem_network {vs : List Tile} {i j : ℕ} : (i, j) ∈ (network vs).2 ↔
    i < j ∧ ∃ x y, vs[i]? = some x ∧ vs[j]? = some y ∧ meets x y = true := by
  simp only [network, List.mem_flatMap, mem_row, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨x, a⟩, ha, ⟨y, b⟩, hb, ⟨hab, hm⟩, rfl, rfl⟩
    exact ⟨hab, x, y, ha, hb, hm⟩
  · rintro ⟨hij, x, y, hx, hy, hm⟩
    exact ⟨(x, i), hx, (y, j), hy, ⟨hij, hm⟩, rfl, rfl⟩

private theorem wellFormed_network (vs : List Tile) : WellFormed (network vs) := by
  constructor
  · -- The entries of a row share their first index and have distinct second indices.
    have hz : vs.zipIdx.Pairwise fun x y => x.2 ≠ y.2 :=
      List.pairwise_map.mp (List.zipIdx_map_snd 0 vs ▸ List.nodup_range')
    refine List.nodup_flatMap.mpr ⟨fun x _ => List.nodup_flatMap.mpr
      ⟨fun y _ => by split <;> simp, hz.imp fun hab e he he' => hab ?_⟩,
      hz.imp fun hab e he he' => hab ?_⟩
    · simp only [List.mem_ite_nil_right, List.mem_singleton] at he he'
      exact (Prod.mk.inj (he.2.symm.trans he'.2)).2
    · obtain ⟨_, -, -, rfl⟩ := mem_row.mp he
      obtain ⟨_, -, -, h⟩ := mem_row.mp he'
      exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ he
    obtain ⟨hij, x, y, hx, hy, -⟩ := mem_network.mp he
    exact ⟨(List.getElem?_eq_some_iff.mp hx).1, (List.getElem?_eq_some_iff.mp hy).1, hij.ne,
      fun h => hij.not_gt (mem_network.mp h).1⟩

private theorem meets_comm (x y : Tile) : meets x y = meets y x := Bool.and_comm _ _

private theorem adj_network {vs : List Tile} (u v : Fin vs.length) :
    (Graph (network vs)).Adj u v ↔ u ≠ v ∧ meets vs[u] vs[v] = true := by
  change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ (network vs).2 ∨ ((v : ℕ), (u : ℕ)) ∈ (network vs).2) ↔ _
  refine and_congr_right fun huv => ?_
  simp only [mem_network, List.getElem?_eq_getElem u.isLt, List.getElem?_eq_getElem v.isLt,
    Option.some.injEq, ↓existsAndEq, true_and]
  rw [show meets vs[(v : ℕ)] vs[(u : ℕ)] = meets vs[u] vs[v] from meets_comm _ _]
  have := lt_or_gt_of_ne (mt Fin.ext huv)
  tauto

-- A tolerance representation of the graph of a list of trapezoids, read on the trapezoids.
private theorem exists_tile_rep {vs : List Tile}
    (hn : ∀ x ∈ vs, ∃ z ∈ vs, z ≠ x ∧ meets x z = true)
    (hd : ∀ x ∈ vs, ∀ y ∈ vs, meets x y = false → ∃ z ∈ vs, z ≠ x ∧ meets x z = true ∧
      meets y z = false)
    (h : ToleranceGraphRecognitionFeasible (network vs)) :
    ∃ l r t : Tile → ℝ, (∀ x, t x ≤ r x - l x) ∧ ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y →
      (meets x y = true ↔ ¬ Before l r t x y ∧ ¬ Before l r t y x) := by
  obtain ⟨l, r, t₀, h⟩ := h
  change Fin vs.length → ℝ at l r t₀
  rcases eq_or_ne vs [] with rfl | hvs
  · exact ⟨0, 0, 0, by simp, by simp⟩
  have index (x : Tile) : ∃ i : Fin vs.length, x ∈ vs → vs[i] = x := by
    by_cases hx : x ∈ vs
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, fun _ => he⟩
    · exact ⟨⟨0, List.length_pos_iff.mpr hvs⟩, fun h => absurd h hx⟩
  choose ix hix using index
  have hm (u v : Fin vs.length) (huv : u ≠ v) :
      (Graph (network vs)).Adj u v ↔ meets vs[u] vs[v] = true :=
    (adj_network u v).trans (and_iff_right huv)
  obtain ⟨t, ht, ha⟩ := exists_bounded h (fun u => by
    obtain ⟨z, hz, hne, hmz⟩ := hn _ (List.getElem_mem u.isLt)
    refine ⟨ix z, (adj_network u (ix z)).mpr ⟨?_, ?_⟩⟩
    · rintro rfl
      exact hne (hix z hz).symm
    · rwa [hix z hz]) (fun u v huv hadj => by
    rw [hm u v huv, Bool.not_eq_true] at hadj
    obtain ⟨z, hz, hne, hmz, hmz'⟩ :=
      hd _ (List.getElem_mem u.isLt) _ (List.getElem_mem v.isLt) hadj
    refine ⟨ix z, (adj_network u (ix z)).mpr ⟨?_, ?_⟩, fun h => ?_⟩
    · rintro rfl
      exact hne (hix z hz).symm
    · rwa [hix z hz]
    · have := ((adj_network v (ix z)).mp h).2
      rw [hix z hz] at this
      exact Bool.false_ne_true (hmz'.symm.trans this))
  refine ⟨l ∘ ix, r ∘ ix, t ∘ ix, fun x => ht _, fun x hx y hy hxy => ?_⟩
  have hne : ix x ≠ ix y := fun e =>
    hxy ((hix x hx).symm.trans ((congrArg (vs[·]) e).trans (hix y hy)))
  have := (hm _ _ hne).symm.trans (ha _ _ hne)
  rwa [hix x hx, hix y hy] at this

/-! ### The graph of a digraph -/

-- Gadget `g` has the positions from `7 * g` to `7 * g + 6` on both lines. It has three posts, which
-- are points on each line: two that cross each other, and one in the middle that crosses both.
private def cross (g : ℕ) (s : Bool) : Tile :=
  if s then ((7 * g + 1, 7 * g + 1), (7 * g + 5, 7 * g + 5))
  else ((7 * g + 5, 7 * g + 5), (7 * g + 1, 7 * g + 1))

private def mid (g : ℕ) : Tile := ((7 * g + 3, 7 * g + 3), (7 * g + 3, 7 * g + 3))

private def posts (g : ℕ) : List Tile := [cross g true, cross g false, mid g]

-- A wire from the gadget `i` to a later gadget `j`. It meets all posts of the gadgets between them,
-- `cross i a` in the gadget `i` and `cross j b` in the gadget `j`, and no other post.
private def wire (i : ℕ) (a : Bool) (j : ℕ) (b : Bool) : Tile :=
  ((7 * i + if a then 6 else 4, 7 * j + if b then 2 else 0),
    (7 * i + if a then 4 else 6, 7 * j + if b then 0 else 2))

-- A vertex `v < n` of a digraph has the gadgets `v` and `n + 1 + v` and three wires between them.
private def block (n v : ℕ) : List Tile :=
  posts v ++ posts (n + 1 + v) ++ [wire v true (n + 1 + v) true, wire v false (n + 1 + v) false,
    wire v true (n + 1 + v) false]

-- The digraph with the arcs `E` on the vertices below `n`: the posts of the gadget `n`, the blocks
-- of the ends of the arcs, and one wire for each arc.
private def tiles (n : ℕ) (E : List (ℕ × ℕ)) : List Tile :=
  posts n ++ E.flatMap fun a => block n a.1 ++ block n a.2 ++ [wire a.1 false (n + 1 + a.2) true]

-- A two-coloring of the vertices, given by `p`, and a function that increases along the arcs inside
-- the first color and decreases along the arcs inside the second.
private def IsPotential {β : Type*} [LT β] (E : List (ℕ × ℕ)) (p : ℕ → Prop) (θ : ℕ → β) : Prop :=
  ∀ a ∈ E, (p a.1 → p a.2 → θ a.1 < θ a.2) ∧ (¬ p a.1 → ¬ p a.2 → θ a.2 < θ a.1)

private theorem mem_posts {g : ℕ} {x : Tile} : x ∈ posts g ↔ (∃ s, x = cross g s) ∨ x = mid g := by
  simp [posts, or_assoc, or_left_comm]

private theorem mem_block {n v : ℕ} {x : Tile} : x ∈ block n v ↔ (x ∈ posts v ∨
    x ∈ posts (n + 1 + v)) ∨ x = wire v true (n + 1 + v) true ∨
      x = wire v false (n + 1 + v) false ∨ x = wire v true (n + 1 + v) false := by
  simp [block, or_assoc]

private theorem mem_tiles {n : ℕ} {E : List (ℕ × ℕ)} {x : Tile} : x ∈ tiles n E ↔ x ∈ posts n ∨
    ∃ a ∈ E, (x ∈ block n a.1 ∨ x ∈ block n a.2) ∨ x = wire a.1 false (n + 1 + a.2) true := by
  simp [tiles, or_assoc]

-- Every tile is a post of a gadget all of whose posts are tiles, or a wire.
private theorem tile_cases {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ a ∈ E, a.1 < n ∧ a.2 < n) {x : Tile}
    (hx : x ∈ tiles n E) : (∃ g < 2 * n + 1, (∀ y ∈ posts g, y ∈ tiles n E) ∧
      ((∃ s, x = cross g s) ∨ x = mid g)) ∨
        ∃ i < n, ∃ j < n, ∃ a b, x = wire i a (n + 1 + j) b := by
  simp only [← mem_posts]
  have hblock {v : ℕ} (hv : v < n) (hb : ∀ y ∈ block n v, y ∈ tiles n E) (hx : x ∈ block n v) :
      (∃ g < 2 * n + 1, (∀ y ∈ posts g, y ∈ tiles n E) ∧ x ∈ posts g) ∨
        ∃ i < n, ∃ j < n, ∃ a b, x = wire i a (n + 1 + j) b := by
    rcases mem_block.mp hx with (h | h) | h | h | h
    · exact .inl ⟨v, by omega, fun y hy => hb y (mem_block.mpr (.inl (.inl hy))), h⟩
    · exact .inl ⟨n + 1 + v, by omega, fun y hy => hb y (mem_block.mpr (.inl (.inr hy))), h⟩
    · exact .inr ⟨v, hv, v, hv, _, _, h⟩
    · exact .inr ⟨v, hv, v, hv, _, _, h⟩
    · exact .inr ⟨v, hv, v, hv, _, _, h⟩
  rcases mem_tiles.mp hx with h | ⟨a, ha, (h | h) | h⟩
  · exact .inl ⟨n, by omega, fun y hy => mem_tiles.mpr (.inl hy), h⟩
  · exact hblock (hE a ha).1 (fun y hy => mem_tiles.mpr (.inr ⟨a, ha, .inl (.inl hy)⟩)) h
  · exact hblock (hE a ha).2 (fun y hy => mem_tiles.mpr (.inr ⟨a, ha, .inl (.inr hy)⟩)) h
  · exact .inr ⟨_, (hE a ha).1, _, (hE a ha).2, _, _, h⟩

private theorem not_meets_iff {x y : Tile} : meets x y = false ↔
    (x.1.2 < y.1.1 ∧ x.2.2 < y.2.1) ∨ (y.1.2 < x.1.1 ∧ y.2.2 < x.2.1) := by
  rw [← Bool.not_eq_true, meets_iff]
  tauto

-- Comparisons of tiles are linear arithmetic.
local macro "tile" : tactic => `(tactic|
  (simp only [meets_iff, not_meets_iff, cross, mid, wire, ne_eq, Prod.mk.injEq,
    Bool.false_eq_true, ↓reduceIte]
   (try split_ifs) <;> (try simp only [Prod.mk.injEq]) <;> omega))

/-! ### From a tolerance representation to a potential -/

private theorem exists_potential {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ a ∈ E, a.1 < n ∧ a.2 < n)
    (h : ToleranceGraphRecognitionFeasible (network (tiles n E))) :
    ∃ (p : ℕ → Prop) (θ : ℕ → ℝ), IsPotential E p θ := by
  have hc {g : ℕ} (hg : ∀ y ∈ posts g, y ∈ tiles n E) (s : Bool) : cross g s ∈ tiles n E :=
    hg _ (mem_posts.mpr (.inl ⟨s, rfl⟩))
  have hm {g : ℕ} (hg : ∀ y ∈ posts g, y ∈ tiles n E) : mid g ∈ tiles n E :=
    hg _ (mem_posts.mpr (.inr rfl))
  have hmn : mid n ∈ tiles n E := hm fun y hy => mem_tiles.mpr (.inl hy)
  have hn : ∀ x ∈ tiles n E, ∃ z ∈ tiles n E, z ≠ x ∧ meets x z = true := by
    intro x hx
    rcases tile_cases hE hx with ⟨g, hg, hp, ⟨s, rfl⟩ | rfl⟩ | ⟨i, hi, j, hj, a, b, rfl⟩
    · exact ⟨mid g, hm hp, by tile, by tile⟩
    · exact ⟨cross g true, hc hp _, by tile, by tile⟩
    · exact ⟨mid n, hmn, by tile, by tile⟩
  have hd : ∀ x ∈ tiles n E, ∀ y ∈ tiles n E, meets x y = false →
      ∃ z ∈ tiles n E, z ≠ x ∧ meets x z = true ∧ meets y z = false := by
    intro x hx y hy hxy
    rcases tile_cases hE hx with ⟨g, hg, hp, ⟨s, rfl⟩ | rfl⟩ | ⟨i, hi, j, hj, a, b, rfl⟩
    · refine ⟨mid g, hm hp, by tile, by tile, ?_⟩
      revert hxy
      rcases tile_cases hE hy with ⟨h, hh, -, ⟨s', rfl⟩ | rfl⟩ | ⟨i, hi, j, hj, a, b, rfl⟩ <;> tile
    · have : meets y (cross g true) = false ∨ meets y (cross g false) = false := by
        revert hxy
        rcases tile_cases hE hy with
          ⟨h, hh, -, ⟨s', rfl⟩ | rfl⟩ | ⟨i, hi, j, hj, a, b, rfl⟩ <;> tile
      rcases this with h | h
      · exact ⟨_, hc hp _, by tile, by tile, h⟩
      · exact ⟨_, hc hp _, by tile, by tile, h⟩
    · refine ⟨mid n, hmn, by tile, by tile, ?_⟩
      revert hxy
      rcases tile_cases hE hy with ⟨h, hh, -, ⟨s', rfl⟩ | rfl⟩ | ⟨i, hi, j, hj, a, b, rfl⟩ <;> tile
  obtain ⟨l, r, t, ht, ha⟩ := exists_tile_rep hn hd h
  have near {x y : Tile} (hx : x ∈ tiles n E) (hy : y ∈ tiles n E) (hne : x ≠ y)
      (h : meets x y = true) : ¬ Before l r t x y ∧ ¬ Before l r t y x := (ha x hx y hy hne).mp h
  have far {x y : Tile} (hx : x ∈ tiles n E) (hy : y ∈ tiles n E) (hne : x ≠ y)
      (h : meets x y = false) : Before l r t x y ∨ Before l r t y x := by
    by_contra hno
    exact Bool.false_ne_true (h.symm.trans ((ha x hx y hy hne).mpr (not_or.mp hno)))
  -- The wires on the side `s` of the gadget `g`.
  let S (g : ℕ) (s : Bool) (x : Tile) : Prop := x ∈ tiles n E ∧ x.1.1 < x.1.2 ∧
    meets x (cross g s) = true ∧ meets x (cross g !s) = false ∧ meets x (mid n) = true
  have hS {i j : ℕ} {a b : Bool} (hi : i < n) (hx : wire i a (n + 1 + j) b ∈ tiles n E) :
      S i a (wire i a (n + 1 + j) b) ∧ S (n + 1 + j) b (wire i a (n + 1 + j) b) := by
    refine ⟨⟨hx, ?_⟩, hx, ?_⟩ <;> cases a <;> cases b <;>
      simp only [Bool.not_true, Bool.not_false] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> tile
  have side {g : ℕ} (hg : ∀ y ∈ posts g, y ∈ tiles n E) (hgn : g ≠ n) :
      (∀ x y, S g true x → S g false y → t x < t y) ∨
        ∀ x y, S g true x → S g false y → t y < t x := by
    have h (s : Bool) (x : Tile) (hx : S g s x) :
        (Before l r t x (cross g !s) ∨ Before l r t (cross g !s) x) ∧
          (¬ Before l r t x (cross g s) ∧ ¬ Before l r t (cross g s) x) ∧
            ¬ Before l r t x (mid n) ∧ ¬ Before l r t (mid n) x := by
      obtain ⟨hx, hlt, h1, h2, h3⟩ := hx
      have hne {y : Tile} (hy : y.1.1 = y.1.2) : x ≠ y := fun e => hlt.ne (e ▸ hy)
      exact ⟨far hx (hc hg _) (hne (by cases s <;> rfl)) h2,
        near hx (hc hg _) (hne (by cases s <;> rfl)) h1, near hx hmn (hne rfl) h3⟩
    exact gadget ht (near (hc hg true) (hc hg false) (by tile) (by tile))
      (far (hc hg _) hmn (by tile) (by tile)) (far (hc hg _) hmn (by tile) (by tile))
      (h true) (h false)
  refine ⟨fun v => ∀ x y, S v true x → S v false y → t x < t y,
    fun v => t (wire v true (n + 1 + v) false), fun a ha => ?_⟩
  obtain ⟨hu, hv⟩ := hE a ha
  have hbu (y : Tile) (hy : y ∈ block n a.1) : y ∈ tiles n E :=
    mem_tiles.mpr (.inr ⟨a, ha, .inl (.inl hy)⟩)
  have hbv (y : Tile) (hy : y ∈ block n a.2) : y ∈ tiles n E :=
    mem_tiles.mpr (.inr ⟨a, ha, .inl (.inr hy)⟩)
  have hzu := hS hu (hbu _ (mem_block.mpr (.inr (.inr (.inr rfl)))))
  have hxv := hS hv (hbv _ (mem_block.mpr (.inr (.inl rfl))))
  have hyv := hS hv (hbv _ (mem_block.mpr (.inr (.inr (.inl rfl)))))
  have hzv := hS hv (hbv _ (mem_block.mpr (.inr (.inr (.inr rfl)))))
  have harc := hS hu (mem_tiles.mpr (.inr ⟨a, ha, .inr rfl⟩))
  have left {v : ℕ} (hv : v < n) (hb : ∀ y ∈ block n v, y ∈ tiles n E) :=
    side (fun y hy => hb y (mem_block.mpr (.inl (.inl hy)))) hv.ne
  have right := side (fun y hy => hbv y (mem_block.mpr (.inl (.inr hy)))) (by omega)
  constructor
  · intro pu pv
    have h := pv _ _ hxv.1 hyv.1
    exact (pu _ _ hzu.1 harc.1).trans
      ((right.resolve_right fun hr => (hr _ _ hxv.2 hyv.2).not_gt h) _ _ harc.2 hzv.2)
  · intro pu pv
    have h := (left hv hbv).resolve_left pv _ _ hxv.1 hyv.1
    exact ((right.resolve_left fun hr => (hr _ _ hxv.2 hyv.2).not_gt h) _ _ harc.2 hzv.2).trans
      ((left hu hbu).resolve_left pu _ _ hzu.1 harc.1)

/-! ### From a potential to a tolerance representation -/

-- The lower and the upper side of the parallelogram drawn for a tile. The two colors are `1` and
-- `0`, given by `p`. Gadget `g` has the positions from `50 * g - 2` to `50 * g + 42` on the lower
-- line, and these positions shifted by `50` on the upper line. The slope of a wire is `2 * t + 10`.
-- In the gadget `v` the cross posts separate the wires with `t < 4 * θ v + 2 * p v + 2` from those
-- with larger `t`, and in the gadget `n + 1 + v` those with `t < 4 * θ v - 2 * p v + 4` from those
-- with larger `t`.
private inductive Drawn (n : ℕ) (p θ : ℕ → ℕ) : Tile → (ℤ × ℤ) × (ℤ × ℤ) → Prop
  | left {g a b : ℕ} {x y : ℤ} (hg : g ≤ n) (h : (a = 3 ∧ b = 3 ∧ x = -1 ∧ y = -1) ∨
      (a = 1 ∧ b = 5 ∧ p g = 1 ∨ a = 5 ∧ b = 1 ∧ p g = 0) ∧ x = -2 ∧ y = 4 * θ g + 2 * p g + 2 ∨
      (a = 1 ∧ b = 5 ∧ p g = 0 ∨ a = 5 ∧ b = 1 ∧ p g = 1) ∧ x = 38 - 4 * θ g - 2 * p g ∧ y = -2) :
      Drawn n p θ ((7 * g + a, 7 * g + a), (7 * g + b, 7 * g + b))
        ((50 * g + x, 50 * g + x), (50 * g + y + 50, 50 * g + y + 50))
  | right {v a b : ℕ} {x y : ℤ} (h : (a = 3 ∧ b = 3 ∧ x = 41 ∧ y = 41) ∨
      (a = 1 ∧ b = 5 ∧ p v = 1 ∨ a = 5 ∧ b = 1 ∧ p v = 0) ∧ x = 36 - 4 * θ v + 2 * p v ∧ y = 42 ∨
      (a = 1 ∧ b = 5 ∧ p v = 0 ∨ a = 5 ∧ b = 1 ∧ p v = 1) ∧ x = 42 ∧ y = 4 * θ v - 2 * p v + 4) :
      Drawn n p θ ((7 * (n + 1 + v) + a, 7 * (n + 1 + v) + a),
          (7 * (n + 1 + v) + b, 7 * (n + 1 + v) + b))
        ((50 * (n + 1 + v) + x, 50 * (n + 1 + v) + x),
          (50 * (n + 1 + v) + y + 50, 50 * (n + 1 + v) + y + 50))
  | wire {i v a b c d : ℕ} {t : ℤ} (hi : i < n) (h0 : 0 ≤ t) (h1 : t ≤ 40)
      (hl : (a = 6 ∧ b = 4 ∧ p i = 1 ∨ a = 4 ∧ b = 6 ∧ p i = 0) ∧ t < 4 * θ i + 2 * p i + 2 ∨
        (a = 6 ∧ b = 4 ∧ p i = 0 ∨ a = 4 ∧ b = 6 ∧ p i = 1) ∧ 4 * θ i + 2 * p i + 2 < t)
      (hr : (c = 2 ∧ d = 0 ∧ p v = 1 ∨ c = 0 ∧ d = 2 ∧ p v = 0) ∧ t < 4 * θ v - 2 * p v + 4 ∨
        (c = 2 ∧ d = 0 ∧ p v = 0 ∨ c = 0 ∧ d = 2 ∧ p v = 1) ∧ 4 * θ v - 2 * p v + 4 < t) :
      Drawn n p θ ((7 * i + a, 7 * (n + 1 + v) + c), (7 * i + b, 7 * (n + 1 + v) + d))
        ((50 * i + 40 - t, 50 * (n + 1 + v) + 40 - t),
          (50 * i + 50 + t, 50 * (n + 1 + v) + 50 + t))

private theorem Drawn.isLeft_iff {n : ℕ} {p θ : ℕ → ℕ} (hθ : ∀ v, θ v < 8) {x y : Tile}
    {X Y : (ℤ × ℤ) × (ℤ × ℤ)} (hx : Drawn n p θ x X) (hy : Drawn n p θ y Y) :
    x.1.2 < y.1.1 ∧ x.2.2 < y.2.1 ↔ X.1.2 < Y.1.1 ∧ X.2.2 < Y.2.1 := by
  rcases hx with @⟨g, a, b, x, y, hg, h⟩ | @⟨v, a, b, x, y, h⟩ |
      @⟨i, v, a, b, c, d, t, hi, h0, h1, hl, hr⟩ <;>
    rcases hy with @⟨g', a', b', x', y', hg', h'⟩ | @⟨v', a', b', x', y', h'⟩ |
      @⟨i', v', a', b', c', d', t', hi', h0', h1', hl', hr'⟩ <;> dsimp only
  · have := hθ g
    have := hθ g'
    rcases lt_trichotomy g g' with hgg | rfl | hgg <;> omega
  · have := hθ g
    have := hθ v'
    omega
  · have := hθ g
    rcases lt_trichotomy g i' with hgg | rfl | hgg <;> omega
  · have := hθ v
    have := hθ g'
    omega
  · have := hθ v
    have := hθ v'
    rcases lt_trichotomy v v' with hgg | rfl | hgg <;> omega
  · have := hθ v
    omega
  · have := hθ g'
    omega
  · have := hθ v'
    rcases lt_trichotomy v v' with hgg | rfl | hgg <;> omega
  · omega

private theorem Drawn.shape {n : ℕ} {p θ : ℕ → ℕ} (hθ : ∀ v, θ v < 8) {x : Tile}
    {X : (ℤ × ℤ) × (ℤ × ℤ)} (hx : Drawn n p θ x X) :
    X.1.1 ≤ X.1.2 ∧ X.1.1 < X.2.1 ∧ X.1.2 - X.1.1 = X.2.2 - X.2.1 := by
  rcases hx with @⟨g, a, b, x, y, hg, h⟩ | @⟨v, a, b, x, y, h⟩ |
      @⟨i, v, a, b, c, d, t, hi, h0, h1, hl, hr⟩ <;> dsimp only
  · have := hθ g
    omega
  · have := hθ v
    omega
  · omega

private theorem exists_rep {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ a ∈ E, a.1 < n ∧ a.2 < n)
    {q : ℕ → Prop} {θ : ℕ → ℕ} (hθ : ∀ v, θ v < 8) (h : IsPotential E q θ) :
    ∃ l r t : Fin (network (tiles n E)).1 → ℝ,
      IsToleranceRepresentation (Graph (network (tiles n E))) l r t ∧ ∀ v, t v ≤ r v - l v := by
  have hq (v : ℕ) : ∃ k : ℕ, q v ∧ k = 1 ∨ ¬ q v ∧ k = 0 := by
    by_cases hv : q v
    · exact ⟨1, .inl ⟨hv, rfl⟩⟩
    · exact ⟨0, .inr ⟨hv, rfl⟩⟩
  choose p hp using hq
  have hp' (v : ℕ) : p v = 0 ∨ p v = 1 := by
    have := hp v
    omega
  have hpost {g : ℕ} {x : Tile} (hg : g < 2 * n + 1) (hx : x ∈ posts g) :
      ∃ X, Drawn n p θ x X := by
    rcases le_or_gt g n with hgn | hgn
    · rcases mem_posts.mp hx with ⟨s, rfl⟩ | rfl
      · cases s <;> rcases hp' g with h | h
        · exact ⟨_, .left hgn (.inr (.inl ⟨.inr ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .left hgn (.inr (.inr ⟨.inr ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .left hgn (.inr (.inr ⟨.inl ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .left hgn (.inr (.inl ⟨.inl ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
      · exact ⟨_, .left hgn (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · obtain ⟨v, rfl⟩ : ∃ v, g = n + 1 + v := ⟨g - (n + 1), by omega⟩
      rcases mem_posts.mp hx with ⟨s, rfl⟩ | rfl
      · cases s <;> rcases hp' v with h | h
        · exact ⟨_, .right (.inr (.inl ⟨.inr ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .right (.inr (.inr ⟨.inr ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .right (.inr (.inr ⟨.inl ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
        · exact ⟨_, .right (.inr (.inl ⟨.inl ⟨rfl, rfl, h⟩, rfl, rfl⟩))⟩
      · exact ⟨_, .right (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  have hblock {v : ℕ} {x : Tile} (hv : v < n) (hx : x ∈ block n v) : ∃ X, Drawn n p θ x X := by
    have h8 := hθ v
    rcases mem_block.mp hx with (h | h) | rfl | rfl | rfl
    · exact hpost (by omega) h
    · exact hpost (by omega) h
    · change ∃ X, Drawn n p θ ((7 * v + 6, 7 * (n + 1 + v) + 2),
        (7 * v + 4, 7 * (n + 1 + v) + 0)) X
      rcases hp' v with h | h
      · exact ⟨_, .wire (t := 40) hv (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, .wire (t := 0) hv (by omega) (by omega) (by omega) (by omega)⟩
    · change ∃ X, Drawn n p θ ((7 * v + 4, 7 * (n + 1 + v) + 0),
        (7 * v + 6, 7 * (n + 1 + v) + 2)) X
      rcases hp' v with h | h
      · exact ⟨_, .wire (t := 0) hv (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, .wire (t := 40) hv (by omega) (by omega) (by omega) (by omega)⟩
    · change ∃ X, Drawn n p θ ((7 * v + 6, 7 * (n + 1 + v) + 0),
        (7 * v + 4, 7 * (n + 1 + v) + 2)) X
      rcases hp' v with h | h <;>
        exact ⟨_, .wire (t := 4 * θ v + 3) hv (by omega) (by omega) (by omega) (by omega)⟩
  have hex (x : Tile) (hx : x ∈ tiles n E) : ∃ X, Drawn n p θ x X := by
    rcases mem_tiles.mp hx with hx | ⟨a, ha, (hx | hx) | rfl⟩
    · exact hpost (by omega) hx
    · exact hblock (hE a ha).1 hx
    · exact hblock (hE a ha).2 hx
    · obtain ⟨h1, h0⟩ := h a ha
      have hu := (hE a ha).1
      have h8 := hθ a.1
      have h8' := hθ a.2
      change ∃ X, Drawn n p θ ((7 * a.1 + 4, 7 * (n + 1 + a.2) + 2),
        (7 * a.1 + 6, 7 * (n + 1 + a.2) + 0)) X
      rcases hp a.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hp a.2 with ⟨h', _⟩ | ⟨h', _⟩
      · have := h1 h h'
        exact ⟨_, .wire (t := 4 * θ a.1 + 5) hu (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, .wire (t := 40) hu (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, .wire (t := 0) hu (by omega) (by omega) (by omega) (by omega)⟩
      · have := h0 h h'
        exact ⟨_, .wire (t := 4 * θ a.2 + 5) hu (by omega) (by omega) (by omega) (by omega)⟩
  choose X hX using hex
  let Y (u : Fin (tiles n E).length) := X _ (List.getElem_mem u.isLt)
  have hY (u : Fin (tiles n E).length) : Drawn n p θ (tiles n E)[u] (Y u) := hX _ _
  let l (u : Fin (tiles n E).length) : ℝ := (Y u).1.1
  let r (u : Fin (tiles n E).length) : ℝ := (Y u).2.2
  let t (u : Fin (tiles n E).length) : ℝ := (Y u).2.1 - (Y u).1.1
  have hs (u) : (Y u).1.1 ≤ (Y u).1.2 ∧ (Y u).1.1 < (Y u).2.1 ∧
    (Y u).1.2 - (Y u).1.1 = (Y u).2.2 - (Y u).2.1 := (hY u).shape hθ
  have hsub (u) : r u - t u = (Y u).1.2 := by
    have : ((Y u).1.2 : ℝ) - (Y u).1.1 = (Y u).2.2 - (Y u).2.1 := by exact_mod_cast (hs u).2.2
    simp only [r, t]
    linarith
  have ht (u) : 0 < t u := sub_pos.mpr (by exact_mod_cast (hs u).2.1)
  have htl (u) : t u ≤ r u - l u := by
    have h1 := hsub u
    have h2 : l u ≤ (Y u).1.2 := Int.cast_le.mpr (hs u).1
    linarith
  have hB (u v) : Before l r t u v ↔ (tiles n E)[u].1.2 < (tiles n E)[v].1.1 ∧
      (tiles n E)[u].2.2 < (tiles n E)[v].2.1 := by
    rw [(hY u).isLeft_iff hθ (hY v), Before, hsub u, show l v + t v = (Y v).2.1 by simp [l, t]]
    exact and_congr Int.cast_lt Int.cast_lt
  refine ⟨l, r, t, ⟨fun u => ⟨by linarith [ht u, htl u], ht u⟩, fun u v huv => ?_⟩, htl⟩
  change Fin (tiles n E).length at u v
  rw [min_le_overlap_iff (ht u) (ht v) (htl u) (htl v), hB, hB, ← meets_iff]
  exact (adj_network u v).trans (and_iff_right huv)

/-! ### The digraph of a 3-COLOR instance -/

section Coloring

open Cslib.Complexity.Karp (ColProper)

-- The vertex `9 * v + c + 1` stands for the statement that the vertex `v` has the color `c`, and
-- the color of the vertex `0` for false. The cycle has a vertex with a true statement.
private def cycle (v : ℕ) : List (ℕ × ℕ) :=
  [(0, 9 * v + 1), (9 * v + 1, 9 * v + 2), (9 * v + 2, 9 * v + 3), (9 * v + 3, 0)]

-- For the edge number `i`, which joins `u` to `v`, the vertices `9 * i + c + 4` and `9 * i + c + 7`
-- stand for the statements that `u` and `v` do not have the color `c`: each has arcs from and to
-- the vertex of the opposite statement. The cycle through `0` has a vertex with a true statement.
private def clash (u v i c : ℕ) : List (ℕ × ℕ) :=
  [(9 * u + c + 1, 9 * i + c + 4), (9 * i + c + 4, 9 * u + c + 1),
    (9 * v + c + 1, 9 * i + c + 7), (9 * i + c + 7, 9 * v + c + 1),
    (0, 9 * i + c + 4), (9 * i + c + 4, 9 * i + c + 7), (9 * i + c + 7, 0)]

private def arcs (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun q => cycle q.1.1 ++ cycle q.1.2 ++
    [0, 1, 2].flatMap fun c => clash q.1.1 q.1.2 q.2 c

private def make (n : ℕ) (es : List (ℕ × ℕ)) : ToleranceGraphRecognitionInstance :=
  network (tiles (9 * (n + es.length) + 1) (arcs es))

private theorem mem_arcs {es : List (ℕ × ℕ)} {a : ℕ × ℕ} : a ∈ arcs es ↔
    ∃ i u v, es[i]? = some (u, v) ∧ ((a ∈ cycle u ∨ a ∈ cycle v) ∨ ∃ c < 3, a ∈ clash u v i c) := by
  have h3 : ([0, 1, 2] : List ℕ) = List.range 3 := rfl
  simp only [arcs, List.mem_flatMap, List.mem_append, List.mem_zipIdx_iff_getElem?, h3,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨u, v⟩, i⟩, hi, h⟩
    exact ⟨i, u, v, hi, h⟩
  · rintro ⟨i, u, v, hi, h⟩
    exact ⟨((u, v), i), hi, h⟩

private theorem arcs_lt {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ a ∈ arcs es, a.1 < 9 * (n + es.length) + 1 ∧ a.2 < 9 * (n + es.length) + 1 := by
  intro a ha
  obtain ⟨i, u, v, hi, h⟩ := mem_arcs.mp ha
  obtain ⟨hu, hv⟩ := hb _ (List.mem_of_getElem? hi)
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  simp only [cycle, clash, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
    ⟨c, hc, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only at hu hv ⊢ <;> omega

private theorem exists_coloring {es : List (ℕ × ℕ)} {p : ℕ → Prop} {θ : ℕ → ℝ}
    (h : IsPotential (arcs es) p θ) : ∃ c, ColProper c es := by
  have hcyc (v : ℕ) : ∃ c : Fin 3,
      (∀ a ∈ cycle v, a ∈ arcs es) → ¬ (p (9 * v + c + 1) ↔ p 0) := by
    by_contra! hno
    have hv := (hno 0).1
    have h0 := (hno 0).2
    have h1 := (hno 1).2
    have h2 := (hno 2).2
    simp only [cycle, List.forall_mem_cons] at hv
    obtain ⟨a1, a2, a3, a4, -⟩ := hv
    have a1 := h _ a1
    have a2 := h _ a2
    have a3 := h _ a3
    have a4 := h _ a4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2
    simp only [h0, h1, h2] at a1 a2 a3 a4
    by_cases hp : p 0
    · linarith [a1.1 hp hp, a2.1 hp hp, a3.1 hp hp, a4.1 hp hp]
    · linarith [a1.2 hp hp, a2.2 hp hp, a3.2 hp hp, a4.2 hp hp]
  have hne {x y : ℕ} (hx : (x, y) ∈ arcs es) (hy : (y, x) ∈ arcs es) : ¬ (p x ↔ p y) := by
    intro he
    by_cases hp : p x
    · exact ((h _ hx).1 hp (he.mp hp)).not_gt ((h _ hy).1 (he.mp hp) hp)
    · exact ((h _ hx).2 hp (mt he.mpr hp)).not_gt ((h _ hy).2 (mt he.mpr hp) hp)
  choose c hc using hcyc
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hu := hc e.1 fun a ha => mem_arcs.mpr ⟨i, _, _, hi, .inl (.inl ha)⟩
  have hv := hc e.2 fun a ha => mem_arcs.mpr ⟨i, _, _, hi, .inl (.inr ha)⟩
  have hcl : ∀ a ∈ clash e.1 e.2 i (c e.1), a ∈ arcs es :=
    fun a ha => mem_arcs.mpr ⟨i, _, _, hi, .inr ⟨_, (c e.1).isLt, ha⟩⟩
  rw [← heq] at hv
  generalize (c e.1 : ℕ) = k at hu hv hcl
  simp only [clash, List.forall_mem_cons] at hcl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hcl
  have h1 : p (9 * i + k + 4) ↔ p 0 := by
    have := hne b1 b2
    tauto
  have h2 : p (9 * i + k + 7) ↔ p 0 := by
    have := hne b3 b4
    tauto
  have b5 := h _ b5
  have b6 := h _ b6
  have b7 := h _ b7
  simp only [h1, h2] at b5 b6 b7
  by_cases hp : p 0
  · linarith [b5.1 hp hp, b6.1 hp hp, b7.1 hp hp]
  · linarith [b5.2 hp hp, b6.2 hp hp, b7.2 hp hp]

private theorem potential_of_coloring {es : List (ℕ × ℕ)} {c : ℕ → Fin 3} (hc : ColProper c es) :
    ∃ (p : ℕ → Prop) (θ : ℕ → ℕ), (∀ v, θ v < 8) ∧ IsPotential (arcs es) p θ := by
  -- The truth of the statement of a vertex, and the place of the vertex on its cycle.
  let p (x : ℕ) : Prop := if x = 0 then False else
    if (x - 1) % 9 < 3 then (c ((x - 1) / 9)).val = (x - 1) % 9
    else if (x - 1) % 9 < 6 then (c (es.getD ((x - 1) / 9) (0, 0)).1).val ≠ (x - 1) % 9 - 3
    else (c (es.getD ((x - 1) / 9) (0, 0)).2).val ≠ (x - 1) % 9 - 6
  let θ (x : ℕ) : ℕ := if x = 0 then 4 else
    if (x - 1) % 9 < 3 then
      if (x - 1) % 9 < (c ((x - 1) / 9)).val then 3 - (x - 1) % 9 else 7 - (x - 1) % 9
    else if (x - 1) % 9 < 6 then 3 else 5
  have hp (v k : ℕ) (hk : k < 3) : p (9 * v + k + 1) ↔ (c v).val = k := by
    simp [p, show (9 * v + k) % 9 = k by omega, show (9 * v + k) / 9 = v by omega, hk]
  have hp' {i u v : ℕ} (hi : es[i]? = some (u, v)) (k : ℕ) (hk : k < 3) :
      (p (9 * i + k + 4) ↔ (c u).val ≠ k) ∧ (p (9 * i + k + 7) ↔ (c v).val ≠ k) := by
    constructor
    · simp [p, show (9 * i + k + 3) % 9 = k + 3 by omega, show (9 * i + k + 3) / 9 = i by omega,
        hk, List.getD_eq_getElem?_getD, hi]
    · simp [p, show (9 * i + k + 6) % 9 = k + 6 by omega, show (9 * i + k + 6) / 9 = i by omega,
        List.getD_eq_getElem?_getD, hi]
  have hθ (v k : ℕ) (hk : k < 3) :
      θ (9 * v + k + 1) = if k < (c v).val then 3 - k else 7 - k := by
    simp [θ, show (9 * v + k) % 9 = k by omega, show (9 * v + k) / 9 = v by omega, hk]
  have hθ' (i k : ℕ) (hk : k < 3) : θ (9 * i + k + 4) = 3 ∧ θ (9 * i + k + 7) = 5 := by
    constructor
    · simp [θ, show (9 * i + k + 3) % 9 = k + 3 by omega, hk]
    · simp [θ, show (9 * i + k + 6) % 9 = k + 6 by omega]
  have p0 : p 0 ↔ False := Iff.rfl
  have θ0 : θ 0 = 4 := rfl
  have hcyc (v : ℕ) : IsPotential (cycle v) p θ := by
    have p1 : p (9 * v + 1) ↔ _ := hp v 0 (by omega)
    have p2 : p (9 * v + 2) ↔ _ := hp v 1 (by omega)
    have p3 : p (9 * v + 3) ↔ _ := hp v 2 (by omega)
    have θ1 : θ (9 * v + 1) = _ := hθ v 0 (by omega)
    have θ2 : θ (9 * v + 2) = _ := hθ v 1 (by omega)
    have θ3 : θ (9 * v + 3) = _ := hθ v 2 (by omega)
    have := (c v).isLt
    simp only [IsPotential, cycle, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, p0, θ0, p1, p2, p3, θ1, θ2, θ3]
    split_ifs <;> simp <;> omega
  refine ⟨p, θ, fun v => ?_, fun a ha => ?_⟩
  · dsimp only [θ]
    split_ifs <;> omega
  · obtain ⟨i, u, v, hi, (h | h) | ⟨k, hk, h⟩⟩ := mem_arcs.mp ha
    · exact hcyc u a h
    · exact hcyc v a h
    · have hne : (c u).val ≠ (c v).val := fun e => hc _ (List.mem_of_getElem? hi) (Fin.ext e)
      clear ha
      revert a
      simp only [clash, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, p0, θ0, hp u k hk, hp v k hk, (hp' hi k hk).1, (hp' hi k hk).2, hθ u k hk,
        hθ v k hk, (hθ' i k hk).1, (hθ' i k hk).2]
      split_ifs <;> simp <;> omega

end Coloring

/-! ### The reduction is polynomial-time -/

open Cslib.Complexity Karp PolynomialEncoding MetaMathlibExt.BitstringEncoding
open GraphColoring.Hardness GraphColoring.Transducer

private theorem polyRaw_make :
    PolyRaw fun i : GraphColoring.GraphColoringInstance => make i.1 i.2.1 := by
  have h₁ : PolyRaw arcs := by
    unfold arcs cycle clash
    fun_prop
  have h₂ : PolyRaw fun p : ℕ × List (ℕ × ℕ) => tiles p.1 p.2 := by
    simp only [tiles, block, posts, cross, mid, wire, Bool.false_eq_true, ↓reduceIte]
    fun_prop
  have h₃ : PolyRaw network := by
    unfold network row meets isLeft
    fun_prop
  unfold make
  fun_prop

-- One map serves for tolerance graphs and for bounded tolerance graphs: on satisfiable formulas the
-- output has a representation in which no tolerance exceeds the length of its interval.
private theorem exists_reduction : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, ∃ i : ToleranceGraphRecognitionInstance, f x = bitEncode i ∧ WellFormed i ∧
      (ToleranceGraphRecognitionFeasible i → Cslib.CookLevin.satDec x = true) ∧
      (Cslib.CookLevin.satDec x = true → ∃ l r t : Fin i.1 → ℝ,
        IsToleranceRepresentation (Graph i) l r t ∧ ∀ v, t v ≤ r v - l v) := by
  obtain ⟨write, hw, hwrites⟩ := polyRaw_make
  refine ⟨fun x => write (convF (reduceCol x)),
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp hw, fun x => ?_⟩
  obtain ⟨n, es, heq, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨-, hu, hv, hne, -⟩ := (gad_good n es n le_rfl hb').2 e he
    exact ⟨hu, hv, hne⟩
  have hsat : Cslib.CookLevin.satDec x = true ↔ ∃ c, ColProper c (gad n es) := by
    rw [satDec_eq_col3Dec_reduceCol, heq, col3Dec_encodeE_eq_true, and_iff_right hb',
      ← colorable_target_iff hb]
    exact colorable_iff_exists_colProper hg
  have hE := arcs_lt fun e he => ⟨(hg e he).1, (hg e he).2.1⟩
  refine ⟨make (n + 3 * es.length) (gad n es), ?_, wellFormed_network _, fun h => ?_, fun h => ?_⟩
  · change write (convF (reduceCol x)) = _
    rw [heq, convF_encodeE, hwrites]
    rfl
  · obtain ⟨p, θ, h⟩ := exists_potential hE h
    exact hsat.mpr (exists_coloring h)
  · obtain ⟨c, hc⟩ := hsat.mp h
    obtain ⟨p, θ, hθ, h⟩ := potential_of_coloring hc
    exact exists_rep hE hθ h

/-- **SAT reduces to TOLERANCE GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Mertzios, Sau and Zaks (2011). -/
public theorem satDec_polyManyOneRed_toleranceGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec toleranceGraphRecognitionDec := by
  obtain ⟨f, hf, h⟩ := exists_reduction
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨i, hi, hw, hs, hr⟩ := h x
  rw [hi, Bool.eq_iff_iff]
  simp only [toleranceGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  refine ⟨fun hx => ?_, hs⟩
  obtain ⟨l, r, t, h, -⟩ := hr hx
  exact ⟨l, r, t, h⟩

end MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
