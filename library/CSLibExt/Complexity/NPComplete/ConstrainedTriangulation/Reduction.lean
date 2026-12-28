/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Grid
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# The coloring grid

`gridLinks N mem` lists, by vertex numbers, the edges of the grid whose literals encode the
3-colorings of a graph on the vertices `0, …, N - 1` with edge test `mem`, and `gridInstance K R l`
is the instance on the points of the grid with the edges `l`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open Cslib.Complexity.Karp

/-- The Boolean form of a condition on a column or row. -/
def Zone.test (n i : ℕ) : Zone → Bool
  | .every => decide (i ≤ n)
  | .below => decide (i < n)
  | .first => decide (i = 0)
  | .last => decide (i = n)

private theorem Zone.test_iff (z : Zone) (n i : ℕ) : z.test n i = true ↔ z.Holds n i := by
  cases z <;> simp [Zone.test, Zone.Holds]

private theorem Zone.le_of_holds {z : Zone} {n i : ℕ} (h : z.Holds n i) : i ≤ n := by
  cases z <;> simp only [Zone.Holds] at h <;> omega

/-- Whether an edge of the pattern not reserved for a literal is present at `(i, j)`. -/
def baseTest (K R : ℕ) (p : Part) (i j : ℕ) : Bool :=
  p.column.test K i && p.row.test R j && match p with
    | .along b => (!decide (j = 0) || !b) && (!decide (j = R) || b)
    | .literal _ _ => false
    | _ => true

private theorem available_iff {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop} (p : Part) (i j : ℕ) :
    Available K R lit p i j ↔ baseTest K R p i j = true ∨
      ∃ h s, p = .literal h s ∧ i < K ∧ j < R ∧ lit i j h ∧ s = decide (j % 2 = 1) := by
  cases p with
  | literal h s =>
    simp only [Available, Part.column, Part.row, Zone.Holds, baseTest, Bool.and_false,
      Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨hi, hj, hl, hs⟩
      exact ⟨h, s, rfl, hi, hj, hl, hs⟩
    · rintro ⟨h', s', he, hi, hj, hl, hs⟩
      cases he
      exact ⟨hi, hj, hl, hs⟩
  | along b =>
    cases b <;> simp [Available, baseTest, Part.column, Part.row, Zone.Holds, Zone.test] <;> tauto
  | corner r t =>
    cases r <;> cases t <;> simp [Available, baseTest, Part.column, Part.row, Zone.Holds, Zone.test]
  | _ => simp [Available, baseTest, Part.column, Part.row, Zone.Holds, Zone.test]

/-- The literal test for row `(v, d)` and column `(u, w, c)`. If `u = w`, it requires `b = true`,
`v = u` and `d ≠ 3`. Otherwise, if `mem u w` holds, it requires `b = false`, `d = c` and `v` equal
to one of the endpoints. All other pairs impose no restriction. -/
def litTest (mem : ℕ → ℕ → Bool) (u w c v d : ℕ) (b : Bool) : Bool :=
  if u = w then b && decide (v = u) && !decide (d = 3)
  else if mem u w then !b && decide (d = c) && (decide (v = u) || decide (v = w))
  else true

/-- The literal of value `b` at column `k` and row `j` of the coloring grid for `N` vertices with
edge test `mem`. -/
def colorLit (N : ℕ) (mem : ℕ → ℕ → Bool) (k j : ℕ) (b : Bool) : Prop :=
  ∃ u < N, ∃ w < N, ∃ c < 3, ∃ v < N, ∃ d < 4, k = 3 * (N * u + w) + c ∧ j = 4 * v + d ∧
    litTest mem u w c v d b = true

private theorem cell_lt {N u w c : ℕ} (hu : u < N) (hw : w < N) (hc : c < 3) :
    3 * (N * u + w) + c < 3 * (N * N) := by
  have := Nat.mul_le_mul_left N (show u + 1 ≤ N from hu)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

private theorem cell_unique {N u w c u' w' c' : ℕ} (hw : w < N) (hw' : w' < N) (hc : c < 3)
    (hc' : c' < 3) (h : 3 * (N * u + w) + c = 3 * (N * u' + w') + c') :
    u = u' ∧ w = w' ∧ c = c' := by
  have h1 : N * u + w = N * u' + w' := by omega
  have hN : 0 < N := by omega
  have hu : u = u' := by
    have := congrArg (· / N) h1
    simpa [Nat.mul_add_div hN, Nat.div_eq_of_lt hw, Nat.div_eq_of_lt hw'] using this
  subst hu
  exact ⟨rfl, by omega, by omega⟩

/-- For an edge list with distinct endpoints below `N` on each edge, some Boolean assignment of
the `4 * N` rows satisfies all `3 * N * N` columns exactly when the list admits a proper
3-coloring. -/
theorem colorLit_iff {N : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) :
    (∃ x : ℕ → Bool, ∀ k < 3 * (N * N), ∃ j < 4 * N,
      colorLit N (fun u w => decide ((u, w) ∈ es)) k j (x j)) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨x, hx⟩
    have has (v : ℕ) (hv : v < N) : ∃ d < 3, x (4 * v + d) = true := by
      obtain ⟨j, -, u, hu, w, hw, c, hc, v', hv', d, hd, hk, rfl, ht⟩ :=
        hx (3 * (N * v + v) + 0) (cell_lt hv hv (by norm_num))
      obtain ⟨rfl, rfl, rfl⟩ := cell_unique hw hv hc (by norm_num) hk.symm
      simp only [litTest, ite_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at ht
      obtain ⟨⟨h1, rfl⟩, h3⟩ := ht
      exact ⟨d, by omega, h1⟩
    choose! col hcol using has
    refine ⟨fun v => ⟨col v % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he heq => ?_⟩
    obtain ⟨ha, hb', hne⟩ := hb e he
    obtain ⟨c1, x1⟩ := hcol e.1 ha
    obtain ⟨c2, x2⟩ := hcol e.2 hb'
    have hc : col e.1 = col e.2 := by
      have := congrArg Fin.val heq
      simp only at this
      omega
    obtain ⟨j, -, u, hu, w, hw, c, hc', v, hv, d, hd, hk, rfl, ht⟩ :=
      hx (3 * (N * e.1 + e.2) + col e.1) (cell_lt ha hb' c1)
    obtain ⟨rfl, rfl, rfl⟩ := cell_unique hw hb' hc' c1 hk.symm
    simp only [litTest, hne, ite_false, show (e.1, e.2) ∈ es from he, decide_true, ite_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at ht
    obtain ⟨⟨h1, rfl⟩, rfl | rfl⟩ := ht
    · rw [x1] at h1; exact Bool.noConfusion h1
    · rw [← hc] at x2; rw [x2] at h1; exact Bool.noConfusion h1
  · rintro ⟨col, hcol⟩
    refine ⟨fun j => decide ((col (j / 4)).val = j % 4), fun k hk => ?_⟩
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h] at hk
      · exact h
    have hq : k / 3 < N * N := by omega
    have hu : k / 3 / N < N := Nat.div_lt_of_lt_mul hq
    have hw : k / 3 % N < N := Nat.mod_lt _ hN
    have hk' : k = 3 * (N * (k / 3 / N) + k / 3 % N) + k % 3 := by
      rw [Nat.div_add_mod]; omega
    have hc : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    set u := k / 3 / N
    set w := k / 3 % N
    set c := k % 3
    have val (v d : ℕ) (hd : d < 4) : (4 * v + d) / 4 = v ∧ (4 * v + d) % 4 = d := by omega
    by_cases huw : u = w
    · have h3 := (col u).isLt
      refine ⟨4 * u + (col u).val, by omega, u, hu, w, hw, c, hc, u, hu, (col u).val, by omega,
        hk', rfl, ?_⟩
      have hx1 : (4 * u + (col u).val) / 4 = u := by omega
      have hx2 : (4 * u + (col u).val) % 4 = (col u).val := by omega
      have hxv : decide ((col ((4 * u + (col u).val) / 4)).val =
          (4 * u + (col u).val) % 4) = true := by
        rw [hx1, hx2]
        exact decide_eq_true rfl
      change litTest _ u w c u (col u).val (decide ((col ((4 * u + (col u).val) / 4)).val =
        (4 * u + (col u).val) % 4)) = true
      rw [hxv]
      have h3' : (col w).val ≠ 3 := by rw [← huw]; omega
      simp [litTest, huw, h3']
    · by_cases hm : (u, w) ∈ es
      · have hne : col u ≠ col w := hcol (u, w) hm
        refine ⟨4 * (if (col u).val = c then w else u) + c, ?_, u, hu, w, hw, c, hc,
          if (col u).val = c then w else u, ?_, c, by omega, hk', rfl, ?_⟩
        · split <;> omega
        · split <;> omega
        · simp only [litTest, huw, ite_false, hm, decide_true, ite_true]
          rw [(val _ c (by omega)).1, (val _ c (by omega)).2]
          split
          · rename_i h
            have : (col w).val ≠ c := fun e => hne (Fin.ext (h.trans e.symm))
            simp [this]
          · rename_i h
            simp [h]
      · refine ⟨0, by omega, u, hu, w, hw, c, hc, 0, hN, 0, by norm_num, hk', rfl, ?_⟩
        simp [litTest, huw, hm]

/-! ### The edges of the coloring grid -/

/-- The pair of vertex numbers of an edge translated to `(i, j)`. -/
def linkCode (K i j : ℕ) (e : Link) : ℕ × ℕ := (codeOf K (shift i j e.1), codeOf K (shift i j e.2))

/-- The edges at `(i, j)` other than literal ones. -/
def baseLinks (K R i j : ℕ) : List (ℕ × ℕ) :=
  parts.flatMap fun e => if baseTest K R e.1 i j then [linkCode K i j e.2] else []

/-- All triples of a color below `3`, a row offset below `4` and a Boolean value. -/
def litChoices : List (ℕ × ℕ × Bool) :=
  (List.range 3).flatMap fun c => (List.range 4).flatMap fun d => [(c, d, false), (c, d, true)]

private theorem mem_litChoices {t : ℕ × ℕ × Bool} : t ∈ litChoices ↔ t.1 < 3 ∧ t.2.1 < 4 := by
  obtain ⟨c, d, h⟩ := t
  cases h <;> simp [litChoices]

/-- The literal edges for vertex pair `(u, w)` and row vertex `v`, over all colors, row offsets
and Boolean values accepted by `litTest`. -/
def litLinks (N : ℕ) (mem : ℕ → ℕ → Bool) (u w v : ℕ) : List (ℕ × ℕ) :=
  litChoices.flatMap fun t => if litTest mem u w t.1 v t.2.1 t.2.2 then
    [linkCode (3 * (N * N)) (3 * (N * u + w) + t.1) (4 * v + t.2.1)
      (literalEdge t.2.2 (decide (t.2.1 % 2 = 1)))] else []

/-- The edges of the coloring grid, by vertex numbers. -/
def gridLinks (N : ℕ) (mem : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range (4 * N + 1)).flatMap fun j => (List.range (3 * (N * N) + 1)).flatMap fun i =>
      baseLinks (3 * (N * N)) (4 * N) i j) ++
    ((List.range N).flatMap fun u => (List.range N).flatMap fun w =>
      (List.range N).flatMap fun v => litLinks N mem u w v)

private theorem literal_mem : ∀ h s : Bool, (Part.literal h s, literalEdge h s) ∈ parts := by
  decide +kernel

private theorem literal_eq : ∀ e ∈ parts, ∀ h s : Bool,
    e.1 = .literal h s → e.2 = literalEdge h s := by
  decide +kernel

private theorem mem_ite_singleton {α : Type} {x y : α} {c : Bool} :
    x ∈ (if c then [y] else []) ↔ c = true ∧ x = y := by
  cases c <;> simp

/-- A pair belongs to `gridLinks N mem` exactly when it encodes the endpoints of an allowed
oriented edge of the coloring grid. -/
theorem mem_gridLinks {N : ℕ} {mem : ℕ → ℕ → Bool} {a b : ℕ} :
    (a, b) ∈ gridLinks N mem ↔ ∃ u v, Allowed (3 * (N * N)) (4 * N) (colorLit N mem) u v ∧
      a = codeOf (3 * (N * N)) u ∧ b = codeOf (3 * (N * N)) v := by
  have rhs : (∃ u v, Allowed (3 * (N * N)) (4 * N) (colorLit N mem) u v ∧
      a = codeOf (3 * (N * N)) u ∧ b = codeOf (3 * (N * N)) v) ↔ ∃ e ∈ parts, ∃ i j,
        Available (3 * (N * N)) (4 * N) (colorLit N mem) e.1 i j ∧
          (a, b) = linkCode (3 * (N * N)) i j e.2 := by
    constructor
    · rintro ⟨u, v, ⟨e, he, i, j, hav, heq⟩, rfl, rfl⟩
      refine ⟨e, he, i, j, hav, ?_⟩
      simp only [shiftLink, Prod.mk.injEq] at heq
      simp [linkCode, heq.1, heq.2]
    · rintro ⟨e, he, i, j, hav, heq⟩
      simp only [linkCode, Prod.mk.injEq] at heq
      exact ⟨_, _, ⟨e, he, i, j, hav, rfl⟩, heq⟩
  rw [rhs]
  simp only [gridLinks, List.mem_append, List.mem_flatMap, List.mem_range, baseLinks, litLinks,
    mem_ite_singleton]
  constructor
  · rintro (⟨j, -, i, -, e, he, hb, hx⟩ | ⟨u, hu, w, hw, v, hv, ⟨c, d, h⟩, ht, hl, hx⟩)
    · exact ⟨e, he, i, j, (available_iff _ _ _).mpr (Or.inl hb), hx⟩
    · obtain ⟨hc, hd⟩ := mem_litChoices.mp ht
      simp only at hc hd
      refine ⟨_, literal_mem h (decide (d % 2 = 1)), 3 * (N * u + w) + c, 4 * v + d,
        (available_iff _ _ _).mpr (Or.inr ⟨h, _, rfl, cell_lt hu hw hc, by omega,
          ⟨u, hu, w, hw, c, hc, v, hv, d, hd, rfl, rfl, hl⟩, ?_⟩), hx⟩
      rw [show (4 * v + d) % 2 = d % 2 by omega]
  · rintro ⟨e, he, i, j, hav, hx⟩
    rcases (available_iff _ _ _).mp hav with hb | ⟨h, s, hp, -, -,
        ⟨u, hu, w, hw, c, hc, v, hv, d, hd, rfl, rfl, ht⟩, rfl⟩
    · left
      have h1 := hb
      simp only [baseTest, Bool.and_eq_true, Zone.test_iff] at h1
      exact ⟨j, by have := Zone.le_of_holds h1.1.2; omega, i,
        by have := Zone.le_of_holds h1.1.1; omega, e, he, hb, hx⟩
    · right
      refine ⟨u, hu, w, hw, v, hv, (c, d, h), mem_litChoices.mpr ⟨hc, hd⟩, ht, ?_⟩
      rw [hx, literal_eq e he h _ hp, show (4 * v + d) % 2 = d % 2 by omega]

/-! ### The instance -/

/-- The coordinates of vertex `v` in a grid with `K + 1` columns of stars, each encoded as a pair
`(n, 0)`. -/
def coordOf (K v : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := (((pos (nodeOf K v)).1, 0), ((pos (nodeOf K v)).2, 0))

/-- The instance on the stars in columns `0, …, K` and rows `0, …, R`, listing each in-range
nonloop edge of `l` once, smaller vertex first. -/
def gridInstance (K R : ℕ) (l : List (ℕ × ℕ)) : ConstrainedTriangulationInstance :=
  (8 * ((K + 1) * (R + 1)),
    (List.range (8 * ((K + 1) * (R + 1))) ×ˢ List.range (8 * ((K + 1) * (R + 1)))).filter
      (fun e => decide (e.1 < e.2) && (decide (e ∈ l) || decide ((e.2, e.1) ∈ l))),
    (List.range (8 * ((K + 1) * (R + 1)))).map (coordOf K))

private theorem coord_gridInstance (K R : ℕ) (l : List (ℕ × ℕ)) (v : Fin (gridInstance K R l).1) :
    coord (gridInstance K R l) v = (((pos (nodeOf K v)).1 : ℤ), ((pos (nodeOf K v)).2 : ℤ)) := by
  have hv : (v : ℕ) < 8 * ((K + 1) * (R + 1)) := v.2
  simp [coord, gridInstance, coordOf, List.getD_eq_getElem?_getD, hv]

/-- For any grid dimensions and any list of vertex pairs, `gridInstance` is well formed. -/
theorem wellFormed_gridInstance (K R : ℕ) (l : List (ℕ × ℕ)) :
    WellFormed (gridInstance K R l) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, fun ⟨a, b⟩ he => ?_⟩,
    by simp [gridInstance], fun v w h => ?_⟩
  · simp only [gridInstance, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at he ⊢
    refine ⟨he.1.1, he.1.2, by omega, ?_⟩
    intro h
    omega
  · rw [coord_gridInstance, coord_gridInstance, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj] at h
    exact Fin.ext (nodeOf_injective K (pos_injective (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Prod.ext h.1 h.2)))

/-- If `l` consists exactly of the coded endpoint pairs of the allowed oriented edges,
`gridInstance K R l` realizes the grid with literals `lit`. -/
theorem realizes_gridInstance {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop} {l : List (ℕ × ℕ)}
    (hl : ∀ a b, (a, b) ∈ l ↔ ∃ u v, Allowed K R lit u v ∧ a = codeOf K u ∧ b = codeOf K v) :
    Realizes K R lit (gridInstance K R l) where
  size := rfl
  point_eq v := by
    simp only [point, coord_gridInstance, toPlane, Int.cast_natCast]
  adj_iff v w := by
    have key (a b : ℕ) : (a, b) ∈ l ↔ Allowed K R lit (nodeOf K a) (nodeOf K b) := by
      rw [hl]
      constructor
      · rintro ⟨u, u', h, rfl, rfl⟩
        obtain ⟨hu, hu', -⟩ := h.inGrid
        rwa [nodeOf_codeOf hu.1 hu.2.2, nodeOf_codeOf hu'.1 hu'.2.2]
      · intro h
        exact ⟨_, _, h, (codeOf_nodeOf K a).symm, (codeOf_nodeOf K b).symm⟩
    have hv : (v : ℕ) < 8 * ((K + 1) * (R + 1)) := v.2
    have hw : (w : ℕ) < 8 * ((K + 1) * (R + 1)) := w.2
    have hne : v ≠ w ↔ (v : ℕ) ≠ w := Fin.val_ne_iff.symm
    rw [Graph, edgeGraph, SimpleGraph.fromRel_adj, hne]
    simp only [gridInstance, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, hv, hw, key, true_and]
    constructor
    · rintro ⟨h, (⟨-, h1⟩ | ⟨-, h1⟩)⟩
      · exact ⟨h, h1⟩
      · exact ⟨h, h1.symm⟩
    · rintro ⟨h, h1⟩
      refine ⟨h, ?_⟩
      rcases Nat.lt_or_gt_of_ne h with h2 | h2
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1.symm⟩

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
