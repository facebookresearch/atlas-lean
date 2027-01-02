/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Pattern
import Mathlib.Tactic.Ring

/-!
# The point set and the edges of a grid of cells

`Allowed K R lit` is the edge relation on the stars of the lattice points with columns `0, …, K` and
rows `0, …, R`: every edge of the pattern in its place, where the lowest ports only have the value
`false`, the highest ports only have the value `true`, and the diagonals reserved for literals are
present when `lit` says so. `Realizes K R lit i` says that an instance consists of these points and
edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-- The vertex with number `v` when there are columns `0, …, K`. -/
def nodeOf (K v : ℕ) : Node := (v / 8 % (K + 1), v / 8 / (K + 1), v % 8)

/-- The vertex number in a grid with `K + 1` columns of stars, ordered by row, column and star
index. -/
def codeOf (K : ℕ) (u : Node) : ℕ := 8 * ((K + 1) * u.2.1 + u.1) + u.2.2

/-- The node has column at most `K`, row at most `R` and star index below `8`. -/
def InGrid (K R : ℕ) (u : Node) : Prop := u.1 ≤ K ∧ u.2.1 ≤ R ∧ u.2.2 < 8

/-- Part `p` at `(i, j)` must meet both zone conditions. A vertical port value must be `false` at
the bottom and `true` at the top; a literal `(h, s)` requires `lit i j h` and `s` equal to the
parity bit of `j`. -/
def Available (K R : ℕ) (lit : ℕ → ℕ → Bool → Prop) (p : Part) (i j : ℕ) : Prop :=
  p.column.Holds K i ∧ p.row.Holds R j ∧
    match p with
    | .along b => (j = 0 → b = false) ∧ (j = R → b = true)
    | .literal h s => lit i j h ∧ s = decide (j % 2 = 1)
    | _ => True

/-- An oriented grid edge from `u` to `v` is a translate of an available pattern edge. -/
def Allowed (K R : ℕ) (lit : ℕ → ℕ → Bool → Prop) (u v : Node) : Prop :=
  ∃ e ∈ parts, ∃ i j, Available K R lit e.1 i j ∧ (u, v) = shiftLink i j e.2

/-- The instance `i` has the vertex count, positions and undirected adjacency of the grid with
columns `0, …, K`, rows `0, …, R` and literals `lit`. -/
structure Realizes (K R : ℕ) (lit : ℕ → ℕ → Bool → Prop)
    (i : ConstrainedTriangulationInstance) : Prop where
  /-- The vertex count is eight times the number of lattice points. -/
  size : i.1 = 8 * ((K + 1) * (R + 1))
  /-- Each vertex lies at the grid position of its decoded node. -/
  point_eq : ∀ v : Fin i.1, point i v = toPlane (pos (nodeOf K v))
  /-- Adjacency means distinct vertices whose nodes are allowed in at least one orientation. -/
  adj_iff : ∀ v w : Fin i.1, (Graph i).Adj v w ↔ v ≠ w ∧
    (Allowed K R lit (nodeOf K v) (nodeOf K w) ∨ Allowed K R lit (nodeOf K w) (nodeOf K v))

/-- Decoding a vertex number and encoding the resulting node returns the original number. -/
theorem codeOf_nodeOf (K v : ℕ) : codeOf K (nodeOf K v) = v := by
  simp only [codeOf, nodeOf, Nat.div_add_mod]

/-- Decoding the number of a node recovers it if its column is at most `K` and its star index is
below `8`. -/
theorem nodeOf_codeOf {K : ℕ} {u : Node} (h1 : u.1 ≤ K) (h2 : u.2.2 < 8) :
    nodeOf K (codeOf K u) = u := by
  have h3 : (8 * ((K + 1) * u.2.1 + u.1) + u.2.2) / 8 = (K + 1) * u.2.1 + u.1 := by omega
  have h4 : (8 * ((K + 1) * u.2.1 + u.1) + u.2.2) % 8 = u.2.2 := by omega
  simp only [nodeOf, codeOf, h3, h4, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h1),
    Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt (Nat.lt_succ_of_le h1), add_zero]

/-- The number of a node in the grid is less than the number of grid vertices. -/
theorem codeOf_lt {K R : ℕ} {u : Node} (h : InGrid K R u) :
    codeOf K u < 8 * ((K + 1) * (R + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (K + 1) * (u.2.1 + 1) ≤ (K + 1) * (R + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at h4
  unfold codeOf
  omega

/-- Every number below the vertex count decodes to a node in the grid. -/
theorem inGrid_nodeOf {K R v : ℕ} (h : v < 8 * ((K + 1) * (R + 1))) : InGrid K R (nodeOf K v) := by
  have h1 : v / 8 < (K + 1) * (R + 1) := by omega
  exact ⟨Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos K)),
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1), Nat.mod_lt _ (by omega)⟩

/-- For a fixed grid width, distinct vertex numbers decode to distinct nodes. -/
theorem nodeOf_injective (K : ℕ) : Function.Injective (nodeOf K) := fun v w h => by
  rw [← codeOf_nodeOf K v, h, codeOf_nodeOf]

/-! ### Translations -/

/-- Shifting by `i` columns and `j` rows translates the position by `(8 * i, 8 * j)`. -/
theorem pos_shift (i j : ℕ) (u : Node) : pos (shift i j u) = pos u + (8 * i, 8 * j) := by
  ext <;> simp [pos, shift] <;> ring

/-- Every horizontal offset in a star is at most `6`. -/
theorem offX_le (p : ℕ) : offX p ≤ 6 := by unfold offX; split <;> omega

/-- Every vertical offset in a star is at most `6`. -/
theorem offY_le (p : ℕ) : offY p ≤ 6 := by unfold offY; split <;> omega

/-- The separation test for two translated edges is unchanged when their base points move to
`(1, 1)` and `(a, b)` with the same relative displacement. -/
theorem linksApart_shift {i j i' j' a b : ℕ} (hi : i' + 1 = i + a) (hj : j' + 1 = j + b)
    (e e' : Link) : linksApart (shiftLink i j e) (shiftLink i' j' e') =
      linksApart (shiftLink 1 1 e) (shiftLink a b e') := by
  have h1 (u : Node) : pos (shift i j u) + (8, 8) = pos (shift 1 1 u) + (8 * i, 8 * j) := by
    rw [pos_shift, pos_shift]; ext <;> simp <;> ring
  have h2 (u : Node) : pos (shift i' j' u) + (8, 8) = pos (shift a b u) + (8 * i, 8 * j) := by
    rw [pos_shift, pos_shift]; ext <;> simp <;> omega
  unfold linksApart shiftLink
  rw [← apart_add _ _ _ _ (8, 8), h1, h1, h2, h2, apart_add]

/-- The orientation test for two nodes based at `(i, j)` and a third based at `(i′, j′)` is
unchanged when the bases move to `(1, 1)` and `(a, b)` with the same relative displacement. -/
theorem left_shift {i j i' j' a b : ℕ} (hi : i' + 1 = i + a) (hj : j' + 1 = j + b)
    (u v w : Node) : left (pos (shift i j u)) (pos (shift i j v)) (pos (shift i' j' w)) =
      left (pos (shift 1 1 u)) (pos (shift 1 1 v)) (pos (shift a b w)) := by
  have h1 (u : Node) : pos (shift i j u) + (8, 8) = pos (shift 1 1 u) + (8 * i, 8 * j) := by
    rw [pos_shift, pos_shift]; ext <;> simp <;> ring
  have h2 (u : Node) : pos (shift i' j' u) + (8, 8) = pos (shift a b u) + (8 * i, 8 * j) := by
    rw [pos_shift, pos_shift]; ext <;> simp <;> omega
  rw [← left_add _ _ _ (8, 8), h1, h1, h2, left_add]

/-- Translating both edges by the same number of columns and rows preserves the crossing test. -/
theorem crosses_shift (i j : ℕ) (u v u' v' : Node) :
    crosses (pos (shift i j u)) (pos (shift i j v)) (pos (shift i j u')) (pos (shift i j v')) =
      crosses (pos u) (pos v) (pos u') (pos v') := by
  simp only [pos_shift, crosses_add]

/-- For `K > 0`, zones that clash at offset `a` cannot both hold at indices with `i′ + 1 = i + a`
in `0, …, K`. -/
theorem Zone.false_of_clash {K i i' a : ℕ} {r r' : Zone} (h : Zone.clash a r r' = true)
    (hr : r.Holds K i) (hr' : r'.Holds K i') (hi : i' + 1 = i + a) (hK : 0 < K) : False := by
  rcases a with _ | _ | _ | a <;> cases r <;> cases r' <;>
    simp only [Zone.clash, Bool.false_eq_true] at h <;> simp only [Zone.Holds] at hr hr' <;> omega

/-- Both endpoints of every pattern edge have column and row at most `1` and star index below
`8`. -/
theorem parts_bound : ∀ e ∈ parts, (e.2.1.1 ≤ 1 ∧ e.2.1.2.1 ≤ 1 ∧ e.2.1.2.2 < 8) ∧
    e.2.2.1 ≤ 1 ∧ e.2.2.2.1 ≤ 1 ∧ e.2.2.2.2 < 8 := by decide +kernel

/-- For edges whose endpoint columns and rows are at most `1`, the separation test succeeds if the
translation amounts differ by at least two columns or at least two rows. -/
theorem linksApart_of_far {i j i' j' : ℕ} {e e' : Link}
    (he : (e.1.1 ≤ 1 ∧ e.1.2.1 ≤ 1) ∧ e.2.1 ≤ 1 ∧ e.2.2.1 ≤ 1)
    (he' : (e'.1.1 ≤ 1 ∧ e'.1.2.1 ≤ 1) ∧ e'.2.1 ≤ 1 ∧ e'.2.2.1 ≤ 1)
    (h : i + 2 ≤ i' ∨ i' + 2 ≤ i ∨ j + 2 ≤ j' ∨ j' + 2 ≤ j) :
    linksApart (shiftLink i j e) (shiftLink i' j' e') = true := by
  have hb : boxed (pos (shift i j e.1)) (pos (shift i j e.2)) (pos (shift i' j' e'.1))
      (pos (shift i' j' e'.2)) = true := by
    have x1 := offX_le e.1.2.2
    have x2 := offX_le e.2.2.2
    have x3 := offX_le e'.1.2.2
    have x4 := offX_le e'.2.2.2
    have y1 := offY_le e.1.2.2
    have y2 := offY_le e.2.2.2
    have y3 := offY_le e'.1.2.2
    have y4 := offY_le e'.2.2.2
    simp only [boxed, Bool.or_eq_true, decide_eq_true_eq]
    simp only [pos, shift]
    omega
  unfold linksApart apart shiftLink
  rw [hb]
  simp only [Bool.true_or]

/-- Nodes with star indices below `8` and equal positions are equal. -/
theorem pos_injective {u v : Node} (hu : u.2.2 < 8) (hv : v.2.2 < 8) (h : pos u = pos v) :
    u = v := by
  have key : ∀ p < 8, ∀ q < 8, offX p = offX q → offY p = offY q → p = q := by decide
  have h1 := offX_le u.2.2
  have h2 := offX_le v.2.2
  have h3 := offY_le u.2.2
  have h4 := offY_le v.2.2
  simp only [pos, Prod.ext_iff] at h
  have := key _ hu _ hv (by omega) (by omega)
  exact Prod.ext (by omega) (Prod.ext (by omega) this)

/-! ### Graphs on the grid -/

private theorem parts_ends : ∀ e ∈ parts,
    ((e.2.1.1 = 0 ∨ e.1.column = .below) ∧ (e.2.1.2.1 = 0 ∨ e.1.row = .below)) ∧
      ((e.2.2.1 = 0 ∨ e.1.column = .below) ∧ (e.2.2.2.1 = 0 ∨ e.1.row = .below)) ∧
        e.2.1 ≠ e.2.2 := by decide +kernel

/-- The ends of an allowed edge are different vertices of the grid. -/
theorem Allowed.inGrid {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop} {u v : Node}
    (h : Allowed K R lit u v) : InGrid K R u ∧ InGrid K R v ∧ u ≠ v := by
  obtain ⟨e, he, i, j, ⟨hc, hr, -⟩, heq⟩ := h
  obtain ⟨⟨b1, b2, b3⟩, b4, b5, b6⟩ := parts_bound e he
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩ := parts_ends e he
  have le {n k : ℕ} {z : Zone} (hz : z.Holds n k) : k ≤ n := by
    cases z <;> simp only [Zone.Holds] at hz <;> omega
  have bound {n k d : ℕ} {z : Zone} (hz : z.Holds n k) (h0 : d ≤ 1) (hd : d = 0 ∨ z = .below) :
      d + k ≤ n := by
    rcases hd with hd | rfl
    · have := le hz; omega
    · have : k < n := hz; omega
  simp only [shiftLink, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  refine ⟨⟨bound hc b1 c1, bound hr b2 c2, b3⟩, ⟨bound hc b4 c3, bound hr b5 c4, b6⟩,
    fun e' => c5 ?_⟩
  simp only [shift, Prod.ext_iff] at e' ⊢
  omega

/-- For an instance realizing the grid, `SegmentsMeetAtEndpoints` for a graph `T` is equivalent to
`MeetsAtEnds` at the grid positions of each pair of distinct edges of `T`. -/
theorem Realizes.meets_iff {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop}
    {i : ConstrainedTriangulationInstance} (h : Realizes K R lit i) (T : SimpleGraph (Fin i.1)) :
    SegmentsMeetAtEndpoints i T ↔ ∀ ⦃v w x y⦄, T.Adj v w → T.Adj x y → s(v, w) ≠ s(x, y) →
      MeetsAtEnds (pos (nodeOf K v)) (pos (nodeOf K w)) (pos (nodeOf K x)) (pos (nodeOf K y)) := by
  simp only [SegmentsMeetAtEndpoints, MeetsAtEnds, h.point_eq]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
