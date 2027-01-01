/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to EDGE PARTITION INTO TRIANGLES

The reduction starts from the graph on `N` vertices, with edges `e₁, …, e_m`, that the reduction of
SAT to GRAPH COLORING writes. It builds a target graph whose edges can be partitioned into
triangles exactly when that source graph is 3-colorable.

A vertex of the target graph has four coordinates: a source vertex `v < N`, a color `c < 3`, a level
`l ≤ m + 1` and a label `s < 3`. Vertices with equal labels are never joined, so every triangle has
one vertex of each label. Vertices with different labels are joined in the following cases.

* For fixed `v` and `c`, the levels from `1` on form a *strand*: vertices on equal or consecutive
  levels are joined. So each level is a triangle, and two consecutive levels form an octahedron.
* At level `0`, all vertices with the same `v` are joined. They form a complete tripartite graph
  with parts of size three. The strand of color `c` ends there in the triangle whose vertices with
  the labels `0, 1, 2` have the colors `⌊c / 2⌋, c, c`: with level `1` it forms an octahedron.
* For the edge `e_p` with endpoints `v` and `w` and each color `c`, the triangle with the vertices
  `(v, c, p + 1, 0)`, `(v, c, p, 1)` and `(v, c, p, 2)` and the same triangle for `w` form an
  octahedron.

**A partition gives a coloring** (`exists_coloring`). Say that a strand is *covered downwards* at a
level if the three edges of that level lie in triangles whose third vertices are on lower levels.
This passes from each level to the next one, and then the two edges at `(v, c, p + 1, 0)` of the
triangle of `e_p` also lie in triangles of the strand (`low_succ`). So it cannot happen for the same
color at both endpoints of `e_p`: the edge from `(v, c, p, 1)` to `(w, c, p, 2)` would have no
triangle left. It does happen at level `1` for some color of each `v` (`exists_low`): otherwise the
triangles at level `0` of the three strands of `v` are covered from level `1`, and the edge from
`(v, 0, 0, 0)` to `(v, 2, 0, 1)` has no triangle left.

**A coloring gives a partition** (`completes_third`). If `v` has the color `k`, the strand of color
`k` is covered downwards at all its levels. The two other strands are covered upwards: the edges of
each level lie in triangles whose third vertices are one level higher, except that the last level is
itself a triangle of the partition. At level `0` there remains a Latin square of order three without
the triangles of these two strands. The octahedron of `e_p` and `c` covers one of its two triangles,
on the side of an endpoint whose color is not `c`.

A partition is handled as the function that sends each edge to the third vertex of its triangle
(`Completes`, `feasible_iff`). The instance lists the edges from the smaller to the larger label,
as pairs of vertex numbers. It is computed in polynomial time (`polyTriangleInstance`).

The construction is derived here. For the source of the NP-completeness of the problem see
`CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

/-! ### Partitions as completions of edges -/

/-- `τ` completes the edges of the graph `A` to triangles: it sends each edge to a vertex joined to
both endpoints, and it sends each edge of the triangle obtained to the third vertex. -/
private def Completes {X : Type} (A : X → X → Prop) (τ : X → X → X) : Prop :=
  ∀ x y, A x y → A x (τ x y) ∧ τ y x = τ x y ∧ τ x (τ x y) = y

private theorem feasible_iff {i : EdgePartitionIntoTrianglesInstance} :
    EdgePartitionIntoTrianglesFeasible i ↔ ∃ τ, Completes (Graph i).Adj τ := by
  classical
  constructor
  · rintro ⟨T, hT, hcov⟩
    -- The third vertex of the triangle that covers an edge.
    have key : ∀ x y, ∃ z, (Graph i).Adj x y →
        ({x, y, z} : Finset (Fin i.1)) ∈ T ∧ (Graph i).Adj x z ∧ (Graph i).Adj y z := by
      intro x y
      by_cases h : (Graph i).Adj x y
      · obtain ⟨t, ⟨ht, hx, hy⟩, -⟩ := hcov x y h
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp (hT t ht)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hs : ∀ p q r : Fin i.1, (Graph i).Adj p r → (Graph i).Adj q r →
            ({p, q, r} : Finset (Fin i.1)) = {a, b, c} → ∃ z, (Graph i).Adj p q →
              ({p, q, z} : Finset (Fin i.1)) ∈ T ∧ (Graph i).Adj p z ∧ (Graph i).Adj q z :=
          fun p q r h₁ h₂ he => ⟨r, fun _ => ⟨he ▸ ht, h₁, h₂⟩⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | exact absurd h (SimpleGraph.irrefl _)
          | exact hs _ _ c hac hbc rfl
          | exact hs _ _ c hbc hac (by ext; simp; tauto)
          | exact hs _ _ b hab hbc.symm (by ext; simp; tauto)
          | exact hs _ _ b hbc.symm hab (by ext; simp; tauto)
          | exact hs _ _ a hab.symm hac.symm (by ext; simp; tauto)
          | exact hs _ _ a hac.symm hab.symm (by ext; simp; tauto)
      · exact ⟨x, fun h' => absurd h' h⟩
    choose τ hτ using key
    refine ⟨τ, fun x y h => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hτ x y h
    obtain ⟨h₁', h₂', h₃'⟩ := hτ y x h.symm
    obtain ⟨h₄, h₅, h₆⟩ := hτ x (τ x y) h₂
    have e₁ : ({y, x, τ y x} : Finset (Fin i.1)) = {x, y, τ x y} :=
      (hcov x y h).unique ⟨h₁', by simp, by simp⟩ ⟨h₁, by simp, by simp⟩
    have e₂ : ({x, τ x y, τ x (τ x y)} : Finset (Fin i.1)) = {x, y, τ x y} :=
      (hcov x (τ x y) h₂).unique ⟨h₄, by simp, by simp⟩ ⟨h₁, by simp, by simp⟩
    refine ⟨h₂, ?_, ?_⟩
    · have := e₁ ▸ (show τ y x ∈ ({y, x, τ y x} : Finset (Fin i.1)) by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact absurd h' h₃'.ne'
      · exact absurd h' h₂'.ne'
      · exact h'
    · have := e₂ ▸ (show τ x (τ x y) ∈ ({x, τ x y, τ x (τ x y)} : Finset (Fin i.1)) by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact absurd h' h₅.ne'
      · exact h'
      · exact absurd h' h₆.ne'
  · rintro ⟨τ, hτ⟩
    refine ⟨Finset.univ.filter fun t => ∃ x y, (Graph i).Adj x y ∧ t = {x, y, τ x y},
      fun t ht => ?_, fun u v huv => ?_⟩
    · obtain ⟨x, y, h, rfl⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨h₁, h₂, -⟩ := hτ x y h
      exact SimpleGraph.is3Clique_iff.mpr ⟨x, y, τ x y, h, h₁, h₂ ▸ (hτ y x h.symm).1, rfl⟩
    · refine ⟨{u, v, τ u v}, ⟨by simpa using ⟨u, v, huv, rfl⟩, by simp, by simp⟩, ?_⟩
      rintro t ⟨ht, hu, hv⟩
      obtain ⟨x, y, h, rfl⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨h₁, h₂, h₃⟩ := hτ x y h
      obtain ⟨h₄, -, h₆⟩ := hτ y x h.symm
      rw [h₂] at h₄ h₆
      have h₇ := (hτ x _ h₁).2.1
      have h₈ := (hτ y _ h₄).2.1
      rw [h₃] at h₇
      rw [h₆] at h₈
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact absurd huv (SimpleGraph.irrefl _)
        | rfl
        | (simp only [h₂, h₃, h₆, h₇, h₈]; ext; simp; tauto)

/-! ### The target graph -/

/-- The other endpoint of the edge number `p` of `E`, counted from `1`, when `v` is on that edge,
and `v` otherwise. -/
private def mate (E : List (ℕ × ℕ)) (p v : ℕ) : ℕ :=
  let e := ((0, 0) :: E).getD p (0, 0)
  if v = e.1 then e.2 else if v = e.2 then e.1 else v

private theorem mate_zero (E : List (ℕ × ℕ)) (v : ℕ) : mate E 0 v = v := by
  simp only [mate, List.getD_cons_zero]
  split_ifs <;> simp_all

private theorem mate_mate (E : List (ℕ × ℕ)) (p v : ℕ) : mate E p (mate E p v) = v := by
  simp only [mate]
  split_ifs <;> simp_all

private theorem mate_ne {E : List (ℕ × ℕ)} {p v : ℕ} (h : mate E p v ≠ v) :
    p ≠ 0 ∧ p ≤ E.length ∧ ((v, mate E p v) ∈ E ∨ (mate E p v, v) ∈ E) := by
  rcases p with - | p
  · exact absurd (mate_zero E v) h
  · refine ⟨p.succ_ne_zero, ?_⟩
    by_cases hp : p < E.length
    · have hg : ((0, 0) :: E).getD (p + 1) (0, 0) = E[p] := by
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hp]
      refine ⟨hp, ?_⟩
      simp only [mate, hg] at h ⊢
      split_ifs at h ⊢ with h₁ h₂
      · exact Or.inl (h₁ ▸ List.getElem_mem hp)
      · exact Or.inr (h₂ ▸ List.getElem_mem hp)
      · exact absurd rfl h
    · have hg : ((0, 0) :: E).getD (p + 1) (0, 0) = (0, 0) := by
        rw [List.getD_cons_succ, List.getD_eq_default _ _ (by omega)]
      simp only [mate, hg] at h
      split_ifs at h <;> simp_all

private theorem exists_mate {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    ∃ p, mate E p e.1 = e.2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨p + 1, ?_⟩
  simp only [mate, List.getD_cons_succ, List.getD_eq_getElem _ _ hp, ite_true]

private theorem lt_of_mate_ne {N : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) {p v : ℕ} (h : mate E p v ≠ v) :
    v < N ∧ mate E p v < N :=
  (mate_ne h).2.2.elim (fun h => ⟨(hE _ h).1, (hE _ h).2.1⟩) fun h => ⟨(hE _ h).2.1, (hE _ h).1⟩

/-- A vertex of the target graph: the source vertex `v`, the color `c`, the level `l` and the
label `s`. -/
@[ext] private structure Vtx where
  v : ℕ
  c : ℕ
  l : ℕ
  s : ℕ

-- `N` is the number of vertices of the source graph and `E` its edge list.
variable {N : ℕ} {E : List (ℕ × ℕ)}

/-- The coordinates that occur, for `N` source vertices and `m` source edges. -/
private def InRange (N m : ℕ) (x : Vtx) : Prop := x.v < N ∧ x.c < 3 ∧ x.l < m + 2 ∧ x.s < 3

/-- The color coordinate at label `s` of the triangle at level `0` of the strand of color `c`. -/
private def twist (s c : ℕ) : ℕ := if s = 0 then c / 2 else c

/-- `x` is on the triangle at level `0` of the strand of `y`, and `y` is at level `1`. -/
private def Meets (x y : Vtx) : Prop := x.l = 0 ∧ y.l = 1 ∧ x.c = twist x.s y.c

/-- The edges between two vertices with the same `v` and different labels. -/
private def Inside (x y : Vtx) : Prop :=
  x.l = 0 ∧ y.l = 0 ∨ Meets x y ∨ Meets y x ∨
    1 ≤ x.l ∧ 1 ≤ y.l ∧ x.c = y.c ∧ x.l ≤ y.l + 1 ∧ y.l ≤ x.l + 1

/-- The edges of the target graph. The last case is the octahedron of a source edge: its vertices
have level `p + 1` for label `0` and `p` for the labels `1` and `2`. -/
private def Adj (N : ℕ) (E : List (ℕ × ℕ)) (x y : Vtx) : Prop :=
  InRange N E.length x ∧ InRange N E.length y ∧ x.s ≠ y.s ∧
    (x.v = y.v ∧ Inside x y ∨
      x.v ≠ y.v ∧ x.c = y.c ∧ x.l + (1 - y.s) = y.l + (1 - x.s) ∧
        mate E (x.l - (1 - x.s)) x.v = y.v)

private theorem Adj.symm {x y : Vtx} (h : Adj N E x y) : Adj N E y x := by
  obtain ⟨hx, hy, hs, ⟨hv, h⟩ | ⟨h₁, h₂, h₃, h₄⟩⟩ := h
  · refine ⟨hy, hx, hs.symm, Or.inl ⟨hv.symm, ?_⟩⟩
    rcases h with h | h | h | ⟨h₁, h₂, h₃, h₄, h₅⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨h₂, h₁, h₃.symm, h₅, h₄⟩))
  · refine ⟨hy, hx, hs.symm, Or.inr ⟨h₁.symm, h₂.symm, h₃.symm, ?_⟩⟩
    rw [show y.l - (1 - y.s) = x.l - (1 - x.s) by omega, ← h₄, mate_mate]

/-! ### A partition gives a coloring -/

section Coloring

variable {τ : Vtx → Vtx → Vtx}

/-- `τ` sends each edge of the triangle `x y z` to its third vertex. -/
private def Tri (τ : Vtx → Vtx → Vtx) (x y z : Vtx) : Prop :=
  τ x y = z ∧ τ y x = z ∧ τ x z = y ∧ τ z x = y ∧ τ y z = x ∧ τ z y = x

private theorem Tri.swap {x y z : Vtx} (h : Tri τ x y z) : Tri τ y x z :=
  ⟨h.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

private theorem Tri.rot {x y z : Vtx} (h : Tri τ x y z) : Tri τ y z x :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.1, h.1, h.2.2.2.1, h.2.2.1⟩

private theorem Tri.eq {x y z z' : Vtx} (h : Tri τ x y z) (h' : Tri τ x y z') : z = z' :=
  h.1.symm.trans h'.1

private theorem exists_tri (hτ : Completes (Adj N E) τ) {x y : Vtx} (h : Adj N E x y) :
    ∃ z, Adj N E x z ∧ Adj N E y z ∧ Tri τ x y z := by
  obtain ⟨h₁, h₂, h₃⟩ := hτ x y h
  obtain ⟨h₄, -, h₆⟩ := hτ y x h.symm
  rw [h₂] at h₄ h₆
  refine ⟨τ x y, h₁, h₄, rfl, h₂, h₃, ?_, h₆, ?_⟩
  · rw [(hτ x _ h₁).2.1, h₃]
  · rw [(hτ y _ h₄).2.1, h₆]

/-- Each edge of level `l` of the strand of color `c` lies in a triangle whose third vertex is
below that level. -/
private def Low (τ : Vtx → Vtx → Vtx) (v c l : ℕ) : Prop :=
  (∃ z, Tri τ ⟨v, c, l, 0⟩ ⟨v, c, l, 1⟩ z ∧ z.l < l) ∧
    (∃ z, Tri τ ⟨v, c, l, 0⟩ ⟨v, c, l, 2⟩ z ∧ z.l < l) ∧
      ∃ z, Tri τ ⟨v, c, l, 1⟩ ⟨v, c, l, 2⟩ z ∧ z.l < l

/-- A strand that is covered downwards at level `l` is covered downwards at level `l + 1`. The last
two conclusions cover two edges of the triangle that the octahedron of the edge number `l` uses. -/
private theorem low_succ (hτ : Completes (Adj N E) τ) {v c l : ℕ} (hv : v < N) (hc : c < 3)
    (hl : 1 ≤ l) (hm : l ≤ E.length) (h : Low τ v c l) :
    Low τ v c (l + 1) ∧ Tri τ ⟨v, c, l, 1⟩ ⟨v, c, l + 1, 0⟩ ⟨v, c, l + 1, 2⟩ ∧
      Tri τ ⟨v, c, l, 2⟩ ⟨v, c, l + 1, 0⟩ ⟨v, c, l + 1, 1⟩ := by
  -- On an edge from level `l` to a vertex of level `l + 1` whose label is not `0`, the third vertex
  -- is on one of these two levels.
  have cross : ∀ s s' r, s < 3 → s' < 3 → s ≠ s' → s' ≠ 0 → r = 3 - s - s' →
      Tri τ ⟨v, c, l, s⟩ ⟨v, c, l + 1, s'⟩ ⟨v, c, l, r⟩ ∨
        Tri τ ⟨v, c, l, s⟩ ⟨v, c, l + 1, s'⟩ ⟨v, c, l + 1, r⟩ := by
    intro s s' r hs hs' hne h0 hr
    obtain ⟨⟨v', c', l', s''⟩, h₁, h₂, ht⟩ := exists_tri hτ
      (x := ⟨v, c, l, s⟩) (y := ⟨v, c, l + 1, s'⟩) (by
        unfold Adj InRange Inside
        dsimp only
        omega)
    have : (⟨v', c', l', s''⟩ : Vtx) = ⟨v, c, l, r⟩ ∨
        (⟨v', c', l', s''⟩ : Vtx) = ⟨v, c, l + 1, r⟩ := by
      simp only [Vtx.mk.injEq]
      unfold Adj InRange Inside Meets at h₁ h₂
      dsimp only at h₁ h₂
      omega
    exact this.elim (fun h => Or.inl (h ▸ ht)) fun h => Or.inr (h ▸ ht)
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, -⟩ := h
  rcases cross 0 1 2 (by omega) (by omega) (by omega) (by omega) rfl with h₁ | h₁
  · rw [hb.eq h₁.rot.rot.swap] at hb'
    exact absurd hb' (by simp)
  rcases cross 1 2 0 (by omega) (by omega) (by omega) (by omega) rfl with h₂ | h₂
  · rw [ha.eq h₂.rot.rot] at ha'
    exact absurd ha' (by simp)
  rcases cross 2 1 0 (by omega) (by omega) (by omega) (by omega) rfl with h₃ | h₃
  · rw [hb.eq h₃.rot.rot] at hb'
    exact absurd hb' (by simp)
  exact ⟨⟨⟨_, h₃.rot.swap, Nat.lt_succ_self l⟩, ⟨_, h₂.rot.swap, Nat.lt_succ_self l⟩,
    ⟨_, h₁.rot, Nat.lt_succ_self l⟩⟩, h₂.rot.rot.swap, h₃.rot.rot.swap⟩

/-- Some strand of each source vertex is covered downwards at level `1`. -/
private theorem exists_low (hτ : Completes (Adj N E) τ) {v : ℕ} (hv : v < N) :
    ∃ c < 3, Low τ v c 1 := by
  by_contra! hcon
  -- The third vertex on an edge between the levels `0` and `1` is on one of these levels.
  have cross : ∀ c s s' r, c < 3 → s < 3 → s' < 3 → s ≠ s' → r = 3 - s - s' →
      Tri τ ⟨v, twist s c, 0, s⟩ ⟨v, c, 1, s'⟩ ⟨v, twist r c, 0, r⟩ ∨
        Tri τ ⟨v, twist s c, 0, s⟩ ⟨v, c, 1, s'⟩ ⟨v, c, 1, r⟩ := by
    intro c s s' r hc hs hs' hne hr
    have hts : twist s c < 3 := by unfold twist; split_ifs <;> omega
    obtain ⟨⟨v', c', l', s''⟩, h₁, h₂, ht⟩ := exists_tri hτ
      (x := ⟨v, twist s c, 0, s⟩) (y := ⟨v, c, 1, s'⟩) (by
        unfold Adj InRange Inside Meets
        dsimp only
        omega)
    have : (⟨v', c', l', s''⟩ : Vtx) = ⟨v, twist r c, 0, r⟩ ∨
        (⟨v', c', l', s''⟩ : Vtx) = ⟨v, c, 1, r⟩ := by
      simp only [Vtx.mk.injEq]
      unfold Adj InRange Inside Meets at h₁ h₂
      simp only [Nat.zero_sub, mate_zero, true_and, false_and, false_or, one_ne_zero, zero_ne_one]
        at h₁ h₂
      obtain rfl : s'' = r := by omega
      unfold twist at h₁ h₂ ⊢
      split_ifs at h₁ h₂ ⊢ <;> omega
    exact this.elim (fun h => Or.inl (h ▸ ht)) fun h => Or.inr (h ▸ ht)
  -- Otherwise the triangles at level `0` of the three strands are covered from level `1`.
  have high : ∀ c < 3, Tri τ ⟨v, c, 0, 1⟩ ⟨v, c, 0, 2⟩ ⟨v, c, 1, 0⟩ ∧
      Tri τ ⟨v, c / 2, 0, 0⟩ ⟨v, c, 0, 2⟩ ⟨v, c, 1, 1⟩ := by
    intro c hc
    rcases cross c 1 2 0 hc (by omega) (by omega) (by omega) rfl with h₁ | h₁
    · rcases cross c 1 0 2 hc (by omega) (by omega) (by omega) rfl with h₂ | h₂
      · rcases cross c 0 1 2 hc (by omega) (by omega) (by omega) rfl with h₃ | h₃
        · exact ⟨h₂.rot.rot.swap, h₃.rot.rot.swap⟩
        · exact absurd (h₁.rot.swap.eq h₃.rot.rot.swap) (by simp)
      · exact absurd (h₁.eq h₂.rot.rot.swap) (by simp)
    · exfalso
      rcases cross c 2 0 1 hc (by omega) (by omega) (by omega) rfl with h₂ | h₂
      · exact absurd (h₁.rot.rot.swap.eq h₂.rot.swap) (by simp)
      · rcases cross c 0 1 2 hc (by omega) (by omega) (by omega) rfl with h₃ | h₃
        · exact absurd (h₂.rot.rot.swap.eq h₃.rot.swap) (by simp)
        · exact hcon c hc ⟨⟨_, h₂.rot, Nat.zero_lt_one⟩, ⟨_, h₁.rot.swap, Nat.zero_lt_one⟩,
            ⟨_, h₃.rot, Nat.zero_lt_one⟩⟩
  -- Then an edge at level `0` has no triangle left.
  obtain ⟨⟨v', c', l', s'⟩, h₁, h₂, ht⟩ := exists_tri hτ
    (x := ⟨v, 2, 0, 1⟩) (y := ⟨v, 0, 0, 0⟩) (by unfold Adj InRange Inside; dsimp only; omega)
  have hz : v' = v ∧ l' = 0 ∧ s' = 2 ∧ (c' = 0 ∨ c' = 1 ∨ c' = 2) := by
    unfold Adj InRange Inside Meets twist at h₁ h₂
    simp only [Nat.zero_sub, mate_zero, true_and, false_and, one_ne_zero, zero_ne_one, ite_true,
      ite_false] at h₁ h₂
    omega
  obtain ⟨rfl, rfl, rfl, rfl | rfl | rfl⟩ := hz
  · exact absurd ((high 0 (by omega)).2.eq ht.rot) (by simp)
  · exact absurd ((high 1 (by omega)).2.eq ht.rot) (by simp)
  · exact absurd ((high 2 (by omega)).1.eq ht.rot.rot.swap) (by simp)

/-- **A partition gives a coloring.** The color of a vertex is that of a strand that is covered
downwards. -/
private theorem exists_coloring (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (hτ : Completes (Adj N E) τ) : ∃ κ, ColProper κ E := by
  have low : ∀ v, ∃ c < 3, v < N → ∀ l, 1 ≤ l → l ≤ E.length + 1 → Low τ v c l := by
    intro v
    by_cases hv : v < N
    · obtain ⟨c, hc, h⟩ := exists_low hτ hv
      refine ⟨c, hc, fun _ l hl => ?_⟩
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => h
      | succ l hl ih => exact fun hm => (low_succ hτ hv hc hl (by omega) (ih (by omega))).1
    · exact ⟨0, by omega, fun h => absurd h hv⟩
  choose κ hκ hlow using low
  refine ⟨fun v => ⟨κ v, hκ v⟩, fun ⟨v, w⟩ he heq => ?_⟩
  replace heq : κ v = κ w := Fin.mk.inj_iff.mp heq
  obtain ⟨hv, hw, hne⟩ := hE _ he
  obtain ⟨p, hp⟩ := exists_mate he
  dsimp only at hv hw hne hp
  obtain ⟨hp₀, hpE, -⟩ := mate_ne (show mate E p v ≠ v by rw [hp]; exact hne.symm)
  replace hp₀ := Nat.one_le_iff_ne_zero.mpr hp₀
  obtain ⟨-, h₁, -⟩ := low_succ hτ hv (hκ v) hp₀ hpE (hlow v hv p hp₀ (by omega))
  obtain ⟨-, -, h₂⟩ := low_succ hτ hw (hκ w) hp₀ hpE (hlow w hw p hp₀ (by omega))
  rw [← heq] at h₂
  -- The octahedron of the edge number `p` has an edge without a triangle.
  obtain ⟨⟨v', c', l', s'⟩, h₃, h₄, ht⟩ := exists_tri hτ
    (x := ⟨v, κ v, p, 1⟩) (y := ⟨w, κ v, p, 2⟩) (by
      have := hκ v
      refine ⟨?_, ?_, by simp, Or.inr ⟨hne, rfl, rfl, hp⟩⟩ <;>
        · unfold InRange; dsimp only; omega)
  have hz : (v' = v ∨ v' = w) ∧ c' = κ v ∧ l' = p + 1 ∧ s' = 0 := by
    unfold Adj InRange Inside Meets at h₃ h₄
    simp only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub, hp] at h₃ h₄
    omega
  obtain ⟨rfl | rfl, rfl, rfl, rfl⟩ := hz
  · exact absurd (h₁.eq ht.rot.rot.swap) (by simp)
  · exact absurd (h₂.eq ht.rot) (by simp)

end Coloring

/-! ### A coloring gives a partition -/

section Partition

variable {κ : ℕ → Fin 3}

/-- The vertex with label `s` at level `l` of the strand of color `c` of `v`. -/
private def strand (v c l s : ℕ) : Vtx := ⟨v, if l = 0 then twist s c else c, l, s⟩

private theorem strand_of_ne_zero {v c l s : ℕ} (h : l ≠ 0) : strand v c l s = ⟨v, c, l, s⟩ := by
  rw [strand, ite_eq_right h]

/-- The edge at level `0` between the color coordinates `i` and `j` at the labels `s` and `s'` is
on none of the triangles of the strands of the colors other than `k`. -/
private def Plain (k s i s' j : ℕ) : Prop := ∀ c < 3, c ≠ k → ¬ (i = twist s c ∧ j = twist s' c)

private instance instDecidablePlain (k s i s' j : ℕ) : Decidable (Plain k s i s' j) := by
  unfold Plain; infer_instance

private def weight (k s : ℕ) : ℕ := if k = 1 ∧ s = 0 ∨ k = 2 ∧ s = 2 then 2 else 1

/-- The color coordinate at the third label of the triangle on an edge at level `0`. For the
color `k`, these triangles are the solutions `(i₀, i₁, i₂)` of a linear equation modulo `3` with
the coefficients `weight k`. They form a Latin square of order three, which contains the triangles
of the strands of the two other colors and not that of `k`. -/
private def lat (k s i s' j : ℕ) : ℕ :=
  weight k (3 - s - s') * (2 * (weight k s * i + weight k s' * j) + if k = 0 then 2 else 0) % 3

private theorem lat_spec {k s s' i j : ℕ} (hk : k < 3) (hs : s < 3) (hs' : s' < 3) (hi : i < 3)
    (hj : j < 3) (hne : s ≠ s') (h : Plain k s i s' j) : lat k s i s' j < 3 ∧
      lat k s' j s i = lat k s i s' j ∧ lat k s i (3 - s - s') (lat k s i s' j) = j ∧
      Plain k s' j s i ∧ Plain k s i (3 - s - s') (lat k s i s' j) := by
  have key : ∀ k s s' i j : Fin 3, s ≠ s' → Plain k s i s' j → lat k s i s' j < 3 ∧
      lat k s' j s i = lat k s i s' j ∧ lat k s i (3 - s - s') (lat k s i s' j) = j ∧
      Plain k s' j s i ∧ Plain k s i (3 - s - s') (lat k s i s' j) := by decide
  exact key ⟨k, hk⟩ ⟨s, hs⟩ ⟨s', hs'⟩ ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hne (Fin.mk.inj_iff.mp e)) h

/-- The octahedron of the edge number `p` for the color `c` covers its triangle on the side of
`v`. If neither endpoint has the color `c`, this is the smaller endpoint. -/
private def Taken (E : List (ℕ × ℕ)) (κ : ℕ → Fin 3) (p v c : ℕ) : Prop :=
  (κ v : ℕ) ≠ c ∧ mate E p v ≠ v ∧ ((κ (mate E p v) : ℕ) = c ∨ v < mate E p v)

private instance instDecidableTaken (p v c : ℕ) : Decidable (Taken E κ p v c) := by
  unfold Taken; infer_instance

private theorem taken_mate (hκ : ColProper κ E) {p v c : ℕ} (h : mate E p v ≠ v) :
    Taken E κ p (mate E p v) c ↔ ¬ Taken E κ p v c := by
  have h₁ : (κ v : ℕ) ≠ κ (mate E p v) := Fin.val_ne_of_ne
    ((mate_ne h).2.2.elim (fun h => hκ _ h) fun h => (hκ _ h).symm)
  unfold Taken
  rw [mate_mate]
  constructor
  · rintro ⟨h₂, -, h₃⟩ ⟨h₄, -, h₅⟩
    rcases h₃ with h₃ | h₃
    · exact h₄ h₃
    · exact h₅.elim h₂ fun h₅ => lt_asymm h₃ h₅
  · intro h₂
    by_cases h₃ : (κ (mate E p v) : ℕ) = c
    · exact absurd ⟨fun h₄ => h₁ (h₄.trans h₃.symm), h, Or.inl h₃⟩ h₂
    · refine ⟨h₃, h.symm, ?_⟩
      by_contra! h₄
      exact h₂ ⟨h₄.1, h, Or.inr (by omega)⟩

/-- The third vertex on the edge of the strand of color `c` of `v` between level `l`, label `s` and
level `l'`, label `s'`. The strand is covered downwards if `v` has the color `c`. Otherwise it is
covered upwards, with the last level as a triangle, except that an edge of a triangle that the
octahedron of a source edge covers goes to the other side of that octahedron. -/
private def onStrand (E : List (ℕ × ℕ)) (κ : ℕ → Fin 3) (v c l l' s s' : ℕ) : Vtx :=
  if (κ v : ℕ) = c then strand v c (if l = l' then l - 1 else max l l') (3 - s - s')
  else if l - (1 - s) = l' - (1 - s') ∧ Taken E κ (l - (1 - s)) v c then
    ⟨mate E (l - (1 - s)) v, c, l - (1 - s) + (1 - (3 - s - s')), 3 - s - s'⟩
  else strand v c (if l ≠ l' then min l l' else if l = E.length + 1 then l else l + 1) (3 - s - s')

/-- The third vertex on each edge, for a proper coloring `κ`: on the octahedra of the source
edges, on the edges at level `0` that are on no strand covered upwards, and on the strands. -/
private def third (E : List (ℕ × ℕ)) (κ : ℕ → Fin 3) (x y : Vtx) : Vtx :=
  if x.v ≠ y.v then
    ⟨if Taken E κ (x.l - (1 - x.s)) x.v x.c then x.v else y.v, x.c,
      x.l - (1 - x.s) + (1 - (3 - x.s - y.s)), 3 - x.s - y.s⟩
  else if x.l = 0 ∧ y.l = 0 ∧ Plain (κ x.v) x.s x.c y.s y.c then
    ⟨x.v, lat (κ x.v) x.s x.c y.s y.c, 0, 3 - x.s - y.s⟩
  else onStrand E κ x.v (if x.l = 0 ∧ (y.l ≠ 0 ∨ x.s = 0) then y.c else x.c) x.l y.l x.s y.s

private theorem third_strand {v c l l' s s' : ℕ} (hc : c < 3) (hne : s ≠ s')
    (hl : l ≠ 0 ∨ l' ≠ 0 ∨ (κ v : ℕ) ≠ c) :
    third E κ (strand v c l s) (strand v c l' s') = onStrand E κ v c l l' s s' := by
  have h₁ : ¬ (l = 0 ∧ l' = 0 ∧ Plain (κ v) s (strand v c l s).c s' (strand v c l' s').c) := by
    rintro ⟨rfl, rfl, h⟩
    exact h c hc (by tauto) ⟨rfl, rfl⟩
  have h₂ : (if l = 0 ∧ (l' ≠ 0 ∨ s = 0) then (strand v c l' s').c else (strand v c l s).c) =
      c := by
    unfold strand twist
    split_ifs <;> first | rfl | omega
  exact (ite_eq_right fun h => h rfl).trans ((ite_eq_right h₁).trans
    (congrArg (onStrand E κ v · l l' s s') h₂))

private theorem third_octahedron {p v w c s s' : ℕ} (h : v ≠ w) :
    third E κ ⟨v, c, p + (1 - s), s⟩ ⟨w, c, p + (1 - s'), s'⟩ =
      ⟨if Taken E κ p v c then v else w, c, p + (1 - (3 - s - s')), 3 - s - s'⟩ := by
  simp [third, h]

private theorem adj_strand {v c l l' s s' : ℕ} (hv : v < N) (hc : c < 3) (hl : l < E.length + 2)
    (hl' : l' < E.length + 2) (hs : s < 3) (hs' : s' < 3) (hne : s ≠ s') (h₁ : l ≤ l' + 1)
    (h₂ : l' ≤ l + 1) : Adj N E (strand v c l s) (strand v c l' s') := by
  have lt : ∀ l s, (strand v c l s).c < 3 := fun l s => by
    unfold strand twist
    dsimp only
    split_ifs <;> omega
  have meets : ∀ s s', Meets (strand v c 0 s) (strand v c 1 s') := fun _ _ => ⟨rfl, rfl, rfl⟩
  refine ⟨⟨hv, lt l s, hl, hs⟩, ⟨hv, lt l' s', hl', hs'⟩, hne, Or.inl ⟨rfl, ?_⟩⟩
  rcases Nat.eq_zero_or_pos l with rfl | h₃ <;> rcases Nat.eq_zero_or_pos l' with rfl | h₄
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl : l' = 1 := by omega
    exact Or.inr (Or.inl (meets s s'))
  · obtain rfl : l = 1 := by omega
    exact Or.inr (Or.inr (Or.inl (meets s' s)))
  · exact Or.inr (Or.inr (Or.inr ⟨h₃, h₄, by simp [strand, h₃.ne', h₄.ne'], h₁, h₂⟩))

private theorem adj_octahedron (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) {p v c s s' : ℕ}
    (h : mate E p v ≠ v) (hc : c < 3) (hs : s < 3) (hs' : s' < 3) (hne : s ≠ s') :
    Adj N E ⟨v, c, p + (1 - s), s⟩ ⟨mate E p v, c, p + (1 - s'), s'⟩ := by
  obtain ⟨-, hp, -⟩ := mate_ne h
  obtain ⟨hv, hw⟩ := lt_of_mate_ne hE h
  refine ⟨⟨hv, hc, ?_, hs⟩, ⟨hw, hc, ?_, hs'⟩, hne, Or.inr ⟨h.symm, rfl, ?_, ?_⟩⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · rw [Nat.add_sub_cancel]

/-- `third` completes the edges of a strand. -/
private theorem third_strand_spec (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    {v c l l' s s' : ℕ} (hv : v < N) (hc : c < 3) (hs : s < 3) (hs' : s' < 3) (hne : s ≠ s')
    (hl : l < E.length + 2) (hl' : l' < E.length + 2) (h₁ : l ≤ l' + 1) (h₂ : l' ≤ l + 1)
    (h₃ : l ≠ 0 ∨ l' ≠ 0 ∨ (κ v : ℕ) ≠ c) :
    let x := strand v c l s
    let y := strand v c l' s'
    Adj N E x (third E κ x y) ∧ third E κ y x = third E κ x y ∧
      third E κ x (third E κ x y) = y := by
  intro x y
  have comm : third E κ y x = third E κ x y := by
    rw [third_strand hc hne h₃, third_strand hc hne.symm (by tauto), onStrand, onStrand,
      show 3 - s' - s = 3 - s - s' by omega]
    by_cases h : l - (1 - s) = l' - (1 - s')
    · rw [h]
      split_ifs <;> first | rfl | (congr 1; omega)
    · have h' : ¬ l' - (1 - s') = l - (1 - s) := fun e => h e.symm
      simp only [h, h', false_and, ite_false]
      split_ifs <;> congr 1 <;> omega
  suffices h : Adj N E x (third E κ x y) ∧ third E κ x (third E κ x y) = y from
    ⟨h.1, comm, h.2⟩
  obtain ⟨r, hr₀⟩ : ∃ r, r = 3 - s - s' := ⟨_, rfl⟩
  have hr₁ : r < 3 := by omega
  have hr₂ : s ≠ r := by omega
  have hr₃ : 3 - s - r = s' := by omega
  -- The case of a third vertex on the strand, at level `L`.
  have along : ∀ L, L < E.length + 2 → l ≤ L + 1 → L ≤ l + 1 → third E κ x y = strand v c L r →
      third E κ x (strand v c L r) = y → Adj N E x (third E κ x y) ∧
        third E κ x (third E κ x y) = y := by
    intro L h₄ h₅ h₆ e e'
    rw [e]
    exact ⟨adj_strand hv hc hl h₄ hs hr₁ hr₂ h₅ h₆, e'⟩
  have e := third_strand (E := E) hc hne h₃
  rw [onStrand, ← hr₀] at e
  by_cases hk : (κ v : ℕ) = c
  · rw [ite_eq_left hk] at e
    refine along _ ?_ ?_ ?_ e ?_
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [third_strand hc hr₂ (by split_ifs <;> omega), onStrand, ite_eq_left hk, hr₃]
      congr 1
      split_ifs <;> omega
  · rw [ite_eq_right hk] at e
    by_cases ht : l - (1 - s) = l' - (1 - s') ∧ Taken E κ (l - (1 - s)) v c
    · obtain ⟨p, hp⟩ : ∃ p, p = l - (1 - s) := ⟨_, rfl⟩
      rw [ite_eq_left ht, ← hp] at e
      rw [← hp] at ht
      obtain ⟨hp', ht⟩ := ht
      have hp₀ := (mate_ne ht.2.1).1
      have hx : x = ⟨v, c, p + (1 - s), s⟩ := by
        rw [show p + (1 - s) = l by omega]
        exact strand_of_ne_zero (by omega)
      have hy : y = ⟨v, c, p + (1 - s'), s'⟩ := by
        rw [show p + (1 - s') = l' by omega]
        exact strand_of_ne_zero (by omega)
      rw [e, hx, third_octahedron ht.2.1.symm, hr₃, ite_eq_left ht, hy]
      exact ⟨adj_octahedron hE ht.2.1 hc hs hr₁ hr₂, rfl⟩
    · rw [ite_eq_right ht] at e
      refine along _ ?_ ?_ ?_ e ?_
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · rw [third_strand hc hr₂ (Or.inr (Or.inr hk)), onStrand, ite_eq_right hk,
          ite_eq_right, hr₃]
        · congr 1
          split_ifs <;> omega
        · rintro ⟨h, ht'⟩
          refine ht ⟨?_, ht'⟩
          obtain ⟨h₄, h₅, -⟩ := mate_ne ht'.2.1
          split_ifs at h <;> omega

/-- **A coloring gives a partition**: `third` completes the edges of the target graph. -/
private theorem completes_third (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (hκ : ColProper κ E) : Completes (Adj N E) (third E κ) := by
  rintro ⟨v, i, l, s⟩ ⟨w, j, l', s'⟩ ⟨⟨hv, hi, hl, hs⟩, ⟨hw, hj, hl', hs'⟩, hne, h | h⟩
  · dsimp only at hv hi hl hs hw hj hl' hs' hne h
    obtain ⟨rfl, h⟩ := h
    by_cases hp : l = 0 ∧ l' = 0 ∧ Plain (κ v) s i s' j
    · obtain ⟨rfl, rfl, hp⟩ := hp
      have ev : ∀ i s j s', Plain (κ v) s i s' j → third E κ ⟨v, i, 0, s⟩ ⟨v, j, 0, s'⟩ =
          ⟨v, lat (κ v) s i s' j, 0, 3 - s - s'⟩ := fun i s j s' h => by simp [third, h]
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := lat_spec (κ v).2 hs hs' hi hj hne hp
      rw [ev _ _ _ _ hp, ev _ _ _ _ h₄, ev _ _ _ _ h₅, h₂, h₃,
        show 3 - s' - s = 3 - s - s' by omega, show 3 - s - (3 - s - s') = s' by omega]
      refine ⟨?_, rfl, rfl⟩
      unfold Adj InRange Inside
      dsimp only
      omega
    · obtain ⟨c, hc, e₁, e₂, h₁, h₂, h₃⟩ : ∃ c < 3, (⟨v, i, l, s⟩ : Vtx) = strand v c l s ∧
          (⟨v, j, l', s'⟩ : Vtx) = strand v c l' s' ∧ l ≤ l' + 1 ∧ l' ≤ l + 1 ∧
            (l ≠ 0 ∨ l' ≠ 0 ∨ (κ v : ℕ) ≠ c) := by
        by_cases h₀ : l = 0 ∧ l' = 0
        · obtain ⟨rfl, rfl⟩ := h₀
          simp only [Plain, true_and, not_forall, not_not] at hp
          obtain ⟨c, hc, hk, rfl, rfl⟩ := hp
          exact ⟨c, hc, rfl, rfl, by omega, by omega, Or.inr (Or.inr hk.symm)⟩
        · refine ⟨if l = 0 then j else i, ?_⟩
          unfold Inside Meets at h
          unfold strand
          simp only [Vtx.mk.injEq, true_and, and_true]
          dsimp only at h
          split_ifs <;> omega
      rw [e₁, e₂]
      exact third_strand_spec hE hv hc hs hs' hne hl hl' h₁ h₂ h₃
  · dsimp only at hv hi hl hs hw hj hl' hs' hne h
    obtain ⟨h₁, rfl, h₂, h₃⟩ := h
    obtain ⟨p, hp⟩ : ∃ p, p = l - (1 - s) := ⟨_, rfl⟩
    rw [← hp] at h₃
    have h₄ : mate E p v ≠ v := h₃ ▸ h₁.symm
    obtain ⟨hp₀, hpE, -⟩ := mate_ne h₄
    obtain rfl : l = p + (1 - s) := by omega
    obtain rfl : l' = p + (1 - s') := by omega
    obtain ⟨r, hr₀⟩ : ∃ r, r = 3 - s - s' := ⟨_, rfl⟩
    have hr₁ : r < 3 := by omega
    have hr₂ : s ≠ r := by omega
    have hr₃ : 3 - s - r = s' := by omega
    have hsw := taken_mate (c := i) hκ h₄
    rw [h₃] at hsw
    rw [third_octahedron h₁, third_octahedron h₁.symm, show 3 - s' - s = r by omega, ← hr₀]
    by_cases ht : Taken E κ p v i
    · rw [ite_eq_left ht, ite_eq_right (hsw.not.mpr (not_not.mpr ht)),
        ← strand_of_ne_zero (l := p + (1 - s)) (by omega),
        ← strand_of_ne_zero (l := p + (1 - r)) (by omega)]
      refine ⟨adj_strand hv hi hl (by omega) hs hr₁ hr₂ (by omega) (by omega), rfl, ?_⟩
      rw [third_strand hi hr₂ (by omega), onStrand, ite_eq_right ht.1, Nat.add_sub_cancel,
        Nat.add_sub_cancel, ite_eq_left ⟨rfl, ht⟩, hr₃, h₃]
    · rw [ite_eq_right ht, ite_eq_left (hsw.mpr ht)]
      refine ⟨?_, rfl, ?_⟩
      · rw [← h₃]
        exact adj_octahedron hE h₄ hi hs hr₁ hr₂
      · rw [third_octahedron h₁, ite_eq_right ht, hr₃]

end Partition

/-! ### The instance -/

/-- The vertex with number `k`, for levels below `L`. -/
private def vtx (L k : ℕ) : Vtx := ⟨k / 9 / L, k / 3 % 3, k / 9 % L, k % 3⟩

/-- The number of a vertex, for levels below `L`. -/
private def number (L : ℕ) (x : Vtx) : ℕ := 9 * (L * x.v + x.l) + 3 * x.c + x.s

private theorem number_vtx (L k : ℕ) : number L (vtx L k) = k := by
  have := Nat.div_add_mod (k / 9) L
  simp only [number, vtx, this]
  omega

private theorem vtx_number {m : ℕ} {x : Vtx} (h : InRange N m x) :
    vtx (m + 2) (number (m + 2) x) = x := by
  obtain ⟨-, hc, hl, hs⟩ := h
  have h₁ : number (m + 2) x / 9 = (m + 2) * x.v + x.l := by unfold number; omega
  have h₂ : ((m + 2) * x.v + x.l) / (m + 2) = x.v := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
  have h₃ : ((m + 2) * x.v + x.l) % (m + 2) = x.l := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  ext
  · simp only [vtx, h₁, h₂]
  · simp only [vtx]; unfold number; omega
  · simp only [vtx, h₁, h₃]
  · simp only [vtx]; unfold number; omega

private theorem number_lt {m : ℕ} {x : Vtx} (h : InRange N m x) :
    number (m + 2) x < 9 * (N * (m + 2)) := by
  obtain ⟨hv, hc, hl, hs⟩ := h
  have := Nat.mul_le_mul_left (m + 2) (show x.v + 1 ≤ N from hv)
  rw [Nat.mul_succ] at this
  rw [Nat.mul_comm N]
  unfold number
  omega

private theorem inRange_vtx {m k : ℕ} (h : k < 9 * (N * (m + 2))) :
    InRange N m (vtx (m + 2) k) :=
  ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

/-- The edges from the smaller to the larger label. -/
private def Up (E : List (ℕ × ℕ)) (x y : Vtx) : Prop :=
  x.s < y.s ∧ (x.v = y.v ∧ Inside x y ∨
    x.v ≠ y.v ∧ x.c = y.c ∧ x.l + (1 - y.s) = y.l + (1 - x.s) ∧
      mate E (x.l - (1 - x.s)) x.v = y.v)

private instance instDecidableUp (E : List (ℕ × ℕ)) (x y : Vtx) : Decidable (Up E x y) := by
  unfold Up Inside Meets; infer_instance

private theorem adj_iff_up {x y : Vtx} :
    Adj N E x y ↔ InRange N E.length x ∧ InRange N E.length y ∧ (Up E x y ∨ Up E y x) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    rcases Nat.lt_or_gt_of_ne h.2.2.1 with hs | hs
    · exact Or.inl ⟨hs, h.2.2.2⟩
    · exact Or.inr ⟨hs, h.symm.2.2.2⟩
  · rintro ⟨hx, hy, h | h⟩
    · exact ⟨hx, hy, h.1.ne, h.2⟩
    · exact Adj.symm ⟨hy, hx, h.1.ne, h.2⟩

/-- The target graph of a source graph on `N` vertices with edge list `E`, as an instance. -/
private def triangleInstance (N : ℕ) (E : List (ℕ × ℕ)) : EdgePartitionIntoTrianglesInstance :=
  let n := 9 * (N * (E.length + 2))
  (n, (List.range n ×ˢ List.range n).filter fun e =>
    Up E (vtx (E.length + 2) e.1) (vtx (E.length + 2) e.2))

private theorem wellFormed_triangleInstance (N : ℕ) (E : List (ℕ × ℕ)) :
    WellFormed (triangleInstance N E) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun ⟨a, b⟩ he => ?_⟩
  simp only [triangleInstance, List.mem_filter, List.mem_product, List.mem_range,
    decide_eq_true_eq] at he ⊢
  refine ⟨he.1.1, he.1.2, fun h => ?_, fun h => lt_asymm he.2.1 h.2.1⟩
  subst h
  exact lt_irrefl _ he.2.1

private theorem feasible_triangleInstance (N : ℕ) (E : List (ℕ × ℕ)) :
    EdgePartitionIntoTrianglesFeasible (triangleInstance N E) ↔ ∃ τ, Completes (Adj N E) τ := by
  classical
  let n := (triangleInstance N E).1
  let L := E.length + 2
  have lt : ∀ {x}, InRange N E.length x → number L x < n := fun h => number_lt h
  have adj : ∀ a b : Fin n, (Graph (triangleInstance N E)).Adj a b ↔
      Adj N E (vtx L a) (vtx L b) := by
    intro a b
    rw [adj_iff_up, Graph, edgeGraph, SimpleGraph.fromRel_adj]
    have ha : (a : ℕ) < 9 * (N * (E.length + 2)) := a.2
    have hb : (b : ℕ) < 9 * (N * (E.length + 2)) := b.2
    simp only [triangleInstance, List.mem_filter, List.mem_product, List.mem_range,
      decide_eq_true_eq, ha, hb, true_and, L, inRange_vtx ha, inRange_vtx hb, and_iff_right_iff_imp]
    rintro h rfl
    exact h.elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1
  rw [feasible_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    let f (x y : Vtx) : Vtx := if h : InRange N E.length x ∧ InRange N E.length y then
      vtx L (τ ⟨_, lt h.1⟩ ⟨_, lt h.2⟩) else x
    have hf : ∀ {x y} (hx : InRange N E.length x) (hy : InRange N E.length y),
        f x y = vtx L (τ ⟨_, lt hx⟩ ⟨_, lt hy⟩) := fun hx hy => dite_eq_left ⟨hx, hy⟩
    refine ⟨f, fun x y h => ?_⟩
    obtain ⟨hx, hy, -⟩ := id h
    obtain ⟨h₁, h₂, h₃⟩ := hτ ⟨_, lt hx⟩ ⟨_, lt hy⟩ (by
      rw [adj, vtx_number hx, vtx_number hy]
      exact h)
    have h₄ := (adj _ _).mp h₁
    rw [vtx_number hx] at h₄
    have e : (⟨_, lt h₄.2.1⟩ : Fin n) = τ ⟨_, lt hx⟩ ⟨_, lt hy⟩ := Fin.ext (number_vtx _ _)
    rw [hf hx hy, hf hy hx, h₂, hf hx h₄.2.1, e, h₃]
    exact ⟨h₄, rfl, vtx_number hy⟩
  · rintro ⟨τ, hτ⟩
    let g (a b : Fin n) : Fin n :=
      if h : InRange N E.length (τ (vtx L a) (vtx L b)) then ⟨_, lt h⟩ else a
    have hg : ∀ {a b : Fin n} {z : Vtx}, τ (vtx L a) (vtx L b) = z →
        (hz : InRange N E.length z) → g a b = ⟨_, lt hz⟩ := by
      rintro a b _ rfl hz
      exact dite_eq_left hz
    refine ⟨g, fun a b h => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hτ _ _ ((adj a b).mp h)
    rw [hg rfl h₁.2.1, hg h₂ h₁.2.1]
    refine ⟨(adj _ _).mpr ?_, rfl, ?_⟩
    · rw [vtx_number h₁.2.1]
      exact h₁
    · rw [hg (z := vtx L b) (by rw [vtx_number h₁.2.1, h₃]) (inRange_vtx b.2)]
      exact Fin.ext (number_vtx _ _)

private theorem dec_triangleInstance (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) :
    edgePartitionIntoTrianglesDec (bitEncode (triangleInstance N E)) = true ↔
      (edgeGraph N E).Colorable 3 := by
  simp only [edgePartitionIntoTrianglesDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_triangleInstance N E), feasible_triangleInstance,
    colorable_iff_exists_colProper hE]
  exact ⟨fun ⟨_, h⟩ => exists_coloring hE h, fun ⟨_, h⟩ => ⟨_, completes_third hE h⟩⟩

/-! ### The instance is computed in polynomial time -/

section PolyTime

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def PolyDec (p : α → Prop) [DecidablePred p] : Prop := PolyRaw fun a => decide (p a)

private theorem PolyDec.and {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyDec p)
    (hq : PolyDec q) : PolyDec fun a => p a ∧ q a :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun a => by simp

private theorem PolyDec.or {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyDec p)
    (hq : PolyDec q) : PolyDec fun a => p a ∨ q a :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun a => by simp

private theorem PolyDec.not {p : α → Prop} [DecidablePred p] (hp : PolyDec p) :
    PolyDec fun a => ¬ p a :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun a => by simp

private theorem PolyDec.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyDec fun a => f a = g a :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem PolyDec.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyDec fun a => f a < g a :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem PolyDec.le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyDec fun a => f a ≤ g a :=
  (PolyDec.lt hf (hg.comp PolyRaw.succ)).congr fun a => by simp

private theorem PolyDec.ite {p : α → Prop} [DecidablePred p] {f g : α → β} (hp : PolyDec p)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem polyFilter {h : α → List β} {p : α → β → Prop} [∀ a, DecidablePred (p a)]
    (hh : PolyRaw h) (hp : PolyDec fun q : α × β => p q.1 q.2) :
    PolyRaw fun a => (h a).filter fun b => p a b := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hh
    (hp.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases hb : p a b <;> simp [hb]

-- The proof follows that of `PolyRaw.dropTakeOne`.
private theorem polyGetD {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) (d : β) :
    PolyRaw fun a => (l a).getD (i a) d := by
  obtain ⟨F, hF, hFe⟩ := hl
  obtain ⟨G, hG, hGe⟩ := hi
  refine ⟨fun x => if frameLt (G x) (F x) then frameAt (G x) (F x) else bitEncode d,
    polyIte (polyFrameLt hG hF) (polyFrameAt hG hF) (polyConst _), fun a => ?_⟩
  have hb : undelimitBlocks (bitEncode (l a)) = some ((l a).map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [hFe, hGe, PolyRaw.encode_nat, frameLt, frameAt, hb, decode_encodeNat,
    List.length_map]
  by_cases h : i a < (l a).length <;> simp [h]

private theorem polyMate {E : α → List (ℕ × ℕ)} {p v : α → ℕ} (hE : PolyRaw E) (hp : PolyRaw p)
    (hv : PolyRaw v) : PolyRaw fun a => mate (E a) (p a) (v a) := by
  have he := polyGetD ((PolyRaw.const (0, 0)).cons hE) hp (0, 0)
  have h₁ := he.comp PolyRaw.fst
  have h₂ := he.comp PolyRaw.snd
  exact (PolyDec.eq hv h₁).ite h₂ ((PolyDec.eq hv h₂).ite h₁ hv)

private theorem polyUp {E : α → List (ℕ × ℕ)} {f g : α → ℕ} (hE : PolyRaw E) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyDec fun a => Up (E a) (vtx ((E a).length + 2) (f a))
      (vtx ((E a).length + 2) (g a)) := by
  have k (n : ℕ) : PolyRaw fun _ : α => n := .const n
  have add {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a + g a :=
    (hf.pair hg).comp BinaryNatArith.natAdd_raw
  have sub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a - g a :=
    (hf.pair hg).comp BinaryNatArith.natSub_raw
  have div {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a / g a :=
    (hf.pair hg).comp BinaryNatArith.natDiv_raw
  have mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a % g a :=
    (hf.pair hg).comp BinaryNatArith.natMod_raw
  have hL := add (hE.comp PolyRaw.length) (k 2)
  -- The coordinates of both vertices.
  have hv {f : α → ℕ} (hf : PolyRaw f) := div (div hf (k 9)) hL
  have hc {f : α → ℕ} (hf : PolyRaw f) := mod (div hf (k 3)) (k 3)
  have hl {f : α → ℕ} (hf : PolyRaw f) := mod (div hf (k 9)) hL
  have hs {f : α → ℕ} (hf : PolyRaw f) := mod hf (k 3)
  have meets {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :=
    (PolyDec.eq (hl hf) (k 0)).and ((PolyDec.eq (hl hg) (k 1)).and
      (.eq (hc hf) ((PolyDec.eq (hs hf) (k 0)).ite (div (hc hg) (k 2)) (hc hg))))
  have inside := ((PolyDec.eq (hl hf) (k 0)).and (.eq (hl hg) (k 0))).or ((meets hf hg).or
    ((meets hg hf).or ((PolyDec.le (k 1) (hl hf)).and ((PolyDec.le (k 1) (hl hg)).and
      ((PolyDec.eq (hc hf) (hc hg)).and ((PolyDec.le (hl hf) (add (hl hg) (k 1))).and
        (.le (hl hg) (add (hl hf) (k 1)))))))))
  have octahedron := (PolyDec.eq (hv hf) (hv hg)).not.and ((PolyDec.eq (hc hf) (hc hg)).and
    ((PolyDec.eq (add (hl hf) (sub (k 1) (hs hg))) (add (hl hg) (sub (k 1) (hs hf)))).and
      (.eq (polyMate hE (sub (hl hf) (sub (k 1) (hs hf))) (hv hf)) (hv hg))))
  exact ((PolyDec.lt (hs hf) (hs hg)).and
    (((PolyDec.eq (hv hf) (hv hg)).and inside).or octahedron)).congr fun a => by congr 1

/-- The instance is computed in polynomial time when its number of vertices is polynomially bounded
in the input length. -/
private theorem polyTriangleInstance {N : α → ℕ} {E : α → List (ℕ × ℕ)} (hN : PolyRaw N)
    (hE : PolyRaw E) (r : Polynomial ℕ)
    (hr : ∀ a, N a * ((E a).length + 2) ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => triangleInstance (N a) (E a) := by
  have mul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a * g a :=
    (hf.pair hg).comp BinaryNatArith.natMul_raw
  let n (a : α) := 9 * (N a * ((E a).length + 2))
  have hn : PolyRaw n := mul (.const 9) (mul hN (((hE.comp .length).comp .succ).comp .succ))
  have hR : PolyRaw fun a => List.range (n a) := .range hn (9 * r) fun a => by simpa [n] using hr a
  have hP : PolyRaw fun a => List.range (n a) ×ˢ List.range (n a) :=
    .listFlatMap (f := fun a x => (List.range (n a)).map fun y => (x, y)) hR
      (.listMap (h := fun p : α × ℕ => List.range (n p.1)) (f := fun p y => (p.2, y))
        (PolyRaw.fst.comp hR) ((PolyRaw.fst.comp .snd).pair .snd))
  exact hn.pair (polyFilter hP (polyUp (PolyRaw.fst.comp hE) (PolyRaw.snd.comp .fst)
    (PolyRaw.snd.comp .snd)))

end PolyTime

/-! ### The reduction -/

/-- The instance built from the graph of a GRAPH COLORING instance. The number of vertices is
written in binary there, so it is cut off at twice the length of the bit string that comes with the
instance. -/
private def build (a : List Bool × GraphColoring.GraphColoringInstance) :
    EdgePartitionIntoTrianglesInstance :=
  triangleInstance (min a.2.1 (2 * a.1.length)) a.2.2.1

private theorem polyBuild : PolyRaw build := by
  have hN : PolyRaw fun a : List Bool × GraphColoring.GraphColoringInstance => a.2.1 :=
    PolyRaw.snd.comp .fst
  have hE : PolyRaw fun a : List Bool × GraphColoring.GraphColoringInstance => a.2.2.1 :=
    (PolyRaw.snd.comp .snd).comp .fst
  have hl : PolyRaw fun a : List Bool × GraphColoring.GraphColoringInstance => 2 * a.1.length :=
    ((PolyRaw.const 2).pair (PolyRaw.fst.comp .length)).comp BinaryNatArith.natMul_raw
  refine polyTriangleInstance (((PolyDec.le hN hl).ite hN hl).congr fun a => Nat.min_def.symm) hE
    (2 * Polynomial.X * (Polynomial.X + 2)) fun ⟨y, n, E, k⟩ => ?_
  have h₁ : y.length ≤ (bitEncode (y, n, E, k)).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits]
    omega
  have h₂ : E.length ≤ (bitEncode (y, n, E, k)).length := by
    have := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul ((Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 2 h₁))
    (Nat.add_le_add_right h₂ 2)

private theorem le_length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ 2 * (encodeE n es).length := by
  -- Each edge takes at least two bits.
  have := List.length_nsmul_le_sum (es.map fun e => e.1 + (e.2 + 1 + 1)) 2 (by simp; omega)
  simp [encodeE, List.length_flatMap] at this ⊢
  omega

/-- **SAT reduces to EDGE PARTITION INTO TRIANGLES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Holyer (1981). -/
public theorem satDec_polyManyOneRed_edgePartitionIntoTriangles :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgePartitionIntoTrianglesDec := by
  obtain ⟨F, hF, hFe⟩ := polyBuild
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (polyPack (isPolyTime_reduceCol.comp polyEncode)
      (isPolyTime_reduceCol.comp isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hE : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ((gad_good n es n le_rfl hb').2 e he).2.imp_right fun h => ⟨h.1, h.2.1⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, hFe, build, target,
    Nat.min_eq_left (le_length_encodeE n es), Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    and_iff_right hb', ← colorable_target_iff hb, dec_triangleInstance hE]
  rfl

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
