/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLinkTruncatedHexagonalSlitherLinkMemNP
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Local geometry of a horizontal passage

The three vertices of a cut corner are called its flags. Each one has only two possible
neighbors in the same triangle and one outside it. The cycle degree condition therefore
determines the passage up to a one-bit choice of a detour through the vertical flag.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open SimpleGraph

/-- A vertex before truncation. -/
abbrev Site := ℕ × ℕ

/-- The flag facing left. -/
def west (x y : ℕ) : Point := ((x,y),(x-1,y))

/-- The flag facing right. -/
def east (x y : ℕ) : Point := ((x,y),(x+1,y))

/-- The third flag faces down at even sites and up at odd sites. -/
def pole (x y : ℕ) : Point :=
  ((x,y), if (x+y)%2 = 0 then (x,y+1) else (x,y-1))

/-- A site with room for all three incident dodecagons. -/
def Inside (i : TruncatedHexagonalSlitherLinkInstance) (x y : ℕ) : Prop :=
  3 ≤ x ∧ x + 2 ≤ 2 * width i ∧ 1 ≤ y ∧ y < height i

/-- All six edges through the three flags are available. -/
structure Full (i : TruncatedHexagonalSlitherLinkInstance) (x y : ℕ) : Prop where
  lr : (Graph i).Adj (west x y) (east x y)
  rv : (Graph i).Adj (east x y) (pole x y)
  lv : (Graph i).Adj (west x y) (pole x y)
  l : (Graph i).Adj (west x y) (west x y).swap
  r : (Graph i).Adj (east x y) (east x y).swap
  v : (Graph i).Adj (pole x y) (pole x y).swap

private theorem at_origin {i : TruncatedHexagonalSlitherLinkInstance} {x r : ℕ}
    (hx : x + 2 ≤ 2 * width i) (hr : r < height i) (he : (x + r) % 2 = 0)
    {u v : Point} (hne : u ≠ v) (hm : s(u, v) ∈ dodecagonSides (x / 2) r) :
    (Graph i).Adj u v := by
  rw [Graph, fromRel_adj]
  exact ⟨hne, Or.inl ⟨x/2, by omega, r, hr, hm⟩⟩

private theorem side {c r : ℕ} {e : Sym2 Point} (k : ℕ) (hk : k < 12)
    (h : (dodecagonSides c r)[k]'hk = e) : e ∈ dodecagonSides c r :=
  List.mem_iff_getElem.mpr ⟨k, hk, h⟩

/-- **Interior flags.** Two dodecagons on the vertical side and a third across the other
row provide the entire triangle and its external edges. -/
theorem full_of_inside {i : TruncatedHexagonalSlitherLinkInstance} {x y : ℕ}
    (h : Inside i x y) : Full i x y := by
  obtain ⟨hx, hw, hy, hh⟩ := h
  by_cases he : (x+y)%2 = 0
  · have far := @at_origin i (x-1) (y-1) (by omega) (by omega) (by omega)
    have lft := @at_origin i (x-2) y (by omega) hh (by omega)
    have rgt := @at_origin i x y hw hh he
    refine ⟨far ?_ (side 8 (by decide) ?_), rgt ?_ (side 0 (by decide) ?_),
      lft ?_ (side 4 (by decide) ?_), lft ?_ (side 3 (by decide) ?_),
      rgt ?_ (side 1 (by decide) ?_), lft ?_ (side 5 (by decide) ?_)⟩
    all_goals simp [dodecagonSides, west, east, pole, he]
    all_goals omega
  · have far := @at_origin i (x-1) y (by omega) hh (by omega)
    have lft := @at_origin i (x-2) (y-1) (by omega) (by omega) (by omega)
    have rgt := @at_origin i x (y-1) hw (by omega) (by omega)
    refine ⟨far ?_ (side 2 (by decide) ?_), rgt ?_ (side 10 (by decide) ?_),
      lft ?_ (side 6 (by decide) ?_), lft ?_ (side 7 (by decide) ?_),
      rgt ?_ (side 9 (by decide) ?_), lft ?_ (side 5 (by decide) ?_)⟩
    all_goals simp [dodecagonSides, west, east, pole, he]
    all_goals omega

private def flag (u : Point) : Prop :=
  u = west u.1.1 u.1.2 ∨ u = east u.1.1 u.1.2 ∨ u = pole u.1.1 u.1.2

private theorem incident {i : TruncatedHexagonalSlitherLinkInstance} {u v : Point}
    (h : (Graph i).Adj u v) : v = u.swap ∨ u.1 = v.1 ∧ flag v := by
  rw [Graph, fromRel_adj] at h
  have hm : ∃ c r, s(u, v) ∈ dodecagonSides c r := by
    rcases h.2 with ⟨c, _, r, _, h⟩ | ⟨c, _, r, _, h⟩
    · exact ⟨c, r, h⟩
    · exact ⟨c, r, Sym2.eq_swap ▸ h⟩
  obtain ⟨c, r, h⟩ := hm
  simp only [dodecagonSides, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [flag, west, east, pole] <;> omega

/-- The indicator of an undirected edge in a list of edges. -/
def occ (E : List (Sym2 Point)) (u v : Point) : ℕ := if s(u, v) ∈ E then 1 else 0

/-- Local edge data for passage from west to east with detour bit `b`. -/
structure Across (E : List (Sym2 Point)) (x y : ℕ) (b : ℕ) : Prop where
  lr : occ E (west x y) (east x y) + b = 1
  rv : occ E (east x y) (pole x y) = b
  lv : occ E (west x y) (pole x y) = b
  l : occ E (west x y) (west x y).swap = 1
  r : occ E (east x y) (east x y).swap = 1
  v : occ E (pole x y) (pole x y).swap = 0

/-- A triangle-side count as the sum of the three indicators. -/
theorem tri_count (E : List (Sym2 Point)) (x y : ℕ) :
    (triangleSides (x,y)).countP (· ∈ E) =
      occ E (west x y) (pole x y) + occ E (east x y) (pole x y) + occ E (west x y) (east x y) := by
  simp only [triangleSides, List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq]
  rfl

/-- **The detour costs one extra side.** -/
theorem Across.count {E : List (Sym2 Point)} {x y b : ℕ} (h : Across E x y b) :
    (triangleSides (x,y)).countP (· ∈ E) = 1 + b := by
  rw [tri_count, h.lv, h.rv]; have := h.lr; omega

/-- Edge orientation has no effect on the indicator. -/
theorem occ_comm (E : List (Sym2 Point)) (u v : Point) : occ E u v = occ E v u := by
  unfold occ; rw [Sym2.eq_swap (a := u) (b := v)]

private theorem evenFlag {i : TruncatedHexagonalSlitherLinkInstance} {z : Point}
    {w : (Graph i).Walk z z} (hw : w.IsCycle) (u a b : Point)
    (ha : a ≠ b) (hb : a ≠ u.swap) (hc : b ≠ u.swap)
    (h : ∀ v, (Graph i).Adj u v → v = a ∨ v = b ∨ v = u.swap) :
    occ w.edges u a + occ w.edges u b + occ w.edges u u.swap = 0 ∨
      occ w.edges u a + occ w.edges u b + occ w.edges u u.swap = 2 := by
  have mem (v : Point) : s(u, v) ∈ w.edges ↔ v ∈ w.toSubgraph.neighborSet u :=
    w.mem_edges_toSubgraph.symm
  by_cases hu : u ∈ w.support
  · obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp (hw.ncard_neighborSet_toSubgraph_eq_two hu)
    have H (v : Point) (hv : v ∈ w.toSubgraph.neighborSet u) := h v (w.toSubgraph.adj_sub hv)
    have hp := H p (by rw [he]; simp)
    have hq := H q (by rw [he]; simp)
    right
    simp only [occ, mem, he, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · have H (v : Point) : s(u, v) ∉ w.edges := fun hv => hu (w.fst_mem_support_of_mem_edges hv)
    simp [occ, H]

/-- **Parity at the three flags.** A cycle has degree zero or two at each flag. -/
theorem flag_degrees {i : TruncatedHexagonalSlitherLinkInstance} {z : Point}
    {w : (Graph i).Walk z z} (hw : w.IsCycle) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let a := west x y
    let b := east x y
    let c := pole x y
    let o := occ w.edges
    (o a b + o a c + o a a.swap = 0 ∨ o a b + o a c + o a a.swap = 2) ∧
    (o a b + o b c + o b b.swap = 0 ∨ o a b + o b c + o b b.swap = 2) ∧
    (o a c + o b c + o c c.swap = 0 ∨ o a c + o b c + o c c.swap = 2) := by
  have H {u v : Point} (e : u.1 = (x,y)) (h : (Graph i).Adj u v) :
      v = u.swap ∨ v = west x y ∨ v = east x y ∨ v = pole x y := by
    rcases incident h with h | ⟨he, hf⟩
    · exact .inl h
    · right; unfold flag at hf; rwa [← he, e] at hf
  dsimp only
  refine ⟨evenFlag hw _ _ _ ?_ ?_ ?_ ?_, ?_, ?_⟩
  case' refine_5 =>
    rw [occ_comm _ (west x y) (east x y)]
    apply evenFlag hw
  case' refine_6 =>
    rw [occ_comm _ (west x y) (pole x y), occ_comm _ (east x y) (pole x y)]
    apply evenFlag hw
  all_goals first | (intro v hv; have := H rfl hv; have := hv.ne; grind) |
    (by_cases h : (x + y) % 2 = 0 <;> simp [west, east, pole, h])
  all_goals omega

private theorem count_cons (E T : List (Sym2 Point)) (u v : Point) :
    (s(u, v) :: T).countP (· ∈ E) = T.countP (· ∈ E) + occ E u v := by
  rw [List.countP_cons]; simp only [decide_eq_true_eq]; rfl

/-- **Dodecagon count.** The two upper corner detours add a side each. The lower
central detour removes a side. The up-pointing triangles must pass straight through. -/
theorem dod_count {E : List (Sym2 Point)} {c y a b z : ℕ}
    (x : ℕ) (hx : x = 2 * c + y % 2)
    (h₀ : Across E x y a) (h₁ : Across E (x + 1) y 0) (h₂ : Across E (x + 2) y b)
    (h₃ : Across E (x + 2) (y + 1) 0) (h₄ : Across E (x + 1) (y + 1) z)
    (h₅ : Across E x (y + 1) 0) :
    (dodecagonSides c y).countP (· ∈ E) + z = 6 + a + b := by
  have eq : dodecagonSides c y =
      [s(pole x y, east x y), s(east x y, (east x y).swap),
       s(west (x + 1) y, east (x + 1) y), s(east (x + 1) y, (east (x + 1) y).swap),
       s(west (x + 2) y, pole (x + 2) y), s(pole (x + 2) y, (pole (x + 2) y).swap),
       s(pole (x + 2) (y + 1), west (x + 2) (y + 1)),
       s(west (x + 2) (y + 1), (west (x + 2) (y + 1)).swap),
       s(east (x + 1) (y + 1), west (x + 1) (y + 1)),
       s(west (x + 1) (y + 1), (west (x + 1) (y + 1)).swap),
       s(east x (y + 1), pole x (y + 1)), s(pole x (y + 1), (pole x (y + 1)).swap)] := by
    have e₁ : (x+y)%2 = 0 := by omega
    have e₂ : (x+2+y)%2 = 0 := by omega
    have e₃ : (x+2+(y + 1))%2 ≠ 0 := by omega
    have e₄ : (x+(y + 1))%2 ≠ 0 := by omega
    simp only [dodecagonSides, ← hx, pole, east, west, e₁, e₂, e₃, e₄, ↓reduceIte]
    rfl
  rw [eq]
  simp only [count_cons, List.countP_nil]
  rw [occ_comm _ (pole x y) (east x y), occ_comm _ (pole (x + 2) (y + 1)) (west (x + 2) (y + 1)),
    occ_comm _ (east (x + 1) (y + 1)) (west (x + 1) (y + 1)), h₀.rv, h₀.r, h₁.r, h₂.lv,
    h₂.v, h₃.lv, h₃.l, h₄.l, h₅.rv, h₅.v]
  have := h₁.lr
  have := h₄.lr
  omega

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
