/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadgets
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Sort
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GridNetwork
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Linarith

/-!
# A finite check for gadgets with two grey points

For a gadget with two grey points, a lower bound for the length of a network inside it is reduced to
a check that the kernel can carry out. Let such a gadget (`Gadget.twoGrey`) be placed with a scale
`σ ≥ 1`, with `Gadget.CaseData` for the values of its strips, and take a network of axis-parallel
segments that together with the free segments joins the five grey pairs by shortest routes. Then
`Gadget.GridCheck` for `ℓ` gives the lower bound `σ ℓ` for the length of the network
(`Gadget.twoGrey_le_of_gridCheck`). For the proof, the network is moved onto a grid of a few lines,
where the five routes follow walks along unit edges. For strictly increasing grid coordinates and
indices below `16`, `Gadget.GridCheck` says that for all combinations of such walks their distinct
unit edges outside the free segments have a total length of at least `ℓ`, in units of the source.
-/

/-!
## Unit edges covered by a network

The midpoints of the unit edges of a walk lie in the set in which the walk runs
(`UpWalk.covered`). In a network of axis-parallel segments on a grid, different unit edges whose
midpoints lie in the network have a total length of at most the length of the network
(`sum_unitEdges_le_netLength`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

-- A horizontal unit edge `((a, b), h)` (between consecutive abscissae `a < b` of `Sx`, at height
-- `h`) whose midpoint lies in the network.
def CoveredH (Sx : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) (e : (ℝ × ℝ) × ℝ) : Prop :=
  Consecutive Sx e.1.1 e.1.2 ∧ ((e.1.1 + e.1.2) / 2, e.2) ∈ netUnion N

-- A vertical unit edge `((a, b), g)` (between consecutive ordinates `a < b` of `Sy`, at abscissa
-- `g`) whose midpoint lies in the network.
def CoveredV (Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) (e : (ℝ × ℝ) × ℝ) : Prop :=
  Consecutive Sy e.1.1 e.1.2 ∧ (e.2, (e.1.1 + e.1.2) / 2) ∈ netUnion N

-- Unit edges of a grid network. For a grid network of axis-parallel segments and duplicate-free
-- lists of covered horizontal and vertical unit edges, the total length of the unit edges is at
-- most the length of the network.
theorem sum_unitEdges_le_netLength {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N)
    (Eh Ev : List ((ℝ × ℝ) × ℝ)) (hEh : Eh.Nodup) (hEv : Ev.Nodup)
    (hch : ∀ e ∈ Eh, CoveredH Sx N e) (hcv : ∀ e ∈ Ev, CoveredV Sy N e) :
    (Eh.map fun e => e.1.2 - e.1.1).sum + (Ev.map fun e => e.1.2 - e.1.1).sum ≤ netLength N := by
  have key := sum_cells_le_netLength N (Eh.map fun e => (e.1, ({e.2} : Set ℝ)))
    (Ev.map fun e => (e.1, ({e.2} : Set ℝ)))
    (by
      rw [List.pairwise_map]
      refine hEh.imp_of_mem fun {e e'} he he' hne => ?_
      rcases (hch e he).1.disjoint_or_eq (hch e' he').1 with ⟨h₁, h₂⟩ | h
      · right
        rw [Set.disjoint_singleton]
        intro h₃
        exact hne (Prod.ext (Prod.ext h₁ h₂) h₃)
      · exact Or.inl h)
    (by
      rw [List.pairwise_map]
      refine hEv.imp_of_mem fun {e e'} he he' hne => ?_
      rcases (hcv e he).1.disjoint_or_eq (hcv e' he').1 with ⟨h₁, h₂⟩ | h
      · right
        rw [Set.disjoint_singleton]
        intro h₃
        exact hne (Prod.ext (Prod.ext h₁ h₂) h₃)
      · exact Or.inl h)
    (by
      intro c hc x hx _
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hcons, hmid⟩ := hch e he
      obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp hmid
      have hm : (e.1.1 + e.1.2) / 2 ∈ Ioo e.1.1 e.1.2 :=
        ⟨by linarith [hcons.2.2.1], by linarith [hcons.2.2.1]⟩
      obtain ⟨hh, hy, hcov⟩ := GridNet.horizontal_of_mem hN hG hcons hm hs hms
      exact ⟨s, hs, hh, hy, hcov (Ioo_subset_Icc_self hx)⟩)
    (by
      intro c hc y hy _
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hcons, hmid⟩ := hcv e he
      obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp hmid
      have hm : (e.1.1 + e.1.2) / 2 ∈ Ioo e.1.1 e.1.2 :=
        ⟨by linarith [hcons.2.2.1], by linarith [hcons.2.2.1]⟩
      obtain ⟨hv, hx, hcov⟩ := GridNet.vertical_of_mem hN hG hcons hm hs hms
      exact ⟨s, hs, hv, hx, hcov (Ioo_subset_Icc_self hy)⟩)
  simpa [List.map_map, Function.comp_def] using key

-- Every unit edge of a unit walk has its midpoint in the set the walk lies in.
theorem UpWalk.covered {Sx Sy : Finset ℝ} {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy U p q Eh Ev) :
    (∀ e ∈ Eh, Consecutive Sx e.1.1 e.1.2 ∧ ((e.1.1 + e.1.2) / 2, e.2) ∈ U) ∧
      (∀ e ∈ Ev, Consecutive Sy e.1.1 e.1.2 ∧ (e.2, (e.1.1 + e.1.2) / 2) ∈ U) := by
  induction w with
  | refl p => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | right b hb hm _ ih =>
    refine ⟨fun e he => ?_, ih.2⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hb, hm⟩
    · exact ih.1 e he
  | up b hb hm _ ih =>
    refine ⟨ih.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hb, hm⟩
    · exact ih.2 e he

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Unions of strictly increasing lists of naturals

`sUnion` merges two strictly increasing lists of naturals into the strictly increasing list of the
numbers in at least one of them (`mem_sUnion`, `sorted_sUnion`). It is defined by structural
recursion on the number of steps, so that the kernel can evaluate many such unions in a `decide`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-- The merge of two lists of naturals that keeps one copy of equal heads, in at most `n` steps and
with the rests concatenated after them, by recursion on `n` so that the kernel can evaluate it. -/
@[expose] public def sUnionAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, m => l ++ m
  | _ + 1, [], m => m
  | _ + 1, a :: s, [] => a :: s
  | n + 1, a :: s, b :: t =>
    if a < b then a :: sUnionAux n s (b :: t)
    else if b < a then b :: sUnionAux n (a :: s) t
    else a :: sUnionAux n s t

/-- The merge of two lists of naturals, which for strictly increasing lists is the strictly
increasing list of the numbers in at least one of them. -/
@[expose] public def sUnion (l m : List ℕ) : List ℕ := sUnionAux (l.length + m.length) l m

theorem mem_sUnionAux : ∀ (n : ℕ) {l m : List ℕ} {x : ℕ},
    x ∈ sUnionAux n l m ↔ x ∈ l ∨ x ∈ m
  | 0, l, m, x => by simp [sUnionAux]
  | n + 1, [], m, x => by simp [sUnionAux]
  | n + 1, a :: s, [], x => by simp [sUnionAux]
  | n + 1, a :: s, b :: t, x => by
    unfold sUnionAux
    split_ifs with h₁ h₂
    · rw [List.mem_cons, mem_sUnionAux n, List.mem_cons, List.mem_cons]
      tauto
    · rw [List.mem_cons, mem_sUnionAux n, List.mem_cons, List.mem_cons]
      tauto
    · have hab : a = b := by omega
      subst hab
      rw [List.mem_cons, mem_sUnionAux n, List.mem_cons, List.mem_cons]
      tauto

theorem mem_sUnion {l m : List ℕ} {x : ℕ} : x ∈ sUnion l m ↔ x ∈ l ∨ x ∈ m :=
  mem_sUnionAux _

theorem sorted_sUnionAux : ∀ (n : ℕ) {l m : List ℕ}, l.length + m.length ≤ n →
    l.Pairwise (· < ·) → m.Pairwise (· < ·) → (sUnionAux n l m).Pairwise (· < ·)
  | 0, l, m, hn, hl, hm => by
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm0 : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl0; subst hm0
    simp [sUnionAux]
  | n + 1, [], m, _, _, hm => by simpa [sUnionAux] using hm
  | n + 1, a :: s, [], _, hl, _ => by simpa [sUnionAux] using hl
  | n + 1, a :: s, b :: t, hn, hl, hm => by
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hl
    obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hm
    simp only [List.length_cons] at hn
    unfold sUnionAux
    split_ifs with h₁ h₂
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
        sorted_sUnionAux n (by simp only [List.length_cons]; omega) hs hm⟩
      rcases (mem_sUnionAux n).mp hx with h | h
      · exact ha x h
      · rcases List.mem_cons.mp h with rfl | h
        · exact h₁
        · exact h₁.trans (hb x h)
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
        sorted_sUnionAux n (by simp only [List.length_cons]; omega) hl ht⟩
      rcases (mem_sUnionAux n).mp hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact h₂
        · exact h₂.trans (ha x h)
      · exact hb x h
    · have hab : a = b := by omega
      subst hab
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, sorted_sUnionAux n (by omega) hs ht⟩
      rcases (mem_sUnionAux n).mp hx with h | h
      · exact ha x h
      · exact hb x h

theorem sorted_sUnion {l m : List ℕ} (hl : l.Pairwise (· < ·)) (hm : m.Pairwise (· < ·)) :
    (sUnion l m).Pairwise (· < ·) :=
  sorted_sUnionAux _ le_rfl hl hm

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Unit walks in index coordinates

For a grid whose abscissae and ordinates are the values of strictly increasing maps `gx` and
`gy` on `{0, …, nx - 1}` and `{0, …, ny - 1}`, every up-right unit walk between grid points
follows one of the walks listed by `indexWalks`, in index coordinates (`UpWalk.index`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-- The unit walks with at most `n` steps on the grid of pairs of naturals that go right and up from
`(i, j)` to `(i', j')`, each given by the lists of the lower left corners of its horizontal and of
its vertical unit edges, by recursion on `n` so that the kernel can evaluate them. -/
@[expose] public def indexWalksAux : ℕ → ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, i, j, i', j' => if i = i' ∧ j = j' then [([], [])] else []
  | n + 1, i, j, i', j' =>
    (if i = i' ∧ j = j' then [([], [])] else []) ++
    (if i < i' then (indexWalksAux n (i + 1) j i' j').map fun w => ((i, j) :: w.1, w.2)
      else []) ++
    (if j < j' then (indexWalksAux n i (j + 1) i' j').map fun w => (w.1, (i, j) :: w.2) else [])

/-- All unit walks on the grid of pairs of naturals that go right and up from `(i, j)` to
`(i', j')`, each given by the lists of the lower left corners of its horizontal and of its vertical
unit edges. -/
@[expose] public def indexWalks (i j i' j' : ℕ) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  indexWalksAux ((i' - i) + (j' - j)) i j i' j'

-- In the image of a strictly increasing map on `{0, …, n - 1}`, the element after the value at `i`
-- is the value at `i + 1`.
theorem Consecutive.image_succ {g : ℕ → ℝ} (hg : StrictMono g) {n i : ℕ} {b : ℝ}
    (h : Consecutive ((Finset.range n).image g) (g i) b) : b = g (i + 1) ∧ i + 1 < n := by
  obtain ⟨-, hb, hlt, hgap⟩ := h
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
  have hk' : k < n := Finset.mem_range.mp hk
  have hik : i < k := hg.lt_iff_lt.mp hlt
  have hle : k ≤ i + 1 := by
    by_contra hc
    have hc := lt_of_not_ge hc
    rcases hgap (g (i + 1)) (Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega))) with
      c | c
    · exact absurd (hg.le_iff_le.mp c) (by omega)
    · exact absurd (hg.le_iff_le.mp c) (by omega)
  have : k = i + 1 := by omega
  subst this
  exact ⟨rfl, hk'⟩

theorem mem_indexWalks_refl (i j : ℕ) : ([], []) ∈ indexWalks i j i j := by
  simp [indexWalks, indexWalksAux]

theorem mem_indexWalks_right {i j i' j' : ℕ} (h : i < i') {W : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hW : W ∈ indexWalks (i + 1) j i' j') : ((i, j) :: W.1, W.2) ∈ indexWalks i j i' j' := by
  unfold indexWalks at hW ⊢
  rw [show (i' - i) + (j' - j) = ((i' - (i + 1)) + (j' - j)) + 1 by omega, indexWalksAux]
  simp only [h, ↓reduceIte, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨W, hW, rfl⟩)

theorem mem_indexWalks_up {i j i' j' : ℕ} (h : j < j') {W : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hW : W ∈ indexWalks i (j + 1) i' j') : (W.1, (i, j) :: W.2) ∈ indexWalks i j i' j' := by
  unfold indexWalks at hW ⊢
  rw [show (i' - i) + (j' - j) = ((i' - i) + (j' - (j + 1))) + 1 by omega, indexWalksAux]
  simp only [h, ↓reduceIte, List.mem_append, List.mem_map]
  exact Or.inr ⟨W, hW, rfl⟩

-- The horizontal unit edge with lower-left corner of index `e`.
def hEdge (gx gy : ℕ → ℝ) (e : ℕ × ℕ) : (ℝ × ℝ) × ℝ := ((gx e.1, gx (e.1 + 1)), gy e.2)

-- The vertical unit edge with lower-left corner of index `e`.
def vEdge (gx gy : ℕ → ℝ) (e : ℕ × ℕ) : (ℝ × ℝ) × ℝ := ((gy e.2, gy (e.2 + 1)), gx e.1)

-- Unit walks in index coordinates. An up-right unit walk between grid points follows one of the
-- walks of `indexWalks`.
theorem UpWalk.index {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy) {nx ny : ℕ}
    {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {Eh Ev : List ((ℝ × ℝ) × ℝ)}
    (w : UpWalk ((Finset.range nx).image gx) ((Finset.range ny).image gy) U p q Eh Ev) :
    ∀ i j i' j' : ℕ, p = (gx i, gy j) → q = (gx i', gy j') →
      ∃ W ∈ indexWalks i j i' j', Eh = W.1.map (hEdge gx gy) ∧ Ev = W.2.map (vEdge gx gy) := by
  induction w with
  | refl p =>
    intro i j i' j' hp hq
    rw [hp] at hq
    have h₁ : i = i' := hx.injective (congrArg Prod.fst hq)
    have h₂ : j = j' := hy.injective (congrArg Prod.snd hq)
    subst h₁; subst h₂
    exact ⟨([], []), mem_indexWalks_refl i j, rfl, rfl⟩
  | @right p q Eh Ev b hb hm w' ih =>
    intro i j i' j' hp hq
    subst hp
    obtain ⟨hb', -⟩ := Consecutive.image_succ hx hb
    obtain ⟨W, hW, e₁, e₂⟩ := ih (i + 1) j i' j' (by rw [hb']) hq
    have hle := w'.le
    rw [hq, hb'] at hle
    have hi : i < i' := by
      have := hx.le_iff_le.mp hle.1
      omega
    refine ⟨((i, j) :: W.1, W.2), mem_indexWalks_right hi hW, ?_, e₂⟩
    rw [e₁, hb']
    rfl
  | @up p q Eh Ev b hb hm w' ih =>
    intro i j i' j' hp hq
    subst hp
    obtain ⟨hb', -⟩ := Consecutive.image_succ hy hb
    obtain ⟨W, hW, e₁, e₂⟩ := ih i (j + 1) i' j' (by rw [hb']) hq
    have hle := w'.le
    rw [hq, hb'] at hle
    have hj : j < j' := by
      have := hy.le_iff_le.mp hle.2
      omega
    refine ⟨(W.1, (i, j) :: W.2), mem_indexWalks_up hj hW, e₁, ?_⟩
    rw [e₂, hb']
    rfl

/-- The code `j * B + i` of the horizontal unit edge with lower left corner `(i, j)`. -/
@[expose] public def hCode (B : ℕ) (e : ℕ × ℕ) : ℕ := e.2 * B + e.1

/-- The code `i * B + j` of the vertical unit edge with lower left corner `(i, j)`. -/
@[expose] public def vCode (B : ℕ) (e : ℕ × ℕ) : ℕ := e.1 * B + e.2

-- Bounds on the corners of the unit edges of an index walk, and the codes of its horizontal and of
-- its vertical unit edges increase strictly along the walk.
theorem indexWalksAux_spec (B : ℕ) : ∀ (n i j i' j' : ℕ), ∀ W ∈ indexWalksAux n i j i' j',
    i ≤ i' ∧ j ≤ j' ∧ (∀ e ∈ W.1, i ≤ e.1 ∧ e.1 < i' ∧ j ≤ e.2 ∧ e.2 ≤ j') ∧
      (∀ e ∈ W.2, i ≤ e.1 ∧ e.1 ≤ i' ∧ j ≤ e.2 ∧ e.2 < j') ∧
      (W.1.map (hCode B)).Pairwise (· < ·) ∧ (W.2.map (vCode B)).Pairwise (· < ·) := by
  intro n
  induction n with
  | zero =>
    intro i j i' j' W hW
    simp only [indexWalksAux] at hW
    split_ifs at hW with h
    · rcases List.mem_singleton.mp hW with rfl
      obtain ⟨rfl, rfl⟩ := h
      simp
    · exact absurd hW List.not_mem_nil
  | succ n ih =>
    intro i j i' j' W hW
    simp only [indexWalksAux, List.mem_append] at hW
    rcases hW with (hW | hW) | hW
    · split_ifs at hW with h
      · rcases List.mem_singleton.mp hW with rfl
        obtain ⟨rfl, rfl⟩ := h
        simp
      · exact absurd hW List.not_mem_nil
    · split_ifs at hW with hi
      · obtain ⟨W', hW', rfl⟩ := List.mem_map.mp hW
        obtain ⟨h₁, h₂, b₁, b₂, s₁, s₂⟩ := ih (i + 1) j i' j' W' hW'
        refine ⟨by omega, h₂, fun e he => ?_, fun e he => ?_, ?_, s₂⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨le_rfl, hi, le_rfl, h₂⟩
          · have := b₁ e he; exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩
        · have := b₂ e he; exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩
        · rw [List.map_cons]
          refine List.pairwise_cons.mpr ⟨fun c hc => ?_, s₁⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          have := b₁ e he
          simp only [hCode]
          nlinarith [this.1, this.2.2.1]
      · exact absurd hW List.not_mem_nil
    · split_ifs at hW with hj
      · obtain ⟨W', hW', rfl⟩ := List.mem_map.mp hW
        obtain ⟨h₁, h₂, b₁, b₂, s₁, s₂⟩ := ih i (j + 1) i' j' W' hW'
        refine ⟨h₁, by omega, fun e he => ?_, fun e he => ?_, s₁, ?_⟩
        · have := b₁ e he; exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨le_rfl, h₁, le_rfl, hj⟩
          · have := b₂ e he; exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
        · rw [List.map_cons]
          refine List.pairwise_cons.mpr ⟨fun c hc => ?_, s₂⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          have := b₂ e he
          simp only [vCode]
          nlinarith [this.1, this.2.2.1]
      · exact absurd hW List.not_mem_nil

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Routes across one grid cell

If a grid network of axis-parallel segments contains a shortest route from the upper-left to the
lower-right corner of one grid cell, it contains the midpoints of the top and the right side of the
cell or those of its left and its bottom side (`ShortestRoute.cell`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

-- If a unit walk in `U` leads from the lower-left to the upper-right corner of one grid cell, `U`
-- contains the midpoints of the bottom and the right side of the cell or those of its left and its
-- top side.
theorem UpWalk.cell {Sx Sy : Finset ℝ} {U : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hx : Consecutive Sx a b) (hy : Consecutive Sy c d) {Eh Ev : List ((ℝ × ℝ) × ℝ)}
    (w : UpWalk Sx Sy U (a, c) (b, d) Eh Ev) :
    (((a + b) / 2, c) ∈ U ∧ (b, (c + d) / 2) ∈ U) ∨
      ((a, (c + d) / 2) ∈ U ∧ ((a + b) / 2, d) ∈ U) := by
  generalize hp : ((a, c) : ℝ × ℝ) = p at w
  generalize hq : ((b, d) : ℝ × ℝ) = q at w
  cases w with
  | refl =>
    rw [← hq] at hp
    exact absurd (congrArg Prod.fst hp) (ne_of_lt hx.2.2.1)
  | @right p₀ q₀ Eh₀ Ev₀ b₁ hb₁ hm₁ w₁ =>
    subst hp
    have e₁ : b₁ = b := hb₁.unique hx
    subst e₁
    left
    refine ⟨hm₁, ?_⟩
    generalize hp' : ((b₁, c) : ℝ × ℝ) = p' at w₁
    cases w₁ with
    | refl =>
      rw [← hq] at hp'
      exact absurd (congrArg Prod.snd hp') (ne_of_lt hy.2.2.1)
    | right b₂ hb₂ _ w₂ =>
      subst hp'
      have := w₂.le
      rw [← hq] at this
      exact absurd (hb₂.2.2.1.trans_le this.1) (lt_irrefl _)
    | up b₂ hb₂ hm₂ w₂ =>
      subst hp'
      have e₂ : b₂ = d := hb₂.unique hy
      subst e₂
      exact hm₂
  | @up p₀ q₀ Eh₀ Ev₀ b₁ hb₁ hm₁ w₁ =>
    subst hp
    have e₁ : b₁ = d := hb₁.unique hy
    subst e₁
    right
    refine ⟨hm₁, ?_⟩
    generalize hp' : ((a, b₁) : ℝ × ℝ) = p' at w₁
    cases w₁ with
    | refl =>
      rw [← hq] at hp'
      exact absurd (congrArg Prod.fst hp') (ne_of_lt hx.2.2.1)
    | right b₂ hb₂ hm₂ w₂ =>
      subst hp'
      have e₂ : b₂ = b := hb₂.unique hx
      subst e₂
      exact hm₂
    | up b₂ hb₂ _ w₂ =>
      subst hp'
      have := w₂.le
      rw [← hq] at this
      exact absurd (hb₂.2.2.1.trans_le this.2) (lt_irrefl _)

-- Routes across one grid cell. If a grid network of axis-parallel segments contains a shortest
-- route from the upper-left corner `(a, d)` to the lower-right corner `(b, c)` of one grid cell, it
-- contains the midpoints of the top and the right side of the cell or those of its left and its
-- bottom side.
theorem ShortestRoute.cell {Sx Sy : Finset ℝ} {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) (hG : GridNet Sx Sy M) {a b c d : ℝ}
    (hx : Consecutive Sx a b) (hy : Consecutive Sy c d)
    (h : ShortestRoute (netUnion M) (a, d) (b, c)) :
    (((a + b) / 2, d) ∈ netUnion M ∧ (b, (c + d) / 2) ∈ netUnion M) ∨
      ((a, (c + d) / 2) ∈ netUnion M ∧ ((a + b) / 2, c) ∈ netUnion M) := by
  have hf := h.flipY
  have hy' := hy.neg
  obtain ⟨Eh, Ev, w⟩ := ShortestRoute.upWalk (flipNet_axis hM) hG.flipNet _ _ _ le_rfl
    ⟨hx.1, hy'.1⟩ ⟨hx.2.1, hy'.2.1⟩ ⟨le_of_lt hx.2.2.1, le_of_lt hy'.2.2.1⟩ hf
  have key := UpWalk.cell hx hy' w
  have conv : ∀ z : ℝ × ℝ, Internal.flipY z ∈ netUnion (flipNet M) →
      z ∈ netUnion M :=
    fun z hz => mem_netUnion_flipNet.mp hz
  rcases key with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    refine ⟨conv _ (by simpa [Internal.flipY] using h₁), conv _ ?_⟩
    have e : Internal.flipY (b, (c + d) / 2) = (b, (-d + -c) / 2) := by
      simp only [Internal.flipY, Prod.map_apply, id_eq, Prod.mk.injEq, true_and]; ring
    rw [e]; exact h₂
  · right
    refine ⟨conv _ ?_, conv _ (by simpa [Internal.flipY] using h₂)⟩
    have e : Internal.flipY (a, (c + d) / 2) = (a, (-d + -c) / 2) := by
      simp only [Internal.flipY, Prod.map_apply, id_eq, Prod.mk.injEq, true_and]; ring
    rw [e]; exact h₁

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Lengths of index edges

On a grid given by strictly increasing maps `gx` and `gy`, distinct index edges in the range of the
grid whose midpoints lie in a network of axis-parallel segments on this grid give a lower bound on
its length (`sum_index_le_netLength`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

theorem hEdge_injective {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy) :
    Function.Injective (hEdge gx gy) := by
  intro a b h
  simp only [hEdge, Prod.mk.injEq] at h
  exact Prod.ext (hx.injective h.1.1) (hy.injective h.2)

theorem vEdge_injective {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy) :
    Function.Injective (vEdge gx gy) := by
  intro a b h
  simp only [vEdge, Prod.mk.injEq] at h
  exact Prod.ext (hx.injective h.2) (hy.injective h.1.1)

-- Lengths of index edges. For a grid network `N` on the grid of `gx` and `gy` and duplicate-free
-- lists `H` and `V` of index edges (lower-left corners `(i, j)` with `i + 1 < nx`, resp. `j + 1 <
-- ny`) whose midpoints lie in the network, the total length of the edges is at most the length of
-- the network.
theorem sum_index_le_netLength {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy)
    {nx ny : ℕ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)
    (hG : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy) N)
    (H V : List (ℕ × ℕ)) (hH : H.Nodup) (hV : V.Nodup)
    (hHr : ∀ e ∈ H, e.1 + 1 < nx) (hVr : ∀ e ∈ V, e.2 + 1 < ny)
    (hHc : ∀ e ∈ H, ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion N)
    (hVc : ∀ e ∈ V, (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion N) :
    (H.map fun e => gx (e.1 + 1) - gx e.1).sum + (V.map fun e => gy (e.2 + 1) - gy e.2).sum ≤
      netLength N := by
  have hcons : ∀ (g : ℕ → ℝ) (hg : StrictMono g) (n i : ℕ), i + 1 < n →
      Consecutive ((Finset.range n).image g) (g i) (g (i + 1)) := by
    intro g hg n i hi
    refine ⟨Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega)),
      Finset.mem_image_of_mem g (Finset.mem_range.mpr hi), hg (Nat.lt_succ_self i), ?_⟩
    intro c hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
    rcases le_or_gt k i with h | h
    · exact Or.inl (hg.monotone h)
    · exact Or.inr (hg.monotone (by omega))
  have key := sum_unitEdges_le_netLength hN hG (H.map (hEdge gx gy)) (V.map (vEdge gx gy))
    ((List.nodup_map_iff (hEdge_injective hx hy)).mpr hH)
    ((List.nodup_map_iff (vEdge_injective hx hy)).mpr hV)
    (by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨hcons gx hx nx e'.1 (hHr e' he'), hHc e' he'⟩)
    (by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨hcons gy hy ny e'.2 (hVr e' he'), hVc e' he'⟩)
  simpa [List.map_map, Function.comp_def, hEdge, vEdge] using key

/-- The lower left corner `(i, j)` of the horizontal unit edge with the code `j * B + i`, for
`i < B`. -/
@[expose] public def hDecode (B c : ℕ) : ℕ × ℕ := (c % B, c / B)

/-- The lower left corner `(i, j)` of the vertical unit edge with the code `i * B + j`, for
`j < B`. -/
@[expose] public def vDecode (B c : ℕ) : ℕ × ℕ := (c / B, c % B)

theorem hDecode_hCode {B : ℕ} {e : ℕ × ℕ} (h : e.1 < B) : hDecode B (hCode B e) = e := by
  have hB : 0 < B := by omega
  simp only [hDecode, hCode]
  refine Prod.ext ?_ ?_
  · simp [Nat.add_mod, Nat.mod_eq_of_lt h]
  · simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h, Nat.zero_add]

theorem vDecode_vCode {B : ℕ} {e : ℕ × ℕ} (h : e.2 < B) : vDecode B (vCode B e) = e := by
  have hB : 0 < B := by omega
  simp only [vDecode, vCode]
  refine Prod.ext ?_ ?_
  · simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h, Nat.zero_add]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt h]

/-- The merged codes of those horizontal unit edges of a list of index walks that the test `keep`
accepts. -/
@[expose] public def unionH (B : ℕ) (keep : ℕ × ℕ → Bool)
    (Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : List ℕ :=
  Ws.foldr (fun W acc => sUnion ((W.1.filter keep).map (hCode B)) acc) []

/-- The merged codes of those vertical unit edges of a list of index walks that the test `keep`
accepts. -/
@[expose] public def unionV (B : ℕ) (keep : ℕ × ℕ → Bool)
    (Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : List ℕ :=
  Ws.foldr (fun W acc => sUnion ((W.2.filter keep).map (vCode B)) acc) []

theorem mem_unionH {B : ℕ} {keep : ℕ × ℕ → Bool} {Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    {c : ℕ} : c ∈ unionH B keep Ws ↔ ∃ W ∈ Ws, ∃ e ∈ W.1, keep e = true ∧ hCode B e = c := by
  induction Ws with
  | nil => simp [unionH]
  | cons W Ws ih =>
    simp only [unionH, List.foldr_cons] at ih ⊢
    rw [mem_sUnion, ih]
    simp only [List.mem_map, List.mem_filter, List.mem_cons]
    constructor
    · rintro (⟨e, ⟨he, hk⟩, rfl⟩ | ⟨W', hW', e, he, hk, rfl⟩)
      · exact ⟨W, Or.inl rfl, e, he, hk, rfl⟩
      · exact ⟨W', Or.inr hW', e, he, hk, rfl⟩
    · rintro ⟨W', rfl | hW', e, he, hk, rfl⟩
      · exact Or.inl ⟨e, ⟨he, hk⟩, rfl⟩
      · exact Or.inr ⟨W', hW', e, he, hk, rfl⟩

theorem mem_unionV {B : ℕ} {keep : ℕ × ℕ → Bool} {Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    {c : ℕ} : c ∈ unionV B keep Ws ↔ ∃ W ∈ Ws, ∃ e ∈ W.2, keep e = true ∧ vCode B e = c := by
  induction Ws with
  | nil => simp [unionV]
  | cons W Ws ih =>
    simp only [unionV, List.foldr_cons] at ih ⊢
    rw [mem_sUnion, ih]
    simp only [List.mem_map, List.mem_filter, List.mem_cons]
    constructor
    · rintro (⟨e, ⟨he, hk⟩, rfl⟩ | ⟨W', hW', e, he, hk, rfl⟩)
      · exact ⟨W, Or.inl rfl, e, he, hk, rfl⟩
      · exact ⟨W', Or.inr hW', e, he, hk, rfl⟩
    · rintro ⟨W', rfl | hW', e, he, hk, rfl⟩
      · exact Or.inl ⟨e, ⟨he, hk⟩, rfl⟩
      · exact Or.inr ⟨W', hW', e, he, hk, rfl⟩

theorem sorted_unionH {B : ℕ} {keep : ℕ × ℕ → Bool} {Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    (hWs : ∀ W ∈ Ws, (W.1.map (hCode B)).Pairwise (· < ·)) :
    (unionH B keep Ws).Pairwise (· < ·) := by
  induction Ws with
  | nil => simp [unionH]
  | cons W Ws ih =>
    simp only [unionH, List.foldr_cons] at ih ⊢
    refine sorted_sUnion ?_ (ih fun W' hW' => hWs W' (List.mem_cons_of_mem W hW'))
    have := hWs W List.mem_cons_self
    rw [List.pairwise_map] at this ⊢
    exact this.sublist List.filter_sublist

theorem sorted_unionV {B : ℕ} {keep : ℕ × ℕ → Bool} {Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    (hWs : ∀ W ∈ Ws, (W.2.map (vCode B)).Pairwise (· < ·)) :
    (unionV B keep Ws).Pairwise (· < ·) := by
  induction Ws with
  | nil => simp [unionV]
  | cons W Ws ih =>
    simp only [unionV, List.foldr_cons] at ih ⊢
    refine sorted_sUnion ?_ (ih fun W' hW' => hWs W' (List.mem_cons_of_mem W hW'))
    have := hWs W List.mem_cons_self
    rw [List.pairwise_map] at this ⊢
    exact this.sublist List.filter_sublist

-- Union bound. For index walks in the grid whose kept edges have their midpoints in a grid network,
-- the total length of the distinct kept edges, read from the merged codes, is at most the length of
-- the network. The codes have to increase along every walk, and `B` has to exceed the first index
-- of every horizontal and the second index of every vertical edge.
theorem union_le_netLength {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy)
    {nx ny : ℕ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)
    (hG : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy) N)
    (B : ℕ) (keepH keepV : ℕ × ℕ → Bool) (Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hBh : ∀ W ∈ Ws, ∀ e ∈ W.1, e.1 < B) (hBv : ∀ W ∈ Ws, ∀ e ∈ W.2, e.2 < B)
    (hsh : ∀ W ∈ Ws, (W.1.map (hCode B)).Pairwise (· < ·))
    (hsv : ∀ W ∈ Ws, (W.2.map (vCode B)).Pairwise (· < ·))
    (hrh : ∀ W ∈ Ws, ∀ e ∈ W.1, e.1 + 1 < nx) (hrv : ∀ W ∈ Ws, ∀ e ∈ W.2, e.2 + 1 < ny)
    (hch : ∀ W ∈ Ws, ∀ e ∈ W.1, keepH e = true →
      ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion N)
    (hcv : ∀ W ∈ Ws, ∀ e ∈ W.2, keepV e = true →
      (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion N) :
    ((unionH B keepH Ws).map fun c => gx ((hDecode B c).1 + 1) - gx (hDecode B c).1).sum +
      ((unionV B keepV Ws).map fun c => gy ((vDecode B c).2 + 1) - gy (vDecode B c).2).sum ≤
      netLength N := by
  -- Every merged code is the code of a kept edge of some walk.
  have hmemH : ∀ c ∈ unionH B keepH Ws, ∃ W ∈ Ws, ∃ e ∈ W.1, keepH e = true ∧
      hDecode B c = e := by
    intro c hc
    obtain ⟨W, hW, e, he, hk, rfl⟩ := mem_unionH.mp hc
    exact ⟨W, hW, e, he, hk, hDecode_hCode (hBh W hW e he)⟩
  have hmemV : ∀ c ∈ unionV B keepV Ws, ∃ W ∈ Ws, ∃ e ∈ W.2, keepV e = true ∧
      vDecode B c = e := by
    intro c hc
    obtain ⟨W, hW, e, he, hk, rfl⟩ := mem_unionV.mp hc
    exact ⟨W, hW, e, he, hk, vDecode_vCode (hBv W hW e he)⟩
  have hnodH : ((unionH B keepH Ws).map (hDecode B)).Nodup := by
    refine (sorted_unionH hsh).nodup.map_on fun c hc c' hc' h => ?_
    obtain ⟨W, hW, e, he, -, rfl⟩ := mem_unionH.mp hc
    obtain ⟨W', hW', e', he', -, rfl⟩ := mem_unionH.mp hc'
    rw [hDecode_hCode (hBh W hW e he), hDecode_hCode (hBh W' hW' e' he')] at h
    rw [h]
  have hnodV : ((unionV B keepV Ws).map (vDecode B)).Nodup := by
    refine (sorted_unionV hsv).nodup.map_on fun c hc c' hc' h => ?_
    obtain ⟨W, hW, e, he, -, rfl⟩ := mem_unionV.mp hc
    obtain ⟨W', hW', e', he', -, rfl⟩ := mem_unionV.mp hc'
    rw [vDecode_vCode (hBv W hW e he), vDecode_vCode (hBv W' hW' e' he')] at h
    rw [h]
  have key := sum_index_le_netLength hx hy hN hG _ _ hnodH hnodV
    (by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      obtain ⟨W, hW, e, he, -, h⟩ := hmemH c hc
      rw [h]; exact hrh W hW e he)
    (by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      obtain ⟨W, hW, e, he, -, h⟩ := hmemV c hc
      rw [h]; exact hrv W hW e he)
    (by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      obtain ⟨W, hW, e, he, hk, h⟩ := hmemH c hc
      rw [h]; exact hch W hW e he hk)
    (by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      obtain ⟨W, hW, e, he, hk, h⟩ := hmemV c hc
      rw [h]; exact hcv W hW e he hk)
  simpa [List.map_map, Function.comp_def] using key

/-- For strictly increasing maps `xc` and `yc` that turn indices into grid coordinates, whether the
segment `t` with natural coordinates covers the horizontal unit edge with lower left corner `e`. -/
@[expose] public def coversH (xc yc : ℕ → ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (t.1.2 = t.2.2 ∧ t.1.2 = yc e.2 ∧ min t.1.1 t.2.1 ≤ xc e.1 ∧
    xc (e.1 + 1) ≤ max t.1.1 t.2.1)

/-- For strictly increasing maps `xc` and `yc` that turn indices into grid coordinates, whether the
segment `t` with natural coordinates covers the vertical unit edge with lower left corner `e`. -/
@[expose] public def coversV (xc yc : ℕ → ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (t.1.1 = t.2.1 ∧ t.1.1 = xc e.1 ∧ min t.1.2 t.2.2 ≤ yc e.2 ∧
    yc (e.2 + 1) ≤ max t.1.2 t.2.2)

theorem nat_between {xc : ℕ → ℕ} (hxc : StrictMono xc) {i k : ℕ} (h₁ : xc i < xc k)
    (h₂ : xc k < xc (i + 1)) : False := by
  have a := hxc.lt_iff_lt.mp h₁
  have b := hxc.lt_iff_lt.mp h₂
  omega

-- Let `t` be an axis-parallel source segment whose ends have their abscissae among the values of
-- `xc`. If the midpoint of a placed horizontal index edge lies on the placed copy of `t`, then `t`
-- covers the edge.
theorem coversH_of_mem {xc yc : ℕ → ℕ} (hxc : StrictMono xc) {x y σ : ℝ} (hσ : 0 < σ)
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (hax : t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hgx : ∀ c ∈ [t.1.1, t.2.1], ∃ k, xc k = c) {e : ℕ × ℕ}
    (hm : ((x + σ * xc e.1 + (x + σ * xc (e.1 + 1))) / 2, y + σ * yc e.2) ∈
      segment ℝ (place x y σ t.1) (place x y σ t.2)) :
    coversH xc yc t e = true := by
  have hlt : (xc e.1 : ℝ) < xc (e.1 + 1) := by exact_mod_cast hxc (Nat.lt_succ_self _)
  rcases hax with hv | hh
  · exfalso
    have hv' : (place x y σ t.1).1 = (place x y σ t.2).1 := by simp [place, hv]
    obtain ⟨e₁, -⟩ := (mem_segment_of_fst_eq hv').mp hm
    simp only [place] at e₁
    obtain ⟨k, hk⟩ := hgx t.1.1 (by simp)
    have hmid : ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 = xc k := by
      rw [hk]; field_simp at e₁ ⊢; nlinarith
    have a : (xc e.1 : ℝ) < xc k := by linarith
    have b : (xc k : ℝ) < xc (e.1 + 1) := by linarith
    exact nat_between hxc (by exact_mod_cast a) (by exact_mod_cast b)
  · have hh' : (place x y σ t.1).2 = (place x y σ t.2).2 := by simp [place, hh]
    obtain ⟨e₁, e₂⟩ := (mem_segment_of_snd_eq hh').mp hm
    simp only [place] at e₁ e₂
    have hy : (t.1.2 : ℝ) = yc e.2 := by
      have := e₁; field_simp at this; nlinarith
    have hy' : t.1.2 = yc e.2 := by exact_mod_cast hy
    obtain ⟨k₁, hk₁⟩ := hgx t.1.1 (by simp)
    obtain ⟨k₂, hk₂⟩ := hgx t.2.1 (by simp)
    -- The source abscissae of the segment bracket the edge.
    have hin : ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 ∈ uIcc (t.1.1 : ℝ) t.2.1 := by
      rw [mem_uIcc] at e₂ ⊢
      rcases e₂ with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith
    have hlo : min t.1.1 t.2.1 ≤ xc e.1 := by
      by_contra hc
      have hc' : xc e.1 < min t.1.1 t.2.1 := lt_of_not_ge hc
      rcases min_choice t.1.1 t.2.1 with hm' | hm' <;> rw [hm'] at hc'
      · rw [← hk₁] at hc'
        have : (min (t.1.1 : ℝ) t.2.1) ≤ ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 := hin.1
        have hmin : min (t.1.1 : ℝ) t.2.1 = t.1.1 := by
          rw [min_eq_left]; exact_mod_cast (min_eq_left_iff.mp hm')
        rw [hmin, ← hk₁] at this
        have h₃ : (xc k₁ : ℝ) < xc (e.1 + 1) := by linarith
        exact nat_between hxc hc' (by exact_mod_cast h₃)
      · rw [← hk₂] at hc'
        have : (min (t.1.1 : ℝ) t.2.1) ≤ ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 := hin.1
        have hmin : min (t.1.1 : ℝ) t.2.1 = t.2.1 := by
          rw [min_eq_right]; exact_mod_cast (min_eq_right_iff.mp hm')
        rw [hmin, ← hk₂] at this
        have h₃ : (xc k₂ : ℝ) < xc (e.1 + 1) := by linarith
        exact nat_between hxc hc' (by exact_mod_cast h₃)
    have hhi : xc (e.1 + 1) ≤ max t.1.1 t.2.1 := by
      by_contra hc
      have hc' : max t.1.1 t.2.1 < xc (e.1 + 1) := lt_of_not_ge hc
      rcases max_choice t.1.1 t.2.1 with hm' | hm' <;> rw [hm'] at hc'
      · rw [← hk₁] at hc'
        have : ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 ≤ max (t.1.1 : ℝ) t.2.1 := hin.2
        have hmax : max (t.1.1 : ℝ) t.2.1 = t.1.1 := by
          rw [max_eq_left]; exact_mod_cast (max_eq_left_iff.mp hm')
        rw [hmax, ← hk₁] at this
        have h₃ : (xc e.1 : ℝ) < xc k₁ := by linarith
        exact nat_between hxc (by exact_mod_cast h₃) hc'
      · rw [← hk₂] at hc'
        have : ((xc e.1 : ℝ) + xc (e.1 + 1)) / 2 ≤ max (t.1.1 : ℝ) t.2.1 := hin.2
        have hmax : max (t.1.1 : ℝ) t.2.1 = t.2.1 := by
          rw [max_eq_right]; exact_mod_cast (max_eq_right_iff.mp hm')
        rw [hmax, ← hk₂] at this
        have h₃ : (xc e.1 : ℝ) < xc k₂ := by linarith
        exact nat_between hxc (by exact_mod_cast h₃) hc'
    simp only [coversH, decide_eq_true_eq]
    exact ⟨hh, hy', hlo, hhi⟩

theorem swap_mem_segment {a b z : ℝ × ℝ} :
    z.swap ∈ segment ℝ a.swap b.swap ↔ z ∈ segment ℝ a b := by
  rw [mem_segment_iff_wbtw, mem_segment_iff_wbtw]
  have h := (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv.wbtw_map_iff (x := a) (y := z) (z := b)
  exact h

-- The vertical version of `coversH_of_mem`, for a segment whose ends have their ordinates among the
-- values of `yc`; it follows by exchanging the coordinates.
theorem coversV_of_mem {xc yc : ℕ → ℕ} (hyc : StrictMono yc) {x y σ : ℝ} (hσ : 0 < σ)
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (hax : t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hgy : ∀ c ∈ [t.1.2, t.2.2], ∃ k, yc k = c) {e : ℕ × ℕ}
    (hm : (x + σ * xc e.1, (y + σ * yc e.2 + (y + σ * yc (e.2 + 1))) / 2) ∈
      segment ℝ (place x y σ t.1) (place x y σ t.2)) :
    coversV xc yc t e = true := by
  have h := coversH_of_mem (xc := yc) (yc := xc) (x := y) (y := x) hyc hσ
    (t := (t.1.swap, t.2.swap)) (e := e.swap) (hax.symm) (by simpa using hgy)
    (by
      have := swap_mem_segment.mpr hm
      simpa [place] using this)
  simpa [coversH, coversV, and_comm, and_left_comm, and_assoc] using h

theorem projNet_append (f g : ℝ → ℝ) (A B : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    projNet f g (A ++ B) = projNet f g A ++ projNet f g B :=
  List.map_append

-- Moving a grid network by maps that fix the coordinates of the grid changes nothing.
theorem projNet_eq_self {Sx Sy : Finset ℝ} {f g : ℝ → ℝ} (hf : ∀ x ∈ Sx, f x = x)
    (hg : ∀ y ∈ Sy, g y = y) {M : List ((ℝ × ℝ) × (ℝ × ℝ))} (hG : GridNet Sx Sy M) :
    projNet f g M = M := by
  unfold projNet
  conv_rhs => rw [← List.map_id M]
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hG s hs
  exact Prod.ext (Prod.ext (hf _ h₁) (hg _ h₃)) (Prod.ext (hf _ h₂) (hg _ h₄))

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## The finite check on a gadget's coarse grid

Let the grey points of a gadget have the grid indices `(i, j + 1)` and `(i + 1, j)`, and its black
points the indices `(0, 0)` and `(I, J)`, with `i + 1 ≤ I < 16` and `j + 1 ≤ J < 16`, and let `xc`
and `yc` be strictly increasing. Then `GridCheck xc yc F₀ i j I J ℓ` states that, for every choice
of index walks for the five grey routes, the distinct unit edges of the walks that no free segment
of `F₀` covers have a total length of at least `ℓ`, in units of the source. In general it compares
`ℓ` with `gridWt` for all these choices. It is stated so that kernel reduction decides it. `extend`
turns a nonempty strictly increasing list of grid coordinates into a strictly increasing map on all
naturals (`extend_strictMono`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

/-- The `k`-th element of the list `l`, or `l.sum + k` if `k` is past its end. -/
@[expose] public def extend (l : List ℕ) (k : ℕ) : ℕ := l.getD k (l.sum + k)

theorem getD_le_sum {l : List ℕ} {k : ℕ} (hk : k < l.length) : l.getD k 0 ≤ l.sum := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.le_sum_of_mem (List.getElem_mem hk)

theorem extend_strictMono {l : List ℕ} (hl : l ≠ []) (h : l.SortedLT) : StrictMono (extend l) := by
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold extend
  rcases lt_trichotomy (k + 1) l.length with hk | hk | hk
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
    exact h.strictMono_get (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩) (Nat.lt_succ_self k)
  · have h₁ := getD_le_sum (l := l) (k := k) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega)] at h₁
    omega
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    omega

/-- For strictly increasing `xc` and `yc`, whether no segment of `F₀` covers the horizontal unit
edge with lower left corner `e`. -/
@[expose] public def keepH (xc yc : ℕ → ℕ) (F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))) (e : ℕ × ℕ) : Bool :=
  !(F₀.any fun t => coversH xc yc t e)

/-- For strictly increasing `xc` and `yc`, whether no segment of `F₀` covers the vertical unit edge
with lower left corner `e`. -/
@[expose] public def keepV (xc yc : ℕ → ℕ) (F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))) (e : ℕ × ℕ) : Bool :=
  !(F₀.any fun t => coversV xc yc t e)

/-- For strictly increasing `xc` and `yc` and index walks with indices below `16`, each with
strictly increasing codes of its horizontal and of its vertical unit edges, the total length of the
distinct unit edges of the walks that no segment of `F₀` covers. -/
@[expose] public def gridWt (xc yc : ℕ → ℕ) (F₀ : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (Ws : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : ℕ :=
  ((unionH 16 (keepH xc yc F₀) Ws).map
      fun c => xc ((hDecode 16 c).1 + 1) - xc (hDecode 16 c).1).sum +
    ((unionV 16 (keepV xc yc F₀) Ws).map
      fun c => yc ((vDecode 16 c).2 + 1) - yc (vDecode 16 c).2).sum

/-- The two walks from the upper left to the lower right corner of the grid cell with lower left
corner `(i, j)`: along its top and its right side, and along its left and its bottom side. -/
@[expose] public def cellWalks (i j : ℕ) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(i, j + 1)], [(i + 1, j)]), ([(i, j)], [(i, j)])]

/-- The finite statement that the kernel checks: `ℓ` is at most `gridWt` for all index walks that
join the grey points of indices `(i, j + 1)` and `(i + 1, j)` to the corners `(0, 0)` and `(I, J)`,
and for both walks between these grey points. For strictly increasing `xc` and `yc`,
`i + 1 ≤ I < 16` and `j + 1 ≤ J < 16`, it says that the distinct unit edges of these walks that no
segment of `F₀` covers always have a total length of at least `ℓ`. -/
@[expose] public def GridCheck (xc yc : ℕ → ℕ) (F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j I J ℓ : ℕ) :
    Prop :=
  ((indexWalks 0 0 i (j + 1)).all fun W₁ => (indexWalks i (j + 1) I J).all fun W₂ =>
    (indexWalks 0 0 (i + 1) j).all fun W₃ => (indexWalks (i + 1) j I J).all fun W₄ =>
      (cellWalks i j).all fun R => decide (ℓ ≤ gridWt xc yc F₀ [W₁, W₂, W₃, W₄, R])) = true

theorem GridCheck.le {xc yc : ℕ → ℕ} {F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))} {i j I J ℓ : ℕ}
    (h : GridCheck xc yc F₀ i j I J ℓ) {W₁ W₂ W₃ W₄ R : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (h₁ : W₁ ∈ indexWalks 0 0 i (j + 1)) (h₂ : W₂ ∈ indexWalks i (j + 1) I J)
    (h₃ : W₃ ∈ indexWalks 0 0 (i + 1) j) (h₄ : W₄ ∈ indexWalks (i + 1) j I J)
    (h₅ : R ∈ cellWalks i j) : ℓ ≤ gridWt xc yc F₀ [W₁, W₂, W₃, W₄, R] := by
  unfold GridCheck at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h W₁ h₁ W₂ h₂ W₃ h₃ W₄ h₄ R h₅

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

/-!
## From the finite check to the local lower bound

For a gadget with two grey points, a placement with scale `σ ≥ 1` and an assignment of its strips,
`twoGrey_le_of_gridCheck` turns `GridCheck` on the gadget's coarse grid into the bound
`σ ℓ ≤ netLength N` for every network `N` of axis-parallel segments which, together with the free
segments, joins the five grey pairs by shortest routes. The routes do not need the segments at the
white points (`greyRoute_dropWhites`), the network is moved onto the placed grid, the routes there
follow index walks, and the kept unit edges of the walks have their midpoints in the moved network.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open Set
open ThreeColorabilityB0CPG (gridPoint)

/-- The data for the finite check of a gadget with two grey points: nonempty strictly increasing
lists `xs` and `ys` of at most `16` grid coordinates, from `0` to the width and to the height of the
box, grey points at the grid indices `(i, j + 1)` and `(i + 1, j)`, axis-parallel segments
`sideSegs₀` and `stripSegs₀` with ends on the grid, and strips no wider than the width and the
height of the box. -/
public abbrev CaseData (s : Shape) (v : List Bool) (xs ys : List ℕ) (i j : ℕ) : Prop :=
  xs ≠ [] ∧ ys ≠ [] ∧ xs.SortedLT ∧ ys.SortedLT ∧
  i + 1 < xs.length ∧ j + 1 < ys.length ∧ xs.length ≤ 16 ∧ ys.length ≤ 16 ∧
  extend xs 0 = 0 ∧ extend ys 0 = 0 ∧ extend xs (xs.length - 1) = s.W ∧
  extend ys (ys.length - 1) = s.H ∧ s.g₁ = (extend xs i, extend ys (j + 1)) ∧
  s.g₂ = (extend xs (i + 1), extend ys j) ∧
  (∀ t ∈ sideSegs₀ s ++ stripSegs₀ s v, (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧
    t.1.1 ∈ (List.range xs.length).map (extend xs) ∧
    t.2.1 ∈ (List.range xs.length).map (extend xs) ∧
    t.1.2 ∈ (List.range ys.length).map (extend ys) ∧
    t.2.2 ∈ (List.range ys.length).map (extend ys)) ∧
  (∀ t ∈ s.strips, t.2 ≤ s.W ∧ t.2 ≤ s.H)

theorem strictMono_place {xc : ℕ → ℕ} (hxc : StrictMono xc) (x σ : ℝ) (hσ : 0 < σ) :
    StrictMono fun k => x + σ * (xc k : ℝ) := by
  intro a b hab
  have : (xc a : ℝ) < xc b := by exact_mod_cast hxc hab
  dsimp only
  nlinarith

theorem consecutive_image {g : ℕ → ℝ} (hg : StrictMono g) {n i : ℕ} (hi : i + 1 < n) :
    Consecutive ((Finset.range n).image g) (g i) (g (i + 1)) := by
  refine ⟨Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega)),
    Finset.mem_image_of_mem g (Finset.mem_range.mpr hi), hg (Nat.lt_succ_self i), ?_⟩
  intro c hc
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
  rcases le_or_gt k i with h | h
  · exact Or.inl (hg.monotone h)
  · exact Or.inr (hg.monotone (by omega))

-- If a grid network of axis-parallel segments contains a shortest route from a grid point to a grid
-- point with indices at least as large, some index walk between them has the midpoints of all its
-- unit edges in the network.
theorem exists_indexWalk {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy) {nx ny : ℕ}
    {M : List ((ℝ × ℝ) × (ℝ × ℝ))} (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hG : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy) M)
    {a b c d : ℕ} (ha : a < nx) (hb : b < ny) (hc : c < nx) (hd : d < ny) (hac : a ≤ c)
    (hbd : b ≤ d) (h : ShortestRoute (netUnion M) (gx a, gy b) (gx c, gy d)) :
    ∃ W ∈ indexWalks a b c d,
      (∀ e ∈ W.1, ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion M) ∧
      (∀ e ∈ W.2, (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion M) := by
  obtain ⟨Eh, Ev, w⟩ := ShortestRoute.upWalk hM hG _ (gx a, gy b) (gx c, gy d) le_rfl
    ⟨Finset.mem_image_of_mem gx (Finset.mem_range.mpr ha),
      Finset.mem_image_of_mem gy (Finset.mem_range.mpr hb)⟩
    ⟨Finset.mem_image_of_mem gx (Finset.mem_range.mpr hc),
      Finset.mem_image_of_mem gy (Finset.mem_range.mpr hd)⟩
    ⟨hx.monotone hac, hy.monotone hbd⟩ h
  obtain ⟨W, hW, e₁, e₂⟩ := UpWalk.index hx hy w a b c d rfl rfl
  obtain ⟨c₁, c₂⟩ := w.covered
  refine ⟨W, hW, fun e he => ?_, fun e he => ?_⟩
  · have hm : hEdge gx gy e ∈ Eh := by
      rw [e₁]; exact List.mem_map_of_mem (f := hEdge gx gy) he
    simpa [hEdge] using (c₁ _ hm).2
  · have hm : vEdge gx gy e ∈ Ev := by
      rw [e₂]; exact List.mem_map_of_mem (f := vEdge gx gy) he
    simpa [vEdge] using (c₂ _ hm).2

-- If a grid network of axis-parallel segments contains a shortest route from the upper-left to the
-- lower-right corner of a grid cell, one of the two cell walks has the midpoints of its unit edges
-- in the network.
theorem exists_cellWalk {gx gy : ℕ → ℝ} (hx : StrictMono gx) (hy : StrictMono gy) {nx ny : ℕ}
    {M : List ((ℝ × ℝ) × (ℝ × ℝ))} (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hG : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy) M)
    {i j : ℕ} (hi : i + 1 < nx) (hj : j + 1 < ny)
    (h : ShortestRoute (netUnion M) (gx i, gy (j + 1)) (gx (i + 1), gy j)) :
    ∃ R ∈ cellWalks i j,
      (∀ e ∈ R.1, ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion M) ∧
      (∀ e ∈ R.2, (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion M) := by
  rcases ShortestRoute.cell hM hG (consecutive_image hx hi) (consecutive_image hy hj) h with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨([(i, j + 1)], [(i + 1, j)]), by simp [cellWalks], ?_, ?_⟩
    · intro e he; rw [List.mem_singleton.mp he]; exact h₁
    · intro e he; rw [List.mem_singleton.mp he]; exact h₂
  · refine ⟨([(i, j)], [(i, j)]), by simp [cellWalks], ?_, ?_⟩
    · intro e he; rw [List.mem_singleton.mp he]; exact h₂
    · intro e he; rw [List.mem_singleton.mp he]; exact h₁

-- A kept horizontal unit edge whose midpoint lies in a network together with the placed free
-- segments has its midpoint in the network.
theorem mem_of_keepH {xc yc : ℕ → ℕ} (hxc : StrictMono xc) {x y σ : ℝ} (hσ : 0 < σ)
    {gx gy : ℕ → ℝ} (hgx : ∀ k, gx k = x + σ * xc k) (hgy : ∀ k, gy k = y + σ * yc k)
    {F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hF : ∀ t ∈ F₀, (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧ (∃ k, xc k = t.1.1) ∧ (∃ k, xc k = t.2.1))
    {N' : List ((ℝ × ℝ) × (ℝ × ℝ))} {e : ℕ × ℕ} (hk : keepH xc yc F₀ e = true)
    (hm : ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion (N' ++ placeNet x y σ F₀)) :
    ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion N' := by
  rw [netUnion_append] at hm
  rcases hm with hm | hm
  · exact hm
  · exfalso
    obtain ⟨t', ht', hzt⟩ := mem_iUnion₂.mp hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hax, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hF t ht
    rw [hgx, hgx, hgy] at hzt
    have hc := coversH_of_mem (yc := yc) hxc hσ hax (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨k₁, hk₁⟩
      · exact ⟨k₂, hk₂⟩) hzt
    have : (F₀.any fun t => coversH xc yc t e) = true := List.any_eq_true.mpr ⟨t, ht, hc⟩
    simp [keepH, this] at hk

-- The vertical version of `mem_of_keepH`.
theorem mem_of_keepV {xc yc : ℕ → ℕ} (hyc : StrictMono yc) {x y σ : ℝ} (hσ : 0 < σ)
    {gx gy : ℕ → ℝ} (hgx : ∀ k, gx k = x + σ * xc k) (hgy : ∀ k, gy k = y + σ * yc k)
    {F₀ : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hF : ∀ t ∈ F₀, (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧ (∃ k, yc k = t.1.2) ∧ (∃ k, yc k = t.2.2))
    {N' : List ((ℝ × ℝ) × (ℝ × ℝ))} {e : ℕ × ℕ} (hk : keepV xc yc F₀ e = true)
    (hm : (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion (N' ++ placeNet x y σ F₀)) :
    (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion N' := by
  rw [netUnion_append] at hm
  rcases hm with hm | hm
  · exact hm
  · exfalso
    obtain ⟨t', ht', hzt⟩ := mem_iUnion₂.mp hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hax, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hF t ht
    rw [hgx, hgy, hgy] at hzt
    have hc := coversV_of_mem (xc := xc) hyc hσ hax (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨k₁, hk₁⟩
      · exact ⟨k₂, hk₂⟩) hzt
    have : (F₀.any fun t => coversV xc yc t e) = true := List.any_eq_true.mpr ⟨t, ht, hc⟩
    simp [keepV, this] at hk

theorem sum_scaledH {gx : ℕ → ℝ} {xc : ℕ → ℕ} {σ : ℝ}
    (h : ∀ k, gx (k + 1) - gx k = σ * ((xc (k + 1) - xc k : ℕ) : ℝ)) :
    ∀ L : List ℕ, (L.map fun c => gx ((hDecode 16 c).1 + 1) - gx (hDecode 16 c).1).sum =
      σ * (((L.map fun c => xc ((hDecode 16 c).1 + 1) - xc (hDecode 16 c).1).sum : ℕ) : ℝ)
  | [] => by simp
  | c :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_scaledH h L, h, Nat.cast_add]
    ring

theorem sum_scaledV {gy : ℕ → ℝ} {yc : ℕ → ℕ} {σ : ℝ}
    (h : ∀ k, gy (k + 1) - gy k = σ * ((yc (k + 1) - yc k : ℕ) : ℝ)) :
    ∀ L : List ℕ, (L.map fun c => gy ((vDecode 16 c).2 + 1) - gy (vDecode 16 c).2).sum =
      σ * (((L.map fun c => yc ((vDecode 16 c).2 + 1) - yc (vDecode 16 c).2).sum : ℕ) : ℝ)
  | [] => by simp
  | c :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_scaledV h L, h, Nat.cast_add]
    ring

theorem indexWalks_spec {a b c d : ℕ} {W : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hW : W ∈ indexWalks a b c d) :
    (∀ e ∈ W.1, e.1 < c ∧ e.2 ≤ d) ∧ (∀ e ∈ W.2, e.1 ≤ c ∧ e.2 < d) ∧
      (W.1.map (hCode 16)).Pairwise (· < ·) ∧ (W.2.map (vCode 16)).Pairwise (· < ·) := by
  obtain ⟨-, -, b₁, b₂, s₁, s₂⟩ := indexWalksAux_spec 16 _ a b c d W hW
  exact ⟨fun e he => ⟨(b₁ e he).2.1, (b₁ e he).2.2.2⟩,
    fun e he => ⟨(b₂ e he).2.1, (b₂ e he).2.2.2⟩, s₁, s₂⟩

theorem cellWalks_spec {i j : ℕ} {R : List (ℕ × ℕ) × List (ℕ × ℕ)} (hR : R ∈ cellWalks i j) :
    (∀ e ∈ R.1, e.1 = i ∧ e.2 ≤ j + 1) ∧ (∀ e ∈ R.2, e.1 ≤ i + 1 ∧ e.2 = j) ∧
      (R.1.map (hCode 16)).Pairwise (· < ·) ∧ (R.2.map (vCode 16)).Pairwise (· < ·) := by
  simp only [cellWalks, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl <;> simp

theorem forall_mem_five {α : Type*} {P : α → Prop} {a b c d e : α} (ha : P a) (hb : P b)
    (hc : P c) (hd : P d) (he : P e) : ∀ w ∈ [a, b, c, d, e], P w := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- For a gadget with two grey points placed with a scale `σ ≥ 1`, with case data and with
`GridCheck` for the bound `ℓ`, every network of axis-parallel segments that together with the free
segments joins the five grey pairs by shortest routes has length at least `σ ℓ`. -/
public theorem twoGrey_le_of_gridCheck {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 1 ≤ σ) (x y : ℤ)
    {v : List Bool} {xs ys : List ℕ} {i j ℓ : ℕ} (hd : CaseData s v xs ys i j)
    (hcheck : GridCheck (extend xs) (extend ys) (sideSegs₀ s ++ stripSegs₀ s v) i j
      (xs.length - 1) (ys.length - 1) ℓ)
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ greyPairs s σ x y,
      ShortestRoute (netUnion (N ++ freeSegments s σ x y v)) pq.1 pq.2) :
    (σ : ℝ) * ℓ ≤ netLength N := by
  obtain ⟨hxs, hys, hix, hiy, hi, hj, hnx, hny, hx0, hy0, hxW, hyH, hg₁, hg₂, hF, hst⟩ := hd
  have hxc : StrictMono (extend xs) := extend_strictMono hxs hix
  have hyc : StrictMono (extend ys) := extend_strictMono hys hiy
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast (show 0 < σ by omega)
  obtain ⟨gx, hgx⟩ : ∃ gx : ℕ → ℝ, ∀ k, gx k = (x : ℝ) + σ * (extend xs k : ℝ) :=
    ⟨fun k => (x : ℝ) + σ * (extend xs k : ℝ), fun _ => rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ gy : ℕ → ℝ, ∀ k, gy k = (y : ℝ) + σ * (extend ys k : ℝ) :=
    ⟨fun k => (y : ℝ) + σ * (extend ys k : ℝ), fun _ => rfl⟩
  have hgxm : StrictMono gx := by
    have := strictMono_place hxc (x : ℝ) σ hσ0
    intro a b hab; rw [hgx, hgx]; exact this hab
  have hgym : StrictMono gy := by
    have := strictMono_place hyc (y : ℝ) σ hσ0
    intro a b hab; rw [hgy, hgy]; exact this hab
  set nx := xs.length with hnx_def
  set ny := ys.length with hny_def
  set F₀ := sideSegs₀ s ++ stripSegs₀ s v with hF₀
  set P := placeNet (x : ℝ) (y : ℝ) (σ : ℝ) F₀ with hP
  -- The placed free segments are the sides and strip paths, a grid network.
  have hPeq : P = sideSegs s σ x y ++ stripSegs s σ x y v := by
    rw [hP, hF₀]
    unfold placeNet
    rw [List.map_append]
    congr 1
    · exact placeNet_sideSegs₀ s σ x y
    · exact placeNet_stripSegs₀ s σ x y v (fun t ht => (hst t ht).1) (fun t ht => (hst t ht).2)
  have hmemx : ∀ c ∈ (List.range nx).map (extend xs), ∃ k < nx, extend xs k = c := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  have hmemy : ∀ c ∈ (List.range ny).map (extend ys), ∃ k < ny, extend ys k = c := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  have hPax : ∀ t ∈ P, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    rcases (hF t₀ ht₀).1 with e | e
    · left; simp [place, e]
    · right; simp [place, e]
  have hPG : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy) P := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hF t₀ ht₀
    obtain ⟨k₁, hk₁, e₁⟩ := hmemx _ h₁
    obtain ⟨k₂, hk₂, e₂⟩ := hmemx _ h₂
    obtain ⟨k₃, hk₃, e₃⟩ := hmemy _ h₃
    obtain ⟨k₄, hk₄, e₄⟩ := hmemy _ h₄
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨k₁, Finset.mem_range.mpr hk₁, by rw [hgx, e₁]; rfl⟩
    · exact Finset.mem_image.mpr ⟨k₂, Finset.mem_range.mpr hk₂, by rw [hgx, e₂]; rfl⟩
    · exact Finset.mem_image.mpr ⟨k₃, Finset.mem_range.mpr hk₃, by rw [hgy, e₃]; rfl⟩
    · exact Finset.mem_image.mpr ⟨k₄, Finset.mem_range.mpr hk₄, by rw [hgy, e₄]; rfl⟩
  -- The five grid points.
  have pb₁ : gridPoint (b₁ s σ x y) = (gx 0, gy 0) := by
    rw [hgx, hgy, hx0, hy0]; simp [gridPoint, b₁]
  have pb₂ : gridPoint (b₂ s σ x y) = (gx (nx - 1), gy (ny - 1)) := by
    rw [hgx, hgy, hxW, hyH]; simp [gridPoint, b₂]
  have pg₁ : gridPoint (grey₁ s σ x y) = (gx i, gy (j + 1)) := by
    rw [hgx, hgy]; simp [gridPoint, grey₁, hg₁]
  have pg₂ : gridPoint (grey₂ s σ x y) = (gx (i + 1), gy j) := by
    rw [hgx, hgy]; simp [gridPoint, grey₂, hg₂]
  -- The routes without the white rays.
  have route : ∀ pq ∈ greyPairs s σ x y, ShortestRoute (netUnion (N ++ P)) pq.1 pq.2 := by
    intro pq hpq
    rw [hPeq]
    exact greyRoute_dropWhites hs hσ x y v hpq (hr pq hpq)
  -- Rounding the network onto the grid.
  have hSxne : ((Finset.range nx).image gx).Nonempty :=
    ⟨gx 0, Finset.mem_image_of_mem gx (Finset.mem_range.mpr (by omega))⟩
  have hSyne : ((Finset.range ny).image gy).Nonempty :=
    ⟨gy 0, Finset.mem_image_of_mem gy (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨f, g, hf, hg, hfS, hfix, hgS, hgix, hlen⟩ := exists_projNet N hSxne hSyne
  have hM : ∀ t ∈ N ++ P, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hN t h
    · exact hPax t h
  have hproj : projNet f g (N ++ P) = projNet f g N ++ P := by
    rw [projNet_append, projNet_eq_self hfix hgix hPG]
  have hfixpt : ∀ a b, a < nx → b < ny → Prod.map f g (gx a, gy b) = (gx a, gy b) := by
    intro a b ha hb
    simp only [Prod.map_apply]
    rw [hfix _ (Finset.mem_image_of_mem gx (Finset.mem_range.mpr ha)),
      hgix _ (Finset.mem_image_of_mem gy (Finset.mem_range.mpr hb))]
  have move : ∀ a b c d, a < nx → b < ny → c < nx → d < ny →
      ShortestRoute (netUnion (N ++ P)) (gx a, gy b) (gx c, gy d) →
      ShortestRoute (netUnion (projNet f g N ++ P)) (gx a, gy b) (gx c, gy d) := by
    intro a b c d ha hb hc hd h
    have := ShortestRoute.project hM hf hg hfS hgS _ _ _ le_rfl h
    rwa [hproj, hfixpt a b ha hb, hfixpt c d hc hd] at this
  have hG' : GridNet ((Finset.range nx).image gx) ((Finset.range ny).image gy)
      (projNet f g N ++ P) := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact gridNet_projNet hfS hgS N t h
    · exact hPG t h
  have hM' : ∀ t ∈ projNet f g N ++ P, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact projNet_axis hN t h
    · exact hPax t h
  -- The five routes, moved onto the grid.
  have r₁ : ShortestRoute (netUnion (N ++ P)) (gx i, gy (j + 1)) (gx 0, gy 0) := by
    have := route _ (show (gridPoint (grey₁ s σ x y), gridPoint (b₁ s σ x y)) ∈ greyPairs s σ x y by
      simp [greyPairs])
    rw [← pg₁, ← pb₁]; exact this
  have r₂ : ShortestRoute (netUnion (N ++ P)) (gx i, gy (j + 1)) (gx (nx - 1), gy (ny - 1)) := by
    have := route _ (show (gridPoint (grey₁ s σ x y), gridPoint (b₂ s σ x y)) ∈ greyPairs s σ x y by
      simp [greyPairs])
    rw [← pg₁, ← pb₂]; exact this
  have r₃ : ShortestRoute (netUnion (N ++ P)) (gx (i + 1), gy j) (gx 0, gy 0) := by
    have := route _ (show (gridPoint (grey₂ s σ x y), gridPoint (b₁ s σ x y)) ∈ greyPairs s σ x y by
      simp [greyPairs])
    rw [← pg₂, ← pb₁]; exact this
  have r₄ : ShortestRoute (netUnion (N ++ P)) (gx (i + 1), gy j) (gx (nx - 1), gy (ny - 1)) := by
    have := route _ (show (gridPoint (grey₂ s σ x y), gridPoint (b₂ s σ x y)) ∈ greyPairs s σ x y by
      simp [greyPairs])
    rw [← pg₂, ← pb₂]; exact this
  have r₅ : ShortestRoute (netUnion (N ++ P)) (gx i, gy (j + 1)) (gx (i + 1), gy j) := by
    have := route _ (show (gridPoint (grey₁ s σ x y), gridPoint (grey₂ s σ x y)) ∈
      greyPairs s σ x y by simp [greyPairs])
    rw [← pg₁, ← pg₂]; exact this
  obtain ⟨W₁, hW₁, m₁h, m₁v⟩ := exists_indexWalk hgxm hgym hM' hG' (by omega) (by omega)
    (by omega) (by omega) (Nat.zero_le i) (Nat.zero_le (j + 1))
    (move i (j + 1) 0 0 (by omega) (by omega) (by omega) (by omega) r₁).symm
  obtain ⟨W₂, hW₂, m₂h, m₂v⟩ := exists_indexWalk hgxm hgym hM' hG' (by omega) (by omega)
    (by omega) (by omega) (by omega : i ≤ nx - 1) (by omega : j + 1 ≤ ny - 1)
    (move i (j + 1) (nx - 1) (ny - 1) (by omega) (by omega) (by omega) (by omega) r₂)
  obtain ⟨W₃, hW₃, m₃h, m₃v⟩ := exists_indexWalk hgxm hgym hM' hG' (by omega) (by omega)
    (by omega) (by omega) (Nat.zero_le (i + 1)) (Nat.zero_le j)
    (move (i + 1) j 0 0 (by omega) (by omega) (by omega) (by omega) r₃).symm
  obtain ⟨W₄, hW₄, m₄h, m₄v⟩ := exists_indexWalk hgxm hgym hM' hG' (by omega) (by omega)
    (by omega) (by omega) (by omega : i + 1 ≤ nx - 1) (by omega : j ≤ ny - 1)
    (move (i + 1) j (nx - 1) (ny - 1) (by omega) (by omega) (by omega) (by omega) r₄)
  obtain ⟨R, hR, m₅h, m₅v⟩ := exists_cellWalk hgxm hgym hM' hG' hi hj
    (move i (j + 1) (i + 1) j (by omega) (by omega) (by omega) (by omega) r₅)
  have hℓ := hcheck.le hW₁ hW₂ hW₃ hW₄ hR
  obtain ⟨s₁h, s₁v, o₁h, o₁v⟩ := indexWalks_spec hW₁
  obtain ⟨s₂h, s₂v, o₂h, o₂v⟩ := indexWalks_spec hW₂
  obtain ⟨s₃h, s₃v, o₃h, o₃v⟩ := indexWalks_spec hW₃
  obtain ⟨s₄h, s₄v, o₄h, o₄v⟩ := indexWalks_spec hW₄
  obtain ⟨s₅h, s₅v, o₅h, o₅v⟩ := cellWalks_spec hR
  have hkeyx : ∀ t ∈ F₀, (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧ (∃ k, extend xs k = t.1.1) ∧
      (∃ k, extend xs k = t.2.1) := by
    intro t ht
    obtain ⟨hax, h₁, h₂, -, -⟩ := hF t ht
    obtain ⟨k₁, -, e₁⟩ := hmemx _ h₁
    obtain ⟨k₂, -, e₂⟩ := hmemx _ h₂
    exact ⟨hax, ⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩
  have hkeyy : ∀ t ∈ F₀, (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧ (∃ k, extend ys k = t.1.2) ∧
      (∃ k, extend ys k = t.2.2) := by
    intro t ht
    obtain ⟨hax, -, -, h₃, h₄⟩ := hF t ht
    obtain ⟨k₃, -, e₃⟩ := hmemy _ h₃
    obtain ⟨k₄, -, e₄⟩ := hmemy _ h₄
    exact ⟨hax, ⟨k₃, e₃⟩, ⟨k₄, e₄⟩⟩
  have kh : ∀ {e : ℕ × ℕ}, keepH (extend xs) (extend ys) F₀ e = true →
      ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion (projNet f g N ++ P) →
      ((gx e.1 + gx (e.1 + 1)) / 2, gy e.2) ∈ netUnion (projNet f g N) :=
    fun hk hm => mem_of_keepH hxc hσ0 hgx hgy hkeyx hk hm
  have kv : ∀ {e : ℕ × ℕ}, keepV (extend xs) (extend ys) F₀ e = true →
      (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion (projNet f g N ++ P) →
      (gx e.1, (gy e.2 + gy (e.2 + 1)) / 2) ∈ netUnion (projNet f g N) :=
    fun hk hm => mem_of_keepV hyc hσ0 hgx hgy hkeyy hk hm
  have key := union_le_netLength hgxm hgym (projNet_axis hN) (gridNet_projNet hfS hgS N) 16
    (keepH (extend xs) (extend ys) F₀) (keepV (extend xs) (extend ys) F₀) [W₁, W₂, W₃, W₄, R]
    (forall_mem_five (fun e he => by have := s₁h e he; omega)
      (fun e he => by have := s₂h e he; omega) (fun e he => by have := s₃h e he; omega)
      (fun e he => by have := s₄h e he; omega) (fun e he => by have := s₅h e he; omega))
    (forall_mem_five (fun e he => by have := s₁v e he; omega)
      (fun e he => by have := s₂v e he; omega) (fun e he => by have := s₃v e he; omega)
      (fun e he => by have := s₄v e he; omega) (fun e he => by have := s₅v e he; omega))
    (forall_mem_five o₁h o₂h o₃h o₄h o₅h) (forall_mem_five o₁v o₂v o₃v o₄v o₅v)
    (forall_mem_five (fun e he => by have := s₁h e he; omega)
      (fun e he => by have := s₂h e he; omega) (fun e he => by have := s₃h e he; omega)
      (fun e he => by have := s₄h e he; omega) (fun e he => by have := s₅h e he; omega))
    (forall_mem_five (fun e he => by have := s₁v e he; omega)
      (fun e he => by have := s₂v e he; omega) (fun e he => by have := s₃v e he; omega)
      (fun e he => by have := s₄v e he; omega) (fun e he => by have := s₅v e he; omega))
    (forall_mem_five (fun e he hk => kh hk (m₁h e he)) (fun e he hk => kh hk (m₂h e he))
      (fun e he hk => kh hk (m₃h e he)) (fun e he hk => kh hk (m₄h e he))
      (fun e he hk => kh hk (m₅h e he)))
    (forall_mem_five (fun e he hk => kv hk (m₁v e he)) (fun e he hk => kv hk (m₂v e he))
      (fun e he hk => kv hk (m₃v e he)) (fun e he hk => kv hk (m₄v e he))
      (fun e he hk => kv hk (m₅v e he)))
  have hsx : ∀ k, gx (k + 1) - gx k = σ * ((extend xs (k + 1) - extend xs k : ℕ) : ℝ) := by
    intro k
    rw [hgx, hgx, Nat.cast_sub (le_of_lt (hxc (Nat.lt_succ_self k)))]
    ring
  have hsy : ∀ k, gy (k + 1) - gy k = σ * ((extend ys (k + 1) - extend ys k : ℕ) : ℝ) := by
    intro k
    rw [hgy, hgy, Nat.cast_sub (le_of_lt (hyc (Nat.lt_succ_self k)))]
    ring
  rw [sum_scaledH hsx, sum_scaledV hsy] at key
  have hℓr : (ℓ : ℝ) ≤ (gridWt (extend xs) (extend ys) F₀ [W₁, W₂, W₃, W₄, R] : ℝ) := by
    exact_mod_cast hℓ
  calc (σ : ℝ) * ℓ ≤ σ * (gridWt (extend xs) (extend ys) F₀ [W₁, W₂, W₃, W₄, R] : ℝ) :=
        mul_le_mul_of_nonneg_left hℓr hσ0.le
    _ = _ := by rw [gridWt, Nat.cast_add, mul_add]
    _ ≤ netLength (projNet f g N) := key
    _ ≤ netLength N := hlen

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget
