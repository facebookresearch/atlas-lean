/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.GotohTable
public import CSLibExt.Bioinformatics.Alignment.SmithWaterman

/-!
# Local affine alignment on position-annotated sequences

A substitution function on an arbitrary alphabet may read position labels carried by its inputs.
Gap scores do not depend on these labels: a run of length `k ≥ 1` contributes `o + (k - 1) * e`.
`localTable` uses Gotoh's global affine-gap score on each pair of contiguous intervals and takes
the largest score. `tableMax` combines Gotoh's three states with Smith and Waterman's local
stopping rule in one suffix table. Both maxima are attained, even for positive gap scores.

Source: O. Gotoh, *An improved algorithm for matching biological sequences*,
J. Mol. Biol. 162 (1982), 705–708.

Source: T. F. Smith and M. S. Waterman, *Identification of common molecular subsequences*,
J. Mol. Biol. 147 (1981), 195–197.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.PositionWeightedLocal

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Alignment

/-- `localTable σ o e xs ys = max {G(u,v) | u infix of xs, v infix of ys}`, where
`G(u,v) = Gotoh.gotohTab σ o e u v` is the global affine-gap optimum. Both intervals may be
empty, so the maximum includes `G([],[]) = 0`. Each interval pair has its own global table.

Source: O. Gotoh (1982), *An improved algorithm for matching biological sequences*.

Source: T. F. Smith and M. S. Waterman (1981), *Identification of common molecular subsequences*. -/
def localTable {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) : ℤ :=
  listMax ((infixPairs xs ys).map fun p => Gotoh.gotohTab σ o e p.1 p.2)

/-- A local alignment consists of valid columns spelling one contiguous interval on each strand. -/
def IsLocalAlignment {α : Type*} (A : Alignment α) (xs ys : List α) : Prop :=
  ∃ u v, u <:+: xs ∧ v <:+: ys ∧ IsAlignment A u v

private theorem mem_intervals {α : Type*} {u v xs ys : List α} :
    (u, v) ∈ infixPairs xs ys ↔ u <:+: xs ∧ v <:+: ys := by
  rw [mem_infixPairs]
  constructor
  · rintro ⟨x, y, hx, hy, hu, hv⟩
    exact ⟨hu.isInfix.trans hx.isInfix, hv.isInfix.trans hy.isInfix⟩
  · rintro ⟨⟨l, r, rfl⟩, ⟨l', r', rfl⟩⟩
    exact ⟨l ++ u, l' ++ v, ⟨r, by simp⟩, ⟨r', by simp⟩, ⟨l, rfl⟩, ⟨l', rfl⟩⟩

-- The corresponding bound in SequenceAlignment is private; keep this proof local rather than
-- changing that prerequisite's public API just to expose its fold lemma.
private theorem le_listMax_of_member {x : ℤ} {l : List ℤ} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Exact local optimality: the table value is attained by valid columns on actual intervals,
and every such alignment has score at most that value. -/
theorem localTable_isGreatest {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    IsGreatest {s | ∃ A, IsLocalAlignment A xs ys ∧ affineScore σ o e A = s}
      (localTable σ o e xs ys) := by
  constructor
  · have hm := listMax_mem (xs := (infixPairs xs ys).map fun p => Gotoh.gotohTab σ o e p.1 p.2)
    rcases List.mem_cons.mp hm with h | h
    · exact ⟨[], ⟨[], [], List.nil_infix, List.nil_infix, by simp [IsAlignment]⟩, h.symm⟩
    · obtain ⟨⟨u,v⟩, huv, hs⟩ := List.mem_map.mp h
      obtain ⟨A, hA, hscore⟩ := Gotoh.exists_affineScore_eq_gotohTab σ o e u v
      exact ⟨A, ⟨u, v, (mem_intervals.mp huv).1, (mem_intervals.mp huv).2, hA⟩, hscore.trans hs⟩
  · rintro s ⟨A, ⟨u, v, hu, hv, hA⟩, rfl⟩
    refine (Gotoh.affineScore_le_gotohTab σ o e A u v hA).trans (le_listMax_of_member ?_)
    exact List.mem_map.mpr ⟨(u, v), mem_intervals.mpr ⟨hu, hv⟩, rfl⟩

private theorem gotohAux_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (n : ℕ) (xs ys : List α) (s : GapState) :
    gotohAux (fun a b => σ (f a) (f b)) o e n xs ys s =
      gotohAux σ o e n (xs.map f) (ys.map f) s := by
  induction n generalizing xs ys s with
  | zero => rfl
  | succ n ih => cases xs <;> cases ys <;> simp [gotohAux, ih]

private theorem gotohTab_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (xs ys : List α) :
    Gotoh.gotohTab (fun a b => σ (f a) (f b)) o e xs ys =
      Gotoh.gotohTab σ o e (xs.map f) (ys.map f) := by
  simp only [Gotoh.gotohTab_eq_gotohScore, gotohScore, gotohContNone, List.length_map]
  exact gotohAux_map f σ o e _ _ _ _

/-- Relabeling both sequences by `f` before alignment is equivalent to scoring a pair `a, b`
by `σ (f a) (f b)`; the gap scores `o, e` are unchanged. -/
theorem localTable_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (xs ys : List α) : localTable (fun a b => σ (f a) (f b)) o e xs ys =
      localTable σ o e (xs.map f) (ys.map f) := by
  simp [localTable, infixPairs, prefixPairs, List.product, List.map_inits, List.map_tails,
    List.map_flatMap, List.flatMap_assoc, List.flatMap_map, Function.comp_def, gotohTab_map]

private theorem affine_uniform_aux {α : Type*} (σ : α → α → ℤ) (k o e : ℤ)
    (A : Alignment α) (s : GapState) :
    affineScoreAux (fun a b => k * σ a b) o e A s =
      k * affineScoreAux σ 0 0 A s + affineScoreAux (fun _ _ => 0) o e A s := by
  induction A generalizing s with
  | nil => simp [affineScoreAux]
  | cons col A ih =>
    obtain ⟨a, b⟩ := col
    cases a <;> cases b <;> simp [affineScoreAux, ih, gapCost, mul_add] <;> ring

/-- For a fixed alignment `A` and any integer `k`, scaling all substitution scores by `k`
gives `k` times the score with zero gap costs plus the gap-only score with costs `o, e`. -/
theorem affineScore_scale_pairs {α : Type*} (σ : α → α → ℤ) (k o e : ℤ) (A : Alignment α) :
    affineScore (fun a b => k * σ a b) o e A =
      k * affineScore σ 0 0 A + affineScore (fun _ _ => 0) o e A :=
  affine_uniform_aux ..

private theorem gotohAux_scale {α : Type*} (σ : α → α → ℤ) (o e k : ℤ) (hk : 0 ≤ k)
    (n : ℕ) (xs ys : List α) (s : GapState) :
    gotohAux (fun a b => k * σ a b) (k * o) (k * e) n xs ys s = k * gotohAux σ o e n xs ys s := by
  have hg (p q : GapState) : gapCost (k * o) (k * e) p q = k * gapCost o e p q := by
    by_cases h : p = q <;> simp [gapCost, h]
  induction n generalizing xs ys s with
  | zero => simp [gotohAux]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [gotohAux, ih, hg, mul_add, mul_max_of_nonneg _ _ hk]

private theorem listMax_scale (k : ℤ) (hk : 0 ≤ k) (l : List ℤ) :
    listMax (l.map (k * ·)) = k * listMax l := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih => exact (congrArg (max (k * a)) ih).trans (mul_max_of_nonneg _ _ hk).symm

private theorem replace_pair_aux {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a b c : α)
    (pre post : Alignment α) (s : GapState) :
    affineScoreAux σ o e (pre ++ (some a, some b) :: post) s -
      affineScoreAux σ o e (pre ++ (some a, some c) :: post) s = σ a b - σ a c := by
  induction pre generalizing s with
  | nil => simp [affineScoreAux]
  | cons col pre ih =>
    obtain ⟨x, y⟩ := col
    cases x <;> cases y <;> simp [affineScoreAux, ih]

/-- In a fixed trace, replacing the second letter `c` of a paired column by `b` changes the
score by `σ a b - σ a c`, independently of adjacent gap runs and the gap scores. -/
theorem affineScore_replace_pair {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a b c : α)
    (pre post : Alignment α) :
    affineScore σ o e (pre ++ (some a, some b) :: post) -
      affineScore σ o e (pre ++ (some a, some c) :: post) = σ a b - σ a c :=
  replace_pair_aux ..

/-- A continuation value is attainable when valid columns consume prefixes of both remaining
strands. Stopping immediately is allowed in every previous gap state. -/
private def PrefixScores {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (p : GapState)
    (xs ys : List α) : Set ℤ :=
  {z | ∃ A : Alignment α, ∃ u v, u <+: xs ∧ v <+: ys ∧ IsAlignment A u v ∧
    affineScoreAux σ o e A p = z}

private theorem prefix_zero {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (p : GapState)
    (xs ys : List α) : 0 ∈ PrefixScores σ o e p xs ys :=
  ⟨[], [], [], List.nil_prefix, List.nil_prefix, by simp [IsAlignment], rfl⟩

/-- `Cell = ℤ × ℤ × ℤ`. For a pair of suffixes the triple `(M, X, Y)` gives the best
continuation scores after no open gap (a start or a pair), a gap in the second strand, or a gap
in the first strand, respectively. Each continuation may stop with score zero. -/
abbrev Cell := ℤ × ℤ × ℤ

private def val (t : Cell) : GapState → ℤ
  | .none => t.1
  | .gapX => t.2.1
  | .gapY => t.2.2

/-- `allowStop (M, X, Y) = (max 0 M, max 0 X, max 0 Y)`: stopping before the next column
scores zero in every state. -/
def allowStop (t : Cell) : Cell := (max 0 t.1, max 0 t.2.1, max 0 t.2.2)

/-- The row for an empty first strand contains one cell per suffix of the second, longest first.
`firstCells o e [] = [(0, 0, 0)]`. If `r = firstCells o e ys` and `Y` is the third component
of its first cell, then `firstCells o e (b :: ys) = allowStop (Y + o, Y + o, Y + e) :: r`:
consuming `b` opens a gap in the first strand or extends one already open there. -/
def firstCells {α : Type*} (o e : ℤ) : List α → List Cell
  | [] => [0]
  | _ :: ys =>
    let row := firstCells o e ys
    let y := (row.headD 0).2.2
    allowStop (y + o, y + o, y + e) :: row

/-- The row for `a :: xs`, computed from the row for `xs`. For a second suffix `b :: ys`, let
`D` be the no-gap score at `(xs, ys)` plus `σ a b`, `X` the gap-in-second score at
`(xs, b :: ys)`, and `Y` the gap-in-first score at `(a :: xs, ys)`. The new cell is
`allowStop (max D (max (X + o) (Y + o)), max D (max (X + e) (Y + o)),
max D (max (X + o) (Y + e)))`. At the empty second suffix, with `X` from `(xs, [])`, the
cell is `allowStop (X + o, X + e, X + o)`. Missing cells in the supplied row default to zero. -/
def nextCells {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) :
    List α → List Cell → List Cell
  | [], prev => [allowStop (Gotoh.stepX o e (prev.headD 0))]
  | b :: ys, prev =>
    let right := nextCells σ o e a ys prev.tail
    allowStop (Gotoh.step σ o e a b (prev.tail.headD 0) (prev.headD 0) (right.headD 0)) :: right

/-- All suffix-pair cells, longest suffix first along both axes. With `R = scoreRows σ o e`,
`R [] ys = [firstCells o e ys]`. If `rows = R xs ys`, then
`R (a :: xs) ys = nextCells σ o e a ys (rows.headD []) :: rows`. Thus row `i`, column `j`
holds the three continuation scores for `xs.drop i` and `ys.drop j` in the table `R xs ys`. -/
def scoreRows {α : Type*} (σ : α → α → ℤ) (o e : ℤ) : List α → List α → List (List Cell)
  | [], ys => [firstCells o e ys]
  | a :: xs, ys =>
    let rows := scoreRows σ o e xs ys
    nextCells σ o e a ys (rows.headD []) :: rows

private inductive Path {α : Type*} (σ : α → α → ℤ) (o e : ℤ) :
    List α → List α → GapState → ℤ → Prop where
  | stop {xs ys p} : Path σ o e xs ys p 0
  | pair {a b xs ys p t} : Path σ o e xs ys .none t →
      Path σ o e (a :: xs) (b :: ys) p (t + σ a b)
  | left {a xs ys p t} : Path σ o e xs ys .gapX t →
      Path σ o e (a :: xs) ys p (t + gapCost o e p .gapX)
  | right {b xs ys p t} : Path σ o e xs ys .gapY t →
      Path σ o e xs (b :: ys) p (t + gapCost o e p .gapY)

private theorem path_sound {α : Type*} {σ : α → α → ℤ} {o e t : ℤ} {xs ys : List α} {p : GapState}
    (h : Path σ o e xs ys p t) : t ∈ PrefixScores σ o e p xs ys := by
  induction h with
  | stop => exact prefix_zero ..
  | pair h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, _ :: u, _ :: v, List.cons_prefix_cons.mpr ⟨rfl, hu⟩,
      List.cons_prefix_cons.mpr ⟨rfl, hv⟩, isAlignment_cons_match ha, add_comm ..⟩
  | left h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, _ :: u, v, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, hv,
      isAlignment_cons_gapX ha, add_comm ..⟩
  | right h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, u, _ :: v, hu, List.cons_prefix_cons.mpr ⟨rfl, hv⟩,
      isAlignment_cons_gapY ha, add_comm ..⟩

private theorem path_complete {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (A : Alignment α)
    (p : GapState) (xs ys : List α) (hx : A.filterMap Prod.fst <+: xs)
    (hy : A.filterMap Prod.snd <+: ys) (hv : ∀ c ∈ A, c ≠ (none, none)) :
    Path σ o e xs ys p (affineScoreAux σ o e A p) := by
  induction A generalizing xs ys p with
  | nil => exact .stop
  | cons col A ih =>
    have ht (c) (hc : c ∈ A) := hv c (List.mem_cons_of_mem col hc)
    obtain ⟨a, b⟩ := col
    cases a with
    | none =>
      cases b with
      | none => exact (hv _ List.mem_cons_self rfl).elim
      | some b =>
        obtain ⟨ys', rfl⟩ := hy
        simpa [affineScoreAux, add_comm] using (Path.right (p := p) (b := b)
          (ih .gapY xs (A.filterMap Prod.snd ++ ys') hx ⟨ys', rfl⟩ ht))
    | some a =>
      obtain ⟨xs', rfl⟩ := hx
      cases b with
      | none =>
        simpa [affineScoreAux, add_comm] using (Path.left (p := p) (a := a)
          (ih .gapX (A.filterMap Prod.fst ++ xs') ys ⟨xs', rfl⟩ hy ht))
      | some b =>
        obtain ⟨ys', rfl⟩ := hy
        simpa [affineScoreAux, add_comm] using (Path.pair (p := p) (a := a) (b := b)
          (ih .none _ _ ⟨xs', rfl⟩ ⟨ys', rfl⟩ ht))

private def optimum {α : Type*} (σ : α → α → ℤ) (o e : ℤ) : List α → List α → Cell
  | [], [] => 0
  | [], _ :: ys =>
    let y := (optimum σ o e [] ys).2.2
    allowStop (y + o, y + o, y + e)
  | _ :: xs, [] => allowStop (Gotoh.stepX o e (optimum σ o e xs []))
  | a :: xs, b :: ys => allowStop (Gotoh.step σ o e a b (optimum σ o e xs ys)
      (optimum σ o e xs (b :: ys)) (optimum σ o e (a :: xs) ys))
termination_by xs ys => xs.length + ys.length

private theorem opt_both {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a b : α) (xs ys : List α)
    (p : GapState) : val (optimum σ o e (a :: xs) (b :: ys)) p =
      max 0 (max (val (optimum σ o e xs ys) .none + σ a b)
        (max (val (optimum σ o e xs (b :: ys)) .gapX + gapCost o e p .gapX)
          (val (optimum σ o e (a :: xs) ys) .gapY + gapCost o e p .gapY))) := by
  rw [optimum]
  cases p <;> rfl

private theorem opt_x {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) (xs : List α)
    (p : GapState) : val (optimum σ o e (a :: xs) []) p =
      max 0 (val (optimum σ o e xs []) .gapX + gapCost o e p .gapX) := by
  rw [optimum]
  cases p <;> rfl

private theorem opt_y {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (b : α) (ys : List α)
    (p : GapState) : val (optimum σ o e [] (b :: ys)) p =
      max 0 (val (optimum σ o e [] ys) .gapY + gapCost o e p .gapY) := by
  rw [optimum]
  cases p <;> rfl

private theorem path_le {α : Type*} {σ : α → α → ℤ} {o e t : ℤ} {xs ys : List α} {p : GapState}
    (h : Path σ o e xs ys p t) : t ≤ val (optimum σ o e xs ys) p := by
  induction h with
  | @stop xs ys p =>
    cases xs <;> cases ys
    · rw [optimum]
      cases p <;> rfl
    · rw [opt_y]; exact le_max_left ..
    · rw [opt_x]; exact le_max_left ..
    · rw [opt_both]; exact le_max_left ..
  | pair h ih => rw [opt_both]; omega
  | @left a xs ys p t h ih => cases ys <;> first | (rw [opt_x]; omega) | (rw [opt_both]; omega)
  | @right b xs ys p t h ih => cases xs <;> first | (rw [opt_y]; omega) | (rw [opt_both]; omega)

private theorem max_closed {a b : ℤ} {P : ℤ → Prop} (ha : P a) (hb : P b) : P (max a b) := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

private theorem opt_path {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) (p : GapState) :
    Path σ o e xs ys p (val (optimum σ o e xs ys) p) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rw [optimum]; cases p <;> exact .stop
    | cons b ys =>
      rw [opt_y]
      exact max_closed .stop (.right (opt_path σ o e [] ys .gapY))
  | cons a xs =>
    cases ys with
    | nil => rw [opt_x]; exact max_closed .stop (.left (opt_path σ o e xs [] .gapX))
    | cons b ys =>
      rw [opt_both]
      exact max_closed .stop (max_closed (.pair (opt_path σ o e xs ys .none))
        (max_closed (.left (opt_path σ o e xs (b :: ys) .gapX))
          (.right (opt_path σ o e (a :: xs) ys .gapY))))
termination_by xs.length + ys.length

private theorem tails_head {α β : Type*} (f : List α → β) (ys : List α) (d : β) :
    (ys.tails.map f).headD d = f ys := by cases ys <;> rfl

private theorem firstCells_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (ys : List α) :
    firstCells o e ys = ys.tails.map (optimum σ o e []) := by
  induction ys with
  | nil => simp [firstCells, optimum]
  | cons b ys ih =>
    rw [firstCells, ih]
    dsimp only
    rw [tails_head, List.tails_cons, List.map_cons, optimum]

private theorem nextCells_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) (xs ys : List α) :
    nextCells σ o e a ys (ys.tails.map (optimum σ o e xs)) =
      ys.tails.map (optimum σ o e (a :: xs)) := by
  induction ys with
  | nil => simp [nextCells, optimum]
  | cons b ys ih =>
    rw [List.tails_cons, List.map_cons, nextCells, List.tail_cons, ih]
    dsimp only
    rw [tails_head, tails_head, List.headD_cons, List.map_cons, optimum]

private theorem scoreRows_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    scoreRows σ o e xs ys = xs.tails.map fun u => ys.tails.map (optimum σ o e u) := by
  induction xs with
  | nil => simp [scoreRows, firstCells_spec σ]
  | cons a xs ih =>
    rw [scoreRows, ih]
    dsimp only
    rw [tails_head, nextCells_spec, List.tails_cons, List.map_cons]

/-- `tableMax σ o e xs ys = max {M(i,j) | 0 ≤ i ≤ xs.length, 0 ≤ j ≤ ys.length}`, where
`M(i,j)` is the first (no open gap) component of `scoreRows σ o e xs ys` at row `i`, column `j`.
This lets an alignment start at any suffix pair, including the pair of empty suffixes. Each of
the `(xs.length + 1) * (ys.length + 1)` cells uses a constant number of additions and comparisons.

Source: O. Gotoh (1982), *An improved algorithm for matching biological sequences*.

Source: T. F. Smith and M. S. Waterman (1981), *Identification of common molecular subsequences*. -/
def tableMax {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) : ℤ :=
  listMax ((scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst)

private theorem mem_cells {α : Type*} {σ : α → α → ℤ} {o e z : ℤ} {xs ys : List α} :
    z ∈ ((scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst) ↔
      ∃ u v, u <:+ xs ∧ v <:+ ys ∧ val (optimum σ o e u v) .none = z := by
  rw [scoreRows_spec]
  simp [List.flatMap_map, List.map_map, Function.comp_def, List.mem_tails, val]

/-- The local recurrence is both sound and complete: a feasible alignment attains its maximum,
and no local alignment between the two original strands exceeds it. -/
theorem tableMax_isGreatest {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    IsGreatest {z | ∃ A, IsLocalAlignment A xs ys ∧ affineScore σ o e A = z}
      (tableMax σ o e xs ys) := by
  constructor
  · have hm := listMax_mem (xs := (scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst)
    rcases List.mem_cons.mp hm with h | h
    · exact ⟨[], ⟨[], [], List.nil_infix, List.nil_infix, by simp [IsAlignment]⟩, h.symm⟩
    · obtain ⟨u, v, hu, hv, hz⟩ := mem_cells.mp h
      obtain ⟨A, x, y, hx, hy, hA, hscore⟩ := path_sound (opt_path σ o e u v .none)
      exact ⟨A, ⟨x, y, List.infix_iff_prefix_suffix.mpr ⟨u, hx, hu⟩,
        List.infix_iff_prefix_suffix.mpr ⟨v, hy, hv⟩, hA⟩, hscore.trans hz⟩
  · rintro z ⟨A, ⟨x, y, hx, hy, hA⟩, rfl⟩
    obtain ⟨u, hxu, hu⟩ := List.infix_iff_prefix_suffix.mp hx
    obtain ⟨v, hyv, hv⟩ := List.infix_iff_prefix_suffix.mp hy
    obtain ⟨hvalid, rfl, rfl⟩ := hA
    refine (path_le (path_complete σ o e A .none u v hxu hyv hvalid)).trans ?_
    exact le_listMax_of_member (mem_cells.mpr ⟨u, v, hu, hv, rfl⟩)

/-- The single local recurrence and maximization over ordinary affine interval tables agree. -/
theorem tableMax_eq_localTable {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    tableMax σ o e xs ys = localTable σ o e xs ys :=
  (tableMax_isGreatest ..).unique (localTable_isGreatest ..)

/-- For any integer `k ≥ 0`, multiplying both substitution scores and gap scores by `k`
multiplies their optimal local alignment score by `k`. -/
theorem tableMax_scale {α : Type*} (σ : α → α → ℤ) (k o e : ℤ) (hk : 0 ≤ k) (xs ys : List α) :
    tableMax (fun a b => k * σ a b) (k * o) (k * e) xs ys = k * tableMax σ o e xs ys := by
  simp only [tableMax_eq_localTable, localTable]
  rw [← listMax_scale _ hk]
  simp only [List.map_map, Function.comp_def, Gotoh.gotohTab_eq_gotohScore, gotohScore,
    gotohContNone, gotohAux_scale _ _ _ _ hk]

/-- For equal gap opening and extension scores `g ≤ 0`, maximizing the affine Gotoh score over
interval pairs equals the ordinary linear-gap Smith–Waterman table on the same sequences. -/
theorem localTable_eq_swTab {α : Type*} (σ : α → α → ℤ) (g : ℤ) (hg : g ≤ 0) (xs ys : List α) :
    localTable σ g g xs ys = SmithWaterman.swTab σ g xs ys := by
  rw [SmithWaterman.swTab_eq_localScore _ _ hg]
  simp only [localTable, localScore, Gotoh.gotohTab_eq_nwScore _ _ _ g rfl rfl]

end Cslib.Bioinformatics.Alignment.PositionWeightedLocal
