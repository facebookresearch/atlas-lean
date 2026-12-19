/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JigsawPuzzleDefs
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect

import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Internal combinatorial gadget for the 3-COLOR to JIGSAW PUZZLE reduction (derived here).
Unlike the square-box NP-completeness reduction from 3-partition via edge-matching puzzles in
Demaine and Demaine (authors' preprint, Section 6, Theorem 5 and Corollary 2, p. 10), this module
derives a direct rectangular bar-gadget construction from 3-COLOR
(`Cslib.Complexity.Karp.ColProper`).

Provides the bar-rigidity lemma and two distinct contracts for `buildJigsaw n es`:
- `wellFormed_buildJigsaw`: requires `0 < n` (positive vertex count; for `n = 0` and `es = []`,
  the box has height `0` and fails `WellFormed`).
- `buildJigsaw_feasible_iff`: gives the exact equivalence between
  `JigsawPuzzleFeasible (buildJigsaw n es)` and 3-colorability of `(n, es)` for loopless edge
  lists with endpoints below `n` (`∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2`), which holds
  vacuously on `n = 0, es = []` even though the output is not well formed.
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle.Internal

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.Karp

/- ### Section 1: Shape codes and bars -/

/- Natural number whose canonical binary code is `bs ++ [true]`. -/
@[expose] public def natOfBits (bs : List Bool) : ℕ :=
  decodeNat (bs ++ [true])

public theorem bitEncode_natOfBits (bs : List Bool) :
    bitEncode (natOfBits bs) = bs ++ [true] := by
  change encodeNat (decodeNat (bs ++ [true])) = bs ++ [true]
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat]

private theorem natOfBits_injective : Function.Injective natOfBits := by
  intro a b h
  have hc := congrArg bitEncode h
  rw [bitEncode_natOfBits, bitEncode_natOfBits] at hc
  exact List.append_cancel_right hc

/- Injective shape identifier encoded directly from four natural numbers. -/
@[expose] public def shapeCode (tag a b c : ℕ) : ℕ :=
  natOfBits (bitEncode (tag, a, b, c))

public theorem shapeCode_injective {t₁ a₁ b₁ c₁ t₂ a₂ b₂ c₂ : ℕ}
    (h : shapeCode t₁ a₁ b₁ c₁ = shapeCode t₂ a₂ b₂ c₂) :
    t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := natOfBits_injective h
  have h2 := congrArg (bitDecode (α := ℕ × ℕ × ℕ × ℕ)) h1
  simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2

private theorem bitEncode_shapeCode (tag a b c : ℕ) :
    bitEncode (shapeCode tag a b c) =
      delimit (encodeNat tag) ++ delimit (encodeNat a) ++
        delimit (encodeNat b) ++ encodeNat c ++ [true] := by
  rw [shapeCode, bitEncode_natOfBits]
  change (delimit (encodeNat tag) ++
    (delimit (encodeNat a) ++ (delimit (encodeNat b) ++ encodeNat c))) ++ [true] = _
  simp [List.append_assoc]

/- A horizontal bar of `len` jigsaw pieces glued by unique internal shapes, with optional outer
left pocket and outer right tab. -/
public structure Bar where
  len : ℕ
  left : Option ℕ
  right : Option ℕ
  deriving DecidableEq

@[expose] public def optLeft : Option ℕ → Edge
  | none => (0, 0)
  | some s => (2, s)

@[expose] public def optRight : Option ℕ → Edge
  | none => (0, 0)
  | some s => (1, s)

/- Piece `t` of bar `b` with bar index `bid`. Internal links use tag `0`. -/
@[expose] public def barPiece (bid : ℕ) (b : Bar) (t : ℕ) : Piece :=
  let lEdge : Edge := if t = 0 then optLeft b.left else (2, shapeCode 0 bid t 0)
  let rEdge : Edge := if t + 1 = b.len then optRight b.right else (1, shapeCode 0 bid (t + 1) 0)
  ((0, 0), rEdge, (0, 0), lEdge)

@[expose] public def barPieces (bid : ℕ) (b : Bar) : List Piece :=
  (List.range b.len).map (barPiece bid b)

@[expose] public def expandBars (bs : List Bar) : List Piece :=
  bs.zipIdx.flatMap fun p => barPieces p.2 p.1

private theorem barPiece_wellFormed (bid : ℕ) (b : Bar) (t : ℕ) :
    let p := barPiece bid b t
    p.1 = (0, 0) ∧ p.2.2.1 = (0, 0) ∧
      (p.2.1.1 = 0 ∨ p.2.1.1 = 1) ∧ (p.2.2.2.1 = 0 ∨ p.2.2.2.1 = 2) := by
  dsimp only [barPiece]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · split_ifs
    · cases b.right <;> simp [optRight]
    · right; rfl
  · split_ifs
    · cases b.left <;> simp [optLeft]
    · right; rfl

private theorem expandBars_wellFormed (bs : List Bar) (p : Piece) (hp : p ∈ expandBars bs) :
    p.1 = (0, 0) ∧ p.2.2.1 = (0, 0) ∧
      (p.2.1.1 = 0 ∨ p.2.1.1 = 1) ∧ (p.2.2.2.1 = 0 ∨ p.2.2.2.1 = 2) := by
  simp only [expandBars, barPieces, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨⟨b, bid⟩, _, t, _, rfl⟩ := hp
  exact barPiece_wellFormed bid b t

private theorem length_expandBars (bs : List Bar) :
    (expandBars bs).length = (bs.map Bar.len).sum := by
  unfold expandBars
  rw [List.length_flatMap]
  have h : ∀ (l : List Bar) (k : ℕ),
      ((l.zipIdx k).map fun p => (barPieces p.2 p.1).length).sum = (l.map Bar.len).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro k
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), List.map_cons, List.sum_cons]
      simp [barPieces]
  exact h bs 0

/- ### Section 2: General bar-chain geometry -/

/- Starting piece index of bar `bid` in `expandBars bs`. -/
private def barOffset (bs : List Bar) (bid : ℕ) : ℕ :=
  ((bs.take bid).map Bar.len).sum

private theorem barOffset_add_lt {bs : List Bar} (bid : Fin bs.length) (t : Fin bs[bid].len) :
    barOffset bs bid + t < (expandBars bs).length := by
  rw [length_expandBars, barOffset]
  have hsplit : bs = bs.take bid.val ++ bs[bid] :: bs.drop (bid.val + 1) := by
    have hd : bs.drop bid.val = bs[bid] :: bs.drop (bid.val + 1) :=
      List.drop_eq_getElem_cons bid.isLt
    rw [← hd, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem getElem_expandBars {bs : List Bar} (bid : Fin bs.length) (t : Fin bs[bid].len) :
    (expandBars bs)[barOffset bs bid + t]'(barOffset_add_lt bid t) =
      barPiece bid bs[bid] t := by
  have haux : ∀ (l : List Bar) (k bid' : ℕ) (hbid : bid' < l.length)
      (t' : ℕ) (ht : t' < l[bid'].len)
      (hlt : ((l.take bid').map Bar.len).sum + t' <
        ((l.zipIdx k).flatMap fun p => barPieces p.2 p.1).length),
      ((l.zipIdx k).flatMap fun p => barPieces p.2 p.1)[
        ((l.take bid').map Bar.len).sum + t']'hlt =
        barPiece (k + bid') l[bid'] t' := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons b l ih =>
      intro k bid' hbid t' ht hlt
      cases bid' with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.zipIdx_cons, List.flatMap_cons, List.getElem_cons_zero]
        have hlt0 : t' < (barPieces k b).length := by
          simp only [barPieces, List.length_map, List.length_range]
          exact ht
        rw [List.getElem_append_left hlt0]
        simp [barPieces]
      | succ bid' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
          List.zipIdx_cons, List.flatMap_cons, List.getElem_cons_succ]
        have h1 : (barPieces k b).length = b.len := by simp [barPieces]
        have hge : (barPieces k b).length ≤ b.len + ((l.take bid').map Bar.len).sum + t' := by
          omega
        rw [List.getElem_append_right hge]
        have hidx : b.len + ((l.take bid').map Bar.len).sum + t' - (barPieces k b).length =
            ((l.take bid').map Bar.len).sum + t' := by omega
        have hlt_tail : ((l.take bid').map Bar.len).sum + t' <
            ((l.zipIdx (k + 1)).flatMap fun p => barPieces p.2 p.1).length := by
          have := hlt
          simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, h1,
            List.take_succ_cons, List.map_cons, List.sum_cons] at this
          omega
        trans ((l.zipIdx (k + 1)).flatMap fun p => barPieces p.2 p.1)[
          ((l.take bid').map Bar.len).sum + t']'hlt_tail
        · simp only [hidx]
        · rw [ih (k + 1) bid' (by simpa using hbid) t' ht hlt_tail]
          congr 1
          omega
  simpa [expandBars, barOffset] using
    haux bs 0 bid.val bid.isLt t.val t.isLt (barOffset_add_lt bid t)

/- Decompose a piece index of `expandBars bs` into its bar index and offset inside the bar. -/
private theorem exists_bar_offset {bs : List Bar} (idx : Fin (expandBars bs).length) :
    ∃ (bid : Fin bs.length) (t : Fin bs[bid].len), idx.val = barOffset bs bid + t := by
  have haux : ∀ (l : List Bar) (i : ℕ), i < (l.map Bar.len).sum →
      ∃ (bid : ℕ) (hbid : bid < l.length) (t : ℕ),
        t < l[bid].len ∧ i = ((l.take bid).map Bar.len).sum + t := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons b l ih =>
      intro i hi
      simp only [List.map_cons, List.sum_cons] at hi
      by_cases h : i < b.len
      · exact ⟨0, by simp, i, h, by simp⟩
      · obtain ⟨bid, hbid, t, ht, heq⟩ := ih (i - b.len) (by omega)
        exact ⟨bid + 1, by simpa using Nat.succ_lt_succ hbid, t, by simpa using ht, by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega⟩
  have hi : idx.val < (bs.map Bar.len).sum := by rw [← length_expandBars]; exact idx.isLt
  obtain ⟨bid, hbid, t, ht, heq⟩ := haux bs idx.val hi
  exact ⟨⟨bid, hbid⟩, ⟨t, ht⟩, heq⟩

private theorem barOffset_add_inj {bs : List Bar}
    {b₁ b₂ : Fin bs.length} {t₁ : Fin bs[b₁].len} {t₂ : Fin bs[b₂].len}
    (h : barOffset bs b₁ + t₁ = barOffset bs b₂ + t₂) :
    b₁ = b₂ ∧ t₁.val = t₂.val := by
  have hlt : ∀ {a b : Fin bs.length}, a < b → barOffset bs a + bs[a].len ≤ barOffset bs b := by
    intro a b hab
    have hsplit : bs.take b.val =
        bs.take a.val ++ bs[a] :: (bs.drop (a.val + 1)).take (b.val - a.val - 1) := by
      have h1 : bs.take b.val = bs.take a.val ++ (bs.drop a.val).take (b.val - a.val) := by
        conv_lhs => rw [← List.take_append_drop a.val (bs.take b.val)]
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hab), List.drop_take]
      rw [h1]
      congr 1
      have h2 : bs.drop a.val = bs[a] :: bs.drop (a.val + 1) := List.drop_eq_getElem_cons a.isLt
      have hk : b.val - a.val = (b.val - a.val - 1) + 1 := by omega
      rw [hk, h2]
      rfl
    unfold barOffset
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  rcases lt_trichotomy b₁ b₂ with h1 | rfl | h2
  · have := hlt h1; omega
  · exact ⟨rfl, by omega⟩
  · have := hlt h2; omega

/- Scalar coordinate along direction `d : Fin 4` (0=E, 1=S, 2=W, 3=N). -/
private def coordAlong (H W : ℕ) (d : Fin 4) (q : Fin H × Fin W) : ℕ :=
  match d.val with
  | 0 => q.2.val
  | 1 => q.1.val
  | 2 => W - 1 - q.2.val
  | _ => H - 1 - q.1.val

private def boundAlong (H W : ℕ) (d : Fin 4) : ℕ :=
  if d.val = 0 ∨ d.val = 2 then W else H

private theorem coordAlong_lt (H W : ℕ) (d : Fin 4) (q : Fin H × Fin W) :
    coordAlong H W d q < boundAlong H W d := by
  rcases d with ⟨d, hd⟩
  interval_cases d <;> simp [coordAlong, boundAlong] <;> omega

/- One step in direction `d : Fin 4`, when inside the box. -/
private def stepRel {H W : ℕ} (d : Fin 4) (q q' : Fin H × Fin W) : Prop :=
  match d.val with
  | 0 => q'.1 = q.1 ∧ q'.2.val = q.2.val + 1
  | 1 => q'.1.val = q.1.val + 1 ∧ q'.2 = q.2
  | 2 => q'.1 = q.1 ∧ q.2.val = q'.2.val + 1
  | _ => q.1.val = q'.1.val + 1 ∧ q'.2 = q.2

private theorem stepRel_coordAlong {H W : ℕ} {d : Fin 4} {q q' : Fin H × Fin W}
    (hs : stepRel d q q') : coordAlong H W d q' = coordAlong H W d q + 1 := by
  rcases d with ⟨d, hd⟩
  interval_cases d <;> simp only [stepRel, coordAlong] at hs ⊢ <;> omega

private theorem stepRel_left_unique {H W : ℕ} {d : Fin 4} {q₁ q₂ q' : Fin H × Fin W}
    (h1 : stepRel d q₁ q') (h2 : stepRel d q₂ q') : q₁ = q₂ := by
  rcases d with ⟨d, hd⟩
  interval_cases d <;> simp only [stepRel] at h1 h2
  · exact Prod.ext (h1.1.symm.trans h2.1) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (h1.2.symm.trans h2.2)
  · exact Prod.ext (h1.1.symm.trans h2.1) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (h1.2.symm.trans h2.2)

private theorem rotate_four_cases (p : Piece) (d : Fin 4) :
    rotate^[d.val] p =
      match d.val with
      | 0 => (p.1, p.2.1, p.2.2.1, p.2.2.2)
      | 1 => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      | 2 => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      | _ => (p.2.1, p.2.2.1, p.2.2.2, p.1) := by
  fin_cases d <;> rfl

/- When a bar-piece at cell `q` with rotation `d` has a right tab `(1, s)`, the adjacent cell
`q'` in direction `d` exists, has the same rotation `d`, and holds a piece whose unrotated left
edge is the matching pocket `(2, s)`. -/
private theorem next_of_tab {bs : List Bar} {H W : ℕ}
    {place : Fin H × Fin W → Fin (expandBars bs).length}
    {turns : Fin H × Fin W → Fin 4}
    (hH : ∀ (y : Fin H) (x x' : Fin W), (x' : ℕ) = (x : ℕ) + 1 →
      Fits (placed (expandBars bs, H, W) place turns (y, x)).2.1
        (placed (expandBars bs, H, W) place turns (y, x')).2.2.2)
    (hV : ∀ (y y' : Fin H) (x : Fin W), (y' : ℕ) = (y : ℕ) + 1 →
      Fits (placed (expandBars bs, H, W) place turns (y, x)).2.2.1
        (placed (expandBars bs, H, W) place turns (y', x)).1)
    (hB : ∀ q : Fin H × Fin W,
      ((q.1 : ℕ) = 0 → (placed (expandBars bs, H, W) place turns q).1.1 = 0) ∧
      ((q.1 : ℕ) + 1 = H → (placed (expandBars bs, H, W) place turns q).2.2.1.1 = 0) ∧
      ((q.2 : ℕ) = 0 → (placed (expandBars bs, H, W) place turns q).2.2.2.1 = 0) ∧
      ((q.2 : ℕ) + 1 = W → (placed (expandBars bs, H, W) place turns q).2.1.1 = 0))
    (q : Fin H × Fin W) (s : ℕ)
    (htab : ((expandBars bs).get (place q)).2.1 = (1, s)) :
    ∃ q' : Fin H × Fin W, stepRel (turns q) q q' ∧ turns q' = turns q ∧
      ((expandBars bs).get (place q')).2.2.2 = (2, s) := by
  have hwf : ∀ r : Fin H × Fin W,
      let p := (expandBars bs).get (place r)
      p.1 = (0, 0) ∧ p.2.2.1 = (0, 0) ∧
        (p.2.1.1 = 0 ∨ p.2.1.1 = 1) ∧ (p.2.2.2.1 = 0 ∨ p.2.2.2.1 = 2) := fun r =>
    expandBars_wellFormed bs _ (List.get_mem _ _)
  obtain ⟨y, x⟩ := q
  have hd : ∀ (d : Fin 4), turns (y, x) = d →
      ∃ q' : Fin H × Fin W, stepRel d (y, x) q' ∧ turns q' = d ∧
        ((expandBars bs).get (place q')).2.2.2 = (2, s) := by
    intro d htd
    fin_cases d
    · -- d = 0 (East)
      have hxb : x.val + 1 ≠ W := by
        intro heq
        have h1 := (hB (y, x)).2.2.2 heq
        simp only [placed, htd] at h1
        change ((expandBars bs).get (place (y, x))).2.1.1 = 0 at h1
        rw [htab] at h1; cases h1
      let x' : Fin W := ⟨x.val + 1, by omega⟩
      have hfit := hH y x x' rfl
      simp only [placed, htd] at hfit
      change Fits ((expandBars bs).get (place (y, x))).2.1 _ at hfit
      rw [htab] at hfit
      have h2 : (rotate^[turns (y, x')] ((expandBars bs).get (place (y, x')))).2.2.2 = (2, s) := by
        rcases hfit with ⟨h0, _⟩ | ⟨_, h2, hs⟩ | ⟨h2, _⟩
        · cases h0
        · exact Prod.ext h2 hs.symm
        · cases h2
      have hwf' := hwf (y, x')
      rw [rotate_four_cases] at h2
      have ht' : turns (y, x') = 0 := by
        rcases htr : turns (y, x') with ⟨t', ht'lt⟩
        rw [htr] at h2
        interval_cases t'
        · rfl
        · dsimp only at h2; rw [hwf'.2.1] at h2; cases h2
        · dsimp only at h2 hwf'
          have h2f : ((expandBars bs).get (place (y, x'))).2.1.1 = 2 := congrArg Prod.fst h2
          rcases hwf'.2.2.1 with h | h <;> rw [h] at h2f <;> cases h2f
        · dsimp only at h2; rw [hwf'.1] at h2; cases h2
      rw [ht'] at h2
      exact ⟨(y, x'), ⟨rfl, rfl⟩, ht', h2⟩
    · -- d = 1 (South)
      have hyb : y.val + 1 ≠ H := by
        intro heq
        have h1 := (hB (y, x)).2.1 heq
        simp only [placed, htd] at h1
        change (rotate ((expandBars bs).get (place (y, x)))).2.2.1.1 = 0 at h1
        simp only [rotate, htab] at h1
        cases h1
      let y' : Fin H := ⟨y.val + 1, by omega⟩
      have hfit := hV y y' x rfl
      simp only [placed, htd] at hfit
      change Fits (rotate ((expandBars bs).get (place (y, x)))).2.2.1 _ at hfit
      simp only [rotate, htab] at hfit
      have h2 : (rotate^[turns (y', x)] ((expandBars bs).get (place (y', x)))).1 = (2, s) := by
        rcases hfit with ⟨h0, _⟩ | ⟨_, h2, hs⟩ | ⟨h2, _⟩
        · cases h0
        · exact Prod.ext h2 hs.symm
        · cases h2
      have hwf' := hwf (y', x)
      rw [rotate_four_cases] at h2
      have ht' : turns (y', x) = 1 := by
        rcases htr : turns (y', x) with ⟨t', ht'lt⟩
        rw [htr] at h2
        interval_cases t'
        · dsimp only at h2; rw [hwf'.1] at h2; cases h2
        · rfl
        · dsimp only at h2; rw [hwf'.2.1] at h2; cases h2
        · dsimp only at h2 hwf'
          have h2f : ((expandBars bs).get (place (y', x))).2.1.1 = 2 := congrArg Prod.fst h2
          rcases hwf'.2.2.1 with h | h <;> rw [h] at h2f <;> cases h2f
      rw [ht'] at h2
      exact ⟨(y', x), ⟨rfl, rfl⟩, ht', h2⟩
    · -- d = 2 (West)
      have hxb : x.val ≠ 0 := by
        intro heq
        have h1 := (hB (y, x)).2.2.1 heq
        simp only [placed, htd] at h1
        change (rotate (rotate ((expandBars bs).get (place (y, x))))).2.2.2.1 = 0 at h1
        simp only [rotate, htab] at h1
        cases h1
      let x' : Fin W := ⟨x.val - 1, by omega⟩
      have hfit := hH y x' x (by simp [x']; omega)
      simp only [placed, htd] at hfit
      change Fits _ (rotate (rotate ((expandBars bs).get (place (y, x))))).2.2.2 at hfit
      simp only [rotate, htab] at hfit
      have h2 : (rotate^[turns (y, x')] ((expandBars bs).get (place (y, x')))).2.1 = (2, s) := by
        rcases hfit with ⟨_, h0⟩ | ⟨h2, _⟩ | ⟨h2, _, hs⟩
        · omega
        · omega
        · exact Prod.ext h2 hs
      have hwf' := hwf (y, x')
      rw [rotate_four_cases] at h2
      have ht' : turns (y, x') = 2 := by
        rcases htr : turns (y, x') with ⟨t', ht'lt⟩
        rw [htr] at h2
        interval_cases t'
        · dsimp only at h2 hwf'
          have h2f : ((expandBars bs).get (place (y, x'))).2.1.1 = 2 := congrArg Prod.fst h2
          rcases hwf'.2.2.1 with h | h <;> rw [h] at h2f <;> cases h2f
        · dsimp only at h2; rw [hwf'.1] at h2; cases h2
        · rfl
        · dsimp only at h2; rw [hwf'.2.1] at h2; cases h2
      rw [ht'] at h2
      exact ⟨(y, x'), ⟨rfl, by simp [x']; omega⟩, ht', h2⟩
    · -- d = 3 (North)
      have hyb : y.val ≠ 0 := by
        intro heq
        have h1 := (hB (y, x)).1 heq
        simp only [placed, htd] at h1
        change (rotate (rotate (rotate ((expandBars bs).get (place (y, x)))))).1.1 = 0 at h1
        simp only [rotate, htab] at h1
        cases h1
      let y' : Fin H := ⟨y.val - 1, by omega⟩
      have hfit := hV y' y x (by simp [y']; omega)
      simp only [placed, htd] at hfit
      change Fits _ (rotate (rotate (rotate ((expandBars bs).get (place (y, x)))))).1 at hfit
      simp only [rotate, htab] at hfit
      have h2 : (rotate^[turns (y', x)] ((expandBars bs).get (place (y', x)))).2.2.1 = (2, s) := by
        rcases hfit with ⟨_, h0⟩ | ⟨h2, _⟩ | ⟨h2, _, hs⟩
        · omega
        · omega
        · exact Prod.ext h2 hs
      have hwf' := hwf (y', x)
      rw [rotate_four_cases] at h2
      have ht' : turns (y', x) = 3 := by
        rcases htr : turns (y', x) with ⟨t', ht'lt⟩
        rw [htr] at h2
        interval_cases t'
        · dsimp only at h2; rw [hwf'.2.1] at h2; cases h2
        · dsimp only at h2 hwf'
          have h2f : ((expandBars bs).get (place (y', x))).2.1.1 = 2 := congrArg Prod.fst h2
          rcases hwf'.2.2.1 with h | h <;> rw [h] at h2f <;> cases h2f
        · dsimp only at h2; rw [hwf'.1] at h2; cases h2
        · rfl
      rw [ht'] at h2
      exact ⟨(y', x), ⟨by simp [y']; omega, rfl⟩, ht', h2⟩
  exact hd (turns (y, x)) rfl

/- Extract the bar-linking map `nextBar` and coordinate bounds from any feasible placement of a
list of positive-length bars whose outer shapes do not use tag `0`. -/
private theorem bar_chain_structure {bs : List Bar} {H W : ℕ}
    (hlen : ∀ b ∈ bs, 0 < b.len)
    (houter : ∀ b ∈ bs, (∀ s, b.left = some s → ∀ a c d, s ≠ shapeCode 0 a c d) ∧
      (∀ s, b.right = some s → ∀ a c d, s ≠ shapeCode 0 a c d))
    (hfeas : JigsawPuzzleFeasible (expandBars bs, H, W)) :
    ∃ (barDir : Fin bs.length → Fin 4) (barStart : Fin bs.length → ℕ)
      (nextBar : Fin bs.length → Option (Fin bs.length)),
      (∀ i, barStart i + bs[i].len ≤ boundAlong H W (barDir i)) ∧
      (∀ i s, bs[i].right = some s →
        ∃ j, nextBar i = some j ∧ barDir j = barDir i ∧ bs[j].left = some s ∧
          barStart j = barStart i + bs[i].len) ∧
      (∀ i, bs[i].right = none → nextBar i = none) ∧
      (∀ i₁ i₂ j, nextBar i₁ = some j → nextBar i₂ = some j → i₁ = i₂) := by
  classical
  obtain ⟨place, hbij, turns, hH, hV, hB⟩ := hfeas
  let ePlace := Equiv.ofBijective place hbij
  let pos : (i : Fin bs.length) → Fin bs[i].len → Fin H × Fin W := fun i t =>
    ePlace.symm ⟨barOffset bs i + t, barOffset_add_lt i t⟩
  have hplace_pos : ∀ i t, place (pos i t) = ⟨barOffset bs i + t, barOffset_add_lt i t⟩ :=
    fun i t => ePlace.apply_symm_apply _
  have hget_pos : ∀ i t, (expandBars bs).get (place (pos i t)) = barPiece i bs[i] t := by
    intro i t
    rw [hplace_pos]
    simpa [List.get_eq_getElem] using getElem_expandBars i t
  have hpos_inj : ∀ i₁ t₁ i₂ t₂, pos i₁ t₁ = pos i₂ t₂ → i₁ = i₂ ∧ t₁.val = t₂.val := by
    intro i₁ t₁ i₂ t₂ h
    have hp := congrArg (fun q => (place q).val) h
    rw [hplace_pos, hplace_pos] at hp
    exact barOffset_add_inj hp
  -- Within every bar `i`, piece `t` links to piece `t + 1` in direction `turns (pos i 0)`.
  have hstep_in : ∀ (i : Fin bs.length) (t : ℕ) (ht : t + 1 < bs[i].len),
      stepRel (turns (pos i ⟨t, by omega⟩)) (pos i ⟨t, by omega⟩) (pos i ⟨t + 1, ht⟩) ∧
        turns (pos i ⟨t + 1, ht⟩) = turns (pos i ⟨t, by omega⟩) := by
    intro i t ht
    have htab : ((expandBars bs).get (place (pos i ⟨t, by omega⟩))).2.1 =
        (1, shapeCode 0 i (t + 1) 0) := by
      rw [hget_pos]
      simp only [barPiece]
      rw [ite_eq_right (by omega)]
    obtain ⟨q', hrel, htd, hpkt⟩ := next_of_tab hH hV hB (pos i ⟨t, by omega⟩) _ htab
    obtain ⟨j, u, hju⟩ := exists_bar_offset (place q')
    have hq' : q' = pos j u := ePlace.injective (Fin.ext (by
      change (place q').val = (place (pos j u)).val
      rw [hplace_pos]
      exact hju))
    rw [hq', hget_pos] at hpkt
    simp only [barPiece] at hpkt
    split_ifs at hpkt with hu0
    · cases hl : bs[j].left with
      | none =>
        rw [hl] at hpkt
        simp [optLeft] at hpkt
      | some s =>
        rw [hl] at hpkt
        simp only [optLeft, Prod.mk.injEq, true_and] at hpkt
        exact absurd hpkt ((houter bs[j] (List.getElem_mem j.isLt)).1 s hl i (t + 1) 0)
    · simp only [Prod.mk.injEq, true_and] at hpkt
      obtain ⟨-, hji, hut, -⟩ := shapeCode_injective hpkt
      have hj : j = i := Fin.ext hji
      subst hj
      have hu : u = ⟨t + 1, ht⟩ := Fin.ext hut
      rw [hu] at hq'
      exact ⟨hq' ▸ hrel, hq' ▸ htd⟩
  -- Rigid bar lemma: every piece `t` of bar `i` has rotation `barDir i` and coordinate `start + t`.
  let barDir : Fin bs.length → Fin 4 := fun i =>
    turns (pos i ⟨0, hlen bs[i] (List.getElem_mem i.isLt)⟩)
  let barStart : Fin bs.length → ℕ := fun i =>
    coordAlong H W (barDir i) (pos i ⟨0, hlen bs[i] (List.getElem_mem i.isLt)⟩)
  have hbar_all : ∀ (i : Fin bs.length) (t : Fin bs[i].len),
      turns (pos i t) = barDir i ∧ coordAlong H W (barDir i) (pos i t) = barStart i + t := by
    intro i ⟨t, ht⟩
    induction t with
    | zero => exact ⟨rfl, by simp [barStart]⟩
    | succ t ih =>
      obtain ⟨ht0, hc0⟩ := ih (by omega)
      obtain ⟨hrel, htd⟩ := hstep_in i t ht
      have ht1 : turns (pos i ⟨t + 1, ht⟩) = barDir i := htd.trans ht0
      rw [ht0] at hrel
      refine ⟨ht1, (stepRel_coordAlong hrel).trans ?_⟩
      rw [hc0]
      rfl
  have hbound : ∀ i : Fin bs.length, barStart i + bs[i].len ≤ boundAlong H W (barDir i) := by
    intro i
    have hi0 := hlen bs[i] (List.getElem_mem i.isLt)
    let tlast : Fin bs[i].len := ⟨bs[i].len - 1, by omega⟩
    have hc := (hbar_all i tlast).2
    have hlt := coordAlong_lt H W (barDir i) (pos i tlast)
    have htv : tlast.val = bs[i].len - 1 := rfl
    omega
  -- Outer linking at the right end of bar `i`.
  have houter_link : ∀ (i : Fin bs.length) (s : ℕ), bs[i].right = some s →
      ∃ j : Fin bs.length,
        stepRel (barDir i)
          (pos i ⟨bs[i].len - 1, by have := hlen bs[i] (List.getElem_mem i.isLt); omega⟩)
          (pos j ⟨0, hlen bs[j] (List.getElem_mem j.isLt)⟩) ∧
        barDir j = barDir i ∧ bs[j].left = some s ∧
        barStart j = barStart i + bs[i].len := by
    intro i s hrs
    have hi0 := hlen bs[i] (List.getElem_mem i.isLt)
    let tlast : Fin bs[i].len := ⟨bs[i].len - 1, by omega⟩
    have htab : ((expandBars bs).get (place (pos i tlast))).2.1 = (1, s) := by
      rw [hget_pos]
      simp only [barPiece, tlast]
      rw [ite_eq_left (by omega), hrs]
      rfl
    obtain ⟨q', hrel, htd, hpkt⟩ := next_of_tab hH hV hB (pos i tlast) s htab
    obtain ⟨htl, hcl⟩ := hbar_all i tlast
    rw [htl] at hrel htd
    obtain ⟨j, u, hju⟩ := exists_bar_offset (place q')
    have hq' : q' = pos j u := ePlace.injective (Fin.ext (by
      change (place q').val = (place (pos j u)).val
      rw [hplace_pos]
      exact hju))
    rw [hq', hget_pos] at hpkt
    simp only [barPiece] at hpkt
    split_ifs at hpkt with hu0
    · cases hl : bs[j].left with
      | none =>
        rw [hl] at hpkt
        simp [optLeft] at hpkt
      | some s' =>
        rw [hl] at hpkt
        simp only [optLeft, Prod.mk.injEq, true_and] at hpkt
        subst hpkt
        have hu : u = ⟨0, hlen bs[j] (List.getElem_mem j.isLt)⟩ := Fin.ext hu0
        rw [hu] at hq'
        rw [hq'] at hrel htd
        refine ⟨j, hrel, htd, hl, ?_⟩
        have hc' := stepRel_coordAlong hrel
        have hcs : barStart j = coordAlong H W (barDir i)
            (pos j ⟨0, hlen bs[j] (List.getElem_mem j.isLt)⟩) :=
          congrArg (fun d => coordAlong H W d _) htd
        rw [hcs, hc', hcl]
        have htv : tlast.val = bs[i].len - 1 := rfl
        omega
    · simp only [Prod.mk.injEq, true_and] at hpkt
      exact absurd hpkt.symm ((houter bs[i] (List.getElem_mem i.isLt)).2 s hrs j u 0)
  have hex : ∀ i : Fin bs.length, ∃ o : Option (Fin bs.length),
      (∀ s, bs[i].right = some s → ∃ j, o = some j ∧
        stepRel (barDir i)
          (pos i ⟨bs[i].len - 1, by have := hlen bs[i] (List.getElem_mem i.isLt); omega⟩)
          (pos j ⟨0, hlen bs[j] (List.getElem_mem j.isLt)⟩) ∧
        barDir j = barDir i ∧ bs[j].left = some s ∧
        barStart j = barStart i + bs[i].len) ∧
      (bs[i].right = none → o = none) := by
    intro i
    cases hr : bs[i].right with
    | none => exact ⟨none, (fun _ h => by cases h), (fun _ => rfl)⟩
    | some s =>
      obtain ⟨j, hj⟩ := houter_link i s hr
      exact ⟨some j, (fun s' hs' => by
        obtain rfl : s = s' := Option.some.inj hs'
        exact ⟨j, rfl, hj⟩), (fun h => by cases h)⟩
  obtain ⟨nextBar, hnb⟩ := Classical.axiomOfChoice hex
  refine ⟨barDir, barStart, nextBar, hbound, ?_, ?_, ?_⟩
  · intro i s hrs
    obtain ⟨j, hj, -, h1, h2, h3⟩ := (hnb i).1 s hrs
    exact ⟨j, hj, h1, h2, h3⟩
  · intro i hrn
    exact (hnb i).2 hrn
  · intro i₁ i₂ j h₁ h₂
    cases hr₁ : bs[i₁].right with
    | none => rw [(hnb i₁).2 hr₁] at h₁; cases h₁
    | some s₁ =>
      cases hr₂ : bs[i₂].right with
      | none => rw [(hnb i₂).2 hr₂] at h₂; cases h₂
      | some s₂ =>
        obtain ⟨j₁, hj₁, hstep₁, hd₁, -, -⟩ := (hnb i₁).1 s₁ hr₁
        obtain ⟨j₂, hj₂, hstep₂, hd₂, -, -⟩ := (hnb i₂).1 s₂ hr₂
        rw [h₁, Option.some.injEq] at hj₁
        rw [h₂, Option.some.injEq] at hj₂
        subst hj₁; subst hj₂
        have hdir : barDir i₁ = barDir i₂ := hd₁.symm.trans hd₂
        rw [hdir] at hstep₁
        exact (hpos_inj _ _ _ _ (stepRel_left_unique hstep₁ hstep₂)).1

/- ### Section 3: The 3-COLOR to JIGSAW PUZZLE construction -/

@[expose] public def paramK (m : ℕ) : ℕ := m + 1
@[expose] public def paramH (n m : ℕ) : ℕ := 5 * n + n * m + m
@[expose] public def paramD (n m : ℕ) : ℕ := paramH n m + 3 * paramK m + 4
@[expose] public def paramW (n m : ℕ) : ℕ := 3 * paramD n m + 3 * m + 6

@[expose] public def sRootIn (v c : ℕ) : ℕ := shapeCode 1 v c 0
@[expose] public def sRootOut (v c : ℕ) : ℕ := shapeCode 2 v c 0
@[expose] public def sCIn (v c j : ℕ) : ℕ := shapeCode 3 v c j
@[expose] public def sCOut (v c j : ℕ) : ℕ := shapeCode 4 v c j
@[expose] public def sSlack (j : ℕ) : ℕ := shapeCode 5 j 0 0

/- Unique identity tag for every bar in the construction. -/
public inductive BarTag
  | startS (v c : ℕ)
  | stepS (v c j : ℕ)
  | endS (v c : ℕ)
  | rootBar (v c : ℕ) (hi : Bool)
  | cBar (v c j : ℕ) (hi : Bool)
  | leftRS (v : ℕ)
  | midRS1 (v : ℕ)
  | midRS2 (v : ℕ)
  | rightRS (v : ℕ)
  | leftV (v j : ℕ)
  | midV1 (v j : ℕ)
  | midV2 (v j : ℕ)
  | rightV (v j : ℕ)
  | leftE (j c : ℕ)
  | midE (j c : ℕ)
  | preSlack (j c : ℕ)
  | slack (j : ℕ) (k : Fin 3)
  deriving DecidableEq

/- The bar geometry determined by a `BarTag` for graph parameters `(n, es)`. -/
@[expose] public def barOfTag (n : ℕ) (es : List (ℕ × ℕ)) : BarTag → Bar
  | .startS v c => ⟨3 * paramD n es.length + 1, none, some (sRootIn v c)⟩
  | .stepS v c 0 => ⟨1, some (sRootOut v c), some (sCIn v c 0)⟩
  | .stepS v c (j + 1) => ⟨1, some (sCOut v c j), some (sCIn v c (j + 1))⟩
  | .endS v c => ⟨1, some (sCOut v c es.length), none⟩
  | .rootBar v c false => ⟨1, some (sRootIn v c), some (sRootOut v c)⟩
  | .rootBar v c true => ⟨1 + paramK es.length, some (sRootIn v c), some (sRootOut v c)⟩
  | .cBar v c j false => ⟨1, some (sCIn v c j), some (sCOut v c j)⟩
  | .cBar v c j true => ⟨2, some (sCIn v c j), some (sCOut v c j)⟩
  | .leftRS v => ⟨paramK es.length, none, some (sRootIn v 0)⟩
  | .midRS1 v => ⟨paramD n es.length, some (sRootOut v 0), some (sRootIn v 1)⟩
  | .midRS2 v => ⟨paramD n es.length, some (sRootOut v 1), some (sRootIn v 2)⟩
  | .rightRS v => ⟨paramD n es.length, some (sRootOut v 2), none⟩
  | .leftV v j => ⟨3 * es.length + 2, none, some (sCIn v 0 j)⟩
  | .midV1 v j => ⟨paramD n es.length, some (sCOut v 0 j), some (sCIn v 1 j)⟩
  | .midV2 v j => ⟨paramD n es.length, some (sCOut v 1 j), some (sCIn v 2 j)⟩
  | .rightV v j => ⟨paramD n es.length, some (sCOut v 2 j), none⟩
  | .leftE j c => ⟨3 * es.length + 2, none, some (sCIn (es.getD j (0, 0)).1 c j)⟩
  | .midE j c =>
      ⟨paramD n es.length, some (sCOut (es.getD j (0, 0)).1 c j),
        some (sCIn (es.getD j (0, 0)).2 c j)⟩
  | .preSlack j c =>
      ⟨2 * paramD n es.length, some (sCOut (es.getD j (0, 0)).2 c j), some (sSlack j)⟩
  | .slack j k => ⟨if k.val = 2 then 2 else 1, some (sSlack j), none⟩

@[expose] public def sinkTagsFor (m v c : ℕ) : List BarTag :=
  [.startS v c, .stepS v c 0] ++
    ((List.range m).map fun j => .stepS v c (j + 1)) ++ [.endS v c]

@[expose] public def sinkTags (n m : ℕ) : List BarTag :=
  (List.range n).flatMap fun v =>
    sinkTagsFor m v 0 ++ sinkTagsFor m v 1 ++ sinkTagsFor m v 2

@[expose] public def rootPoolTags (n : ℕ) : List BarTag :=
  (List.range n).flatMap fun v =>
    [.rootBar v 0 false, .rootBar v 0 true,
     .rootBar v 1 false, .rootBar v 1 true,
     .rootBar v 2 false, .rootBar v 2 true]

@[expose] public def cPoolTags (n m : ℕ) : List BarTag :=
  (List.range n).flatMap fun v =>
    (List.range (m + 1)).flatMap fun j =>
      [.cBar v 0 j false, .cBar v 0 j true,
       .cBar v 1 j false, .cBar v 1 j true,
       .cBar v 2 j false, .cBar v 2 j true]

@[expose] public def rootSumTags (n : ℕ) : List BarTag :=
  (List.range n).flatMap fun v =>
    [.leftRS v, .midRS1 v, .midRS2 v, .rightRS v]

@[expose] public def vSumEdgeTags (n : ℕ) (es : List (ℕ × ℕ)) : List BarTag :=
  (List.range es.length).flatMap fun j =>
    let e := es.getD j (0, 0)
    (List.range n).flatMap fun v =>
      if v ≠ e.1 ∧ v ≠ e.2 then [.leftV v j, .midV1 v j, .midV2 v j, .rightV v j] else []

@[expose] public def vSumLastTags (n m : ℕ) : List BarTag :=
  (List.range n).flatMap fun v =>
    [.leftV v m, .midV1 v m, .midV2 v m, .rightV v m]

@[expose] public def edgeTags (m : ℕ) : List BarTag :=
  (List.range m).flatMap fun j =>
    [.leftE j 0, .midE j 0, .preSlack j 0,
     .leftE j 1, .midE j 1, .preSlack j 1,
     .leftE j 2, .midE j 2, .preSlack j 2,
     .slack j 0, .slack j 1, .slack j 2]

@[expose] public def allTags (n : ℕ) (es : List (ℕ × ℕ)) : List BarTag :=
  sinkTags n es.length ++ rootPoolTags n ++ cPoolTags n es.length ++
    rootSumTags n ++ vSumEdgeTags n es ++ vSumLastTags n es.length ++ edgeTags es.length

@[expose] public def buildBars (n : ℕ) (es : List (ℕ × ℕ)) : List Bar :=
  (allTags n es).map (barOfTag n es)

@[expose] public def buildJigsaw (n : ℕ) (es : List (ℕ × ℕ)) : JigsawPuzzleInstance :=
  (expandBars (buildBars n es), paramH n es.length, paramW n es.length)

private theorem barOfTag_len_pos (n : ℕ) (es : List (ℕ × ℕ)) (t : BarTag) :
    0 < (barOfTag n es t).len := by
  cases t with
  | slack j k => simp only [barOfTag]; split_ifs <;> omega
  | stepS v c j => cases j <;> simp [barOfTag]
  | rootBar v c b => cases b <;> simp [barOfTag, paramK]
  | cBar v c j b => cases b <;> simp [barOfTag]
  | startS _ _ | endS _ _ | leftRS _ | midRS1 _ | midRS2 _ | rightRS _ | leftV _ _ | midV1 _ _
    | midV2 _ _ | rightV _ _ | leftE _ _ | midE _ _ | preSlack _ _ =>
    simp only [barOfTag, paramD, paramK, paramH]; omega

private theorem barOfTag_outer_ne_zero (n : ℕ) (es : List (ℕ × ℕ)) (t : BarTag) :
    (∀ s, (barOfTag n es t).left = some s → ∀ a c d, s ≠ shapeCode 0 a c d) ∧
    (∀ s, (barOfTag n es t).right = some s → ∀ a c d, s ≠ shapeCode 0 a c d) := by
  have hne : ∀ {tag a b c x y z}, tag ≠ 0 → shapeCode tag a b c ≠ shapeCode 0 x y z :=
    fun ht h => ht (shapeCode_injective h).1
  cases t with
  | slack j k =>
    simp only [barOfTag, sSlack, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
      forall_const, and_true]
    exact fun _ _ _ => hne (by decide)
  | stepS v c j =>
    cases j <;>
      simp only [barOfTag, sRootOut, sCIn, sCOut, Option.some.injEq, forall_eq'] <;>
      exact ⟨fun _ _ _ => hne (by decide), fun _ _ _ => hne (by decide)⟩
  | rootBar v c b =>
    cases b <;>
      simp only [barOfTag, sRootIn, sRootOut, Option.some.injEq, forall_eq'] <;>
      exact ⟨fun _ _ _ => hne (by decide), fun _ _ _ => hne (by decide)⟩
  | cBar v c j b =>
    cases b <;>
      simp only [barOfTag, sCIn, sCOut, Option.some.injEq, forall_eq'] <;>
      exact ⟨fun _ _ _ => hne (by decide), fun _ _ _ => hne (by decide)⟩
  | startS _ _ | endS _ _ | leftRS _ | rightRS _ | leftV _ _ | rightV _ _ | leftE _ _ =>
    simp only [barOfTag, sRootIn, sRootOut, sCIn, sCOut, Option.some.injEq, forall_eq',
      reduceCtorEq, false_implies, forall_const, true_and, and_true]
    exact fun _ _ _ => hne (by decide)
  | midRS1 _ | midRS2 _ | midV1 _ _ | midV2 _ _ | midE _ _ | preSlack _ _ =>
    simp only [barOfTag, sRootIn, sRootOut, sCIn, sCOut, sSlack, Option.some.injEq, forall_eq']
    exact ⟨fun _ _ _ => hne (by decide), fun _ _ _ => hne (by decide)⟩

public theorem wellFormed_buildJigsaw {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    WellFormed (buildJigsaw n es) := by
  have hnm : 0 ≤ n * es.length := Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [buildJigsaw, paramH]; omega
  · dsimp only [buildJigsaw, paramW, paramD, paramH, paramK]; omega
  · intro p hp
    obtain ⟨h1, h3, h2, h4⟩ := expandBars_wellFormed _ p hp
    rw [h1, h3]
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rcases h2 with h | h <;> omega
    · rcases h4 with h | h <;> omega

/- ### Section 4: `allTags` invariants and completeness (`ColProper → JigsawPuzzleFeasible`) -/

private def tagGroup (m : ℕ) : BarTag → Fin 7
  | .startS _ _ | .stepS _ _ _ | .endS _ _ => 0
  | .rootBar _ _ _ => 1
  | .cBar _ _ _ _ => 2
  | .leftRS _ | .midRS1 _ | .midRS2 _ | .rightRS _ => 3
  | .leftV _ j | .midV1 _ j | .midV2 _ j | .rightV _ j => if j < m then 4 else 5
  | .leftE _ _ | .midE _ _ | .preSlack _ _ | .slack _ _ => 6

private theorem mem_sinkTagsFor_iff {m v c : ℕ} {t : BarTag} :
    t ∈ sinkTagsFor m v c ↔
      t = .startS v c ∨ t = .stepS v c 0 ∨
        (∃ j < m, t = .stepS v c (j + 1)) ∨ t = .endS v c := by
  simp only [sinkTagsFor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  constructor
  · rintro (((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩ | rfl)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    · exact Or.inr rfl

public theorem mem_allTags_iff {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} :
    t ∈ allTags n es ↔
      match t with
      | .startS v c => v < n ∧ c < 3
      | .stepS v c j => v < n ∧ c < 3 ∧ j ≤ es.length
      | .endS v c => v < n ∧ c < 3
      | .rootBar v c _ => v < n ∧ c < 3
      | .cBar v c j _ => v < n ∧ c < 3 ∧ j ≤ es.length
      | .leftRS v | .midRS1 v | .midRS2 v | .rightRS v => v < n
      | .leftV v j | .midV1 v j | .midV2 v j | .rightV v j =>
          v < n ∧ (j = es.length ∨
            (j < es.length ∧ v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2))
      | .leftE j c | .midE j c | .preSlack j c => j < es.length ∧ c < 3
      | .slack j _ => j < es.length := by
  simp only [allTags, sinkTags, rootPoolTags, cPoolTags, rootSumTags, vSumEdgeTags,
    vSumLastTags, edgeTags, List.mem_append, List.mem_flatMap, List.mem_range,
    mem_sinkTagsFor_iff]
  cases t with
  | startS v c =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, and_false,
      exists_false, BarTag.startS.injEq, List.mem_ite_nil_right]
    constructor
    · rintro ⟨v', hv', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩⟩ <;> exact ⟨hv', by omega⟩
    · rintro ⟨hv, hc⟩; refine ⟨v, hv, ?_⟩; interval_cases c <;> simp
  | stepS v c j =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, BarTag.stepS.injEq, List.mem_ite_nil_right]
    constructor
    · rintro ⟨v', hv', h⟩
      rcases h with ((⟨rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩) |
        (⟨rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩)) |
        (⟨rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩) <;>
        exact ⟨hv', by omega, by omega⟩
    · rintro ⟨hv, hc, hj⟩
      refine ⟨v, hv, ?_⟩
      cases j with
      | zero => interval_cases c <;> simp
      | succ k =>
        have hk : k < es.length := by omega
        interval_cases c
        · exact Or.inl (Or.inl (Or.inr ⟨k, hk, rfl, rfl, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨k, hk, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr ⟨k, hk, rfl, rfl, rfl⟩)
  | endS v c =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, BarTag.endS.injEq, List.mem_ite_nil_right]
    constructor
    · rintro ⟨v', hv', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩⟩ <;> exact ⟨hv', by omega⟩
    · rintro ⟨hv, hc⟩; refine ⟨v, hv, ?_⟩; interval_cases c <;> simp
  | rootBar v c b =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, BarTag.rootBar.injEq, List.mem_ite_nil_right]
    constructor
    · rintro ⟨v', hv', h⟩
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨hv', by omega⟩
    · rintro ⟨hv, hc⟩; refine ⟨v, hv, ?_⟩; cases b <;> interval_cases c <;> simp
  | cBar v c j b =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, BarTag.cBar.injEq, List.mem_ite_nil_right]
    constructor
    · rintro ⟨v', hv', j', hj', h⟩
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨hv', by omega, by omega⟩
    · rintro ⟨hv, hc, hj⟩; refine ⟨v, hv, j, by omega, ?_⟩; cases b <;> interval_cases c <;> simp
  | leftRS v | midRS1 v | midRS2 v | rightRS v =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, List.mem_ite_nil_right,
      BarTag.leftRS.injEq, BarTag.midRS1.injEq, BarTag.midRS2.injEq, BarTag.rightRS.injEq]
    constructor
    · rintro ⟨v', hv', rfl⟩; exact hv'
    · intro hv; exact ⟨v, hv, rfl⟩
  | leftV v j | midV1 v j | midV2 v j | rightV v j =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, List.mem_ite_nil_right,
      BarTag.leftV.injEq, BarTag.midV1.injEq, BarTag.midV2.injEq, BarTag.rightV.injEq]
    constructor
    · rintro (⟨j', hj', v', hv', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩)
      · exact ⟨hv', Or.inr ⟨hj', h1, h2⟩⟩
      · exact ⟨hv', Or.inl rfl⟩
    · rintro ⟨hv, rfl | ⟨hj, h1, h2⟩⟩
      · exact Or.inr ⟨v, hv, rfl, rfl⟩
      · exact Or.inl ⟨j, hj, v, hv, ⟨h1, h2⟩, rfl, rfl⟩
  | leftE j c | midE j c | preSlack j c =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, List.mem_ite_nil_right,
      BarTag.leftE.injEq, BarTag.midE.injEq, BarTag.preSlack.injEq]
    constructor
    · rintro ⟨j', hj', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> exact ⟨hj', by omega⟩
    · rintro ⟨hj, hc⟩; refine ⟨j, hj, ?_⟩; interval_cases c <;> simp
  | slack j k =>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false,
      exists_false, List.mem_ite_nil_right, BarTag.slack.injEq]
    constructor
    · rintro ⟨j', hj', (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)⟩ <;> exact hj'
    · intro hj; refine ⟨j, hj, ?_⟩; fin_cases k <;> simp

private theorem nodup_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).Nodup)
    (hd : ∀ i j, i < n → j < n → i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => hf i (List.mem_range.1 hi), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab x hxa hxb
  simp only [List.length_range, List.getElem_range] at ha hb hxa hxb
  exact hd a b ha hb (by omega) x hxa hxb

private theorem allTags_nodup (n : ℕ) (es : List (ℕ × ℕ)) : (allTags n es).Nodup := by
  let m := es.length
  have h1 : (sinkTags n m).Nodup := by
    apply nodup_flatMap_range
    · intro v _
      have hf : ∀ c, (sinkTagsFor m v c).Nodup := fun c => by
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨by simp,
          List.nodup_range.map (fun _ _ h => by cases h; rfl), ?_⟩, by simp, ?_⟩
        · intro a ha b hb hab; subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range]
            at ha hb
          obtain ⟨j, _, rfl⟩ := hb; rcases ha with h | h <;> cases h
        · intro a ha b hb hab; subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at ha
          rcases ha with (h | h) | ⟨_, _, h⟩ <;> cases h
      have hcd : ∀ c₁ c₂, c₁ ≠ c₂ →
          ∀ x ∈ sinkTagsFor m v c₁, x ∉ sinkTagsFor m v c₂ := by
        intro c₁ c₂ hne x h₁ h₂
        rw [mem_sinkTagsFor_iff] at h₁ h₂
        rcases h₁ with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;>
          rcases h₂ with h | h | ⟨_, _, h⟩ | h <;> cases h <;> exact hne rfl
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hf 0, hf 1,
        fun a ha b hb hab => hcd 0 1 (by decide) a ha (hab ▸ hb)⟩, hf 2, fun a ha b hb hab => ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact hcd 0 2 (by decide) a ha (hab ▸ hb)
      · exact hcd 1 2 (by decide) a ha (hab ▸ hb)
    · intro v₁ v₂ _ _ hne x hx₁ hx₂
      simp only [List.mem_append, mem_sinkTagsFor_iff] at hx₁ hx₂
      let getV : BarTag → ℕ := fun
        | .startS v _ | .stepS v _ _ | .endS v _ => v
        | _ => 0
      have h1' : getV x = v₁ := by
        rcases hx₁ with ((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | rfl | ⟨_, _, rfl⟩ | rfl)) |
          (rfl | rfl | ⟨_, _, rfl⟩ | rfl) <;> rfl
      have h2' : getV x = v₂ := by
        rcases hx₂ with ((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | rfl | ⟨_, _, rfl⟩ | rfl)) |
          (rfl | rfl | ⟨_, _, rfl⟩ | rfl) <;> rfl
      exact hne (h1'.symm.trans h2')
  have h2 : (rootPoolTags n).Nodup :=
    nodup_flatMap_range n _ (fun _ _ => by simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h | h | h <;> cases h <;> exact hne rfl
  have h3 : (cPoolTags n m).Nodup :=
    nodup_flatMap_range n _ (fun v _ =>
      nodup_flatMap_range (m + 1) _ (fun _ _ => by simp) fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h | h | h <;> cases h <;> exact hne rfl)
      fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        obtain ⟨_, _, hx₁⟩ := hx₁; obtain ⟨_, _, hx₂⟩ := hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h | h | h <;> cases h <;> exact hne rfl
  have h4 : (rootSumTags n).Nodup :=
    nodup_flatMap_range n _ (fun _ _ => by simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h <;> cases h <;> exact hne rfl
  have h5 : (vSumEdgeTags n es).Nodup :=
    nodup_flatMap_range m _ (fun j _ =>
      nodup_flatMap_range n _ (fun v _ => by split_ifs <;> simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁.2 with rfl | rfl | rfl | rfl <;>
          rcases hx₂.2 with h | h | h | h <;> cases h <;> exact hne rfl)
      fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hx₁ hx₂
        obtain ⟨_, _, _, hx₁⟩ := hx₁; obtain ⟨_, _, _, hx₂⟩ := hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h <;> cases h <;> exact hne rfl
  have h6 : (vSumLastTags n m).Nodup :=
    nodup_flatMap_range n _ (fun _ _ => by simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h <;> cases h <;> exact hne rfl
  have h7 : (edgeTags m).Nodup :=
    nodup_flatMap_range m _ (fun _ _ => by simp) fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      let getJ : BarTag → ℕ := fun
        | .leftE j _ | .midE j _ | .preSlack j _ | .slack j _ => j
        | _ => 0
      have e1 : getJ x = j₁ := by
        rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
      have e2 : getJ x = j₂ := by
        rcases hx₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
      exact hne (e1.symm.trans e2)
  have hg : ∀ (L : List BarTag) (g : Fin 7), (∀ t ∈ L, tagGroup m t = g) →
      ∀ (L' : List BarTag) (g' : Fin 7), (∀ t ∈ L', tagGroup m t = g') → g ≠ g' →
      ∀ a ∈ L, ∀ b ∈ L', a ≠ b :=
    fun _ _ hL _ _ hL' hne a ha b hb hab => hne ((hL a ha).symm.trans (hab ▸ hL' b hb))
  have hg0 : ∀ t ∈ sinkTags n m, tagGroup m t = 0 := by
    intro t ht; simp only [sinkTags, List.mem_flatMap, List.mem_append, mem_sinkTagsFor_iff] at ht
    obtain ⟨_, _, ((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | rfl | ⟨_, _, rfl⟩ | rfl)) |
      (rfl | rfl | ⟨_, _, rfl⟩ | rfl)⟩ := ht <;> rfl
  have hg1 : ∀ t ∈ rootPoolTags n, tagGroup m t = 1 := by
    intro t ht
    simp only [rootPoolTags, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ := ht <;> rfl
  have hg2 : ∀ t ∈ cPoolTags n m, tagGroup m t = 2 := by
    intro t ht
    simp only [cPoolTags, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨_, _, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ := ht <;> rfl
  have hg3 : ∀ t ∈ rootSumTags n, tagGroup m t = 3 := by
    intro t ht
    simp only [rootSumTags, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨_, _, rfl | rfl | rfl | rfl⟩ := ht <;> rfl
  have hg4 : ∀ t ∈ vSumEdgeTags n es, tagGroup m t = 4 := by
    intro t ht
    simp only [vSumEdgeTags, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨j, hj, _, _, _, rfl | rfl | rfl | rfl⟩ := ht <;> simp [tagGroup, m, hj]
  have hg5 : ∀ t ∈ vSumLastTags n m, tagGroup m t = 5 := by
    intro t ht
    simp only [vSumLastTags, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨_, _, rfl | rfl | rfl | rfl⟩ := ht <;> simp [tagGroup]
  have hg6 : ∀ t ∈ edgeTags m, tagGroup m t = 6 := by
    intro t ht
    simp only [edgeTags, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ := ht <;>
      rfl
  have hcomb : ∀ (gs : List (Fin 7 × List BarTag)),
      (gs.map Prod.fst).Nodup →
      (∀ p ∈ gs, p.2.Nodup ∧ ∀ t ∈ p.2, tagGroup m t = p.1) →
      (gs.flatMap Prod.snd).Nodup := by
    intro gs
    induction gs with
    | nil => intro _ _; simp
    | cons p gs ih =>
      intro hnd hok
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨(hok p (by simp)).1, ih hnd.2 (fun q hq => hok q (List.mem_cons_of_mem _ hq)), ?_⟩
      intro a ha b hb hab
      rw [List.mem_flatMap] at hb
      obtain ⟨q, hq, hbq⟩ := hb
      exact hnd.1 ⟨q, hq, ((hok q (List.mem_cons_of_mem _ hq)).2 b hbq).symm.trans
        (hab ▸ (hok p (by simp)).2 a ha)⟩
  have h7nodup := hcomb [(0, sinkTags n m), (1, rootPoolTags n), (2, cPoolTags n m),
    (3, rootSumTags n), (4, vSumEdgeTags n es), (5, vSumLastTags n m), (6, edgeTags m)]
    (by simp) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h1, hg0⟩
      · exact ⟨h2, hg1⟩
      · exact ⟨h3, hg2⟩
      · exact ⟨h4, hg3⟩
      · exact ⟨h5, hg4⟩
      · exact ⟨h6, hg5⟩
      · exact ⟨h7, hg6⟩)
  simpa [allTags, m, List.append_assoc] using h7nodup

/- Valid horizontal chain of bar tags of total length `W`. -/
private def ValidRow (n : ℕ) (es : List (ℕ × ℕ)) (r : List BarTag) : Prop :=
  (r.map fun t => (barOfTag n es t).len).sum = paramW n es.length ∧
  (∀ t ∈ r, t ∈ allTags n es) ∧
  (match r.head? with | some t => (barOfTag n es t).left = none | none => False) ∧
  (match r.getLast? with | some t => (barOfTag n es t).right = none | none => False) ∧
  (∀ k (hk : k + 1 < r.length),
    (barOfTag n es r[k]).right = (barOfTag n es r[k + 1]).left)

/- Any decomposition of `allTags n es` into `H` valid rows of length `W` yields a feasible
jigsaw placement with all rotations `0`. -/
private theorem feasible_of_rows {n : ℕ} {es : List (ℕ × ℕ)} (rows : List (List BarTag))
    (hlen : rows.length = paramH n es.length)
    (hrows : ∀ r ∈ rows, ValidRow n es r)
    (hperm : rows.flatten.Perm (allTags n es)) :
    JigsawPuzzleFeasible (buildJigsaw n es) := by
  classical
  unfold buildJigsaw
  generalize htags_eq : allTags n es = tags at hrows hperm ⊢
  have htags_nd : tags.Nodup := htags_eq ▸ allTags_nodup n es
  generalize hbs_eq : buildBars n es = bs
  have hbs_map : bs = tags.map (barOfTag n es) := by rw [← hbs_eq, ← htags_eq]; rfl
  have hbs_len : bs.length = tags.length := by rw [hbs_map, List.length_map]
  let idxOf : BarTag → ℕ := fun t => tags.idxOf t
  have hidx_lt : ∀ {t}, t ∈ tags → idxOf t < bs.length := fun ht => by
    rw [hbs_len]; exact List.idxOf_lt_length_iff.2 ht
  have hget_idx : ∀ {t} (ht : t ∈ tags), bs[idxOf t]'(hidx_lt ht) = barOfTag n es t := by
    intro t ht
    have hlt : idxOf t < tags.length := List.idxOf_lt_length_iff.2 ht
    have hm : bs[idxOf t]'(hidx_lt ht) =
        (tags.map (barOfTag n es))[idxOf t]'(by rwa [List.length_map]) := by
      subst hbs_map; rfl
    rw [hm, List.getElem_map]
    exact congrArg (barOfTag n es) (List.getElem_idxOf hlt)
  let barIdxs : BarTag → List ℕ := fun t =>
    (List.range (barOfTag n es t).len).map fun k => barOffset bs (idxOf t) + k
  let rowIdxs : List BarTag → List ℕ := fun r => r.flatMap barIdxs
  have hrow_len : ∀ r ∈ rows, (rowIdxs r).length = paramW n es.length := by
    intro r hr
    simp only [rowIdxs, List.length_flatMap, barIdxs, List.length_map, List.length_range]
    exact (hrows r hr).1
  have htags_flat : (tags.flatMap barIdxs) = List.range (expandBars bs).length := by
    have haux : ∀ (k : ℕ) (hk : k ≤ tags.length),
        ((tags.take k).flatMap barIdxs) = List.range (barOffset bs k) := by
      intro k
      induction k with
      | zero => intro _; simp [barOffset]
      | succ k ih =>
        intro hk
        have hkt : k < tags.length := by omega
        have hkb : k < bs.length := by omega
        have htk : tags.take (k + 1) = tags.take k ++ [tags[k]] :=
          List.take_succ_eq_append_getElem hkt
        rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
        have hi : idxOf tags[k] = k := htags_nd.idxOf_getElem k hkt
        have hlen_k : (barOfTag n es tags[k]).len = (bs[k]'hkb).len := by
          have : bs[k]'hkb = barOfTag n es tags[k] := by
            have := hget_idx (List.getElem_mem hkt)
            simpa only [hi] using this
          rw [this]
        have hoff : barOffset bs (k + 1) = barOffset bs k + (bs[k]'hkb).len := by
          unfold barOffset
          rw [List.take_succ_eq_append_getElem hkb, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
        rw [hoff, List.range_add]
        congr 1
        simp only [barIdxs, hi, hlen_k]
    have hfull := haux tags.length le_rfl
    rw [List.take_length] at hfull
    have hoff : barOffset bs tags.length = (expandBars bs).length := by
      rw [length_expandBars, barOffset, ← hbs_len, List.take_length]
    rwa [hoff] at hfull
  have hmap_flat : ∀ (L : List (List BarTag)),
      (L.map rowIdxs).flatten = L.flatten.flatMap barIdxs := by
    intro L; induction L with | nil => rfl | cons r rs ih => simp [rowIdxs, ih]
  have hflat_perm : (rows.map rowIdxs).flatten.Perm (List.range (expandBars bs).length) := by
    rw [← htags_flat, hmap_flat]
    exact hperm.flatMap_right barIdxs
  have htotal_len : (expandBars bs).length = paramH n es.length * paramW n es.length := by
    have h1 := hflat_perm.length_eq
    rw [List.length_range, List.length_flatten, List.map_map] at h1
    have h2 : (rows.map (fun r => (rowIdxs r).length)) =
        List.replicate rows.length (paramW n es.length) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hir : i < rows.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      exact hrow_len (rows[i]'hir) (List.getElem_mem hir)
    change ((rows.map fun r => (rowIdxs r).length).sum) = _ at h1
    rw [h2, List.sum_replicate, smul_eq_mul, hlen] at h1
    exact h1.symm
  have hget_lt : ∀ (y : Fin (paramH n es.length)) (x : Fin (paramW n es.length)),
      (rowIdxs (rows[y.val]'(by omega)))[x.val]'(by
        rw [hrow_len _ (List.getElem_mem _)]; exact x.isLt) < (expandBars bs).length := by
    intro y x
    have hmem : (rowIdxs (rows[y.val]'(by omega)))[x.val]'(by
        rw [hrow_len _ (List.getElem_mem _)]; exact x.isLt) ∈ (rows.map rowIdxs).flatten := by
      rw [List.mem_flatten]
      exact ⟨rowIdxs (rows[y.val]'(by omega)),
        List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩, List.getElem_mem _⟩
    exact List.mem_range.1 (hflat_perm.subset hmem)
  let place : Fin (paramH n es.length) × Fin (paramW n es.length) →
      Fin (expandBars bs).length := fun q =>
    ⟨(rowIdxs (rows[q.1.val]'(by omega)))[q.2.val]'(by
      rw [hrow_len _ (List.getElem_mem _)]; exact q.2.isLt), hget_lt q.1 q.2⟩
  have hbij : Function.Bijective place := by
    refine (Fintype.bijective_iff_injective_and_card place).2 ⟨?_, ?_⟩
    · have hnd : (rows.map rowIdxs).flatten.Nodup := hflat_perm.nodup_iff.2 List.nodup_range
      rw [List.nodup_flatten] at hnd
      intro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ heq
      have hv : (place (y₁, x₁)).val = (place (y₂, x₂)).val := congrArg Fin.val heq
      dsimp only [place] at hv
      by_cases hy : y₁ = y₂
      · subst hy
        have hrnd : (rowIdxs (rows[y₁.val]'(by omega))).Nodup :=
          hnd.1 _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
        exact Prod.ext rfl (Fin.ext ((List.Nodup.getElem_inj_iff hrnd).1 hv))
      · have hpw := List.pairwise_iff_getElem.1 hnd.2
        have hdisj : List.Disjoint (rowIdxs (rows[y₁.val]'(by omega)))
            (rowIdxs (rows[y₂.val]'(by omega))) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy) with hlt | hlt
          · have h := hpw y₁.val y₂.val (by simp [hlen]) (by simp [hlen]) hlt
            simpa using h
          · have h := hpw y₂.val y₁.val (by simp [hlen]) (by simp [hlen]) hlt
            have h' : List.Disjoint (rowIdxs (rows[y₂.val]'(by omega)))
                (rowIdxs (rows[y₁.val]'(by omega))) := by simpa using h
            exact h'.symm
        have hmem1 : (rowIdxs (rows[y₁.val]'(by omega)))[x₁.val]'(by
            rw [hrow_len _ (List.getElem_mem _)]; exact x₁.isLt) ∈
            rowIdxs (rows[y₁.val]'(by omega)) := List.getElem_mem _
        have hmem2 : (rowIdxs (rows[y₂.val]'(by omega)))[x₂.val]'(by
            rw [hrow_len _ (List.getElem_mem _)]; exact x₂.isLt) ∈
            rowIdxs (rows[y₂.val]'(by omega)) := List.getElem_mem _
        rw [← hv] at hmem2
        exact absurd hmem2 (hdisj hmem1)
    · simp [htotal_len]
  have hpiece_at : ∀ (r : List BarTag) (hr : ValidRow n es r) (x : ℕ) (hx : x < (rowIdxs r).length),
      ∃ (a : ℕ) (ha : a < r.length) (t : ℕ) (ht : t < (barOfTag n es r[a]).len),
        x = ((r.take a).map fun u => (barOfTag n es u).len).sum + t ∧
        ∀ (hidx : (rowIdxs r)[x]'hx < (expandBars bs).length),
          (expandBars bs)[(rowIdxs r)[x]'hx]'hidx =
            barPiece (idxOf r[a]) (barOfTag n es r[a]) t := by
    intro r hr x hx
    have haux : ∀ (l : List BarTag) (i : ℕ) (hi : i < (l.flatMap barIdxs).length),
        ∃ (a : ℕ) (ha : a < l.length) (t : ℕ) (ht : t < (barOfTag n es l[a]).len),
          i = ((l.take a).map fun u => (barOfTag n es u).len).sum + t ∧
          (l.flatMap barIdxs)[i]'hi = barOffset bs (idxOf l[a]) + t := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons u l ih =>
        intro i hi
        simp only [List.flatMap_cons] at hi ⊢
        have hlen_u : (barIdxs u).length = (barOfTag n es u).len := by simp [barIdxs]
        by_cases hlt : i < (barOfTag n es u).len
        · refine ⟨0, by simp, i, hlt, by simp, ?_⟩
          rw [List.getElem_append_left (by omega)]
          simp [barIdxs]
        · have hi' : i - (barIdxs u).length < (l.flatMap barIdxs).length := by
            simp only [List.length_append] at hi; omega
          obtain ⟨a, ha, t, ht, hsum, hval⟩ := ih (i - (barIdxs u).length) hi'
          refine ⟨a + 1, by simpa using Nat.succ_lt_succ ha, t, by simpa using ht, ?_, ?_⟩
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            omega
          · rw [List.getElem_append_right (by omega), hval]
            rfl
    obtain ⟨a, ha, t, ht, hsum, hval⟩ := haux r x hx
    refine ⟨a, ha, t, ht, hsum, fun hidx => ?_⟩
    have hat : r[a] ∈ tags := htags_eq ▸ hr.2.1 r[a] (List.getElem_mem ha)
    have hbl : (barOfTag n es r[a]).len = (bs[idxOf r[a]]'(hidx_lt hat)).len := by
      rw [hget_idx hat]
    have hg := getElem_expandBars ⟨idxOf r[a], hidx_lt hat⟩ ⟨t, hbl ▸ ht⟩
    have hidx_eq : (rowIdxs r)[x]'hx = barOffset bs (idxOf r[a]) + t := hval
    have hcong : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ < (expandBars bs).length)
        (h₂ : k₂ < (expandBars bs).length),
        (expandBars bs)[k₁]'h₁ = (expandBars bs)[k₂]'h₂ := fun hk _ _ => by subst hk; rfl
    have hg' : (expandBars bs)[(rowIdxs r)[x]'hx]'hidx =
        barPiece (idxOf r[a]) (bs[idxOf r[a]]'(hidx_lt hat)) t :=
      (hcong hidx_eq hidx _).trans hg
    rw [hg', hget_idx hat]
  have hsum_step : ∀ (r : List BarTag) (j : ℕ) (hj : j < r.length),
      ((r.take (j + 1)).map fun u => (barOfTag n es u).len).sum =
        ((r.take j).map fun u => (barOfTag n es u).len).sum + (barOfTag n es r[j]).len := by
    intro r j hj
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
  have hsum_mono : ∀ (r : List BarTag) (i j : ℕ), i ≤ j → j ≤ r.length →
      ((r.take i).map fun u => (barOfTag n es u).len).sum ≤
        ((r.take j).map fun u => (barOfTag n es u).len).sum := by
    intro r i j hij hj
    have hsub : r.take j = r.take i ++ (r.drop i).take (j - i) := by
      conv_lhs => rw [← List.take_append_drop i (r.take j)]
      rw [List.take_take, Nat.min_eq_left hij, List.drop_take]
    rw [hsub]; simp
  refine ⟨place, hbij, fun _ => 0, ?_, ?_, ?_⟩
  · -- Horizontal matching along each row.
    intro y x x' hxx
    have hylt : y.val < rows.length := by rw [hlen]; exact y.isLt
    let r := rows[y.val]'hylt
    have hr : ValidRow n es r := hrows r (List.getElem_mem hylt)
    have hx_lt : x.val < (rowIdxs r).length := by
      rw [hrow_len r (List.getElem_mem hylt)]; exact x.isLt
    have hx'_lt : x'.val < (rowIdxs r).length := by
      rw [hrow_len r (List.getElem_mem hylt)]; exact x'.isLt
    obtain ⟨a, ha, t, ht, hx_eq, hp1⟩ := hpiece_at r hr x.val hx_lt
    obtain ⟨a', ha', t', ht', hx'_eq, hp2⟩ := hpiece_at r hr x'.val hx'_lt
    simp only [placed, Fin.val_zero, Function.iterate_zero, id_eq, List.get_eq_getElem]
    change Fits ((expandBars bs)[(rowIdxs r)[x.val]'hx_lt]'_).2.1
      ((expandBars bs)[(rowIdxs r)[x'.val]'hx'_lt]'_).2.2.2
    rw [hp1 _, hp2 _]
    by_cases hlast : t + 1 = (barOfTag n es r[a]).len
    · have ha1 : a + 1 < r.length := by
        by_contra hge
        have hae : a + 1 = r.length := by omega
        have htot : ((r.take (a + 1)).map fun u => (barOfTag n es u).len).sum =
            paramW n es.length := by rw [hae, List.take_length]; exact hr.1
        rw [hsum_step r a ha] at htot
        have : x'.val < paramW n es.length := x'.isLt
        omega
      have ha'eq : a' = a + 1 ∧ t' = 0 := by
        have hbase : ((r.take (a + 1)).map fun u => (barOfTag n es u).len).sum = x'.val := by
          rw [hsum_step r a ha]; omega
        rcases lt_trichotomy a' (a + 1) with h1 | h1 | h1
        · have hm := hsum_mono r (a' + 1) (a + 1) (by omega) (by omega)
          rw [hsum_step r a' ha'] at hm; omega
        · exact ⟨h1, by rw [h1] at hx'_eq; omega⟩
        · have hpos := barOfTag_len_pos n es r[a + 1]
          have hm2 := hsum_mono r (a + 2) a' (by omega) (by omega)
          rw [hsum_step r (a + 1) ha1] at hm2
          omega
      obtain ⟨rfl, rfl⟩ := ha'eq
      simp only [barPiece, ite_eq_left hlast, ↓reduceIte]
      rw [hr.2.2.2.2 a ha1]
      cases (barOfTag n es r[a + 1]).left <;> simp [optRight, optLeft, Fits]
    · have ha'eq : a' = a ∧ t' = t + 1 := by
        rcases lt_trichotomy a' a with h1 | h1 | h1
        · have hm := hsum_mono r (a' + 1) a (by omega) (by omega)
          rw [hsum_step r a' ha'] at hm; omega
        · exact ⟨h1, by rw [h1] at hx'_eq; omega⟩
        · have hm := hsum_mono r (a + 1) a' (by omega) (by omega)
          rw [hsum_step r a ha] at hm; omega
      obtain ⟨rfl, rfl⟩ := ha'eq
      simp only [barPiece, ite_eq_right hlast, ite_eq_right (by omega : t + 1 ≠ 0)]
      right; left; exact ⟨rfl, rfl, rfl⟩
  · -- Vertical matching: every top and bottom edge is flat `(0, 0)`.
    intro y y' x _
    simp only [placed, Fin.val_zero, Function.iterate_zero, id_eq]
    have h1 := expandBars_wellFormed bs _ (List.get_mem _ (place (y, x)))
    have h2 := expandBars_wellFormed bs _ (List.get_mem _ (place (y', x)))
    left; exact ⟨congrArg Prod.fst h1.2.1, congrArg Prod.fst h2.1⟩
  · -- Boundary edges.
    intro ⟨y, x⟩
    simp only [placed, Fin.val_zero, Function.iterate_zero, id_eq]
    have hwf := expandBars_wellFormed bs _ (List.get_mem _ (place (y, x)))
    refine ⟨fun _ => congrArg Prod.fst hwf.1, fun _ => congrArg Prod.fst hwf.2.1, ?_, ?_⟩
    · intro hx0
      have hylt : y.val < rows.length := by rw [hlen]; exact y.isLt
      let r := rows[y.val]'hylt
      have hr : ValidRow n es r := hrows r (List.getElem_mem hylt)
      have hx_lt : x.val < (rowIdxs r).length := by
        rw [hrow_len r (List.getElem_mem hylt)]; exact x.isLt
      obtain ⟨a, ha, t, ht, hx_eq, hp⟩ := hpiece_at r hr x.val hx_lt
      have ht0 : t = 0 := by omega
      have ha0 : a = 0 := by
        by_contra hne
        have hpos := barOfTag_len_pos n es (r[0]'(by omega))
        have hm := hsum_mono r 1 a (by omega) (by omega)
        rw [hsum_step r 0 (by omega)] at hm
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at hm
        omega
      subst ht0; subst ha0
      simp only [List.get_eq_getElem]
      change ((expandBars bs)[(rowIdxs r)[x.val]'hx_lt]'_).2.2.2.1 = 0
      rw [hp _]
      simp only [barPiece, ↓reduceIte]
      have hhead := hr.2.2.1
      have hhd : r.head? = some (r[0]'ha) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ha]
      rw [hhd] at hhead
      simp only [hhead, optLeft]
    · intro hxW
      have hylt : y.val < rows.length := by rw [hlen]; exact y.isLt
      let r := rows[y.val]'hylt
      have hr : ValidRow n es r := hrows r (List.getElem_mem hylt)
      have hx_lt : x.val < (rowIdxs r).length := by
        rw [hrow_len r (List.getElem_mem hylt)]; exact x.isLt
      obtain ⟨a, ha, t, ht, hx_eq, hp⟩ := hpiece_at r hr x.val hx_lt
      have hlast_pos : a + 1 = r.length ∧ t + 1 = (barOfTag n es r[a]).len := by
        have hrem : ((r.take (a + 1)).map fun u => (barOfTag n es u).len).sum +
            ((r.drop (a + 1)).map fun u => (barOfTag n es u).len).sum = paramW n es.length := by
          rw [← List.sum_append, ← List.map_append, List.take_append_drop]; exact hr.1
        rw [hsum_step r a ha] at hrem
        have hda : a + 1 = r.length := by
          by_contra hne
          have hdlt : a + 1 < r.length := by omega
          have hpos := barOfTag_len_pos n es r[a + 1]
          have hdrop : r.drop (a + 1) = r[a + 1] :: r.drop (a + 2) :=
            List.drop_eq_getElem_cons hdlt
          rw [hdrop] at hrem
          simp only [List.map_cons, List.sum_cons] at hrem
          omega
        exact ⟨hda, by
          have hdnil : r.drop (a + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdnil] at hrem
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hrem
          change x.val + 1 = paramW n es.length at hxW
          omega⟩
      simp only [List.get_eq_getElem]
      change ((expandBars bs)[(rowIdxs r)[x.val]'hx_lt]'_).2.1.1 = 0
      rw [hp _]
      simp only [barPiece, ite_eq_left hlast_pos.2]
      have hrl := hr.2.2.2.1
      have hgl : r.getLast? = some r[a] := by
        rw [List.getLast?_eq_getElem?]
        simp [show r.length - 1 = a by omega, ha]
      rw [hgl] at hrl
      simp only [hrl, optRight]

/- Row identifiers for the coloring assembly, allowing O(1) disjointness via `rowOwner`. -/
private inductive RowId
  | sink (v c : ℕ)
  | rootSum (v : ℕ)
  | vSum (v j : ℕ)
  | edge (j c : ℕ)
  deriving DecidableEq

private def slackChoice (a b : Fin 3) (c : ℕ) : Fin 3 :=
  if c = a.val then 0 else if c = b.val then 1 else 2

private def slackInv (a b : Fin 3) (k : Fin 3) : ℕ :=
  if k.val = 0 then a.val else if k.val = 1 then b.val else 3 - a.val - b.val

private theorem slackInv_choice {a b : Fin 3} (hne : a ≠ b) {c : ℕ} (hc : c < 3) :
    slackInv a b (slackChoice a b c) = c := by
  fin_cases a <;> fin_cases b <;> interval_cases c <;>
    first | exact absurd rfl hne | decide

private theorem slackChoice_inv {a b : Fin 3} (hne : a ≠ b) (k : Fin 3) :
    slackInv a b k < 3 ∧ slackChoice a b (slackInv a b k) = k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    first | exact absurd rfl hne | decide

private def sinkRow (m : ℕ) (col : ℕ → Fin 3) (v c : ℕ) : List BarTag :=
  let hi := decide ((col v).val = c)
  [.startS v c, .rootBar v c hi, .stepS v c 0, .cBar v c 0 (!hi)] ++
    ((List.range m).flatMap fun j => [.stepS v c (j + 1), .cBar v c (j + 1) (!hi)]) ++
    [.endS v c]

private def rootSumRow (col : ℕ → Fin 3) (v : ℕ) : List BarTag :=
  [.leftRS v, .rootBar v 0 (!decide ((col v).val = 0)),
   .midRS1 v, .rootBar v 1 (!decide ((col v).val = 1)),
   .midRS2 v, .rootBar v 2 (!decide ((col v).val = 2)),
   .rightRS v]

private def vSumRow (col : ℕ → Fin 3) (v j : ℕ) : List BarTag :=
  [.leftV v j, .cBar v 0 j (decide ((col v).val = 0)),
   .midV1 v j, .cBar v 1 j (decide ((col v).val = 1)),
   .midV2 v j, .cBar v 2 j (decide ((col v).val = 2)),
   .rightV v j]

private def edgeRow (es : List (ℕ × ℕ)) (col : ℕ → Fin 3) (j c : ℕ) : List BarTag :=
  let e := es.getD j (0, 0)
  [.leftE j c, .cBar e.1 c j (decide ((col e.1).val = c)),
   .midE j c, .cBar e.2 c j (decide ((col e.2).val = c)),
   .preSlack j c, .slack j (slackChoice (col e.1) (col e.2) c)]

private def rowOfId (es : List (ℕ × ℕ)) (col : ℕ → Fin 3) : RowId → List BarTag
  | .sink v c => sinkRow es.length col v c
  | .rootSum v => rootSumRow col v
  | .vSum v j => vSumRow col v j
  | .edge j c => edgeRow es col j c

private def rowOwner (es : List (ℕ × ℕ)) (col : ℕ → Fin 3) : BarTag → RowId
  | .startS v c | .stepS v c _ | .endS v c => .sink v c
  | .rootBar v c b => if b = decide ((col v).val = c) then .sink v c else .rootSum v
  | .cBar v c j b =>
      if b = !decide ((col v).val = c) then .sink v c
      else if j < es.length ∧ (v = (es.getD j (0, 0)).1 ∨ v = (es.getD j (0, 0)).2) then .edge j c
      else .vSum v j
  | .leftRS v | .midRS1 v | .midRS2 v | .rightRS v => .rootSum v
  | .leftV v j | .midV1 v j | .midV2 v j | .rightV v j => .vSum v j
  | .leftE j c | .midE j c | .preSlack j c => .edge j c
  | .slack j k => .edge j (slackInv (col (es.getD j (0, 0)).1) (col (es.getD j (0, 0)).2) k)

private def allRowIds (n : ℕ) (es : List (ℕ × ℕ)) : List RowId :=
  ((List.range n).flatMap fun v => [.sink v 0, .sink v 1, .sink v 2]) ++
  ((List.range n).map RowId.rootSum) ++
  ((List.range es.length).flatMap fun j =>
      let e := es.getD j (0, 0)
      (List.range n).flatMap fun v => if v ≠ e.1 ∧ v ≠ e.2 then [.vSum v j] else []) ++
  ((List.range n).map fun v => .vSum v es.length) ++
  ((List.range es.length).flatMap fun j => [.edge j 0, .edge j 1, .edge j 2])

private theorem count_ne_pair (n u w : ℕ) (hu : u < n) (hw : w < n) (hne : u ≠ w) :
    ((List.range n).flatMap fun v => if v ≠ u ∧ v ≠ w then [()] else []).length + 2 = n := by
  have h1 : ∀ (k : ℕ),
      ((List.range k).flatMap fun v => if v ≠ u ∧ v ≠ w then [()] else []).length +
        (if u < k then 1 else 0) + (if w < k then 1 else 0) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      by_cases hku : k = u <;> by_cases hkw : k = w
      · exact absurd (hku.symm.trans hkw) hne
      · subst hku
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        have hlt0 : ¬ k < k := Nat.lt_irrefl k
        by_cases hwk : w < k
        · have hwk1 : w < k + 1 := by omega
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, List.length_nil,
            hlt1, hlt0, hwk, hwk1] at ih ⊢; omega
        · have hwk1 : ¬ w < k + 1 := by omega
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, List.length_nil,
            hlt1, hlt0, hwk, hwk1] at ih ⊢; omega
      · subst hkw
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        have hlt0 : ¬ k < k := Nat.lt_irrefl k
        by_cases huk : u < k
        · have huk1 : u < k + 1 := by omega
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, List.length_nil,
            hlt1, hlt0, huk, huk1] at ih ⊢; omega
        · have huk1 : ¬ u < k + 1 := by omega
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, List.length_nil,
            hlt1, hlt0, huk, huk1] at ih ⊢; omega
      · have hne' : k ≠ u ∧ k ≠ w := ⟨hku, hkw⟩
        rw [ite_eq_left hne']
        simp only [List.length_cons, List.length_nil]
        by_cases huk : u < k <;> by_cases hwk : w < k
        · have huk1 : u < k + 1 := by omega
          have hwk1 : w < k + 1 := by omega
          simp only [huk, hwk, huk1, hwk1, ↓reduceIte] at ih ⊢; omega
        · have huk1 : u < k + 1 := by omega
          have hwk1 : ¬ w < k + 1 := by omega
          simp only [huk, hwk, huk1, hwk1, ↓reduceIte] at ih ⊢; omega
        · have huk1 : ¬ u < k + 1 := by omega
          have hwk1 : w < k + 1 := by omega
          simp only [huk, hwk, huk1, hwk1, ↓reduceIte] at ih ⊢; omega
        · have huk1 : ¬ u < k + 1 := by omega
          have hwk1 : ¬ w < k + 1 := by omega
          simp only [huk, hwk, huk1, hwk1, ↓reduceIte] at ih ⊢; omega
  have := h1 n
  simp only [hu, hw, ↓reduceIte] at this
  omega

private theorem valid_sinkRow {n : ℕ} {es : List (ℕ × ℕ)} (col : ℕ → Fin 3) {v c : ℕ}
    (hv : v < n) (hc : c < 3) : ValidRow n es (sinkRow es.length col v c) := by
  have hlen : ((sinkRow es.length col v c).map fun t => (barOfTag n es t).len).sum =
      paramW n es.length := by
    simp only [sinkRow, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, List.map_flatMap]
    generalize decide ((col v).val = c) = hi
    have hloop : ∀ k : ℕ, ((List.range k).flatMap fun j =>
        [(barOfTag n es (.stepS v c (j + 1))).len,
         (barOfTag n es (.cBar v c (j + 1) (!hi))).len]).sum =
        k * (1 + (if !hi then 2 else 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.sum_append, ih, List.flatMap_singleton]
        cases hi <;> simp [barOfTag] <;> ring
    rw [hloop]
    cases hi <;> simp [barOfTag, paramW, paramK] <;> ring
  have hmem : ∀ t ∈ sinkRow es.length col v c, t ∈ allTags n es := by
    intro t ht
    simp only [sinkRow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at ht
    rcases ht with ((rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩) | rfl <;>
      rw [mem_allTags_iff]
    · exact ⟨hv, hc⟩
    · exact ⟨hv, hc⟩
    · exact ⟨hv, hc, Nat.zero_le _⟩
    · exact ⟨hv, hc, Nat.zero_le _⟩
    · exact ⟨hv, hc, by omega⟩
    · exact ⟨hv, hc, by omega⟩
    · exact ⟨hv, hc⟩
  have hadj : ∀ k (hk : k + 1 < (sinkRow es.length col v c).length),
      (barOfTag n es (sinkRow es.length col v c)[k]).right =
        (barOfTag n es (sinkRow es.length col v c)[k + 1]).left := by
    have hgen : ∀ (hi : Bool),
        let r := [.startS v c, .rootBar v c hi, .stepS v c 0, .cBar v c 0 (!hi)] ++
          ((List.range es.length).flatMap fun j => [.stepS v c (j + 1), .cBar v c (j + 1) (!hi)]) ++
          [.endS v c]
        ∀ k (hk : k + 1 < r.length),
          (barOfTag n es r[k]).right = (barOfTag n es r[k + 1]).left := by
      intro hi r
      let mid : ℕ → List BarTag := fun k =>
        (List.range k).flatMap fun j => [.stepS v c j, .cBar v c j (!hi)]
      have heq : r = .startS v c :: .rootBar v c hi :: (mid (es.length + 1) ++ [.endS v c]) := by
        have hmid : mid (es.length + 1) =
            [.stepS v c 0, .cBar v c 0 (!hi)] ++
              ((List.range es.length).flatMap fun j =>
                [.stepS v c (j + 1), .cBar v c (j + 1) (!hi)]) := by
          simp [mid, List.range_succ_eq_map, List.flatMap_map]
        simp [r, hmid, List.append_assoc]
      have hmid_len : ∀ k, (mid k).length = 2 * k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [mid, List.range_succ, List.flatMap_append, List.length_append,
            List.flatMap_singleton, List.length_cons, List.length_nil] at ih ⊢
          omega
      have hge : ∀ (l₁ l₂ : List BarTag) (e : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length),
          l₁[i]'h1 = l₂[i]'(e ▸ h1) := fun _ _ e _ _ => by subst e; rfl
      have hmid_get : ∀ k i (h : i < (mid k).length),
          (mid k)[i]'h = if i % 2 = 0 then .stepS v c (i / 2) else .cBar v c (i / 2) (!hi) := by
        intro k
        induction k with
        | zero => intro i h; simp [mid] at h
        | succ k ih =>
          intro i h
          have hstep : mid (k + 1) = mid k ++ [.stepS v c k, .cBar v c k (!hi)] := by
            simp [mid, List.range_succ]
          rw [hge _ _ hstep i h]
          by_cases hlt : i < (mid k).length
          · rw [List.getElem_append_left hlt, ih i hlt]
          · rw [List.getElem_append_right (by omega)]
            have hlk := hmid_len k
            have hle : i < 2 * (k + 1) := by rw [← hmid_len (k + 1)]; exact h
            have hi2 : i = 2 * k ∨ i = 2 * k + 1 := by omega
            rcases hi2 with rfl | rfl
            · simp [hlk]
            · simp [hlk, show (2 * k + 1) / 2 = k by omega]
      intro k hk
      have hk' : k + 1 <
          (.startS v c :: .rootBar v c hi :: (mid (es.length + 1) ++ [.endS v c])).length := by
        rwa [← heq]
      rw [hge _ _ heq k (by omega), hge _ _ heq (k + 1) hk]
      cases k with
      | zero => cases hi <;> rfl
      | succ k =>
        cases k with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hlt0 : 0 < (mid (es.length + 1)).length := by rw [hmid_len]; omega
          rw [List.getElem_append_left hlt0, hmid_get]
          cases hi <;> rfl
        | succ k =>
          simp only [List.getElem_cons_succ]
          have hlenM := hmid_len (es.length + 1)
          have hlt1 : k < (mid (es.length + 1)).length := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hk'
            omega
          rw [List.getElem_append_left hlt1, hmid_get]
          by_cases hlt2 : k + 1 < (mid (es.length + 1)).length
          · rw [List.getElem_append_left hlt2, hmid_get]
            by_cases heven : k % 2 = 0
            · have hodd : (k + 1) % 2 ≠ 0 := by omega
              have hdiv : (k + 1) / 2 = k / 2 := by omega
              simp only [ite_eq_left heven, ite_eq_right hodd, hdiv]
              cases hk0 : k / 2 <;> cases hi <;> rfl
            · have hev2 : (k + 1) % 2 = 0 := by omega
              have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
              simp only [ite_eq_right heven, ite_eq_left hev2, hdiv]
              cases hi <;> rfl
          · rw [List.getElem_append_right (by omega)]
            have hsub : k + 1 - (mid (es.length + 1)).length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            have hodd : k % 2 ≠ 0 := by omega
            have hdiv : k / 2 = es.length := by omega
            simp only [ite_eq_right hodd, hdiv]
            cases hi <;> rfl
    exact hgen (decide ((col v).val = c))
  have hlast : match (sinkRow es.length col v c).getLast? with
      | some t => (barOfTag n es t).right = none | none => False := by
    unfold sinkRow
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    simp [barOfTag]
  exact ⟨hlen, hmem, by simp [sinkRow, barOfTag], hlast, hadj⟩

private theorem valid_rootSumRow {n : ℕ} {es : List (ℕ × ℕ)} (col : ℕ → Fin 3) {v : ℕ}
    (hv : v < n) : ValidRow n es (rootSumRow col v) := by
  refine ⟨?_, ?_, by simp [rootSumRow, barOfTag], by simp [rootSumRow, barOfTag], ?_⟩
  · simp only [rootSumRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases hcv : col v with ⟨cv, hcvlt⟩
    interval_cases cv <;> simp [barOfTag, paramW, paramK] <;> ring
  · intro t ht
    simp only [rootSumRow, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_allTags_iff]
    · exact hv
    · exact ⟨hv, by omega⟩
    · exact hv
    · exact ⟨hv, by omega⟩
    · exact hv
    · exact ⟨hv, by omega⟩
    · exact hv
  · intro k hk
    have hk6 : k < 6 := by simp only [rootSumRow, List.length_cons, List.length_nil] at hk; omega
    interval_cases k <;>
      simp only [rootSumRow, List.getElem_cons_zero, List.getElem_cons_succ]
    · cases decide ((col v).val = 0) <;> rfl
    · cases decide ((col v).val = 0) <;> rfl
    · cases decide ((col v).val = 1) <;> rfl
    · cases decide ((col v).val = 1) <;> rfl
    · cases decide ((col v).val = 2) <;> rfl
    · cases decide ((col v).val = 2) <;> rfl

private theorem valid_vSumRow {n : ℕ} {es : List (ℕ × ℕ)} (col : ℕ → Fin 3) {v j : ℕ}
    (hv : v < n)
    (hj : j = es.length ∨
      (j < es.length ∧ v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2)) :
    ValidRow n es (vSumRow col v j) := by
  have hjle : j ≤ es.length := by rcases hj with rfl | ⟨h, _, _⟩ <;> omega
  refine ⟨?_, ?_, by simp [vSumRow, barOfTag], by simp [vSumRow, barOfTag], ?_⟩
  · simp only [vSumRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases hcv : col v with ⟨cv, hcvlt⟩
    interval_cases cv <;> simp [barOfTag, paramW] <;> ring
  · intro t ht
    simp only [vSumRow, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_allTags_iff]
    · exact ⟨hv, hj⟩
    · exact ⟨hv, by omega, hjle⟩
    · exact ⟨hv, hj⟩
    · exact ⟨hv, by omega, hjle⟩
    · exact ⟨hv, hj⟩
    · exact ⟨hv, by omega, hjle⟩
    · exact ⟨hv, hj⟩
  · intro k hk
    have hk6 : k < 6 := by simp only [vSumRow, List.length_cons, List.length_nil] at hk; omega
    interval_cases k <;>
      simp only [vSumRow, List.getElem_cons_zero, List.getElem_cons_succ]
    · cases decide ((col v).val = 0) <;> rfl
    · cases decide ((col v).val = 0) <;> rfl
    · cases decide ((col v).val = 1) <;> rfl
    · cases decide ((col v).val = 1) <;> rfl
    · cases decide ((col v).val = 2) <;> rfl
    · cases decide ((col v).val = 2) <;> rfl

private theorem valid_edgeRow {n : ℕ} {es : List (ℕ × ℕ)} (col : ℕ → Fin 3) {j c : ℕ}
    (hj : j < es.length) (hc : c < 3)
    (he : (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n ∧
      col (es.getD j (0, 0)).1 ≠ col (es.getD j (0, 0)).2) :
    ValidRow n es (edgeRow es col j c) := by
  refine ⟨?_, ?_, by simp [edgeRow, barOfTag], by simp [edgeRow, barOfTag], ?_⟩
  · simp only [edgeRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hneq := he.2.2
    generalize hcu : col (es.getD j (0, 0)).1 = a at hneq ⊢
    generalize hcw : col (es.getD j (0, 0)).2 = b at hneq ⊢
    fin_cases a <;> fin_cases b <;> interval_cases c <;>
      simp_all [slackChoice, barOfTag, paramW] <;> ring
  · intro t ht
    simp only [edgeRow, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_allTags_iff]
    · exact ⟨hj, hc⟩
    · exact ⟨he.1, hc, by omega⟩
    · exact ⟨hj, hc⟩
    · exact ⟨he.2.1, hc, by omega⟩
    · exact ⟨hj, hc⟩
    · exact hj
  · intro k hk
    have hk5 : k < 5 := by simp only [edgeRow, List.length_cons, List.length_nil] at hk; omega
    interval_cases k <;>
      simp only [edgeRow, List.getElem_cons_zero, List.getElem_cons_succ]
    · cases decide ((col (es.getD j (0, 0)).1).val = c) <;> rfl
    · cases decide ((col (es.getD j (0, 0)).1).val = c) <;> rfl
    · cases decide ((col (es.getD j (0, 0)).2).val = c) <;> rfl
    · cases decide ((col (es.getD j (0, 0)).2).val = c) <;> rfl
    · rfl

private theorem allRowIds_nodup (n : ℕ) (es : List (ℕ × ℕ)) : (allRowIds n es).Nodup := by
  let m := es.length
  let ridGroup : RowId → Fin 5 := fun id => match id with
    | .sink _ _ => 0
    | .rootSum _ => 1
    | .vSum _ j => if j < m then 2 else 3
    | .edge _ _ => 4
  have h1 : ((List.range n).flatMap fun v => [RowId.sink v 0, .sink v 1, .sink v 2]).Nodup :=
    nodup_flatMap_range n _ (fun _ _ => by simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;> cases h <;> exact hne rfl
  have h2 : ((List.range n).map RowId.rootSum).Nodup :=
    List.nodup_range.map fun _ _ h => by cases h; rfl
  have h3 : ((List.range m).flatMap fun j =>
      let e := es.getD j (0, 0)
      (List.range n).flatMap fun v => if v ≠ e.1 ∧ v ≠ e.2 then [RowId.vSum v j] else []).Nodup :=
    nodup_flatMap_range m _ (fun j _ =>
      nodup_flatMap_range n _ (fun v _ => by split_ifs <;> simp) fun v₁ v₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rw [hx₁.2] at hx₂; cases hx₂.2; exact hne rfl)
      fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hx₁ hx₂
        obtain ⟨_, _, _, rfl⟩ := hx₁; obtain ⟨_, _, _, h⟩ := hx₂; cases h; exact hne rfl
  have h4 : ((List.range n).map fun v => RowId.vSum v m).Nodup :=
    List.nodup_range.map fun _ _ h => by cases h; rfl
  have h5 : ((List.range m).flatMap fun j => [RowId.edge j 0, .edge j 1, .edge j 2]).Nodup :=
    nodup_flatMap_range m _ (fun _ _ => by simp) fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;> cases h <;> exact hne rfl
  have hcomb : ∀ (gs : List (Fin 5 × List RowId)),
      (gs.map Prod.fst).Nodup →
      (∀ p ∈ gs, p.2.Nodup ∧ ∀ r ∈ p.2, ridGroup r = p.1) →
      (gs.flatMap Prod.snd).Nodup := by
    intro gs; induction gs with
    | nil => intro _ _; simp
    | cons p gs ih =>
      intro hnd hok
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨(hok p (by simp)).1, ih hnd.2 (fun q hq => hok q (List.mem_cons_of_mem _ hq)), ?_⟩
      intro a ha b hb hab
      obtain ⟨q, hq, hbq⟩ := List.mem_flatMap.1 hb
      exact hnd.1 ⟨q, hq, ((hok q (List.mem_cons_of_mem _ hq)).2 b hbq).symm.trans
        (hab ▸ (hok p (by simp)).2 a ha)⟩
  have hres := hcomb
    [(0, (List.range n).flatMap fun v => [.sink v 0, .sink v 1, .sink v 2]),
     (1, (List.range n).map RowId.rootSum),
     (2, (List.range m).flatMap fun j => let e := es.getD j (0, 0)
       (List.range n).flatMap fun v => if v ≠ e.1 ∧ v ≠ e.2 then [.vSum v j] else []),
     (3, (List.range n).map fun v => .vSum v m),
     (4, (List.range m).flatMap fun j => [.edge j 0, .edge j 1, .edge j 2])]
    (by simp) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · refine ⟨h1, fun r hr => ?_⟩
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨_, _, rfl | rfl | rfl⟩ := hr <;> rfl
      · refine ⟨h2, fun r hr => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; rfl
      · refine ⟨h3, fun r hr => ?_⟩
        simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        obtain ⟨j, hj, _, _, _, rfl⟩ := hr; simp [ridGroup, hj]
      · refine ⟨h4, fun r hr => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; simp [ridGroup]
      · refine ⟨h5, fun r hr => ?_⟩
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨_, _, rfl | rfl | rfl⟩ := hr <;> rfl)
  simpa [allRowIds, m, List.append_assoc] using hres

private theorem complete_buildJigsaw {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (col : ℕ → Fin 3) (hcol : ColProper col es) :
    JigsawPuzzleFeasible (buildJigsaw n es) := by
  have hedge : ∀ j < es.length, (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n ∧
      (es.getD j (0, 0)).1 ≠ (es.getD j (0, 0)).2 ∧
      col (es.getD j (0, 0)).1 ≠ col (es.getD j (0, 0)).2 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact ⟨(hb es[j] (List.getElem_mem hj)).1, (hb es[j] (List.getElem_mem hj)).2.1,
      (hb es[j] (List.getElem_mem hj)).2.2, hcol es[j] (List.getElem_mem hj)⟩
  let rows := (allRowIds n es).map (rowOfId es col)
  have hmem_rid : ∀ {id : RowId}, id ∈ allRowIds n es ↔
      match id with
      | .sink v c => v < n ∧ c < 3
      | .rootSum v => v < n
      | .vSum v j => v < n ∧ (j = es.length ∨
          (j < es.length ∧ v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2))
      | .edge j c => j < es.length ∧ c < 3 := by
    intro id
    simp only [allRowIds, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    cases id with
    | sink v c =>
      simp only [reduceCtorEq, or_false, and_false, exists_false, RowId.sink.injEq]
      constructor
      · rintro ⟨v', hv', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨hv', by omega⟩
      · rintro ⟨hv, hc⟩; refine ⟨v, hv, ?_⟩; interval_cases c <;> simp
    | rootSum v =>
      simp only [reduceCtorEq, false_or, or_false, and_false, exists_false, RowId.rootSum.injEq]
      exact ⟨fun ⟨_, hv, h⟩ => h ▸ hv, fun hv => ⟨v, hv, rfl⟩⟩
    | vSum v j =>
      simp only [reduceCtorEq, false_or, or_false, and_false, exists_false, RowId.vSum.injEq]
      constructor
      · rintro (⟨j', hj', v', hv', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩)
        · exact ⟨hv', Or.inr ⟨hj', h1, h2⟩⟩
        · exact ⟨hv', Or.inl rfl⟩
      · rintro ⟨hv, rfl | ⟨hj, h1, h2⟩⟩
        · exact Or.inr ⟨v, hv, rfl, rfl⟩
        · exact Or.inl ⟨j, hj, v, hv, ⟨h1, h2⟩, rfl, rfl⟩
    | edge j c =>
      simp only [reduceCtorEq, false_or, or_false, and_false, exists_false, RowId.edge.injEq]
      constructor
      · rintro ⟨j', hj', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨hj', by omega⟩
      · rintro ⟨hj, hc⟩; refine ⟨j, hj, ?_⟩; interval_cases c <;> simp
  have hvalid : ∀ id ∈ allRowIds n es, ValidRow n es (rowOfId es col id) := by
    intro id hid
    rw [hmem_rid] at hid
    cases id with
    | sink v c => exact valid_sinkRow col hid.1 hid.2
    | rootSum v => exact valid_rootSumRow col hid
    | vSum v j => exact valid_vSumRow col hid.1 hid.2
    | edge j c =>
      have he := hedge j hid.1
      exact valid_edgeRow col hid.1 hid.2 ⟨he.1, he.2.1, he.2.2.2⟩
  apply feasible_of_rows rows
  · -- Row count equals `paramH n es.length`.
    simp only [rows, List.length_map, allRowIds, List.length_append, List.length_flatMap,
      List.length_range]
    have hvsum : ((List.range es.length).map fun j =>
        ((List.range n).map fun v =>
          (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then [RowId.vSum v j]
           else []).length).sum).sum + 2 * es.length = n * es.length := by
      have hterm : ∀ j ∈ List.range es.length,
          ((List.range n).map fun v =>
            (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then [RowId.vSum v j]
             else []).length).sum + 2 = n := by
        intro j hj
        have hlt : j < es.length := List.mem_range.1 hj
        have he := hedge j hlt
        have hc := count_ne_pair n (es.getD j (0, 0)).1 (es.getD j (0, 0)).2 he.1 he.2.1 he.2.2.1
        rw [List.length_flatMap] at hc
        have hfn : (fun v => (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2
            then [RowId.vSum v j] else []).length) =
            (fun v => (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2
            then [()] else []).length) := by
          funext v; split_ifs <;> rfl
        rw [hfn]; exact hc
      have hsum : ∀ (l : List ℕ), (∀ j ∈ l,
          ((List.range n).map fun v =>
            (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then [RowId.vSum v j]
             else []).length).sum + 2 = n) →
          (l.map fun j =>
            ((List.range n).map fun v =>
              (if v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2 then [RowId.vSum v j]
               else []).length).sum).sum + 2 * l.length = n * l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro h
          have ha := h a (by simp)
          have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          linarith
      simpa using hsum (List.range es.length) hterm
    have hconst : ∀ (k a : ℕ), ((List.range k).map fun _ => a).sum = k * a := fun k a => by
      simp [List.map_const', List.sum_replicate]
    simp only [List.length_cons, List.length_nil, hconst]
    unfold paramH
    omega
  · intro r hr
    obtain ⟨id, hid, rfl⟩ := List.mem_map.1 hr
    exact hvalid id hid
  · -- Permutation via `rowOwner`!
    have howner : ∀ id ∈ allRowIds n es, ∀ t ∈ rowOfId es col id, rowOwner es col t = id := by
      intro id hid t ht
      rw [hmem_rid] at hid
      cases id with
      | sink v c =>
        simp only [rowOfId, sinkRow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at ht
        rcases ht with ((rfl | rfl | rfl | rfl) | ⟨j, _, rfl | rfl⟩) | rfl <;>
          simp [rowOwner]
      | rootSum v =>
        simp only [rowOfId, rootSumRow, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rowOwner]
      | vSum v j =>
        simp only [rowOfId, vSumRow, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [rowOwner, Bool.eq_not_self, ↓reduceIte]
        all_goals
          have hcond : ¬ (j < es.length ∧
              (v = (es.getD j (0, 0)).1 ∨ v = (es.getD j (0, 0)).2)) := by
            rcases hid.2 with rfl | ⟨_, h1, h2⟩
            · exact fun h => Nat.lt_irrefl _ h.1
            · rintro ⟨_, rfl | rfl⟩ <;> [exact h1 rfl; exact h2 rfl]
          exact ite_eq_right hcond
      | edge j c =>
        simp only [rowOfId, edgeRow, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · simp [rowOwner, hid.1]
        · rfl
        · simp [rowOwner, hid.1]
        · rfl
        · simp only [rowOwner, slackInv_choice (hedge j hid.1).2.2.2 hid.2]
    have hnd_each : ∀ id ∈ allRowIds n es, (rowOfId es col id).Nodup := by
      intro id hid
      rw [hmem_rid] at hid
      cases id with
      | sink v c =>
        simp only [rowOfId, sinkRow]
        have hmid : ((List.range es.length).flatMap fun j =>
            [BarTag.stepS v c (j + 1), .cBar v c (j + 1) (!decide ((col v).val = c))]).Nodup :=
          nodup_flatMap_range _ _ (fun _ _ => by simp) fun j₁ j₂ _ _ hne x hx₁ hx₂ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h <;> exact hne rfl
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp, hmid, fun a ha b hb hab => ?_⟩, by simp, fun a ha b hb hab => ?_⟩
        · subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
            List.mem_range] at ha hb
          obtain ⟨_, _, rfl | rfl⟩ := hb <;> rcases ha with h | h | h | h <;> cases h
        · subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range] at ha
          rcases ha with (h | h | h | h) | ⟨_, _, h | h⟩ <;> cases h
      | rootSum v => simp [rowOfId, rootSumRow]
      | vSum v j => simp [rowOfId, vSumRow]
      | edge j c =>
        have hne := (hedge j hid.1).2.2.1
        simp only [rowOfId, edgeRow, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_false_eq_true, and_true, reduceCtorEq, not_or, true_and,
          BarTag.cBar.injEq]
        exact fun h => hne h.1
    have hnd_flat : rows.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun r hr => by obtain ⟨id, hid, rfl⟩ := List.mem_map.1 hr; exact hnd_each id hid, ?_⟩
      rw [List.pairwise_map]
      refine (allRowIds_nodup n es).imp_of_mem fun {id₁ id₂} h1 h2 hne t ht₁ ht₂ =>
        hne ((howner id₁ h1 t ht₁).symm.trans (howner id₂ h2 t ht₂))
    rw [List.perm_ext_iff_of_nodup hnd_flat (allTags_nodup n es)]
    intro t
    constructor
    · intro ht
      obtain ⟨r, hr, htr⟩ := List.mem_flatten.1 ht
      obtain ⟨id, hid, rfl⟩ := List.mem_map.1 hr
      exact (hvalid id hid).2.1 t htr
    · intro ht
      rw [mem_allTags_iff] at ht
      rw [List.mem_flatten]
      refine ⟨rowOfId es col (rowOwner es col t),
        List.mem_map.2 ⟨rowOwner es col t, ?_, rfl⟩, ?_⟩
      · rw [hmem_rid]
        cases t with
        | startS v c | endS v c => exact ht
        | stepS v c j => exact ⟨ht.1, ht.2.1⟩
        | rootBar v c b =>
          dsimp only [rowOwner]; split_ifs
          · exact ht
          · exact ht.1
        | cBar v c j b =>
          dsimp only [rowOwner]; split_ifs with h1 h2
          · exact ⟨ht.1, ht.2.1⟩
          · exact ⟨h2.1, ht.2.1⟩
          · refine ⟨ht.1, ?_⟩
            by_cases hj : j = es.length
            · exact Or.inl hj
            · refine Or.inr ⟨by omega, fun heq => h2 ⟨by omega, Or.inl heq⟩,
                fun heq => h2 ⟨by omega, Or.inr heq⟩⟩
        | leftRS v | midRS1 v | midRS2 v | rightRS v => exact ht
        | leftV v j | midV1 v j | midV2 v j | rightV v j => exact ht
        | leftE j c | midE j c | preSlack j c => exact ht
        | slack j k => exact ⟨ht, (slackChoice_inv (hedge j ht).2.2.2 k).1⟩
      · cases t with
        | startS v c => simp [rowOwner, rowOfId, sinkRow]
        | endS v c => simp [rowOwner, rowOfId, sinkRow]
        | stepS v c j =>
          simp only [rowOwner, rowOfId, sinkRow, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_range]
          cases j with
          | zero => exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          | succ k => exact Or.inl (Or.inr ⟨k, by omega, Or.inl rfl⟩)
        | rootBar v c b =>
          dsimp only [rowOwner]; split_ifs with h
          · rw [h]; simp [rowOfId, sinkRow]
          · have h' : b = !decide ((col v).val = c) := by
              cases b <;> cases hcv : decide ((col v).val = c) <;> simp_all
            rw [h']; obtain ⟨_, hc⟩ := ht; interval_cases c <;> simp [rowOfId, rootSumRow]
        | cBar v c j b =>
          dsimp only [rowOwner]; split_ifs with h1 h2
          · rw [h1]
            simp only [rowOfId, sinkRow, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, List.mem_flatMap, List.mem_range]
            cases j with
            | zero => exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
            | succ k => exact Or.inl (Or.inr ⟨k, by omega, Or.inr rfl⟩)
          · have h' : b = decide ((col v).val = c) := by
              cases b <;> cases hcv : decide ((col v).val = c) <;> simp_all
            rw [h']; rcases h2.2 with rfl | rfl <;> simp [rowOfId, edgeRow]
          · have h' : b = decide ((col v).val = c) := by
              cases b <;> cases hcv : decide ((col v).val = c) <;> simp_all
            rw [h']; obtain ⟨_, hc, _⟩ := ht; interval_cases c <;> simp [rowOfId, vSumRow]
        | leftRS v | midRS1 v | midRS2 v | rightRS v => simp [rowOwner, rowOfId, rootSumRow]
        | leftV v j | midV1 v j | midV2 v j | rightV v j => simp [rowOwner, rowOfId, vSumRow]
        | leftE j c | midE j c | preSlack j c => simp [rowOwner, rowOfId, edgeRow]
        | slack j k =>
          dsimp only [rowOwner, rowOfId, edgeRow]
          rw [(slackChoice_inv (hedge j ht).2.2.2 k).2]
          simp

/- ### Section 5: Soundness (`JigsawPuzzleFeasible → ∃ col, ColProper col es`) -/

private theorem left_rootIn {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} {v c : ℕ}
    (h : (barOfTag n es t).left = some (sRootIn v c)) : ∃ b, t = .rootBar v c b := by
  cases t with
  | rootBar v' c' b =>
    cases b <;>
    · simp only [barOfTag, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, -⟩ := shapeCode_injective h
      exact ⟨_, rfl⟩
  | stepS _ _ j =>
    cases j <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | cBar _ _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at h
  | endS _ _ | midRS1 _ | midRS2 _ | rightRS _ | midV1 _ _ | midV2 _ _ | rightV _ _
    | midE _ _ | preSlack _ _ | slack _ _ =>
    simp only [barOfTag, Option.some.injEq] at h
    exact absurd (shapeCode_injective h).1 (by decide)

private theorem left_rootOut {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} {v c : ℕ}
    (h : (barOfTag n es t).left = some (sRootOut v c)) :
    t = .stepS v c 0 ∨ (c = 0 ∧ t = .midRS1 v) ∨ (c = 1 ∧ t = .midRS2 v) ∨
      (c = 2 ∧ t = .rightRS v) := by
  cases t with
  | stepS v' c' j =>
    cases j with
    | zero =>
      simp only [barOfTag, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, -⟩ := shapeCode_injective h
      exact Or.inl rfl
    | succ _ =>
      simp only [barOfTag, Option.some.injEq] at h
      exact absurd (shapeCode_injective h).1 (by decide)
  | midRS1 v' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, hc, -⟩ := shapeCode_injective h
    exact Or.inr (Or.inl ⟨hc.symm, rfl⟩)
  | midRS2 v' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, hc, -⟩ := shapeCode_injective h
    exact Or.inr (Or.inr (Or.inl ⟨hc.symm, rfl⟩))
  | rightRS v' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, hc, -⟩ := shapeCode_injective h
    exact Or.inr (Or.inr (Or.inr ⟨hc.symm, rfl⟩))
  | rootBar _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | cBar _ _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at h
  | endS _ _ | midV1 _ _ | midV2 _ _ | rightV _ _ | midE _ _ | preSlack _ _ | slack _ _ =>
    simp only [barOfTag, Option.some.injEq] at h
    exact absurd (shapeCode_injective h).1 (by decide)

private theorem left_cIn {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} {v c j : ℕ}
    (h : (barOfTag n es t).left = some (sCIn v c j)) : ∃ b, t = .cBar v c j b := by
  cases t with
  | cBar v' c' j' b =>
    cases b <;>
    · simp only [barOfTag, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := shapeCode_injective h
      exact ⟨_, rfl⟩
  | stepS _ _ j' =>
    cases j' <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | rootBar _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at h
  | endS _ _ | midRS1 _ | midRS2 _ | rightRS _ | midV1 _ _ | midV2 _ _ | rightV _ _
    | midE _ _ | preSlack _ _ | slack _ _ =>
    simp only [barOfTag, Option.some.injEq] at h
    exact absurd (shapeCode_injective h).1 (by decide)

private theorem left_cOut {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} {v c j : ℕ}
    (ht : t ∈ allTags n es) (h : (barOfTag n es t).left = some (sCOut v c j)) :
    t = .stepS v c (j + 1) ∨ (j = es.length ∧ t = .endS v c) ∨
      ((barOfTag n es t).len ≥ paramD n es.length ∧
        (t = .midE j c ∧ v = (es.getD j (0, 0)).1 ∨
         t = .preSlack j c ∧ v = (es.getD j (0, 0)).2 ∨
         (j < es.length → v ≠ (es.getD j (0, 0)).1 ∧ v ≠ (es.getD j (0, 0)).2))) := by
  rw [mem_allTags_iff] at ht
  cases t with
  | stepS v' c' j' =>
    cases j' with
    | zero =>
      simp only [barOfTag, Option.some.injEq] at h
      exact absurd (shapeCode_injective h).1 (by decide)
    | succ k =>
      simp only [barOfTag, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := shapeCode_injective h
      exact Or.inl rfl
  | endS v' c' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, rfl, hj⟩ := shapeCode_injective h
    exact Or.inr (Or.inl ⟨hj.symm, rfl⟩)
  | midE j' c' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, hv, rfl, rfl⟩ := shapeCode_injective h
    exact Or.inr (Or.inr ⟨by simp [barOfTag], Or.inl ⟨rfl, hv.symm⟩⟩)
  | preSlack j' c' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, hv, rfl, rfl⟩ := shapeCode_injective h
    exact Or.inr (Or.inr ⟨by simp [barOfTag]; omega, Or.inr (Or.inl ⟨rfl, hv.symm⟩)⟩)
  | midV1 v' j' | midV2 v' j' | rightV v' j' =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, -, rfl⟩ := shapeCode_injective h
    refine Or.inr (Or.inr ⟨by simp [barOfTag], Or.inr (Or.inr fun hlt => ?_)⟩)
    rcases ht.2 with rfl | ⟨_, h1, h2⟩
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact ⟨h1, h2⟩
  | rootBar _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | cBar _ _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at h
  | midRS1 _ | midRS2 _ | rightRS _ | slack _ _ =>
    simp only [barOfTag, Option.some.injEq] at h
    exact absurd (shapeCode_injective h).1 (by decide)

private theorem left_slack {n : ℕ} {es : List (ℕ × ℕ)} {t : BarTag} {j : ℕ}
    (h : (barOfTag n es t).left = some (sSlack j)) : ∃ k, t = .slack j k := by
  cases t with
  | slack j' k =>
    simp only [barOfTag, Option.some.injEq] at h
    obtain ⟨-, rfl, -, -⟩ := shapeCode_injective h
    exact ⟨k, rfl⟩
  | stepS _ _ j' =>
    cases j' <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | rootBar _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | cBar _ _ _ b =>
    cases b <;> simp only [barOfTag, Option.some.injEq] at h <;>
      exact absurd (shapeCode_injective h).1 (by decide)
  | startS _ _ | leftRS _ | leftV _ _ | leftE _ _ => simp [barOfTag] at h
  | endS _ _ | midRS1 _ | midRS2 _ | rightRS _ | midV1 _ _ | midV2 _ _ | rightV _ _
    | midE _ _ | preSlack _ _ =>
    simp only [barOfTag, Option.some.injEq] at h
    exact absurd (shapeCode_injective h).1 (by decide)

private theorem sound_buildJigsaw {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfeas : JigsawPuzzleFeasible (buildJigsaw n es)) :
    ∃ col : ℕ → Fin 3, ColProper col es := by
  classical
  let m := es.length
  let H := paramH n m
  let D := paramD n m
  let W := paramW n m
  let K := paramK m
  have hD_gt_H : H < D := by dsimp only [D, paramD, paramK]; omega
  have hW_lt_4D : W < 4 * D := by dsimp only [W, D, paramW, paramD, paramK]; omega
  generalize htags_eq : allTags n es = tags
  have htags_nd : tags.Nodup := htags_eq ▸ allTags_nodup n es
  unfold buildJigsaw at hfeas
  generalize hbs_eq : buildBars n es = bs at hfeas
  have hbs_map : bs = tags.map (barOfTag n es) := by rw [← hbs_eq, ← htags_eq]; rfl
  have hbs_len : bs.length = tags.length := by rw [hbs_map, List.length_map]
  have hlen_bs : ∀ b ∈ bs, 0 < b.len := by
    intro b hb'
    rw [hbs_map] at hb'
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hb'
    exact barOfTag_len_pos n es t
  have houter_bs : ∀ b ∈ bs,
      (∀ s, b.left = some s → ∀ a c d, s ≠ shapeCode 0 a c d) ∧
      (∀ s, b.right = some s → ∀ a c d, s ≠ shapeCode 0 a c d) := by
    intro b hb'
    rw [hbs_map] at hb'
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hb'
    exact barOfTag_outer_ne_zero n es t
  obtain ⟨barDir, barStart, nextBar, hbound, hlink, _, hinj⟩ :=
    bar_chain_structure hlen_bs houter_bs hfeas
  -- Transfer `barDir`, `barStart`, `nextBar` to `BarTag`.
  let idxOf : (t : BarTag) → t ∈ tags → Fin bs.length := fun t ht =>
    ⟨tags.idxOf t, by rw [hbs_len]; exact List.idxOf_lt_length_iff.2 ht⟩
  have hbar_idx : ∀ t (ht : t ∈ tags), bs[idxOf t ht] = barOfTag n es t := by
    intro t ht
    have hlt : tags.idxOf t < tags.length := List.idxOf_lt_length_iff.2 ht
    have hm : bs[idxOf t ht] =
        (tags.map (barOfTag n es))[tags.idxOf t]'(by rwa [List.length_map]) := by
      subst hbs_map; rfl
    rw [hm, List.getElem_map]
    exact congrArg (barOfTag n es) (List.getElem_idxOf hlt)
  have hidx_inj : ∀ {t₁ t₂} (h₁ : t₁ ∈ tags) (h₂ : t₂ ∈ tags),
      idxOf t₁ h₁ = idxOf t₂ h₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    have hv : tags.idxOf t₁ = tags.idxOf t₂ := congrArg Fin.val heq
    have hlt₁ := List.idxOf_lt_length_iff.2 h₁
    have hlt₂ := List.idxOf_lt_length_iff.2 h₂
    have e1 : tags[tags.idxOf t₁]'hlt₁ = t₁ := List.getElem_idxOf hlt₁
    have e2 : tags[tags.idxOf t₂]'hlt₂ = t₂ := List.getElem_idxOf hlt₂
    rw [← e1, ← e2]
    simp only [hv]
  let dirT : ∀ t, t ∈ tags → Fin 4 := fun t ht => barDir (idxOf t ht)
  let startT : ∀ t, t ∈ tags → ℕ := fun t ht => barStart (idxOf t ht)
  let stepT : BarTag → BarTag → Prop := fun t₁ t₂ =>
    ∃ (h₁ : t₁ ∈ tags) (h₂ : t₂ ∈ tags), nextBar (idxOf t₁ h₁) = some (idxOf t₂ h₂)
  have ht_bound : ∀ t (ht : t ∈ tags),
      startT t ht + (barOfTag n es t).len ≤ boundAlong H W (dirT t ht) := fun t ht => by
    have := hbound (idxOf t ht)
    rwa [hbar_idx t ht] at this
  have ht_horiz : ∀ t (ht : t ∈ tags), H < startT t ht + (barOfTag n es t).len →
      boundAlong H W (dirT t ht) = W := by
    intro t ht hgt
    have hbnd := ht_bound t ht
    unfold boundAlong at hbnd ⊢
    split_ifs at hbnd ⊢ <;> omega
  have ht_link : ∀ t (ht : t ∈ tags) s, (barOfTag n es t).right = some s →
      ∃ (t' : BarTag) (ht' : t' ∈ tags), stepT t t' ∧ dirT t' ht' = dirT t ht ∧
        (barOfTag n es t').left = some s ∧
        startT t' ht' = startT t ht + (barOfTag n es t).len := by
    intro t ht s hrs
    obtain ⟨j, hnj, hdj, hlj, hsj⟩ := hlink (idxOf t ht) s (by rw [hbar_idx t ht]; exact hrs)
    have hjt : j.val < tags.length := by rw [← hbs_len]; exact j.isLt
    let t' := tags[j.val]'hjt
    have ht' : t' ∈ tags := List.getElem_mem hjt
    have hij : idxOf t' ht' = j := Fin.ext (htags_nd.idxOf_getElem j.val hjt)
    refine ⟨t', ht', ⟨ht, ht', hij ▸ hnj⟩, ?_, ?_, ?_⟩
    · change barDir (idxOf t' ht') = barDir (idxOf t ht); rw [hij]; exact hdj
    · rw [← hbar_idx t' ht', hij]; exact hlj
    · change barStart (idxOf t' ht') = barStart (idxOf t ht) + (barOfTag n es t).len
      rw [hij, hsj, hbar_idx t ht]
  have ht_inj : ∀ {t₁ t₂ t'}, stepT t₁ t' → stepT t₂ t' → t₁ = t₂ := by
    rintro t₁ t₂ t' ⟨h₁, h', he₁⟩ ⟨h₂, h'', he₂⟩
    exact hidx_inj h₁ h₂ (hinj _ _ _ he₁ he₂)
  -- Step 1: Analyze `Sink(v, c)` for every `v < n` and `c < 3`.
  have hsink : ∀ v c, v < n → c < 3 →
      ∃ (r : Bool) (cb : ℕ → Bool),
        stepT (.startS v c) (.rootBar v c r) ∧
        stepT (.rootBar v c r) (.stepS v c 0) ∧
        (∀ j ≤ m, stepT (.stepS v c j) (.cBar v c j (cb j))) ∧
        (∀ j < m, stepT (.cBar v c j (cb j)) (.stepS v c (j + 1))) ∧
        (r = true → ∀ j ≤ m, cb j = false) := by
    intro v c hv hc
    have hst_mem : BarTag.startS v c ∈ tags := by
      rw [← htags_eq, mem_allTags_iff]; exact ⟨hv, hc⟩
    have hst_hor : boundAlong H W (dirT (.startS v c) hst_mem) = W := by
      apply ht_horiz (.startS v c) hst_mem
      have : (barOfTag n es (.startS v c)).len = 3 * D + 1 := rfl
      omega
    obtain ⟨tR, htR, hstepR, hdirR, hlR, hposR⟩ := ht_link (.startS v c) hst_mem (sRootIn v c) rfl
    obtain ⟨r, rfl⟩ := left_rootIn hlR
    have hposR' : startT (.rootBar v c r) htR = startT (.startS v c) hst_mem + (3 * D + 1) := hposR
    have hdirR' : boundAlong H W (dirT (.rootBar v c r) htR) = W := by rw [hdirR]; exact hst_hor
    -- From `rootBar v c r`, the next bar must be `stepS v c 0` (the others have length `D`).
    obtain ⟨tS0, htS0, hstepS0, hdirS0, hlS0, hposS0⟩ :=
      ht_link (.rootBar v c r) htR (sRootOut v c) (by cases r <;> rfl)
    have htS0_eq : tS0 = .stepS v c 0 := by
      rcases left_rootOut hlS0 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      all_goals
        have hb0 := ht_bound _ htS0
        rw [hdirS0, hdirR', hposS0, hposR'] at hb0
        change _ + D ≤ W at hb0
        omega
    subst htS0_eq
    have hrlen : (barOfTag n es (.rootBar v c r)).len = 1 + if r then K else 0 := by
      cases r <;> rfl
    -- Walk `j = 0, ..., m` along `stepS v c j → cBar v c j (cb j) → stepS v c (j + 1) / endS v c`.
    have hwalk : ∀ j ≤ m, ∃ (cb : ℕ → Bool) (hSj : BarTag.stepS v c j ∈ tags),
        dirT (.stepS v c j) hSj = dirT (.startS v c) hst_mem ∧
        (∀ i < j, stepT (.stepS v c i) (.cBar v c i (cb i)) ∧
          stepT (.cBar v c i (cb i)) (.stepS v c (i + 1))) ∧
        startT (.stepS v c j) hSj =
          startT (.startS v c) hst_mem + (3 * D + 2) + (if r then K else 0) +
            2 * j + ((List.range j).map fun i => if cb i then 1 else 0).sum := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => false, htS0, hdirS0.trans hdirR, fun _ h => by omega, ?_⟩
        rw [hposS0, hposR', hrlen]
        simp; omega
      | succ j ih =>
        intro hjm
        obtain ⟨cb, hSj, hdirSj, hprev, hposSj⟩ := ih (by omega)
        obtain ⟨tC, htC, hstepC, hdirC, hlC, hposC⟩ :=
          ht_link (.stepS v c j) hSj (sCIn v c j) (by cases j <;> rfl)
        obtain ⟨b, rfl⟩ := left_cIn hlC
        obtain ⟨tN, htN, hstepN, hdirN, hlN, hposN⟩ :=
          ht_link (.cBar v c j b) htC (sCOut v c j) (by cases b <;> rfl)
        have hdirN' : dirT tN htN = dirT (.startS v c) hst_mem :=
          hdirN.trans (hdirC.trans hdirSj)
        have htN_eq : tN = .stepS v c (j + 1) := by
          rcases left_cOut (htags_eq.symm ▸ htN) hlN with rfl | ⟨hje, rfl⟩ | ⟨hlenD, _⟩
          · rfl
          · omega
          · have hbN := ht_bound tN htN
            change D ≤ (barOfTag n es tN).len at hlenD
            rw [hdirN', hst_hor, hposN, hposC, hposSj] at hbN
            omega
        subst htN_eq
        let cb' : ℕ → Bool := fun i => if i = j then b else cb i
        have hsum_eq : ((List.range j).map fun i => if cb' i then 1 else 0) =
            ((List.range j).map fun i => if cb i then 1 else 0) := by
          apply List.map_congr_left
          intro i hi
          have hlt : i < j := List.mem_range.1 hi
          simp [cb', show i ≠ j by omega]
        refine ⟨cb', htN, hdirN', ?_, ?_⟩
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp only [cb', ↓reduceIte]; exact ⟨hstepC, hstepN⟩
          · simp only [cb', ite_eq_right hij]; exact hprev i (by omega)
        · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, hsum_eq, hposN, hposC, hposSj]
          have hlenS : (barOfTag n es (.stepS v c j)).len = 1 := by cases j <;> rfl
          have hlenC : (barOfTag n es (.cBar v c j b)).len = 1 + if b then 1 else 0 := by
            cases b <;> rfl
          simp only [cb', ↓reduceIte, hlenS, hlenC]
          omega
    obtain ⟨cb, hSm, hdirSm, hprev, hposSm⟩ := hwalk m le_rfl
    obtain ⟨tCm, htCm, hstepCm, hdirCm, hlCm, hposCm⟩ :=
      ht_link (.stepS v c m) hSm (sCIn v c m) (by cases m <;> rfl)
    obtain ⟨bm, rfl⟩ := left_cIn hlCm
    obtain ⟨tEnd, htEnd, hstepEnd, hdirEnd, hlEnd, hposEnd⟩ :=
      ht_link (.cBar v c m bm) htCm (sCOut v c m) (by cases bm <;> rfl)
    have hdirEnd' : dirT tEnd htEnd = dirT (.startS v c) hst_mem :=
      hdirEnd.trans (hdirCm.trans hdirSm)
    have htEnd_eq : tEnd = .endS v c := by
      rcases left_cOut (htags_eq.symm ▸ htEnd) hlEnd with rfl | ⟨_, rfl⟩ | ⟨hlenD, _⟩
      · exfalso
        have h1 : BarTag.stepS v c (m + 1) ∈ allTags n es := htags_eq ▸ htEnd
        rw [mem_allTags_iff] at h1
        omega
      · rfl
      · have hbE := ht_bound tEnd htEnd
        change D ≤ (barOfTag n es tEnd).len at hlenD
        rw [hdirEnd', hst_hor, hposEnd, hposCm, hposSm] at hbE
        omega
    subst htEnd_eq
    have hbEnd := ht_bound (.endS v c) htEnd
    rw [hdirEnd', hst_hor, hposEnd, hposCm, hposSm] at hbEnd
    have hlenSm : (barOfTag n es (.stepS v c m)).len = 1 := by cases m <;> rfl
    have hlenCm : (barOfTag n es (.cBar v c m bm)).len = 1 + if bm then 1 else 0 := by
      cases bm <;> rfl
    have hlenEnd : (barOfTag n es (.endS v c)).len = 1 := rfl
    rw [hlenSm, hlenCm, hlenEnd] at hbEnd
    let cbFull : ℕ → Bool := fun j => if j = m then bm else cb j
    refine ⟨r, cbFull, hstepR, hstepS0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp only [cbFull, ↓reduceIte]; exact hstepCm
      · simp only [cbFull, ite_eq_right hjm]; exact (hprev j (by omega)).1
    · intro j hj
      have hne : j ≠ m := by omega
      simp only [cbFull, ite_eq_right hne]; exact (hprev j hj).2
    · intro hr j hj
      subst hr
      have hsum_zero : ((List.range m).map fun i => if cb i then 1 else 0).sum +
          (if bm then 1 else 0) = 0 := by
        simp only [↓reduceIte, W, K, paramW, paramK] at hbEnd
        omega
      by_cases hjm : j = m
      · subst hjm
        simp only [cbFull, ↓reduceIte]
        cases bm <;> simp_all
      · simp only [cbFull, ite_eq_right hjm]
        have hmem : (if cb j then 1 else 0) ∈ ((List.range m).map fun i => if cb i then 1 else 0) :=
          List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩
        have hle_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum := fun l a h => by
          induction l with
          | nil => cases h
          | cons x xs ih =>
            rcases List.mem_cons.1 h with rfl | h'
            · simp
            · simp only [List.sum_cons]; have := ih h'; omega
        have hle := hle_sum _ _ hmem
        cases hcj : cb j
        · rfl
        · simp only [hcj, ↓reduceIte] at hle; omega
  -- Choose opaque `rVal` and `cbVal` via `Classical.axiomOfChoice`.
  have hsink_pair : ∀ p : ℕ × ℕ, ∃ q : Bool × (ℕ → Bool), p.1 < n → p.2 < 3 →
      stepT (.startS p.1 p.2) (.rootBar p.1 p.2 q.1) ∧
      stepT (.rootBar p.1 p.2 q.1) (.stepS p.1 p.2 0) ∧
      (∀ j ≤ m, stepT (.stepS p.1 p.2 j) (.cBar p.1 p.2 j (q.2 j))) ∧
      (∀ j < m, stepT (.cBar p.1 p.2 j (q.2 j)) (.stepS p.1 p.2 (j + 1))) ∧
      (q.1 = true → ∀ j ≤ m, q.2 j = false) := by
    intro ⟨v, c⟩
    by_cases h : v < n ∧ c < 3
    · obtain ⟨r, cb, hr⟩ := hsink v c h.1 h.2
      exact ⟨(r, cb), fun _ _ => hr⟩
    · exact ⟨(false, fun _ => false), fun hv hc => absurd ⟨hv, hc⟩ h⟩
  obtain ⟨fSink, hfSink⟩ := Classical.axiomOfChoice hsink_pair
  let rVal : ℕ → ℕ → Bool := fun v c => (fSink (v, c)).1
  let cbVal : ℕ → ℕ → ℕ → Bool := fun v c => (fSink (v, c)).2
  have hsink_spec : ∀ v c, v < n → c < 3 →
      stepT (.startS v c) (.rootBar v c (rVal v c)) ∧
      stepT (.rootBar v c (rVal v c)) (.stepS v c 0) ∧
      (∀ j ≤ m, stepT (.stepS v c j) (.cBar v c j (cbVal v c j))) ∧
      (∀ j < m, stepT (.cBar v c j (cbVal v c j)) (.stepS v c (j + 1))) ∧
      (rVal v c = true → ∀ j ≤ m, cbVal v c j = false) :=
    fun v c hv hc => hfSink (v, c) hv hc
  -- Step 2: Analyze `RootSum(v)` to show at least one `rVal v c = true` for every `v < n`.
  have hex_color : ∀ v < n, rVal v 0 = true ∨ rVal v 1 = true ∨ rVal v 2 = true := by
    intro v hv
    have hlRS : BarTag.leftRS v ∈ tags := by rw [← htags_eq, mem_allTags_iff]; exact hv
    have hstep_root : ∀ (t : BarTag) (ht : t ∈ tags) (c : ℕ) (hc : c < 3),
        t ≠ .startS v c → (barOfTag n es t).right = some (sRootIn v c) →
        ∃ (htR : BarTag.rootBar v c (!rVal v c) ∈ tags),
          dirT (.rootBar v c (!rVal v c)) htR = dirT t ht ∧
          startT (.rootBar v c (!rVal v c)) htR = startT t ht + (barOfTag n es t).len := by
      intro t ht c hc hne hright
      obtain ⟨t', ht', hst, hdir, hl, hpos⟩ := ht_link t ht (sRootIn v c) hright
      obtain ⟨b, rfl⟩ := left_rootIn hl
      have hbne : b ≠ rVal v c := fun heq =>
        hne (ht_inj hst (heq ▸ (hsink_spec v c hv hc).1))
      have hbeq : b = !rVal v c := Bool.eq_not_of_ne hbne
      subst hbeq
      exact ⟨ht', hdir, hpos⟩
    have hstep_mid : ∀ (c : ℕ) (hc : c < 3) (htR : BarTag.rootBar v c (!rVal v c) ∈ tags)
        (tgt : BarTag),
        (c = 0 ∧ tgt = .midRS1 v ∨ c = 1 ∧ tgt = .midRS2 v ∨ c = 2 ∧ tgt = .rightRS v) →
        ∃ (htT : tgt ∈ tags),
          dirT tgt htT = dirT (.rootBar v c (!rVal v c)) htR ∧
          startT tgt htT = startT (.rootBar v c (!rVal v c)) htR +
            (barOfTag n es (.rootBar v c (!rVal v c))).len := by
      intro c hc htR tgt htgt
      obtain ⟨t', ht', hst, hdir, hl, hpos⟩ :=
        ht_link (.rootBar v c (!rVal v c)) htR (sRootOut v c) (by cases rVal v c <;> rfl)
      have hneS : t' ≠ .stepS v c 0 := fun heq => by
        have h1 := ht_inj (heq ▸ hst) (hsink_spec v c hv hc).2.1
        exact Bool.not_ne_self _ (BarTag.rootBar.inj h1).2.2
      have heq : t' = tgt := by
        rcases left_rootOut hl with h0 | ⟨hc0, rfl⟩ | ⟨hc1, rfl⟩ | ⟨hc2, rfl⟩
        · exact absurd h0 hneS
        · rcases htgt with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | omega
        · rcases htgt with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | omega
        · rcases htgt with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | omega
      subst heq
      exact ⟨ht', hdir, hpos⟩
    obtain ⟨htR0, hd0, hp0⟩ := hstep_root (.leftRS v) hlRS 0 (by omega) (fun h => by cases h) rfl
    obtain ⟨htM1, hdM1, hpM1⟩ := hstep_mid 0 (by omega) htR0 (.midRS1 v) (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨htR1, hd1, hp1⟩ := hstep_root (.midRS1 v) htM1 1 (by omega) (fun h => by cases h) rfl
    obtain ⟨htM2, hdM2, hpM2⟩ :=
      hstep_mid 1 (by omega) htR1 (.midRS2 v) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨htR2, hd2, hp2⟩ := hstep_root (.midRS2 v) htM2 2 (by omega) (fun h => by cases h) rfl
    obtain ⟨htRR, hdRR, hpRR⟩ :=
      hstep_mid 2 (by omega) htR2 (.rightRS v) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hgt : H < startT (.rightRS v) htRR + (barOfTag n es (.rightRS v)).len := by
      rw [hpRR, hp2, hpM2, hp1, hpM1, hp0]
      have hM1 : (barOfTag n es (.midRS1 v)).len = D := rfl
      have hM2 : (barOfTag n es (.midRS2 v)).len = D := rfl
      have hRR : (barOfTag n es (.rightRS v)).len = D := rfl
      rw [hM1, hM2, hRR]; omega
    have hbRR := ht_bound (.rightRS v) htRR
    rw [ht_horiz (.rightRS v) htRR hgt, hpRR, hp2, hpM2, hp1, hpM1, hp0] at hbRR
    by_contra hall
    push Not at hall
    obtain ⟨h0, h1, h2⟩ := hall
    have hr0 : rVal v 0 = false := Bool.eq_false_iff.2 h0
    have hr1 : rVal v 1 = false := Bool.eq_false_iff.2 h1
    have hr2 : rVal v 2 = false := Bool.eq_false_iff.2 h2
    simp only [hr0, hr1, hr2, Bool.not_false, barOfTag, W, paramW, paramK, m] at hbRR
    omega
  -- Define coloring `col v` from `rVal v`.
  let col : ℕ → Fin 3 := fun v =>
    if rVal v 0 then 0 else if rVal v 1 then 1 else 2
  have hcol_true : ∀ v < n, rVal v (col v).val = true := by
    intro v hv
    rcases hex_color v hv with h0 | h1 | h2
    · simp [col, h0]
    · by_cases h0 : rVal v 0 = true
      · simp [col, h0]
      · simp [col, h0, h1]
    · by_cases h0 : rVal v 0 = true
      · simp [col, h0]
      · by_cases h1 : rVal v 1 = true
        · simp [col, h0, h1]
        · simp [col, h0, h1, h2]
  -- Step 3: Analyze `Edge(j, c)` to prove `ColProper col es`.
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  have hjuw : (es.getD j (0, 0)) = es[j] := List.getD_eq_getElem _ _ hj
  have heb := hb es[j] (List.getElem_mem hj)
  obtain ⟨hu, hw, hne⟩ := heb
  intro hceq
  set c := (col es[j].1).val
  have hc : c < 3 := (col es[j].1).isLt
  have hcu : cbVal es[j].1 c j = false :=
    (hsink_spec es[j].1 c hu hc).2.2.2.2 (hcol_true es[j].1 hu) j (by omega)
  have hcw : cbVal es[j].2 c j = false := by
    have h1 : (col es[j].2).val = c := congrArg Fin.val hceq.symm
    exact (hsink_spec es[j].2 c hw hc).2.2.2.2 (h1 ▸ hcol_true es[j].2 hw) j (by omega)
  have hlE : BarTag.leftE j c ∈ tags := by rw [← htags_eq, mem_allTags_iff]; exact ⟨hj, hc⟩
  obtain ⟨tU, htU, hstU, hdU, hlU, hpU⟩ :=
    ht_link (.leftE j c) hlE (sCIn es[j].1 c j) (by dsimp only [barOfTag]; rw [hjuw])
  obtain ⟨bu, rfl⟩ := left_cIn hlU
  have hbu : bu = !cbVal es[j].1 c j := Bool.eq_not_of_ne fun heq => by
    have := ht_inj hstU (heq ▸ (hsink_spec es[j].1 c hu hc).2.2.1 j (by omega))
    cases this
  obtain ⟨tME, htME, hstME, hdME, hlME, hpME⟩ :=
    ht_link (.cBar es[j].1 c j bu) htU (sCOut es[j].1 c j) (by cases bu <;> rfl)
  have htME_eq : tME = .midE j c := by
    rcases left_cOut (htags_eq.symm ▸ htME) hlME with
        rfl | ⟨hje, rfl⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, hv2⟩ | hnot⟩
    · exfalso
      have h1 := ht_inj hstME ((hsink_spec es[j].1 c hu hc).2.2.2.1 j hj)
      rw [hbu] at h1
      exact Bool.not_ne_self _ (BarTag.cBar.inj h1).2.2.2
    · omega
    · rfl
    · rw [hjuw] at hv2; exact absurd hv2 hne
    · rw [hjuw] at hnot; exact absurd rfl (hnot hj).1
  subst htME_eq
  obtain ⟨tW, htW, hstW, hdW, hlW, hpW⟩ :=
    ht_link (.midE j c) htME (sCIn es[j].2 c j) (by dsimp only [barOfTag]; rw [hjuw])
  obtain ⟨bw, rfl⟩ := left_cIn hlW
  have hbw : bw = !cbVal es[j].2 c j := Bool.eq_not_of_ne fun heq => by
    have := ht_inj hstW (heq ▸ (hsink_spec es[j].2 c hw hc).2.2.1 j (by omega))
    cases this
  obtain ⟨tPS, htPS, hstPS, hdPS, hlPS, hpPS⟩ :=
    ht_link (.cBar es[j].2 c j bw) htW (sCOut es[j].2 c j) (by cases bw <;> rfl)
  have htPS_eq : tPS = .preSlack j c := by
    rcases left_cOut (htags_eq.symm ▸ htPS) hlPS with
        rfl | ⟨hje, rfl⟩ | ⟨_, ⟨rfl, hv1⟩ | ⟨rfl, _⟩ | hnot⟩
    · exfalso
      have h1 := ht_inj hstPS ((hsink_spec es[j].2 c hw hc).2.2.2.1 j hj)
      rw [hbw] at h1
      exact Bool.not_ne_self _ (BarTag.cBar.inj h1).2.2.2
    · omega
    · rw [hjuw] at hv1; exact absurd hv1.symm hne
    · rfl
    · rw [hjuw] at hnot; exact absurd rfl (hnot hj).2
  subst htPS_eq
  obtain ⟨tSl, htSl, _, _, hlSl, hpSl⟩ :=
    ht_link (.preSlack j c) htPS (sSlack j) rfl
  obtain ⟨k, rfl⟩ := left_slack hlSl
  have hgt : H < startT (.slack j k) htSl + (barOfTag n es (.slack j k)).len := by
    rw [hpSl, hpPS, hpW, hpME, hpU]
    have h1 : (barOfTag n es (.midE j c)).len = D := rfl
    have h2 : (barOfTag n es (.preSlack j c)).len = 2 * D := rfl
    rw [h1, h2]; omega
  have hbSl := ht_bound (.slack j k) htSl
  rw [ht_horiz (.slack j k) htSl hgt, hpSl, hpPS, hpW, hpME, hpU] at hbSl
  have hbuT : bu = true := by rw [hbu, hcu]; rfl
  have hbwT : bw = true := by rw [hbw, hcw]; rfl
  rw [hbuT, hbwT] at hbSl
  simp only [barOfTag, W, paramW, m] at hbSl
  split_ifs at hbSl <;> omega

public theorem buildJigsaw_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    JigsawPuzzleFeasible (buildJigsaw n es) ↔ ∃ col : ℕ → Fin 3, ColProper col es :=
  ⟨sound_buildJigsaw hb, fun ⟨col, hcol⟩ => complete_buildJigsaw hb col hcol⟩


end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle.Internal
