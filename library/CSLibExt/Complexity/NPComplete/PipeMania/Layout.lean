/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Wires
public import CSLibExt.Complexity.NPComplete.PipeManiaDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import CSLibExt.Complexity.NPComplete.PipeManiaMemNP
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# A board for the four-port switches

Each switch occupies columns `40i` through `40i + 36`, in rows 0 through 16. From row 16
onwards, each pair of wired ports has its own horizontal level and two vertical legs.
The first wire is cut into a source leg and a terminal leg, with no horizontal segment.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Pair := ℕ × ℕ
private abbrev Link := Pair × Pair
private abbrev Family := List (List ℕ)

/-- Input column of a port. Its paired output is four columns to the right. -/
def column (p : ℕ × ℕ) : ℕ := 40 * p.1 + 4 + 8 * p.2

/-- The vertical distance between successive wire levels. -/
def pitch (n : ℕ) : ℕ := 200 * n + 5

/-- Number of rows above the switches, counting the row containing the source. -/
def height (n : ℕ) : ℕ := (4 * n + 1) * pitch n

/-- Vertical length of either leg at an output port, with the cut wire extending to the top. -/
def rise (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p = (0, 0) then height n else (4 * p.1 + p.2 + 1) * pitch n

/-- Number of edges across both legs and the horizontal part, if present. -/
def cost (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  let a := column e.1 + 4
  let b := column e.2
  2 * rise n e.1 + if e.1 = (0, 0) then 0 else a - b + (b - a)

/-- Test for the two vertical legs and, except on the cut wire, the horizontal segment. -/
def onWire (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) (v : ℕ × ℕ) : Bool :=
  let a := column e.1 + 4
  let b := column e.2
  let h := 16 + rise n e.1
  (decide (16 ≤ v.1) && decide (v.1 ≤ h) && (decide (v.2 = a) || decide (v.2 = b))) ||
    (decide (e.1 ≠ (0, 0)) && decide (v.1 = h) &&
      ((decide (a ≤ v.2) && decide (v.2 ≤ b)) || (decide (b ≤ v.2) && decide (v.2 ≤ a))))

/-- Test for the U-shaped gap of a port, the adjacent short gaps, and the outer return. -/
def onRing (p v : ℕ × ℕ) : Bool :=
  let x := column p
  let b := 40 * p.1
  (decide (4 ≤ v.1) && decide (v.1 ≤ 16) && (decide (v.2 = x) || decide (v.2 = x + 4))) ||
    (decide (v.1 = 4) && decide (x ≤ v.2) && decide (v.2 ≤ x + 4)) ||
    (decide (v.1 = 16) &&
      ((decide (x - 4 ≤ v.2) && decide (v.2 ≤ x)) ||
        (decide (x + 4 ≤ v.2) && decide (v.2 ≤ x + 8)))) ||
    (decide (v.1 ≤ 16) && (decide (v.2 = b) || decide (v.2 = b + 36))) ||
    (decide (v.1 = 0) && decide (b ≤ v.2) && decide (v.2 ≤ b + 36))

/-- The cell lies on a ring or on one of the wires. -/
def openAt (c : List (List ℕ)) (v : ℕ × ℕ) : Bool :=
  (wiring c).any fun e => onWire c.length e v || onRing e.1 v

/-- The board with all sites outside the wire and ring segments marked as obstacles. The source
is at the end of the cut leg of the first input reached by the wiring. The target counts the
wire edges and allows 112 ring edges per triple, less 24 per selected triple. -/
def board (q : ℕ) (c : List (List ℕ)) : PipeManiaInstance :=
  let w := wiring c
  let n := c.length
  let cells := (List.range (height n + 17)).map fun r =>
    (List.range (40 * n)).map fun u => !openAt c (r, u)
  (cells, (height n + 16, column (w.getD 0 ((0, 0), (0, 0))).2, 0),
    (w.map (cost n)).sum + 112 * n - 24 * q)

variable {c : List (List ℕ)} {q : ℕ}

/-- Link indexed by its output port. -/
def link (c : List (List ℕ)) (p : Port c) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (address (c := c) p, address (c := c) (wire c p))

/-- The target as a sum over the finite set of port indices. -/
theorem target_board : target (board q c) =
    (∑ p : Port c, cost c.length (link c p)) + 112 * c.length - 24 * q := by
  have he : (outputs c).toFinset = Finset.univ := by
    ext ⟨a, b⟩
    simp [outputs, List.mem_finRange]
  have hn : (outputs c).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  rw [← he, List.sum_toFinset _ hn]
  simp only [board, target, wiring, List.map_map, Function.comp_def, link]

private theorem dimensions : rows (board q c) = height c.length + 17 ∧
    cols (board q c) = 40 * c.length ∧ ∀ r ∈ (board q c).1, r.length = 40 * c.length := by
  refine ⟨by simp [rows, board], ?_, ?_⟩
  · simp [cols, board, List.headD_eq_head?_getD, List.head?_range]
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp

/-- A free tile is exactly an in-bounds point of a wire or a ring. -/
theorem free_iff (v : ℕ × ℕ) : IsFree (board q c) v ↔
    v.1 < height c.length + 17 ∧ v.2 < 40 * c.length ∧
      ∃ p : Port c, onWire c.length (link c p) v = true ∨ onRing (address (c := c) p) v = true := by
  obtain ⟨hr, hc, _⟩ := dimensions (q := q) (c := c)
  rw [IsFree, hr, hc]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  have out (p : Port c) : p ∈ outputs c := by
    obtain ⟨a, b⟩ := p
    simp [outputs, List.mem_finRange]
  have ha' : v.1 < (board q c).1.length := by change v.1 < rows _; rwa [hr]
  rw [List.getD_eq_getElem _ _ ha']
  simp [board, List.getD_eq_getElem?_getD, hb, openAt, wiring, List.any_eq_true, out, link]

/-- For a nonempty family the source is directly above the wired input of output `(0, 0)`. -/
theorem source_board (hn : 0 < c.length) :
    source (board q c) = (height c.length + 16, column (link c (⟨0, hn⟩, 0)).2) := by
  have e : (outputs c).getD 0 (⟨0, hn⟩, 0) = (⟨0, hn⟩, 0) := by
    have hl : 0 < (List.finRange c.length).length := by simpa using hn
    have hd := List.getElem_finRange hl
    cases h : List.finRange c.length with
    | nil => rw [h] at hl; simp at hl
    | cons x l =>
      have hx : x = ⟨0, hn⟩ := by
        have ex : (List.finRange c.length)[0] = x := by simp [h]
        rw [ex] at hd
        exact hd
      rw [outputs, h, hx]
      rfl
  have hl : 0 < (outputs c).length := List.length_pos_of_mem
    (show (⟨0, hn⟩, (0 : Fin 4)) ∈ outputs c by simp [outputs, List.mem_finRange])
  rw [List.getD_eq_getElem _ _ hl] at e
  have hw : 0 < (wiring c).length := by simpa only [wiring, List.length_map] using hl
  have e' : (wiring c)[0] = link c (⟨0, hn⟩, 0) := by
    simp only [wiring, List.getElem_map, e, link]
  change (height c.length + 16, column ((wiring c).getD 0 _).2) = _
  rw [List.getD_eq_getElem _ _ hw, e']

/-- With a nonempty family of triples, the board is rectangular and its source is free. -/
theorem wellFormed_board (hn : 0 < c.length) : WellFormed (board q c) := by
  obtain ⟨hr, hc, hrw⟩ := dimensions (q := q) (c := c)
  refine ⟨by omega, by omega, fun r h => (hrw r h).trans hc.symm, ?_, by change 0 < 4; decide⟩
  let p : Port c := (⟨0, hn⟩, 0)
  rw [source_board hn, free_iff]
  refine ⟨by simp, ?_, p, Or.inl ?_⟩
  · change column (address (c := c) (wire c p)) < 40 * c.length
    unfold column address
    have := (wire c p).1.isLt
    have := (wire c p).2.isLt
    dsimp
    omega
  · change onWire _ (link c p) (_, column (link c p).2) = true
    have he : (link c p).1 = (0, 0) := rfl
    simp [onWire, he, rise, Nat.add_comm]

/-! ## Polynomial-time construction -/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem sum_raw : PolyRaw (fun l : List ℕ => l.sum) := by
  have hadd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.fst.natAdd .snd
  have hb (a : ℕ) (l : List ℕ) : (bitEncode (l.foldl (· + ·) a)).length ≤
      Polynomial.X.eval (bitEncode (a, l)).length := by
    have h := Partition.sum_encoding_length_le (a :: l)
    rw [List.sum_eq_foldl, List.foldl_cons, zero_add] at h
    rw [Polynomial.eval_X]
    exact h
  apply (((PolyRaw.const 0).pair PolyRaw.id).comp (hadd.foldl Polynomial.X hb)).congr
  exact fun _ => List.sum_eq_foldl.symm

/-- Searching a raw polynomial-time list with a raw polynomial-time predicate, which also
has access to the original input, takes polynomial time. -/
theorem any_raw {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).any (f a) := by
  have hits := hl.listFlatMap (f := fun a b => if f a b then [true] else [])
    (hf.ite (.const [true]) .nil)
  apply (((PolyRaw.const 0).pair (hits.comp .length)).comp .natLt).congr
  intro a
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.length_pos_iff_ne_nil,
    Ne, List.flatMap_eq_nil_iff]
  simp

private theorem eq {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a = y a) := (hx.pair hy).comp .natEq

private theorem le {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a ≤ y a) := by
  apply ((hx.pair (hy.natAdd (.const 1))).comp .natLt).congr
  intro a
  simp

private theorem isCut {p : α → Pair} (hp : PolyRaw p) :
    PolyRaw fun a => decide (p a = (0, 0)) := by
  apply (PolyRaw.boolOp Bool.and (eq (hp.comp .fst) (.const 0))
    (eq (hp.comp .snd) (.const 0))).congr
  intro a
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem col {p : α → Pair} (hp : PolyRaw p) : PolyRaw (fun a => column (p a)) :=
  (((PolyRaw.const 40).natMul (hp.comp .fst)).natAdd (.const 4)).natAdd
    ((PolyRaw.const 8).natMul (hp.comp .snd))

private theorem gap {n : α → ℕ} (hn : PolyRaw n) : PolyRaw fun a => pitch (n a) :=
  ((PolyRaw.const 200).natMul hn).natAdd (.const 5)

private theorem top {n : α → ℕ} (hn : PolyRaw n) : PolyRaw fun a => height (n a) :=
  (((PolyRaw.const 4).natMul hn).natAdd (.const 1)).natMul (gap hn)

private theorem level {n : α → ℕ} {p : α → Pair} (hn : PolyRaw n) (hp : PolyRaw p) :
    PolyRaw fun a => rise (n a) (p a) := by
  have k := ((PolyRaw.const 4).natMul (hp.comp .fst)).natAdd (hp.comp .snd)
  apply ((isCut hp).ite (top hn) ((k.natAdd (.const 1)).natMul (gap hn))).congr
  intro a
  simp [rise]

private theorem cost_raw {n : α → ℕ} {e : α → Link} (hn : PolyRaw n) (he : PolyRaw e) :
    PolyRaw fun a => cost (n a) (e a) := by
  have p := he.comp .fst
  have x := (col p).natAdd (.const 4)
  have y := col (he.comp .snd)
  have d := (x.natSub y).natAdd (y.natSub x)
  apply (((PolyRaw.const 2).natMul (level hn p)).natAdd ((isCut p).ite (.const 0) d)).congr
  intro a
  simp [cost]

local infixl:35 " &&ₚ " => PolyRaw.boolOp Bool.and
local infixl:30 " ||ₚ " => PolyRaw.boolOp Bool.or

private theorem wire_raw {n : α → ℕ} {e : α → Link} {v : α → Pair}
    (hn : PolyRaw n) (he : PolyRaw e) (hv : PolyRaw v) :
    PolyRaw fun a => onWire (n a) (e a) (v a) := by
  have p := he.comp .fst
  have x := (col p).natAdd (.const 4)
  have y := col (he.comp .snd)
  have h := (PolyRaw.const 16).natAdd (level hn p)
  have r := hv.comp .fst
  have k := hv.comp .snd
  have nc : PolyRaw fun a => decide ((e a).1 ≠ (0, 0)) := by
    apply ((isCut p).ite (.const false) (.const true)).congr
    intro a
    simp
  exact (le (.const 16) r &&ₚ le r h &&ₚ (eq k x ||ₚ eq k y)) ||ₚ
    (nc &&ₚ eq r h &&ₚ ((le x k &&ₚ le k y) ||ₚ (le y k &&ₚ le k x)))

private theorem ring_raw {p v : α → Pair} (hp : PolyRaw p) (hv : PolyRaw v) :
    PolyRaw fun a => onRing (p a) (v a) := by
  have x := col hp
  have y := x.natAdd (.const 4)
  have b := (PolyRaw.const 40).natMul (hp.comp .fst)
  have d := b.natAdd (.const 36)
  have r := hv.comp .fst
  have k := hv.comp .snd
  exact (le (.const 4) r &&ₚ le r (.const 16) &&ₚ (eq k x ||ₚ eq k y)) ||ₚ
    (eq r (.const 4) &&ₚ le x k &&ₚ le k y) ||ₚ
    (eq r (.const 16) &&ₚ ((le (x.natSub (.const 4)) k &&ₚ le k x) ||ₚ
      (le y k &&ₚ le k (x.natAdd (.const 8))))) ||ₚ
    (le r (.const 16) &&ₚ (eq k b ||ₚ eq k d)) ||ₚ
    (eq r (.const 0) &&ₚ le b k &&ₚ le k d)

private theorem raw_open {c : α → Family} {v : α → Pair} (hc : PolyRaw c) (hv : PolyRaw v) :
    PolyRaw fun a => openAt (c a) (v a) := by
  unfold openAt
  refine any_raw (hc.comp polyRaw_wiring) ?_
  have p := (PolyRaw.fst (β := Link)).comp hv
  exact wire_raw ((PolyRaw.fst.comp hc).comp .length) .snd p ||ₚ ring_raw .snd_fst p

private theorem cells_raw : PolyRaw fun c : Family =>
    (List.range (height c.length + 17)).map fun r =>
      (List.range (40 * c.length)).map fun k => !openAt c (r, k) := by
  have n := PolyRaw.length (α := List ℕ)
  have rows := ((top n).natAdd (.const 17)).range
    ((Polynomial.C 4 * Polynomial.X + 1) * (Polynomial.C 200 * Polynomial.X + Polynomial.C 5)
      + Polynomial.C 17) (by
        intro c
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one, height, pitch]
        have := PolyRaw.length_le_encode_list c
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _)
  have cols := ((PolyRaw.const 40).natMul n).range (Polynomial.C 40 * Polynomial.X) (by
    intro c
    simpa using Nat.mul_le_mul_left 40 (PolyRaw.length_le_encode_list c))
  refine PolyRaw.listMap rows (PolyRaw.listMap (PolyRaw.fst.comp cols) ?_)
  have p := PolyRaw.fst (α := Family × ℕ) (β := ℕ)
  have t := raw_open (p.comp .fst) ((p.comp .snd).pair .snd)
  apply (t.ite (.const false) (.const true)).congr
  intro a
  simp

/-- Computing the entire board, directed source, and binary target is raw polynomial-time in
the encoded pair of `q` and the list of triples. -/
theorem polyRaw_board : PolyRaw fun i : ℕ × List (List ℕ) => board i.1 i.2 := by
  have c := PolyRaw.snd (α := ℕ) (β := Family)
  have n := c.comp .length
  have w := c.comp polyRaw_wiring
  have first := polyRaw_getD w (.const 0) ((0, 0), (0, 0))
  have src := ((top n).natAdd (.const 16)).pair ((col (first.comp .snd)).pair (.const 0))
  have W := w.listMap (f := fun i e => cost i.2.length e)
    (cost_raw (PolyRaw.fst.comp n) .snd)
  have lim := ((W.comp sum_raw).natAdd ((PolyRaw.const 112).natMul n)).natSub
    ((PolyRaw.const 24).natMul (PolyRaw.fst (β := Family)))
  exact (c.comp cells_raw).pair (src.pair lim)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
