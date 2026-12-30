/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Board

/-!
# The board as a list of labelled tiles

Every tile carries the name of the piece it belongs to. A state of the play is the set `P` of the
pieces still present, and its board is obtained from the two full columns of labels by keeping the
present ones.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- The pieces: base tiles (`bl`, `br`, by row), the white input unit `z` with the first separator,
the reds `b` of the balancer, the stacks `st i`; for gadget `j` the lower gate runs `gl`, `gr`,
the whites `c`, the alternating reds `d`, the upper gate tiles `ul`, `ur`, and the separator `s`.
-/
inductive Pc where
  | bl (r : ℕ) | br (r : ℕ) | z | b | st (i : ℕ) | gl (j : ℕ) | gr (j : ℕ) | c (j : ℕ) | d (j : ℕ)
  | ul (j : ℕ) | ur (j : ℕ) | s (j : ℕ)
  deriving DecidableEq

/- The color of a piece. -/
def Pc.col : Pc → ℕ
  | .bl r => if r % 2 = 0 then 0 else 1
  | .br r => if r % 2 = 0 then 1 else 0
  | .z => 0 | .b => 1 | .st _ => 1 | .gl _ => 1 | .gr _ => 1 | .c _ => 0 | .d _ => 1
  | .ul _ => 1 | .ur _ => 1 | .s _ => 0

/- An alternating list. -/
def altG {α : Type} (x y : α) (h : ℕ) : List α :=
  (List.range h).map fun r => if r % 2 = 0 then x else y

theorem altG_map {α : Type} (f : α → ℕ) (x y : α) (h : ℕ) :
    (altG x y h).map f = alt (f x) (f y) h := by
  simp only [altG, alt, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem altG_length {α : Type} (x y : α) (h : ℕ) : (altG x y h).length = h := by simp [altG]

theorem altG_getElem? {α : Type} {x y : α} {h r : ℕ} (hr : r < h) :
    (altG x y h)[r]? = some (if r % 2 = 0 then x else y) := by
  simp [altG, hr]

/- The gadget a piece belongs to, plus one; `0` for the base and the input. -/
def Pc.idx : Pc → ℕ
  | .bl _ => 0 | .br _ => 0 | .z => 0 | .b => 0 | .st _ => 0 | .gl j => j + 1 | .gr j => j + 1
  | .c j => j + 1 | .d j => j + 1 | .ul j => j + 1 | .ur j => j + 1 | .s j => j + 1

/- The shape of one column: what lies below the first gadget, the names of its lower and upper gate
tiles, and its run lengths. -/
structure Spec where
  base : List Pc
  G : ℕ → Pc
  U : ℕ → Pc
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ → ℕ

namespace Spec

variable (C : Spec)

/- The whites of a gadget with the alternating reds. -/
def mid (j : ℕ) : List Pc :=
  List.replicate C.k1 (.c j) ++ altG (.d j) (.c j) (2 * C.k2 + 1) ++ List.replicate C.k3 (.c j)

/- Gadget `j` and its separator. -/
def gad (j : ℕ) : List Pc :=
  List.replicate C.k0 (C.G j) ++ C.mid j ++ [C.U j] ++ List.replicate (C.k4 j) (.s j)

/- The labels below gadget `j`. -/
def up (j : ℕ) : List Pc := C.base ++ (List.range j).flatMap C.gad

end Spec

section Columns

variable (a : List ℕ) (T m : ℕ)

/- The input region, left column. -/
def inL : List Pc :=
  altG .z .b (8 * a.sum) ++ List.replicate (4 * a.sum + a.length + margin a.sum m + 2) .z

/- The input region, right column. -/
def inR : List Pc :=
  List.replicate (8 * a.sum + 1) .z ++
    ((List.range a.length).flatMap fun i => List.replicate (4 * a.getD i 0) (.st i) ++ [.z]) ++
    List.replicate (4 * T + margin a.sum m + 1) .z

/- The left column. -/
def spL : Spec where
  base := (List.range (2 * m)).map .bl ++ inL a m
  G := .gl
  U := .ul
  k0 := m + 5
  k1 := margin a.sum m + 1
  k2 := margin a.sum m
  k3 := 4 * margin a.sum m + 2 * m + 6
  k4 j := 4 * ((j + 1) * T) + margin a.sum m + 1

/- The right column. -/
def spR : Spec where
  base := (List.range (2 * m)).map .br ++ inR a T m
  G := .gr
  U := .ur
  k0 := 3
  k1 := 4 * margin a.sum m + 2
  k2 := margin a.sum m + m + 2
  k3 := margin a.sum m + m + 3
  k4 j := 4 * (if j + 1 < m then (j + 2) * T else 0) + margin a.sum m + 1

/- The board of the state with the pieces `P`. -/
def bd (P : Pc → Bool) : Board :=
  [(((spL a T m).up m).filter P).map Pc.col, (((spR a T m).up m).filter P).map Pc.col]

end Columns

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

/- At the start every piece is present. -/
theorem board_eq_bd (a : List ℕ) (T m : ℕ) : board a T m = bd a T m fun _ => true := by
  have hbl : ((List.range (2 * m)).map Pc.bl).map Pc.col = alt 0 1 (2 * m) := by
    simp only [List.map_map, alt]; rfl
  have hbr : ((List.range (2 * m)).map Pc.br).map Pc.col = alt 1 0 (2 * m) := by
    simp only [List.map_map, alt]; rfl
  have hst : ((List.range a.length).flatMap fun i =>
      List.replicate (4 * a.getD i 0) (Pc.st i) ++ [.z]).map Pc.col =
      a.flatMap fun x => List.replicate (4 * x) 1 ++ [0] := by
    conv_rhs => rw [← map_getD_range a]
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    simp [Pc.col]
  have e1 : ((spL a T m).up m).map Pc.col = leftCol a T m := by
    unfold Spec.up spL inL leftCol
    rw [List.map_append, List.map_append, hbl, List.map_append, altG_map, List.map_flatMap]
    simp only [List.map_replicate, Pc.col, List.append_assoc]
    congr 3
    refine List.flatMap_congr fun j _ => ?_
    simp [Spec.gad, Spec.mid, gadgetLeft, altG_map, Pc.col]
  have e2 : ((spR a T m).up m).map Pc.col = rightCol a T m := by
    rw [show (spR a T m).up m = (List.range (2 * m)).map .br ++ inR a T m ++
      (List.range m).flatMap (spR a T m).gad from rfl]
    unfold inR rightCol
    rw [List.map_append, List.map_append, hbr, List.map_append, List.map_append, hst,
      List.map_flatMap]
    have hg : ((List.range m).flatMap fun j => ((spR a T m).gad j).map Pc.col) =
        (List.range m).flatMap fun j =>
          gadgetRight (if j + 1 < m then (j + 2) * T else 0) (margin a.sum m) m :=
      List.flatMap_congr fun j _ => by
        have e : 2 * (margin a.sum m + m + 2) + 1 = 2 * margin a.sum m + 2 * m + 5 := by omega
        simp [Spec.gad, Spec.mid, spR, gadgetRight, altG_map, Pc.col, e]
    rw [hg, List.map_replicate, List.map_replicate, List.replicate_add]
    simp only [Pc.col, List.append_assoc, List.replicate_one]
  rw [board, bd, List.filter_true, List.filter_true, e1, e2]

/- Removing the rows of the pieces `x` with `g x = true` removes these pieces. -/
theorem keep_map {l : List Pc} {g : Pc → Bool} {G : ℕ → Bool}
    (h : ∀ r x, l[r]? = some x → G r = g x) :
    keep (l.map Pc.col) (fun r => !G r) = (l.filter fun x => !g x).map Pc.col := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hx : G l.length = g x := h _ _ (by simp)
    rw [List.map_append, List.map_singleton, keep_snoc, List.length_map, hx, List.filter_append,
      List.map_append, ih fun r y hy => h r y (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)]
    cases hg : g x <;> simp [hg]

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
