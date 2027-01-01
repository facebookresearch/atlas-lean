/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxShape
import Mathlib.Tactic.FinCases

/-!
# Fitting two equal turns

A long middle segment becomes one side of the central rectangle,
and its translate one unit away becomes the opposite side. Both
leads approach the row of rectangles from below in local coordinates.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

namespace Axes

private def rowSite (l : ℤ) : Fin 8 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (l, 0)
  | 2 => (l, 1)
  | 3 => (0, 1)
  | 4 => (-1, 0)
  | 5 => (-1, 1)
  | 6 => (l + 1, 0)
  | 7 => (l + 1, 1)

private def rowMark (e : Link) (r l s x y : ℤ) : Sym2 Label :=
  let u := baseLabel e.1
  let v := baseLabel (tip e)
  let a := post e
  if y < 0 then
    if x = 0 then if y = -r then s(u, u) else s(u, a 0)
    else if y = -s then s(v, v) else s(v, a 1)
  else if 0 < x ∧ x < l then if y = 0 then s(a 0, a 1) else s(a 3, a 2)
  else
    let i : Fin 8 :=
      if x < 0 then (if y = 0 then 4 else 5)
      else if x = 0 then (if y = 0 then 0 else 3)
      else if x = l then (if y = 0 then 1 else 2)
      else if y = 0 then 6 else 7
    s(a i, a i)

/-- Place the weight-two device between `(0,-r)` and `(l,-s)` for
`r,l,s ≥ 3`. The region must contain rows zero and one from abscissa
`-1` to `l + 1` inclusive and both open vertical leads. -/
theorem hairpin (F : Axes) (e : Link) {T : Set (ℤ × ℤ)}
    (r l s : ℤ) (hr : 3 ≤ r) (hl : 3 ≤ l) (hs : 3 ≤ s)
    (box : ∀ x y : ℤ, -1 ≤ x → x ≤ l + 1 → 0 ≤ y → y ≤ 1 → F.point x y ∈ T)
    (vin : ∀ y, -r < y → y < 0 → F.point 0 y ∈ T)
    (out : ∀ y, -s < y → y < 0 → F.point l y ∈ T) :
    ∃ p, Patch e 2 (F.point 0 (-r)) (F.point l (-s)) T p := by
  let p := F.paint e (0, -r) (l, -s) (rowSite l) (rowMark e r l s)
  have left : p.atSite (baseLabel e.1) = F.point 0 (-r) := by simp [p, paint, baseLabel]
  have right : p.atSite (baseLabel (tip e)) = F.point l (-s) := by
    simp [p, paint, baseLabel, LinkMark.tip_ne]
  have hp : 0 < l := by omega
  have hu : p.Pin (baseLabel e.1) := by
    rw [Plot.Pin, left]
    simp [p, paint, read_point, rowMark, show 0 < r by omega]
  have hv : p.Pin (baseLabel (tip e)) := by
    rw [Plot.Pin, right]
    simp [p, paint, read_point, rowMark, show 0 < s by omega, hp.ne']
  have ha (i) : p.Pin (post e i) := by
    fin_cases i <;> simp [Plot.Pin, p, paint, post, rowSite, read_point, rowMark, hp.ne',
      hp.not_gt, show ¬l + 1 < 0 by omega, show l + 1 ≠ 0 by omega]
  refine ⟨p, left, right, ?_, ?_⟩
  · intro _ i
    fin_cases i <;> simp only [p, paint, post, rowSite] <;> apply box <;> omega
  simp only [pieces, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
    List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨⟨vertical left (t := 0) rfl hu (ha 0) (by omega) ?_,
    horizontal (F := F) (x := 0) (y := 0) (t := l) rfl rfl (ha 0) (ha 1) hp ?_,
    vertical (F := F) (x := 0) (y := 0) (t := 1) rfl rfl (ha 0) (ha 3) (by decide) ?_,
    vertical (F := F) (x := l) (y := 0) (t := 1) rfl rfl (ha 1) (ha 2) (by decide) ?_,
    horizontal (F := F) (x := 0) (y := 1) (t := l) rfl rfl (ha 3) (ha 2) hp ?_,
    (horizontal (F := F) (x := -1) (y := 0) (t := 0) rfl rfl (ha 4) (ha 0) (by decide) ?_).rev,
    vertical (F := F) (x := -1) (y := 0) (t := 1) rfl rfl (ha 4) (ha 5) (by decide) ?_,
    (horizontal (F := F) (x := -1) (y := 1) (t := 0) rfl rfl (ha 5) (ha 3) (by decide) ?_).rev⟩,
    horizontal (F := F) (x := l) (y := 0) (t := l + 1) rfl rfl (ha 1) (ha 6) (by omega) ?_,
    vertical (F := F) (x := l + 1) (y := 0) (t := 1) rfl rfl (ha 6) (ha 7) (by decide) ?_,
    horizontal (F := F) (x := l) (y := 1) (t := l + 1) rfl rfl (ha 2) (ha 7) (by omega) ?_,
    (vertical right (t := 0) rfl hv (ha 1) (by omega) ?_).rev⟩
  all_goals intro x hx hx'; try omega
  · exact ⟨by simp [p, paint, read_point, rowMark, hx', hx.ne'], vin x hx hx'⟩
  · exact ⟨by simp [p, paint, read_point, rowMark, hx, hx'], box _ _ (by omega)
      (by omega) le_rfl (by decide)⟩
  · exact ⟨by simp [p, paint, read_point, rowMark, hx, hx'], box _ _ (by omega)
      (by omega) (by decide) le_rfl⟩
  · exact ⟨by simp [p, paint, read_point, rowMark, hx', hx.ne', hp.ne'], out x hx hx'⟩

end Axes

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
