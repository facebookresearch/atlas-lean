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
# Fitting a single bend

Use the first axis for the exit and the second for the approach.
The eight private sites occupy a three-by-three neighborhood of
the bend. Only the two leads can have interior lattice sites.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

namespace Axes

private def elbowSite : Fin 8 → ℤ × ℤ
  | 0 => (0, -1)
  | 1 => (1, -1)
  | 2 => (1, 0)
  | 3 => (0, 0)
  | 4 => (-1, -1)
  | 5 => (-1, 0)
  | 6 => (1, 1)
  | 7 => (0, 1)

private def elbowMark (e : Link) (r s x y : ℤ) : Sym2 Label :=
  let u := baseLabel e.1
  let v := baseLabel (tip e)
  let a := post e
  if y < -1 then if y = -r then s(u, u) else s(u, a 0)
  else if 1 < x then if x = s then s(v, v) else s(a 2, v)
  else
    let i : Fin 8 :=
      if y < 0 then (if x < 0 then 4 else if x = 0 then 0 else 1)
      else if y = 0 then (if x < 0 then 5 else if x = 0 then 3 else 2)
      else if x = 0 then 7 else 6
    s(a i, a i)

/-- Place the weight-one device between `(0,-r)` and `(s,0)` in the
frame for `r,s ≥ 3`. The region must contain the unit neighborhood
of the origin and the open segments of approach and departure. -/
theorem elbow (F : Axes) (e : Link) {T : Set (ℤ × ℤ)} (r s : ℤ) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (box : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → F.point x y ∈ T)
    (vin : ∀ y, -r < y → y < 0 → F.point 0 y ∈ T)
    (out : ∀ x, 0 < x → x < s → F.point x 0 ∈ T) :
    ∃ p, Patch e 1 (F.point 0 (-r)) (F.point s 0) T p := by
  let p := F.paint e (0, -r) (s, 0) elbowSite (elbowMark e r s)
  have left : p.atSite (baseLabel e.1) = F.point 0 (-r) := by simp [p, paint, baseLabel]
  have right : p.atSite (baseLabel (tip e)) = F.point s 0 := by
    simp [p, paint, baseLabel, LinkMark.tip_ne]
  have hu : p.Pin (baseLabel e.1) := by
    rw [Plot.Pin, left]
    simp [p, paint, read_point, elbowMark, show -r < -1 by omega]
  have hv : p.Pin (baseLabel (tip e)) := by
    rw [Plot.Pin, right]
    simp [p, paint, read_point, elbowMark, show 1 < s by omega]
  have ha (i) : p.Pin (post e i) := by
    fin_cases i <;> simp [Plot.Pin, p, paint, post, elbowSite, read_point, elbowMark]
  refine ⟨p, left, right, ?_, ?_⟩
  · intro _ i
    fin_cases i <;> apply box <;> decide
  simp only [pieces, one_ne_zero, ↓reduceIte, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨vertical left (t := -1) rfl hu (ha 0) (by omega) ?_,
    horizontal (F := F) (x := 0) (y := -1) (t := 1) rfl rfl (ha 0) (ha 1) (by decide) ?_,
    vertical (F := F) (x := 0) (y := -1) (t := 0) rfl rfl (ha 0) (ha 3) (by decide) ?_,
    vertical (F := F) (x := 1) (y := -1) (t := 0) rfl rfl (ha 1) (ha 2) (by decide) ?_,
    horizontal (F := F) (x := 0) (y := 0) (t := 1) rfl rfl (ha 3) (ha 2) (by decide) ?_,
    (horizontal (F := F) (x := -1) (y := -1) (t := 0) rfl rfl (ha 4) (ha 0) (by decide) ?_).rev,
    vertical (F := F) (x := -1) (y := -1) (t := 0) rfl rfl (ha 4) (ha 5) (by decide) ?_,
    (horizontal (F := F) (x := -1) (y := 0) (t := 0) rfl rfl (ha 5) (ha 3) (by decide) ?_).rev⟩,
    vertical (F := F) (x := 1) (y := 0) (t := 1) rfl rfl (ha 2) (ha 6) (by decide) ?_,
    (horizontal (F := F) (x := 0) (y := 1) (t := 1) rfl rfl (ha 7) (ha 6) (by decide) ?_).rev,
    vertical (F := F) (x := 0) (y := 0) (t := 1) rfl rfl (ha 3) (ha 7) (by decide) ?_,
    horizontal (F := F) (x := 1) (y := 0) rfl right (ha 2) hv (by omega) ?_⟩
  · intro y hy hy'
    exact ⟨by simp [p, paint, read_point, elbowMark, hy', hy.ne'], vin y hy (by omega)⟩
  all_goals intro x hx hx'; try omega
  exact ⟨by simp [p, paint, read_point, elbowMark, hx, hx'.ne], out x (by omega) hx'⟩

end Axes

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
