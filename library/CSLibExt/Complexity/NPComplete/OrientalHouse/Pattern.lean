/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Frames
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Station
import Mathlib.Tactic.FinCases

/-!
# Local tile patterns and the free border

The patch flags determine every occupied tile and its orientation. Each
patch contains the north lead, and no switch touches the border of its
tile. This leaves the unused parts of the border available to attach the
empty tiles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Block Connectors

/-- The local template, with `none` for a spacer. -/
def Location.Placed (l : Location) (v : Point) (T : Template) (mode : Option Bool) :=
  ((∃ g d, l.Arm v g d) ∧ T = Template.pick (l.present v) ∧ mode = some (!l.isGate v)) ∨
  (∃ b, l.Spacer v b ∧ T = ⟨.straight, if b then 0 else 1⟩ ∧ mode = none)

namespace Plan

variable (P : Plan)

theorem patch_face {i j v} (hi : i < P.rows) (hj : j < P.cols) (hv : Within v) (T s) :
    (P.flags i j).Placed v T s ↔
      ∃ u, P.tileOf u = offset i j + v ∧ P.form u = T ∧ P.mode u = s := by
  have node (g) (w : P.drawing.Station g) (e : w.val = offset i j + v) :
      (P.flags i j).Placed v (P.drawing.template (P.drawing.rep w)) (some (!g)) := by
    have here := (P.drawing.rep_spec w).1.trans e
    have eq := (P.drawing.rep_spec w).2
    obtain ⟨a, b⟩ := P.local_template hi hj hv _ here
    exact .inl ⟨⟨g, _, (P.arm_iff hi hj hv _ _).mpr ⟨_, here, eq, rfl⟩⟩, a.symm,
      congrArg (fun t => some (!t)) (b.trans eq).symm⟩
  constructor
  · rintro (⟨⟨g, d, hit⟩, rfl, rfl⟩ | ⟨b, live, rfl, rfl⟩)
    · obtain ⟨x, e, a, -⟩ := (P.arm_iff hi hj hv g d).mp hit
      let w : P.drawing.Station g := ⟨_, x, e, a⟩
      obtain ⟨p, q⟩ := P.local_template hi hj hv _ (P.drawing.rep_spec w).1
      exact ⟨.inl ⟨g, w⟩, rfl, p.symm, congrArg (fun t => some (!t))
        (q.trans (P.drawing.rep_spec w).2).symm⟩
    obtain ⟨a, k, lo, up, hit, rfl⟩ := (spacers P _ b).mp ((P.spacer_iff hi hj hv b).mp live)
    exact ⟨.inr ⟨a, ⟨k, lo, up⟩⟩, hit, by simp [form], rfl⟩
  rintro ⟨⟨g, w⟩ | ⟨a, k⟩, e, rfl, rfl⟩
  · exact node g w e
  refine .inr ⟨decide (dir P a = 0 ∨ dir P a = 2), ?_, by simp [form], rfl⟩
  exact (P.spacer_iff hi hj hv _).mpr ((spacers P _ _).mpr
    ⟨a, k.val, k.property.1, k.property.2, e, rfl⟩)

theorem anchor (i j) (hi : i < P.rows) (hj : j < P.cols) :
    offset i j + dilate (64, 0) ∈ Set.range P.tileOf := by
  let e : P.Edge := ⟨northLead.shift (origin i j), .inl ⟨i, j, hi, hj,
    List.mem_map.mpr ⟨northLead, north_mem _, rfl⟩⟩⟩
  let x := P.drawing.circuit.terminal (e, false)
  have site : P.drawing.site x = offset i j + dilate (64, 0) := by
    rw [show x = _ from rfl, Drawing.end_site]
    change dilate (northLead.shift (origin i j)).a = _
    simp [dilate, northLead, Run.shift, origin, offset, Prod.ext_iff]
    omega
  exact ⟨.inl ⟨_, ⟨_, x, site, rfl⟩⟩, rfl⟩

theorem margin (h) {p} (hp : Core.Inside (P.span h) p) :
    let t := (P.drawing.wheel h).origin + p
    (-260 : ℤ) < t.1 ∧ t.1 < 260 ∧ -260 < t.2 ∧ t.2 < 260 := by
  have bound (m) : ∀ w ∈ wheels m, -200 ≤ w.origin.1 ∧ w.origin.1 ≤ 200 ∧
      98 ≤ w.origin.2 ∧ w.origin.2 ≤ 210 := by
    cases m <;> decide +kernel
  have a := bound _ _ (P.drawing.wheel_mem h)
  have b := (P.span_bounds h).2
  simp only [Core.Inside, Prod.fst_add, Prod.snd_add] at hp ⊢
  omega

theorem rim_white (p : Point) (d : Fin 4) (hp : P.InGrid p) {t : ℤ}
    (e : p = put (index p) 0 (rimBlock d t)) : P.white p := by
  refine ⟨hp, ?_⟩
  rintro ⟨h, k, rfl⟩
  have inside : Core.Inside (P.span h) (k.val, 0) := by unfold Core.Inside; omega
  have m := P.margin h inside
  rw [(P.placed h inside).2.1, P.rotate_add, put, put, add_right_inj] at e
  generalize P.angle h = a at e
  generalize (P.drawing.wheel h).origin + ((k.val : ℤ), 0) = q at m e
  fin_cases a <;> fin_cases d <;> simp [spin, rimBlock, Prod.ext_iff] at e <;> omega

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
