/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph

/-!
# The three cables at a local arm

The current route and the routes one step around its switch and disk
can all be read relative to the cell, including across a seam.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords

variable {m k : ℕ} (b : List Bool) (u : Positions.Box m k)

private abbrev Seated (a : Mode) (x : Positions.Place) :=
  ∃ i : Fin 107, Positions.enabled a i ∧ Positions.seat (a.pos || a.neg) a.neg i = x

private def arm (a : Mode) (x : Positions.Place) (i : Fin 4) :=
  binary x (decide (Seated a x)) i

private noncomputable def between (a : Mode) (x : Positions.Place) :=
  if h : Seated a x then border a (Schedule.numbering.symm h.choose) else arm a x 2

private theorem active_seated (x : Positions.Place) :
    Positions.active b (u, x) = decide (Seated (flags b u) x) := by
  apply Bool.eq_iff_iff.mpr
  rw [Positions.active, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Positions.select, flags, Seated, Prod.mk.injEq, true_and]

private theorem ring_arm (x : Positions.Place) (j : Fin 4) :
    ring b (u, x) j = transport (offset u) (arm (flags b u) x j) := by
  simp only [ring, arm, active_seated]

private theorem middle_between (x : Positions.Place) :
    route (b := b) (Incidence.middle (Positions.active b) (u, x) true) =
      transport (offset u) (between (flags b u) x) := by
  by_cases h : Seated (flags b u) x
  · have hx : Positions.active b (u, x) := by rw [active_seated, decide_eq_true h]
    let l := Schedule.numbering.symm h.choose
    have hl : Schedule.code l = h.choose := Schedule.numbering.apply_symm_apply _
    have he : Positions.enabled (flags b u) (Schedule.code l) := hl.symm ▸ h.choose_spec.1
    let y : Schedule.Occ m k := ⟨(u, l), (enabled_iff b u l).mp he⟩
    have hy : Schedule.seatEquiv b y = ⟨(u, x), hx⟩ := by
      apply Subtype.ext
      change Positions.select b u (Schedule.code l) = (u, x)
      rw [hl]
      exact congrArg (u, ·) h.choose_spec.2
    rw [Incidence.middle, dite_eq_left hx, ← hy, ← spoke, spoke_link, between, dite_eq_left h]
    rfl
  · have hx : ¬Positions.active b (u, x) := by rwa [active_seated, decide_eq_true_eq]
    rw [Incidence.middle, dite_eq_right hx, between, dite_eq_right h]
    exact ring_arm b u x 2

private noncomputable def triple (a : Mode) :
    Token a → Lanes.Cable × Lanes.Cable × Lanes.Cable
  | .inl (x, i) =>
    (arm a x i, if i = 1 then between a x else arm a x (i + 1),
      arm a (if i.val < 2 then forward x else previous x) (3 - i))
  | .inr ⟨l, _⟩ =>
    (border a l, arm a (Positions.seat (a.pos || a.neg) a.neg (Schedule.code l)) 2, partner a l)

/-- One table indexed by flags and arm gives the current cable, its switch
successor, and its disk successor after transport by the cell offset. -/
theorem local_cables :
    ∃ f : (a : Mode) → Token a → Lanes.Cable × Lanes.Cable × Lanes.Cable,
      ∀ (m k : ℕ) (b : List Bool) (u : Positions.Box m k) (t : Token (flags b u)),
        let e := lineAt b u t
        let g := diagram m k b
        let c := f (flags b u) t
        route e = transport (offset u) c.1 ∧
        route (g.s e) = transport (offset u) c.2.1 ∧
        route (g.t e) = transport (offset u) c.2.2 := by
  refine ⟨triple, ?_⟩
  rintro m k b u (⟨x, i⟩ | ⟨l, h⟩)
  · dsimp only [triple]
    refine ⟨(cardinal_route b (u, x) i).trans (ring_arm b u x i), ?_⟩
    fin_cases i
    · exact ⟨ring_arm b u x 1, ring_arm b u (forward x) 3⟩
    · exact ⟨middle_between b u x, ring_arm b u (forward x) 2⟩
    · exact ⟨ring_arm b u x 3, ring_arm b u (previous x) 1⟩
    · exact ⟨ring_arm b u x 0, ring_arm b u (previous x) 0⟩
  · let y : Schedule.Occ m k := ⟨(u, l), (enabled_iff b u l).mp h⟩
    dsimp only [lineAt, triple]
    refine ⟨spoke_link b y, ring_arm b u (Schedule.atEntry b y.val).2 2, ?_⟩
    rw [spoke_step, spoke_link]
    exact link_step b (u, l) y.property

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords
