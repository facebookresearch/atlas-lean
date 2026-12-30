/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Template

/-!
# Reading off the network arms at a tile

Index the ports by the ordered centers of the selected template. The
correspondence preserves the rotation and is one-to-one on each tile.
At a signal the relevant arm is identified by the matched gate end of
the link. This changes neither the order around the tile nor its arity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Drawing

variable {E : Type} (D : Drawing E)

/-- The representative used at the common site of the incident ports. -/
noncomputable def template (x : D.circuit.Port) := Tile.Template.pick (D.occupied (D.site x))

/-- At a given vertex there is a port for each bearing of the template. -/
theorem lookup (x : D.circuit.Port) (j : (D.template x).Index) :
    ∃ y, D.site y = D.site x ∧ D.facing y = (D.template x).bearing j := by
  classical
  have h : (D.template x).used ((D.template x).bearing j) = true :=
    decide_eq_true ⟨j, rfl⟩
  rw [show (D.template x).used = D.occupied (D.site x) from D.fits x] at h
  exact of_decide_eq_true h

noncomputable def port (x : D.circuit.Port) (j : (D.template x).Index) := (D.lookup x j).choose

variable (x : D.circuit.Port)

theorem port_spec (j : (D.template x).Index) :
    D.site (D.port x j) = D.site x ∧ D.facing (D.port x j) = (D.template x).bearing j := by
  exact (D.lookup x j).choose_spec

theorem port_kind (j : (D.template x).Index) :
    D.circuit.kind (D.port x j) = D.circuit.kind x := by
  have h := (D.site_orbit x (D.port x j) (D.port_spec x j).1.symm).1
  rcases h with h | h | h <;> rw [h] <;> simp only [(D.circuit.turns _).1]

theorem port_next (j : (D.template x).Index) :
    D.port x (finRotate _ j) = D.circuit.turn (D.port x j) := by
  apply D.site_inj
  · rw [D.site_turn, (D.port_spec x _).1, (D.port_spec x j).1]
  rw [(D.rotation _).2, (D.port_spec x _).2, (D.port_spec x j).1, (D.port_spec x j).2,
    (D.template x).order.2.2 j, show (D.template x).used = _ from D.fits x]

theorem port_all (y : D.circuit.Port) (h : D.site y = D.site x) : ∃ j, D.port x j = y := by
  classical
  have cover : (D.template x).used (D.facing y) = true := by
    rw [show (D.template x).used = _ from D.fits x]
    simp only [occupied, decide_eq_true_eq]
    exact ⟨y, h, rfl⟩
  rw [Tile.Template.used, decide_eq_true_eq] at cover
  obtain ⟨j, hj⟩ := cover
  exact ⟨j, D.site_inj ((D.port_spec x j).1.trans h.symm) ((D.port_spec x j).2.trans hj)⟩

variable [Finite E]

/-- The same numbering, now on the arm type used to index the switches. -/
noncomputable def arms (j : (D.template x).Index) := D.circuit.expand.arm (D.port x j)

theorem arms_inj : Function.Injective (D.arms x) := by
  intro i j eq
  have val := congrArg Subtype.val eq
  have k (a) : D.circuit.expand.gate (D.port x a) = D.circuit.kind x := D.port_kind x a
  have he : D.port x i = D.port x j := by
    cases h : D.circuit.kind x
    · apply D.circuit.expand.pair.injective
      simpa only [arms, Network.arm, k, h, Bool.false_eq_true, dite_false] using val
    · simpa only [arms, Network.arm, k, h, dite_true] using val
  apply (D.template x).order.2.1
  rw [← (D.port_spec x i).2, ← (D.port_spec x j).2, he]

theorem arms_next (j : (D.template x).Index) : D.arms x (finRotate _ j) =
    (if D.circuit.kind x then D.circuit.expand.net.gate else D.circuit.expand.net.sig)
      (D.arms x j) := by
  let G := D.circuit.expand
  let y := D.port x j
  have hk : G.gate y = D.circuit.kind x := D.port_kind x j
  rw [arms, arms, D.port_next]
  change G.arm (G.rot y) = (if D.circuit.kind x then G.constraint else G.signal) (G.arm y)
  rw [← hk]
  split
  · next h =>
    apply Subtype.ext
    change _ = G.rot (G.arm y)
    simp [Network.arm, G.stay, h]
  next h =>
    apply Subtype.ext
    apply G.pair.injective
    rw [G.end_signal]
    simp [Network.arm, G.stay, h, G.pair y, G.pair (G.rot y)]

end Drawing

namespace Location

/-- At a given position, the patch flags determine the set of occupied sides. -/
noncomputable def present (l : Location) (p : Point) (d : Fin 4) : Bool := by
  classical
  exact decide (∃ g, l.Arm p g d)

noncomputable def isGate (l : Location) (p : Point) : Bool := by
  classical
  exact decide (∃ d, l.Arm p true d)

end Location

/-- Local selection recovers the same template for every incident port. -/
theorem Plan.local_template (P : Plan) {i j : ℕ} (hi : i < P.rows) (hj : j < P.cols) {p : Point}
    (hp : Plan.Within p) (x : P.drawing.circuit.Port)
    (hx : P.drawing.site x = Plan.offset i j + p) :
    Tile.Template.pick ((P.flags i j).present p) = P.drawing.template x ∧
      (P.flags i j).isGate p = P.drawing.circuit.kind x := by
  classical
  constructor
  · apply congrArg Tile.Template.pick
    funext d
    rw [Location.present, Drawing.occupied, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨y, hy, -, hd⟩ := (P.arm_iff hi hj hp g d).mp hg
      exact ⟨y, hy.trans hx.symm, hd⟩
    rintro ⟨y, hy, hd⟩
    exact ⟨_, (P.arm_iff hi hj hp _ d).mpr ⟨y, hy.trans hx, rfl, hd⟩⟩
  rw [Location.isGate, Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, hy, hg, -⟩ := (P.arm_iff hi hj hp _ _).mp hd
    obtain ⟨k, rfl⟩ := P.drawing.port_all x y (hy.trans hx.symm)
    exact (P.drawing.port_kind x k).symm.trans hg
  exact fun h => ⟨_, (P.arm_iff hi hj hp _ _).mpr ⟨x, hx, h, rfl⟩⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
