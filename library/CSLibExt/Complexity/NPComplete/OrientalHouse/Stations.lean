/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Vertex
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Slots

/-!
# Addresses of the two ends of every connection

Each arm belongs to exactly one position in the ordered list of a signal
and exactly one position in the ordered list of a gate. Use these two
addresses when joining the templates along the tracks of a connection.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing

variable {E : Type} (D : Drawing E)

/-- A tile with a port of the specified kind. -/
abbrev Station (g : Bool) :=
  {p : Point // ∃ x : D.circuit.Port, D.site x = p ∧ D.circuit.kind x = g}

variable {g : Bool}

/-- Choose any of the ports as a representative of the site. -/
noncomputable def rep (v : D.Station g) : D.circuit.Port := v.property.choose

theorem rep_spec (v : D.Station g) : D.site (D.rep v) = v.val ∧ D.circuit.kind (D.rep v) = g :=
  v.property.choose_spec

variable [Finite E]

/-- A connection has one end of each kind. -/
noncomputable def endOf (g : Bool) (a : D.circuit.expand.Arm) : D.circuit.Port :=
  if g then a.val else D.circuit.mate a.val

theorem end_spec (g : Bool) (a : D.circuit.expand.Arm) :
    D.circuit.kind (D.endOf g a) = g ∧ D.circuit.expand.arm (D.endOf g a) = a := by
  cases g
  · change D.circuit.expand.gate (D.circuit.expand.mate a) = false ∧
      D.circuit.expand.arm (D.circuit.expand.mate a) = a
    simp [a.property, D.circuit.expand.flip]
  exact ⟨a.property, D.circuit.expand.arm_val _⟩

theorem arm_end (x : D.circuit.Port) (h : D.circuit.kind x = g) :
    D.endOf g (D.circuit.expand.arm x) = x := by
  change D.circuit.expand.gate x = g at h
  cases g <;> simp only [endOf, Network.arm, h, Bool.false_eq_true, dite_false, dite_true,
    ite_false, ite_true]
  exact D.circuit.expand.pair x

/-- In a finite drawing, the ordered lists at all signals partition the arms,
as do the lists at all gates. -/
theorem enumerate (g : Bool) :
    Function.Bijective (fun z : Σ v : D.Station g, (D.template (D.rep v)).Index =>
      D.arms (D.rep z.1) z.2) := by
  have site (v : D.Station g) (j : (D.template (D.rep v)).Index) :
      D.site (D.endOf g (D.arms (D.rep v) j)) = v.val := by
    rw [arms, D.arm_end _ ((D.port_kind _ _).trans (D.rep_spec v).2)]
    exact (D.port_spec _ _).1.trans (D.rep_spec v).1
  constructor
  · rintro ⟨v, a⟩ ⟨w, b⟩ eq
    change D.arms (D.rep v) a = D.arms (D.rep w) b at eq
    have same : v = w := Subtype.ext ((site v a).symm.trans
      ((congrArg (fun t => D.site (D.endOf g t)) eq).trans (site w b)))
    subst w
    exact congrArg (Sigma.mk v) (D.arms_inj _ eq)
  intro a
  let x := D.endOf g a
  let v : D.Station g := ⟨D.site x, x, rfl, (D.end_spec g a).1⟩
  obtain ⟨k, hk⟩ := D.port_all (D.rep v) x (D.rep_spec v).1.symm
  exact ⟨⟨v, k⟩, (congrArg D.circuit.expand.arm hk).trans (D.end_spec g a).2⟩

/-- Recover the site and bearing of either end from the connection. -/
noncomputable def addresses (g : Bool) :
    (Σ v : D.Station g, (D.template (D.rep v)).Index) ≃ D.circuit.expand.Arm :=
  Equiv.ofBijective _ (D.enumerate g)

theorem address_site (v : D.Station g) (k : (D.template (D.rep v)).Index) :
    D.site (D.endOf g (D.addresses g ⟨v, k⟩)) = v.val ∧
      D.facing (D.endOf g (D.addresses g ⟨v, k⟩)) = (D.template (D.rep v)).bearing k := by
  have eq : D.endOf g (D.addresses g ⟨v, k⟩) = D.port (D.rep v) k :=
    D.arm_end _ ((D.port_kind _ _).trans (D.rep_spec v).2)
  rw [eq]
  exact ⟨(D.port_spec _ _).1.trans (D.rep_spec v).1, (D.port_spec _ _).2⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing
