/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Poles
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Values for actions with commuting stabilizers

A second-type value is the orbit under the second factor. For the first type take
the union of these orbits over points in the first orbit fixed by a nonidentity
twist. Assume typed readings, the square rules and equal twist actions. If two
such points are related by an element of the first factor, abelian point
stabilizers in that factor and relative malnormality of its twist image force this
element to lie in the twist image. This identifies the two values at a color fixed
by a nonidentity twist.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open MulOpposite MulAction

variable {G H C Q : Type} [Group G] [Group H] [Group Q]

/-- Conjugating a nonidentity member of `H` back into `H` by an element
of `U` forces the conjugator to belong to `H`. This is malnormality in
the ambient group when `U = ⊤`. -/
def MalnormalIn (U H : Subgroup G) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ H → y ≠ 1 → x * y * x⁻¹ ∈ H → x ∈ H

/-- An injective homomorphism preserves the relative conjugation condition
on the images of both subgroups. -/
theorem MalnormalIn.map {U V : Subgroup G} (h : MalnormalIn U V) (f : G →* Q)
    (inj : Function.Injective f) : MalnormalIn (U.map f) (V.map f) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne ⟨z, hz, eq⟩
  rw [← map_inv, ← map_mul, ← map_mul] at eq
  have e := inj eq
  exact ⟨x, h hx hy (fun ey => ne (by rw [ey, map_one])) (e ▸ hz), rfl⟩

variable [MulAction Gᵐᵒᵖ C] {U : Bool → Subgroup G} {j : Bool → H →* G}
  {S : Bool → G → G → G → G → Prop} {A : G → ℕ}

/-- Use the second-factor orbit for type `true`. For type `false` take
the union of the second-factor orbits of all points in the first-factor
orbit fixed by the first image of a nonidentity twist. -/
def orbitValue (U : Bool → Subgroup G) (j : Bool → H →* G) (i : Bool) (p : C) : Set C :=
  if i then orbit (U true).op p else
    {q | ∃ z ∈ orbit (U false).op p, (∃ h : H, h ≠ 1 ∧ op (j false h) • z = z) ∧
      q ∈ orbit (U true).op z}

/-- Orbit values are invariant under the factor of their own type, by
`MulAction.orbit_smul`. -/
theorem invariant_orbitValue (U : Bool → Subgroup G) (j : Bool → H →* G) :
    Invariant U (orbitValue (C := C) U j) := by
  intro i x hx q
  have eq : orbit (U i).op (op x • q) = orbit (U i).op q :=
    orbit_smul (⟨op x, hx⟩ : (U i).op) q
  cases i <;> simp only [orbitValue, Bool.false_eq_true, ite_false, ite_true, eq]

private theorem move_fixed
    (ty : Typed U j S) (inj : Function.Injective (j false))
    (mal : MalnormalIn (U false) (j false).range)
    (comm : ∀ p : C, ∀ x ∈ U false, ∀ y ∈ U false, op x • p = p → op y • p = p → x * y = y * x)
    {p : C} {x : G} (hx : x ∈ U false)
    {a b : H} (na : a ≠ 1) (nb : b ≠ 1)
    (fa : op (j false a) • p = p) (fb : op (j false b) • op x • p = op x • p) :
    x ∈ (j false).range := by
  let y := x * j false b * x⁻¹
  have hy : y ∈ U false :=
    (U _).mul_mem ((U _).mul_mem hx (ty.twist _ _)) ((U _).inv_mem hx)
  have fy : op y • p = p := by
    rw [show y = x * j false b * x⁻¹ from rfl, op_mul, op_mul, mul_smul, mul_smul,
      fb, op_inv, inv_smul_smul]
  have eq := comm p y hy _ (ty.twist _ a) fy fa
  have mem : j false a ∈ (j false).range := ⟨_, rfl⟩
  have ne : j false a ≠ 1 := fun e => na (inj (e.trans (map_one _).symm))
  have mem' : y ∈ (j false).range := mal hy mem ne (by rw [eq, mul_inv_cancel_right]; exact mem)
  have ne' : j false b ≠ 1 := fun e => nb (inj (e.trans (map_one _).symm))
  exact mal hx ⟨b, rfl⟩ ne' mem'

/-- If point stabilizers in the first factor are abelian, the twist maps act alike
and the first twist image satisfies the relative conjugation condition, orbit
values agree at colors fixed by a nonidentity twist. Typing supplies membership in
each factor and the square rules supply injectivity of the first twist map. -/
theorem compatible_orbitValue (ty : Typed U j S) (rules : Rules j S A)
    (mal : MalnormalIn (U false) (j false).range)
    (comm : ∀ p : C, ∀ x ∈ U false, ∀ y ∈ U false, op x • p = p → op y • p = p → x * y = y * x)
    (agree : ∀ i a (q : C), op (j i a) • q = op (j (!i) a) • q) :
    Compatible j S (orbitValue (C := C) U j) := by
  have inv := invariant_orbitValue (C := C) U j
  refine ⟨agree, fun i a => inv i _ (ty.twist i a), fun _ _ _ _ _ h => inv _ _ (ty.first h), ?_⟩
  intro i a na p hp
  have fa : op (j false a) • p = p := by
    cases i
    · exact hp
    exact (agree false a p).trans hp
  suffices orbitValue U j false p = orbitValue U j true p by
    cases i
    · exact this
    exact this.symm
  ext q
  simp only [orbitValue, Bool.false_eq_true, ite_false, ite_true, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, ⟨b, nb, fb⟩, hq⟩
    obtain ⟨x, rfl⟩ := mem_orbit_iff.mp hz
    let g := unop x.val
    have gx : g ∈ U false := x.property
    obtain ⟨d, hd⟩ := move_fixed ty (rules.inj false) mal comm gx na nb fa fb
    change q ∈ orbit (U true).op (op g • p) at hq
    rw [← hd, agree false d p] at hq
    have eq : orbit (U true).op (op (j true d) • p) = orbit (U true).op p :=
      orbit_smul (⟨op (j true d), ty.twist _ _⟩ : (U true).op) p
    exact eq ▸ hq
  exact fun h => ⟨p, mem_orbit_self _, ⟨a, na, fa⟩, h⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
