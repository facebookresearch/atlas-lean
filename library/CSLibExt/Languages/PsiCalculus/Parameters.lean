/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PsiCalculus.NominalDatatype
public import Mathlib.Order.Setoid.Basic

/-!
# Valid parameters for a psi-calculus

Each of the three nominal datatypes admits substitution by terms. Assertions are
identified by the conditions they entail. The composition laws hold on these classes.
-/

@[expose] public section

namespace Cslib.PsiCalculus

open Nominal

variable {Atom : Type*} [Countable Atom] [Infinite Atom] [DecidableEq Atom]
  {T C A : Type*} [MulAction (FinPerm Atom) T] [NominalSet Atom T]
  [MulAction (FinPerm Atom) C] [NominalSet Atom C]
  [MulAction (FinPerm Atom) A] [NominalSet Atom A]

/-- Parameters over common names, with possibly overlapping term, condition and assertion
carriers. Channel tests and assertion composition commute with finite permutations.

Source: [J. Bengtson, M. Johansson, J. Parrow and B. Victor, *Psi-calculi: a framework for
mobile processes with nominal data and logic* (§2.2, Definitions 2.1–2.3 and the remarks
following Definition 2.3, pp. 4–6)][bengtson2011psi] (not read; unverified). -/
structure Parameters (terms : NominalDatatype Atom T) (conditions : NominalDatatype Atom C)
    (assertions : NominalDatatype Atom A) where
  /-- Substitute terms into terms. -/
  termSubst : terms.Substitution terms
  /-- Substitute terms into conditions. -/
  conditionSubst : conditions.Substitution terms
  /-- Substitute terms into assertions. -/
  assertionSubst : assertions.Substitution terms
  /-- The condition testing two terms as channels. -/
  channel : (T × T) →[FinPerm Atom] C
  /-- Composition of two assertions. -/
  compose : (A × A) →[FinPerm Atom] A
  /-- The proposed identity for assertion composition. -/
  unit : A
  /-- Every name transposition fixes the unit. -/
  unit_fixed : ∀ i j : Atom, swap i j • unit = unit
  /-- Entailment of a condition by an assertion. -/
  entails : A → C → Prop
  /-- Simultaneous transposition preserves and reflects entailment. -/
  entails_swap : ∀ (i j : Atom) p u, entails (swap i j • p) (swap i j • u) ↔ entails p u

namespace Parameters

variable {terms : NominalDatatype Atom T} {conditions : NominalDatatype Atom C}
  {assertions : NominalDatatype Atom A} (P : Parameters terms conditions assertions)

/-- Assertion equivalence is the kernel of the map sending an assertion to its tests. -/
def assertionSetoid : Setoid A := Setoid.ker P.entails

/-- By `Setoid.ker_def` and `funext_iff`, assertions are equivalent iff they entail
the same conditions. -/
theorem assertionSetoid_iff (p q : A) :
    P.assertionSetoid p q ↔ ∀ u, P.entails p u ↔ P.entails q u := by
  change Setoid.ker P.entails p q ↔ _
  rw [Setoid.ker_def, funext_iff]
  exact forall_congr' fun _ ↦ eq_iff_iff

/-- The unit fixed by every transposition is fixed by every finite permutation. -/
theorem unit_isEquivariant : IsEquivariant (Atom := Atom) P.unit := by
  intro π
  apply supp_supports (Atom := Atom) P.unit π
  intro i hi
  obtain ⟨j, -, hj⟩ := Set.infinite_univ.exists_notMem_finset (supp (Atom := Atom) P.unit)
  have h := supp_smul P.unit (swap i j)
  rw [P.unit_fixed] at h
  exfalso
  apply hj
  rw [h]
  exact Finset.mem_image.mpr ⟨i, hi, by rw [swap_smul, Equiv.swap_apply_left]⟩

/-- Validity requires symmetry and transitivity of the channel relation under each assertion,
replacement on the left, and the commutative monoid laws up to assertion equivalence.
It does not require channel reflexivity, weakening of entailment, or idempotent composition.

Source: [J. Bengtson, M. Johansson, J. Parrow and B. Victor, *Psi-calculi: a framework for
mobile processes with nominal data and logic* (§2.2, Definitions 2.1–2.3 and the remarks
following Definition 2.3, pp. 4–6)][bengtson2011psi] (not read; unverified). -/
structure IsValid : Prop where
  /-- Interchanging channels preserves an entailed test. -/
  channel_symm (p : A) (x y : T) :
    P.entails p (P.channel (x, y)) → P.entails p (P.channel (y, x))
  /-- Two entailed tests with a common middle term give the endpoint test. -/
  channel_trans (p : A) (x y z : T) :
    P.entails p (P.channel (x, y)) → P.entails p (P.channel (y, z)) →
      P.entails p (P.channel (x, z))
  /-- Equivalent left arguments give equivalent composites. -/
  compose_left (p q r : A) : P.assertionSetoid p q →
    P.assertionSetoid (P.compose (p, r)) (P.compose (q, r))
  /-- Reassociation preserves all entailed conditions. -/
  compose_assoc (p q r : A) :
    P.assertionSetoid (P.compose (P.compose (p, q), r)) (P.compose (p, P.compose (q, r)))
  /-- Exchanging the assertions preserves all entailed conditions. -/
  compose_comm (p q : A) : P.assertionSetoid (P.compose (p, q)) (P.compose (q, p))
  /-- The unit acts as a left identity up to equivalence. -/
  unit_compose (p : A) : P.assertionSetoid (P.compose (P.unit, p)) p
  /-- The unit acts as a right identity up to equivalence. -/
  compose_unit (p : A) : P.assertionSetoid (P.compose (p, P.unit)) p

variable {P}

/-- For valid parameters either operand of a composition may be replaced by an
equivalent assertion, independently of the other operand. -/
theorem IsValid.compose_congr (h : P.IsValid) {p q r s : A}
    (hp : P.assertionSetoid p q) (hr : P.assertionSetoid r s) :
    P.assertionSetoid (P.compose (p, r)) (P.compose (q, s)) :=
  P.assertionSetoid.trans' (h.compose_left p q r hp) <|
    P.assertionSetoid.trans' (h.compose_comm q r) <|
      P.assertionSetoid.trans' (h.compose_left r s q hr) (h.compose_comm s q)

/-- For valid parameters, composition induces a commutative monoid on assertion classes
with the class of the unit as identity. -/
@[instance_reducible]
def IsValid.assertionMonoid (h : P.IsValid) : CommMonoid (Quotient P.assertionSetoid) where
  mul := Quotient.map₂ (fun p q ↦ P.compose (p, q)) fun _ _ e _ _ f ↦ h.compose_congr e f
  one := Quotient.mk _ P.unit
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun p q r ↦
    Quotient.sound (h.compose_assoc p q r)
  mul_comm x y := Quotient.inductionOn₂ x y fun p q ↦ Quotient.sound (h.compose_comm p q)
  one_mul x := Quotient.inductionOn x fun p ↦ Quotient.sound (h.unit_compose p)
  mul_one x := Quotient.inductionOn x fun p ↦ Quotient.sound (h.compose_unit p)

/-- In the monoid of assertion classes, the product of two classes is the
class of the composite of their representatives, by `Quotient.map₂_mk`. -/
theorem IsValid.mul_mk (h : P.IsValid) (p q : A) :
    letI _assertionClasses := h.assertionMonoid
    Quotient.mk P.assertionSetoid p * Quotient.mk P.assertionSetoid q =
      Quotient.mk P.assertionSetoid (P.compose (p, q)) :=
  Quotient.map₂_mk (fun p q ↦ P.compose (p, q)) (fun _ _ e _ _ f ↦ h.compose_congr e f) p q

end Parameters
end Cslib.PsiCalculus
