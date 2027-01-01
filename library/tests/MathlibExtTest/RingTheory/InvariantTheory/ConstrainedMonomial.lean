/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Action
import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Prime
import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Restriction
import Mathlib.Tactic

open MvPolynomial ConstrainedMonomial
noncomputable section
namespace ConstrainedMonomialTests

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma four : IsPrimitiveRoot (2 : ZMod 5) 4 :=
  IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) (by intro j hj h; interval_cases j <;> decide)
private def root : rootsOfUnity 4 (ZMod 5) := four.toRootsOfUnity
private lemma prim : IsPrimitiveRoot root 4 :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp (IsPrimitiveRoot.coe_units_iff.mp four)

-- Proper intermediate constraint: the product of two squares survives, but not independently.
example : fixed (Fin 2) (ZMod 5) 4 4 < fixed (Fin 2) (ZMod 5) 4 2 :=
  (proper (I := Fin 2) (q := 2) (k := 2) (by decide) (by decide) prim).1

example : productPower (Fin 2) (ZMod 5) 2 ∈ fixed (Fin 2) (ZMod 5) 4 2 ∧
    productPower (Fin 2) (ZMod 5) 2 ∉ fixed (Fin 2) (ZMod 5) 4 4 :=
  ⟨product_fixed 4 2, (proper (I := Fin 2) (q := 2) (k := 2) (by decide) (by decide) prim).2⟩

-- Exponents 2 and 6 agree modulo 4; 2 and 4 do not. Symmetry is a separate condition.
private def expPair (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]
example : ∀ σ : phases (Fin 2) (ZMod 5) 4 2, weight (expPair 2 6) σ.val = 1 := by
  apply (weight_trivial (q := 2) (k := 2) (by decide) prim _).mpr
  exact ⟨by decide, by decide⟩

example : ¬∀ σ : phases (Fin 2) (ZMod 5) 4 2, weight (expPair 2 4) σ.val = 1 := by
  intro h; have e := ((weight_trivial (q := 2) (k := 2) (by decide) prim _).mp h).1 0 1
  change 2 % 4 = 4 % 4 at e; omega

example : productPower (Fin 2) (ZMod 5) 2 ^ 2 = productPower (Fin 2) (ZMod 5) 4 := product_pow ..
example : productPower (Fin 2) (ZMod 5) 2 = X 0 ^ 2 * X 1 ^ 2 := by
  rw [product_formula, Fin.prod_univ_two]

example (p : MvPolynomial (Option (Fin 1)) (ZMod 5)) :
    aeval (family (ZMod 5) 1 4 4) p = aeval (family (ZMod 5) 1 4 2)
      (aeval (R := ZMod 5) (fun j : Option (Fin 1) =>
        j.elim (X (R := ZMod 5) (σ := Option (Fin 1)) none ^ 2) (fun i => X (some i))) p) :=
  restriction_substitution 1 2 2 p

example (a : Fin 3 → rootsOfUnity 4 (ZMod 5)) : a ∈ phases (Fin 3) (ZMod 5) 4 4 := all_phases a

example : AlgebraicIndependent (ZMod 5) (family (ZMod 5) 1 4 2) :=
  independent _ 1 2 2 (by decide) (by decide)

example : ∃ e : MvPolynomial (Option (Fin 1)) (ZMod 5) ≃ₐ[ZMod 5] fixed (Fin 2) (ZMod 5) 4 1,
    (e (X none)).val = X 0 * X 1 ∧ (e (X (some 0))).val = X 0 ^ 4 + X 1 ^ 4 := by
  obtain ⟨e, h₁, h₂, _⟩ := dihedral_presentation prim; exact ⟨e, h₁, h₂⟩

example : Function.Injective (Plane.action (Plane.angles prim)) := Plane.faithful _
example (p : MvPolynomial (Fin 2) (ZMod 5)) : p ∈ fixed (Fin 2) (ZMod 5) 4 1 ↔
    ∀ g : DihedralGroup 4, Plane.action (Plane.angles prim) g p = p := Plane.fixed_iff ..

example (g : DihedralGroup 4) :
    monomialAction (Plane.groupIso (Plane.angles prim) g) = Plane.action (Plane.angles prim) g :=
  Plane.groupIso_action ..

example (a : phases (Fin 2) (ZMod 5) 4 1) (π : Equiv.Perm (Fin 2)) :
    ∃ g, Plane.groupIso (Plane.angles prim) g = ⟨a, π⟩ := (Plane.groupIso _).surjective _

-- With one coordinate, no lower elementary generator remains.
example : (presentation 0 (q := 2) (k := 2) (by decide) (by decide) prim (X none)).val =
    (X 0 : MvPolynomial (Fin 1) (ZMod 5)) ^ 2 := by
  rw [presentation_read]; simp [family, product_formula]

-- The two homogeneous generators can have the same degree and still be independent.
example : ∃ e : MvPolynomial (Option (Fin 1)) (ZMod 5) ≃ₐ[ZMod 5] fixed (Fin 2) (ZMod 5) 4 2,
    2 * (e (X none)).val.totalDegree = 8 ∧ 2 * (e (X (some 0))).val.totalDegree = 8 := by
  obtain ⟨e, h⟩ := prime_presentation 5 1 4 2 (by decide) (by decide)
  exact ⟨e, (h none).2, (h (some 0)).2⟩

-- The algebraic presentation also works when p divides the order of the permutation group.
example : ∃ e : MvPolynomial (Option (Fin 2)) (ZMod 3) ≃ₐ[ZMod 3] fixed (Fin 3) (ZMod 3) 2 1,
    2 * (e (X none)).val.totalDegree = 6 := by
  obtain ⟨e, h⟩ := prime_presentation 3 2 2 1 (by decide) (by decide); exact ⟨e, (h none).2⟩

end ConstrainedMonomialTests
