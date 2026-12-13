/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTopRep

/-!
# Points of a Weierstrass curve as a discrete topological Galois representation

The carriers are discrete, automorphisms act on coordinates, the inclusion of the `m`-torsion is
equivariant and is killed by multiplication by `m`, and multiplication by integers composes as
expected. Over the algebraic closure the absolute Galois group acts with open stabilizers.
-/

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace MathlibExtTest.PointTopRep

section Galois

variable {K : Type u} [Field K] (W' : WeierstrassCurve.Affine K) (L : Type u) [Field L]
  [Algebra K L] [DecidableEq L]

example : DiscreteTopology (W'.pointsTopRep L) := inferInstance

example (m : ℕ) : DiscreteTopology (W'.torsionTopRep L m) := inferInstance

example (σ : Gal(L/K)) (P : (W'⁄L).Point) : (W'.pointsTopRep L).ρ σ P = σ • P := by
  simp

example (m : ℕ) (σ : Gal(L/K)) (P : Submodule.torsionBy ℤ (W'⁄L).Point m) :
    (W'.torsionTopRepι L m).hom ((W'.torsionTopRep L m).ρ σ P) =
      (W'.pointsTopRep L).ρ σ ((W'.torsionTopRepι L m).hom P) :=
  rfl

example (m : ℕ) : W'.torsionTopRepι L m ≫ W'.pointsTopRepZSMul L m = 0 := by
  ext P
  exact (Submodule.mem_torsionBy_iff _ _).1 P.2

example (m n : ℤ) :
    W'.pointsTopRepZSMul L m ≫ W'.pointsTopRepZSMul L n = W'.pointsTopRepZSMul L (n * m) := by
  ext P
  exact (mul_smul n m P).symm

example (P : (W'⁄L).Point) : (W'.pointsTopRepZSMul L (-1)).hom P = -P := by
  simp

example [Algebra.IsIntegral K L] (P : (W'⁄L).Point) :
    IsOpen {σ : Gal(L/K) | (W'.pointsTopRep L).ρ σ P = P} :=
  W'.pointsTopRep_isOpen_setOf_ρ_eq L P

end Galois

section Absolute

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]

example : DiscreteTopology W.galoisPoints := inferInstance

example (σ : Field.absoluteGaloisGroup K) (P : (W.toAffine⁄(AlgebraicClosure K)).Point) :
    W.galoisPoints.ρ σ (2 • P) = 2 • W.galoisPoints.ρ σ P := by
  simp

example (P : (W.toAffine⁄(AlgebraicClosure K)).Point) :
    IsOpen {σ : Field.absoluteGaloisGroup K | W.galoisPoints.ρ σ P = P} :=
  W.toAffine.pointsTopRep_isOpen_setOf_ρ_eq _ P

example (m : ℕ) (P : Submodule.torsionBy ℤ (W.toAffine⁄(AlgebraicClosure K)).Point m) :
    IsOpen {σ : Field.absoluteGaloisGroup K | (W.galoisTorsion m).ρ σ P = P} :=
  W.toAffine.torsionTopRep_isOpen_setOf_ρ_eq _ m P

end Absolute

end MathlibExtTest.PointTopRep
