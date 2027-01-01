/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EisensteinPrimeKummerCubic

#print axioms Padic.eisenstein_prime_kummer_cubic_trichotomy

open Polynomial IsLocalRing Module

/-- The radicand 10 gives the split algebra `K³`. -/
example :
    let A := AdjoinRoot (X ^ 2 + C (3 : ℤ_[3]) * X + C 3)
    ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
    let K := FractionRing A
    Nonempty (AdjoinRoot (X ^ 3 - C (10 : K)) ≃ₐ[K] (Fin 3 → K)) := by
  intro A
  obtain ⟨d, v, h⟩ := Padic.eisenstein_prime_kummer_cubic_trichotomy
  refine ⟨d, v, ?_⟩
  obtain ⟨_, _, -, -, -, -, s, -⟩ := h
  exact s

/-- The radicand `1 + (ζ₃ - 1)³` gives ramification index 1 and residue degree 3. -/
example :
    let A := AdjoinRoot (X ^ 2 + C (3 : ℤ_[3]) * X + C 3)
    ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
    let K := FractionRing A
    let ζ₃ := algebraMap A K (1 + AdjoinRoot.root (X ^ 2 + C (3 : ℤ_[3]) * X + C 3))
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : Algebra A B) (_ : Module.Finite A B) (_ : IsLocalHom (algebraMap A B))
      (_ : Algebra K (FractionRing B)) (_ : IsScalarTower A K (FractionRing B)),
      Nonempty (AdjoinRoot (X ^ 3 - C (1 + (ζ₃ - 1) ^ 3)) ≃ₐ[K] FractionRing B) ∧
      (maximalIdeal B).ramificationIdx A = 1 ∧
      finrank (ResidueField A) (ResidueField B) = 3 := by
  intro A
  obtain ⟨d, v, h⟩ := Padic.eisenstein_prime_kummer_cubic_trichotomy
  refine ⟨d, v, ?_⟩
  obtain ⟨_, _, -, -, -, -, -, b⟩ := h
  exact b true

/-- The radicand 2 gives ramification index 3 and residue degree 1. -/
example :
    let A := AdjoinRoot (X ^ 2 + C (3 : ℤ_[3]) * X + C 3)
    ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
    let K := FractionRing A
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : Algebra A B) (_ : Module.Finite A B) (_ : IsLocalHom (algebraMap A B))
      (_ : Algebra K (FractionRing B)) (_ : IsScalarTower A K (FractionRing B)),
      Nonempty (AdjoinRoot (X ^ 3 - C (2 : K)) ≃ₐ[K] FractionRing B) ∧
      (maximalIdeal B).ramificationIdx A = 3 ∧
      finrank (ResidueField A) (ResidueField B) = 1 := by
  intro A
  obtain ⟨d, v, h⟩ := Padic.eisenstein_prime_kummer_cubic_trichotomy
  refine ⟨d, v, ?_⟩
  obtain ⟨_, _, -, -, -, -, -, b⟩ := h
  exact b false
