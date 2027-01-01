/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingCoefficientAction

/-!
# Naturality of external enveloping actions in every Hochschild degree

An actual coefficient map intertwining the two external bimodule actions also
intertwines their native enveloping representation. With the original algebra-map
and coefficient-map compatibility, the existing raw Hochschild map is consequently
linear over the external enveloping ring in all degrees. The algebra and coefficient
universes remain independent, and the two algebras may be noncommutative.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {S : Type s} [Ring S] [Algebra k S]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [Module Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]
  [SMulCommClass S k M] [SMulCommClass Sᵐᵒᵖ k M]
  [IsScalarTower k S M] [IsScalarTower k Sᵐᵒᵖ M]
  [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M]
  [SMulCommClass Sᵐᵒᵖ A M] [SMulCommClass Sᵐᵒᵖ Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [SMulCommClass S k N] [SMulCommClass Sᵐᵒᵖ k N]
  [IsScalarTower k S N] [IsScalarTower k Sᵐᵒᵖ N]
  [SMulCommClass S B N] [SMulCommClass S Bᵐᵒᵖ N]
  [SMulCommClass Sᵐᵒᵖ B N] [SMulCommClass Sᵐᵒᵖ Bᵐᵒᵖ N]
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hS : ∀ (s : S) (m : M), f (s • m) = s • f m)
  (hSop : ∀ (s : Sᵐᵒᵖ) (m : M), f (s • m) = s • f m)

include hS hSop in
/-- The original coefficient map intertwines the native external enveloping representation. -/
theorem envelopingCoefficientRepresentation_naturality (z : S ⊗[k] Sᵐᵒᵖ) (m : M) :
    f (envelopingCoefficientRepresentation (k := k) (M := M) (S := S) z m) =
      envelopingCoefficientRepresentation (k := k) (M := N) (S := S) z (f m) :=
  tensorCoefficientRepresentation_naturality
    (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)
    (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M)
    (Algebra.lsmul k k N : S →ₐ[k] Module.End k N)
    (Algebra.lsmul k k N : Sᵐᵒᵖ →ₐ[k] Module.End k N)
    envelopingCoefficientRepresentations_commute envelopingCoefficientRepresentations_commute
    f hS hSop z m

include hS hSop in
/-- Every original raw Hochschild map is linear over the computed external enveloping ring. -/
theorem envelopingCoefficientHomology_naturality (n : ℕ) (z : S ⊗[k] Sᵐᵒᵖ)
    (x : homology k A M n) :
    letI := envelopingCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    letI := envelopingCoefficientHomologyModule (k := k) (A := B) (M := N) (S := S) n
    rawHomologyLinearMap g f hlf hrf n (z • x) =
      z • rawHomologyLinearMap g f hlf hrf n x := by
  letI := envelopingCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
  letI := envelopingCoefficientHomologyModule (k := k) (A := B) (M := N) (S := S) n
  exact tensorCoefficientHomology_naturality
    (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)
    (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M)
    (Algebra.lsmul k k N : S →ₐ[k] Module.End k N)
    (Algebra.lsmul k k N : Sᵐᵒᵖ →ₐ[k] Module.End k N)
    envelopingCoefficientRepresentations_commute envelopingCoefficientRepresentations_commute
    coefficientLeftRepresentation_left coefficientLeftRepresentation_right
    coefficientRightRepresentation_left coefficientRightRepresentation_right
    coefficientLeftRepresentation_left coefficientLeftRepresentation_right
    coefficientRightRepresentation_left coefficientRightRepresentation_right
    g f hlf hrf hS hSop n z x

end ModuleCat.Algebra.Hochschild
