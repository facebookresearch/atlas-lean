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

public import MathlibExt.Algebra.Homology.Hochschild.TensorActionNaturality
public import MathlibExt.Algebra.Homology.Hochschild.ActionRestriction

/-!
# Simultaneous coefficient-ring and algebra change for tensor actions

The native tensor-product homomorphism changes both external coefficient rings.
The original coefficient map intertwines that homomorphism whenever it intertwines
the two original factor maps. The raw Hochschild map is therefore semilinear over
this actual tensor-product map in every degree, with all algebra worlds retained.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' s t s' t'

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  {S : Type s} [Ring S] [Algebra k S]
  {T : Type t} [Ring T] [Algebra k T]
  {S' : Type s'} [Ring S'] [Algebra k S']
  {T' : Type t'} [Ring T'] [Algebra k T']
  (ρM : S →ₐ[k] Module.End k M) (τM : T →ₐ[k] Module.End k M)
  (ρN : S' →ₐ[k] Module.End k N) (τN : T' →ₐ[k] Module.End k N)
  (hcM : ∀ s t, Commute (ρM s) (τM t))
  (hcN : ∀ s t, Commute (ρN s) (τN t))
  (hlρM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrρM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlτM : ∀ (t : T) (a : A) (m : M), τM t (a • m) = a • τM t m)
  (hrτM : ∀ (t : T) (a : A) (m : M), τM t (MulOpposite.op a • m) = MulOpposite.op a • τM t m)
  (hlρN : ∀ (s : S') (b : B) (x : N), ρN s (b • x) = b • ρN s x)
  (hrρN : ∀ (s : S') (b : B) (x : N), ρN s (MulOpposite.op b • x) = MulOpposite.op b • ρN s x)
  (hlτN : ∀ (t : T') (b : B) (x : N), τN t (b • x) = b • τN t x)
  (hrτN : ∀ (t : T') (b : B) (x : N), τN t (MulOpposite.op b • x) = MulOpposite.op b • τN t x)
  (φ : S →ₐ[k] S') (ψ : T →ₐ[k] T')
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hρ : ∀ (s : S) (m : M), f (ρM s m) = ρN (φ s) (f m))
  (hτ : ∀ (t : T) (m : M), f (τM t m) = τN (ψ t) (f m))

include hρ hτ in
/-- Intertwining both factor maps gives the actual tensor-ring semilinear equation. -/
theorem tensorCoefficientRepresentation_semilinear (z : S ⊗[k] T) (m : M) :
    f (tensorCoefficientRepresentation ρM τM hcM z m) =
      tensorCoefficientRepresentation ρN τN hcN (Algebra.TensorProduct.map φ ψ z) (f m) := by
  have h := tensorCoefficientRepresentation_naturality ρM τM (ρN.comp φ) (τN.comp ψ)
    hcM (fun s t => hcN (φ s) (ψ t)) f hρ hτ z m
  exact h.trans (congrArg (fun e : Module.End k N => e (f m))
    (tensorCoefficientRepresentation_restrict ρN τN hcN φ ψ z))

include hρ hτ in
/-- The original raw homology map is semilinear for the native tensor-ring map in all degrees. -/
theorem tensorCoefficientHomology_semilinear (n : ℕ) (z : S ⊗[k] T)
    (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρM τM hcM hlρM hrρM hlτM hrτM n
    letI := tensorCoefficientHomologyModule ρN τN hcN hlρN hrρN hlτN hrτN n
    rawHomologyLinearMap g f hlf hrf n (z • x) =
      (Algebra.TensorProduct.map φ ψ z) • rawHomologyLinearMap g f hlf hrf n x := by
  letI := tensorCoefficientHomologyModule ρM τM hcM hlρM hrρM hlτM hrτM n
  letI := tensorCoefficientHomologyModule ρN τN hcN hlρN hrρN hlτN hrτN n
  exact rawHomologyLinearMap_semilinear
    (tensorCoefficientRepresentation ρM τM hcM).toRingHom
    (tensorCoefficientRepresentation ρN τN hcN).toRingHom
    (tensorCoefficientRepresentation_left_comm ρM τM hcM hlρM hlτM)
    (tensorCoefficientRepresentation_right_comm ρM τM hcM hrρM hrτM)
    (tensorCoefficientRepresentation_left_comm ρN τN hcN hlρN hlτN)
    (tensorCoefficientRepresentation_right_comm ρN τN hcN hrρN hrτN)
    (Algebra.TensorProduct.map φ ψ).toRingHom g f hlf hrf
    (tensorCoefficientRepresentation_semilinear ρM τM ρN τN hcM hcN φ ψ f hρ hτ)
    n z x

end ModuleCat.Algebra.Hochschild
