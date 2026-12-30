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

public import MathlibExt.Algebra.Homology.Hochschild.TensorCoefficientAction

/-!
# Naturality and scalar restriction of tensor coefficient actions

Intertwining the original two factor representations suffices to intertwine their
native tensor representation. The actual Hochschild map consequently respects the
tensor coefficient action in every homology degree. Restriction along arbitrary
algebra maps of either external ring agrees with the native tensor-product map.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' s t s' t'

namespace ModuleCat.Algebra.Hochschild

section RepresentationNaturality

variable {k : Type u} [CommRing k]
  {M : Type w} [AddCommGroup M] [Module k M]
  {N : Type w'} [AddCommGroup N] [Module k N]
  {S : Type s} [Ring S] [Algebra k S]
  {T : Type t} [Ring T] [Algebra k T]
  (ρM : S →ₐ[k] Module.End k M) (τM : T →ₐ[k] Module.End k M)
  (ρN : S →ₐ[k] Module.End k N) (τN : T →ₐ[k] Module.End k N)
  (hcM : ∀ s t, Commute (ρM s) (τM t))
  (hcN : ∀ s t, Commute (ρN s) (τN t))
  (f : M →ₗ[k] N)
  (hρ : ∀ s m, f (ρM s m) = ρN s (f m))
  (hτ : ∀ t m, f (τM t m) = τN t (f m))

include hρ hτ in
/-- The two original intertwining equations imply the full tensor action equation. -/
theorem tensorCoefficientRepresentation_naturality (z : S ⊗[k] T) (m : M) :
    f (tensorCoefficientRepresentation ρM τM hcM z m) =
      tensorCoefficientRepresentation ρN τN hcN z (f m) := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      rw [tensorCoefficientRepresentation_tmul_apply, tensorCoefficientRepresentation_tmul_apply,
        hρ, hτ]
  | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, f.map_add, hz, hz']

end RepresentationNaturality

section HomologyNaturality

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
  (ρM : S →ₐ[k] Module.End k M) (τM : T →ₐ[k] Module.End k M)
  (ρN : S →ₐ[k] Module.End k N) (τN : T →ₐ[k] Module.End k N)
  (hcM : ∀ s t, Commute (ρM s) (τM t))
  (hcN : ∀ s t, Commute (ρN s) (τN t))
  (hlρM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrρM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlτM : ∀ (t : T) (a : A) (m : M), τM t (a • m) = a • τM t m)
  (hrτM : ∀ (t : T) (a : A) (m : M), τM t (MulOpposite.op a • m) = MulOpposite.op a • τM t m)
  (hlρN : ∀ (s : S) (b : B) (x : N), ρN s (b • x) = b • ρN s x)
  (hrρN : ∀ (s : S) (b : B) (x : N), ρN s (MulOpposite.op b • x) = MulOpposite.op b • ρN s x)
  (hlτN : ∀ (t : T) (b : B) (x : N), τN t (b • x) = b • τN t x)
  (hrτN : ∀ (t : T) (b : B) (x : N), τN t (MulOpposite.op b • x) = MulOpposite.op b • τN t x)
  (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hρ : ∀ (s : S) (m : M), f (ρM s m) = ρN s (f m))
  (hτ : ∀ (t : T) (m : M), f (τM t m) = τN t (f m))

include hρ hτ in
/-- The original Hochschild map respects the native tensor action in every degree. -/
theorem tensorCoefficientHomology_naturality (n : ℕ) (z : S ⊗[k] T)
    (x : homology k A M n) :
    letI := tensorCoefficientHomologyModule ρM τM hcM hlρM hrρM hlτM hrτM n
    letI := tensorCoefficientHomologyModule ρN τN hcN hlρN hrρN hlτN hrτN n
    rawHomologyLinearMap g f hlf hrf n (z • x) =
      z • rawHomologyLinearMap g f hlf hrf n x := by
  letI := tensorCoefficientHomologyModule ρM τM hcM hlρM hrρM hlτM hrτM n
  letI := tensorCoefficientHomologyModule ρN τN hcN hlρN hrρN hlτN hrτN n
  exact rawHomologyLinearMap_smul
    (tensorCoefficientRepresentation ρM τM hcM).toRingHom
    (tensorCoefficientRepresentation ρN τN hcN).toRingHom
    (tensorCoefficientRepresentation_left_comm ρM τM hcM hlρM hlτM)
    (tensorCoefficientRepresentation_right_comm ρM τM hcM hrρM hrτM)
    (tensorCoefficientRepresentation_left_comm ρN τN hcN hlρN hlτN)
    (tensorCoefficientRepresentation_right_comm ρN τN hcN hrρN hrτN)
    g f hlf hrf (tensorCoefficientRepresentation_naturality ρM τM ρN τN hcM hcN f hρ hτ)
    n z x

end HomologyNaturality

section RingRestriction

variable {k : Type u} [CommRing k]
  {M : Type w} [AddCommGroup M] [Module k M]
  {S : Type s} [Ring S] [Algebra k S]
  {T : Type t} [Ring T] [Algebra k T]
  {S' : Type s'} [Ring S'] [Algebra k S']
  {T' : Type t'} [Ring T'] [Algebra k T']
  (ρ : S' →ₐ[k] Module.End k M) (τ : T' →ₐ[k] Module.End k M)
  (hc : ∀ s t, Commute (ρ s) (τ t))
  (φ : S →ₐ[k] S') (ψ : T →ₐ[k] T')

/-- Restricting the two factor representations is the native tensor-product restriction. -/
theorem tensorCoefficientRepresentation_restrict (z : S ⊗[k] T) :
    tensorCoefficientRepresentation (ρ.comp φ) (τ.comp ψ)
      (fun s t => hc (φ s) (ψ t)) z =
    tensorCoefficientRepresentation ρ τ hc (Algebra.TensorProduct.map φ ψ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      apply LinearMap.ext
      intro m
      refine Eq.trans
        (tensorCoefficientRepresentation_tmul_apply (ρ.comp φ) (τ.comp ψ)
          (fun a b => hc (φ a) (ψ b)) s t m) ?_
      exact Eq.trans
        (tensorCoefficientRepresentation_tmul_apply ρ τ hc (φ s) (ψ t) m).symm
        (congrArg (fun z : S' ⊗[k] T' => tensorCoefficientRepresentation ρ τ hc z m)
          (Algebra.TensorProduct.map_tmul φ ψ s t).symm)
  | add z z' hz hz' =>
      simp only [map_add, hz, hz']

/-- The ring restriction equation also holds as an equality of original algebra maps. -/
theorem tensorCoefficientRepresentation_restrict_hom :
    tensorCoefficientRepresentation (ρ.comp φ) (τ.comp ψ)
        (fun s t => hc (φ s) (ψ t)) =
      (tensorCoefficientRepresentation ρ τ hc).comp (Algebra.TensorProduct.map φ ψ) := by
  apply AlgHom.ext
  intro z
  exact tensorCoefficientRepresentation_restrict ρ τ hc φ ψ z

end RingRestriction

end ModuleCat.Algebra.Hochschild
