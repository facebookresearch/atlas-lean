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

public import MathlibExt.Algebra.Homology.Hochschild.ActionNaturality

/-!
# Restriction and semilinear maps of Hochschild coefficient actions

A homomorphism of the external coefficient rings restricts the original representation.
Its homology module is the restriction of the already computed homology module. An
actual coefficient map intertwining this ring homomorphism therefore gives the original
raw Hochschild map as a semilinear map in every degree, without a new homology model.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v v' w w' s t

namespace ModuleCat.Algebra.Hochschild

section Restriction

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type s} [Semiring S] {T : Type t} [Semiring T]
  (ρ : T →+* Module.End k M)
  (hl : ∀ (t : T) (a : A) (m : M), ρ t (a • m) = a • ρ t m)
  (hr : ∀ (t : T) (a : A) (m : M), ρ t (MulOpposite.op a • m) = MulOpposite.op a • ρ t m)
  (φ : S →+* T)

/-- Restriction of the original representation agrees with restriction on homology. -/
theorem coefficientHomologyModule_restrict (n : ℕ) :
    coefficientHomologyModule (ρ.comp φ) (fun s => hl (φ s)) (fun s => hr (φ s)) n =
      letI := coefficientHomologyModule ρ hl hr n
      Module.compHom (homology k A M n).carrier φ := by
  exact Module.ext' _ _ (fun s x => rfl)

/-- Restriction has the original elementwise scalar formula on every homology degree. -/
theorem coefficientHomologyModule_restrict_smul (n : ℕ) (s : S)
    (x : homology k A M n) :
    letI := coefficientHomologyModule (ρ.comp φ) (fun s => hl (φ s)) (fun s => hr (φ s)) n
    letI := coefficientHomologyModule ρ hl hr n
    s • x = φ s • x := rfl

end Restriction

section Semilinear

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
  {S : Type s} [Semiring S] {T : Type t} [Semiring T]
  (ρM : S →+* Module.End k M) (ρN : T →+* Module.End k N)
  (hlM : ∀ (s : S) (a : A) (m : M), ρM s (a • m) = a • ρM s m)
  (hrM : ∀ (s : S) (a : A) (m : M), ρM s (MulOpposite.op a • m) = MulOpposite.op a • ρM s m)
  (hlN : ∀ (t : T) (b : B) (x : N), ρN t (b • x) = b • ρN t x)
  (hrN : ∀ (t : T) (b : B) (x : N), ρN t (MulOpposite.op b • x) = MulOpposite.op b • ρN t x)
  (φ : S →+* T) (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hlf : ∀ (a : A) (m : M), f (a • m) = g a • f m)
  (hrf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
  (hφ : ∀ (s : S) (m : M), f (ρM s m) = ρN (φ s) (f m))

include hφ in
/-- The original coefficient square gives semilinearity on actual homology. -/
theorem rawHomologyLinearMap_semilinear (n : ℕ) (s : S) (x : homology k A M n) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    rawHomologyLinearMap g f hlf hrf n (s • x) =
      φ s • rawHomologyLinearMap g f hlf hrf n x := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  have h := rawHomologyLinearMap_smul ρM (ρN.comp φ) hlM hrM
    (fun s => hlN (φ s)) (fun s => hrN (φ s)) g f hlf hrf hφ n s x
  change rawHomologyLinearMap g f hlf hrf n (s • x) =
    φ s • rawHomologyLinearMap g f hlf hrf n x at h
  exact h

/-- The raw homology map bundled over the specified external ring homomorphism. -/
def coefficientSemilinearHomologyMap (n : ℕ) :
    letI := coefficientHomologyModule ρM hlM hrM n
    letI := coefficientHomologyModule ρN hlN hrN n
    homology k A M n →ₛₗ[φ] homology k B N n := by
  letI := coefficientHomologyModule ρM hlM hrM n
  letI := coefficientHomologyModule ρN hlN hrN n
  exact
    { toFun := rawHomologyLinearMap g f hlf hrf n
      map_add' := (rawHomologyLinearMap g f hlf hrf n).map_add
      map_smul' := rawHomologyLinearMap_semilinear ρM ρN hlM hrM hlN hrN φ g f hlf hrf hφ n }

/-- Semilinear packaging retains the exact native raw map on the original carrier. -/
@[simp]
theorem coefficientSemilinearHomologyMap_apply (n : ℕ) (x : homology k A M n) :
    coefficientSemilinearHomologyMap ρM ρN hlM hrM hlN hrN φ g f hlf hrf hφ n x =
      rawHomologyLinearMap g f hlf hrf n x := rfl

end Semilinear

end ModuleCat.Algebra.Hochschild
