/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.FirstVariable
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.SecondVariableNaturality
public import MathlibExt.CategoryTheory.Iso

/-!
# First-variable epimorphism and sequence maps

The transported boundary respects the specified maps of short exact sequences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace ModuleCat.UniverseTensor

universe u v
variable (R : Type u) [CommRing R]

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For a fixed coefficient N, Tor_0^R(b,id_N):Tor_0^R(B,N)→Tor_0^R(C,N) is an epimorphism. It is
the symmetry transport of the right-exact degree-zero quotient map in the second variable. -/
theorem nativeTor_epi_zero_first (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) :
    Epi (((Tor (ModuleCat.{max u v} R) 0).map S.g).app N) := by
  have : Epi (((Tor (ModuleCat.{max u v} R) 0).obj N).map S.g) :=
    nativeTor_epi_zero R N S hS
  let E := ((nativeTorSymmetryNatIso R 0).app N).symm
  let e : Arrow.mk (((Tor (ModuleCat.{max u v} R) 0).map S.g).app N) ≅
      Arrow.mk (((Tor (ModuleCat.{max u v} R) 0).obj N).map S.g) :=
    Arrow.isoMk (E.app S.X₂) (E.app S.X₃) (E.hom.naturality S.g).symm
  exact ((MorphismProperty.epimorphisms (ModuleCat.{max u v} R)).arrow_mk_iso_iff e).mpr
    (MorphismProperty.epimorphisms.infer_property _)

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. For a morphism f between short exact sequences S=(0→A→B→C→0) and
S′=(0→A′→B′→C′→0), fixed N and q∈ℕ, the transported boundaries satisfy
Tor_{q+1}(f_C,id_N)≫δ′_{S′,q}=δ′_{S,q}≫Tor_q(f_A,id_N). Both sequences and their specified
endpoint maps enter the square. -/
@[reassoc]
theorem nativeTorConnectingFirst_naturality_sequence (N : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (q + 1)).map f.τ₃).app N ≫
        nativeTorConnectingFirst R N S' hS' q =
      nativeTorConnectingFirst R N S hS q ≫
        ((Tor (ModuleCat.{max u v} R) q).map f.τ₁).app N := by
  let E₁ := ((nativeTorSymmetryNatIso R (q + 1)).app N).symm
  let E₀ := ((nativeTorSymmetryNatIso R q).app N).symm
  have hδ := (nativeTorConnecting_naturality_sequence R N f hS hS' q).symm
  have h := Iso.conjugate_naturality (E₁.app S'.X₃) (E₁.app S.X₃)
    (E₀.app S'.X₁) (E₀.app S.X₁)
    (nativeTorConnecting R N S' hS' q) (nativeTorConnecting R N S hS q)
    (((Tor (ModuleCat.{max u v} R) (q + 1)).map f.τ₃).app N)
    (((Tor (ModuleCat.{max u v} R) q).map f.τ₁).app N)
    (((Tor (ModuleCat.{max u v} R) (q + 1)).obj N).map f.τ₃)
    (((Tor (ModuleCat.{max u v} R) q).obj N).map f.τ₁)
    (E₁.hom.naturality f.τ₃) (E₀.inv.naturality f.τ₁) hδ
  exact h.symm

end ModuleCat.UniverseTensor
