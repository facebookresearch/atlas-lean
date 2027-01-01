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
# First-variable coefficient naturality

The transported boundary is natural in the fixed coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace ModuleCat.UniverseTensor

universe u v
variable (R : Type u) [CommRing R]

private theorem nativeTorSymmetry_parameter_hom
    {N N' : ModuleCat.{max u v} R} (g : N ⟶ N') (X : ModuleCat.{max u v} R) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) q).map g).app X ≫ (nativeTorSymmetry R N' X q).hom =
      (nativeTorSymmetry R N X q).hom ≫ ((Tor (ModuleCat.{max u v} R) q).obj X).map g := by
  let T := Tor (ModuleCat.{max u v} R) q
  let E := nativeTorSymmetryNatIso R q
  exact congrArg (fun a : T.obj N ⟶ T.flip.obj N' => a.app X) (E.hom.naturality g)

private theorem nativeTorSymmetry_parameter_inv
    {N N' : ModuleCat.{max u v} R} (g : N ⟶ N') (X : ModuleCat.{max u v} R) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) q).obj X).map g ≫ (nativeTorSymmetry R N' X q).inv =
      (nativeTorSymmetry R N X q).inv ≫ ((Tor (ModuleCat.{max u v} R) q).map g).app X := by
  let T := Tor (ModuleCat.{max u v} R) q
  let E := nativeTorSymmetryNatIso R q
  exact congrArg (fun a : T.flip.obj N ⟶ T.obj N' => a.app X) (E.inv.naturality g)

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For a map g:N→N′ and q∈ℕ, the first-variable boundaries satisfy
Tor_{q+1}(id_C,g)≫δ′_{N′,q}=δ′_{N,q}≫Tor_q(id_A,g). The equality follows from naturality of the
canonical symmetry and of the second-variable boundary. -/
@[reassoc]
theorem nativeTorConnectingFirst_naturality_coefficient
    {N N' : ModuleCat.{max u v} R} (g : N ⟶ N')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).map g ≫
        nativeTorConnectingFirst R N' S hS q =
      nativeTorConnectingFirst R N S hS q ≫
        ((Tor (ModuleCat.{max u v} R) q).obj S.X₁).map g := by
  let T₁ := Tor (ModuleCat.{max u v} R) (q + 1)
  let T₀ := Tor (ModuleCat.{max u v} R) q
  have hs := nativeTorSymmetry_parameter_inv R g S.X₃ (q + 1)
  have ht := nativeTorSymmetry_parameter_hom R g S.X₁ q
  have hδ := (nativeTorConnecting_naturality_coefficient R g S hS q).symm
  have h := Iso.conjugate_naturality
    (nativeTorSymmetry R N' S.X₃ (q + 1)).symm
    (nativeTorSymmetry R N S.X₃ (q + 1)).symm
    (nativeTorSymmetry R N' S.X₁ q).symm (nativeTorSymmetry R N S.X₁ q).symm
    (nativeTorConnecting R N' S hS q) (nativeTorConnecting R N S hS q)
    ((T₁.obj S.X₃).map g) ((T₀.obj S.X₁).map g)
    ((T₁.map g).app S.X₃) ((T₀.map g).app S.X₁) hs ht hδ
  exact h.symm

end ModuleCat.UniverseTensor
