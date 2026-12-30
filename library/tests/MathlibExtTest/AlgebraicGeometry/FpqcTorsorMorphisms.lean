/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms

/-!
# Tests for maps of fpqc torsors over an affine base
-/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open MathlibExt.AlgebraicGeometry.WittDiscTorsorModels
open MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.FpqcTorsorMorphisms

variable {E : Type} [CommRing E] {G : Over (Spec (.of E))} [GrpObj G] [IsAffineHom G.hom]
  {A : CommRingCat.{0}} {α : CommRingCat.of E ⟶ A}
  {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G (Over.mk (Spec.map α)))}

/-- One test suffices when its ring map is injective. -/
example (hN : IsTorsor _ _ N) (hN' : IsTorsor _ _ N') (a b : N ⟶ N')
    {C : CommRingCat.{0}} (ψ : A ⟶ C) (hψ : Function.Injective ψ)
    (y : N.sheaf.obj.obj (op (affineTest α ψ)))
    (hy : a.val.hom.app (op (affineTest α ψ)) y = b.val.hom.app (op (affineTest α ψ)) y) : a = b :=
  hom_ext_of_injective_tests hN hN' a b (fun _ : Unit ↦ C) (fun _ ↦ ψ)
    (fun _ hr ↦ hψ ((hr ()).trans (map_zero ψ.hom).symm)) fun _ ↦ ⟨y, hy⟩

/-- Two closed subschemes suffice when their ideals have zero intersection, although they need not
form a flat cover. -/
example (hN : IsTorsor _ _ N) (hN' : IsTorsor _ _ N') (a b : N ⟶ N')
    (I : Bool → Ideal A) (hI : I true ⊓ I false = ⊥)
    (y : ∀ i, N.sheaf.obj.obj (op (affineTest α (CommRingCat.ofHom (Ideal.Quotient.mk (I i))))))
    (hy : ∀ i, a.val.hom.app _ (y i) = b.val.hom.app _ (y i)) : a = b := by
  refine hom_ext_of_injective_tests hN hN' a b (fun i ↦ .of (A ⧸ I i))
    (fun i ↦ CommRingCat.ofHom (Ideal.Quotient.mk (I i))) (fun r hr ↦ ?_) fun i ↦ ⟨y i, hy i⟩
  have hr (i : Bool) : r ∈ I i := Ideal.Quotient.eq_zero_iff_mem.1 (hr i)
  exact (Ideal.mem_bot).1 (hI ▸ ⟨hr true, hr false⟩)

end MathlibExtTest.AlgebraicGeometry.FpqcTorsorMorphisms
