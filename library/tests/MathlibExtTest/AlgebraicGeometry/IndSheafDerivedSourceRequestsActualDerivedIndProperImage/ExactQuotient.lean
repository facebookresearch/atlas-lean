/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.ExactQuotient

open CategoryTheory TopologicalSpace Opposite Cardinal
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafObservations
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests (stalkAt)

variable {k : Type} [Field k] {X : TopCat.{0}} {μ : Cardinal.{0}}
  (hμ : ℵ₀ ≤ μ) (ho : #(Opens X) ≤ μ) (hx : #X ≤ μ)

include hμ ho hx in
example (F : OrdinarySheaf k X) :
    (∀ U, #(F.obj.obj (op U)) ≤ 2 ^ μ) ↔ (∀ x, #((stalkAt k x).obj F) ≤ 2 ^ μ) :=
  ⟨mk_stalk_le hμ ho F, mk_sections_le hμ hx F⟩

include hμ ho hx in
example (A : CochainComplex (OrdinarySheaf k X) ℤ) (hA : A.Acyclic)
    (B : OrdinarySheaf k X) (f : ∀ i, A.X i ⟶ B)
    (hB : ∀ U, #(B.obj.obj (op U)) ≤ 2 ^ μ) :
    ∃ (Q : CochainComplex (OrdinarySheaf k X) ℤ) (p : A ⟶ Q), Q.Acyclic ∧
      (∀ i U, #((Q.X i).obj.obj (op U)) ≤ 2 ^ μ) ∧
      ∀ i, ∃ g : Q.X i ⟶ B, p.f i ≫ g = f i := by
  obtain ⟨Q, p, hQ, _, hb, hf⟩ :=
    exists_acyclic_quotient hμ ho A hA (B := fun _ => B) f (fun _ => hB)
  exact ⟨Q, p, hQ, fun i => mk_sections_le hμ hx _ (hb i), hf⟩
