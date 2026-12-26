/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.PrincipalEhresmannConnections

/-! # Tests for principal Ehresmann connections -/

set_option backward.isDefEq.respectTransparency false

open WantedExt.Physics.PrincipalEhresmann

open scoped Manifold ContDiff

attribute [local instance] lieNorm lieNormedSpace

example (B : PrincipalBundle) (g : B.group.Carrier) (A : LieAlgebra B) :
    adjoint B g (adjoint B g⁻¹ A) = A := by
  obtain ⟨_, _, _, _, hOne, hMul, _⟩ := principal_ehresmann_connections B
  rw [← hMul, mul_inv_cancel, hOne]

example (B : PrincipalBundle) (form : OneForm B) (h : IsConnection B form) :
    ∀ p, IsCompl (vertical B p) (form p).ker := by
  obtain ⟨_, _, _, _, _, _, hKernel, _⟩ := principal_ehresmann_connections B
  exact (hKernel form h).2.1

example (B : PrincipalBundle) (A : LieAlgebra B) :
    ∃ curve : ℝ → B.group.Carrier,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, B.group.Model) ∞ curve ∧
      (∀ t, curve t * curve (-t) = 1) ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, B.group.Model) curve 0 unitTangent = A := by
  obtain ⟨⟨exp, hExp, hZero, hAdd, hDeriv, _⟩, _⟩ := principal_ehresmann_connections B
  have hScale : ContMDiff 𝓘(ℝ) 𝓘(ℝ, LieAlgebra B) ∞ (fun t : ℝ => t • A) :=
    contMDiff_id.smul contMDiff_const
  refine ⟨fun t => exp (t • A), hExp.comp hScale, ?_, hDeriv A⟩
  intro t
  change exp (t • A) * exp (-t • A) = 1
  rw [← hAdd, add_neg_cancel, zero_smul, hZero]

example (B : PrincipalBundle) (p : B.total.Carrier) (A : LieAlgebra B) :
    ∃ curve : ℝ → B.total.Carrier, curve 0 = p ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, B.total.Model) curve 0 unitTangent = fundamental B p A := by
  obtain ⟨⟨exp, _, hZero, _, _, hOrbit⟩, _⟩ := principal_ehresmann_connections B
  refine ⟨fun t => B.rightAction p (exp (t • A)), ?_, hOrbit p A⟩
  change B.rightAction p (exp ((0 : ℝ) • A)) = p
  rw [zero_smul, hZero, B.action_one]

example (B : PrincipalBundle) (p : B.total.Carrier) :
    Function.Injective (fundamental B p) := by
  obtain ⟨_, hVertical, _⟩ := principal_ehresmann_connections B
  obtain ⟨e, he⟩ := hVertical p
  intro A D h
  exact e.injective (Subtype.ext ((he A).trans (h.trans (he D).symm)))

example (B : PrincipalBundle) (A : LieAlgebra B) :
    Continuous (fun p : B.total.Carrier => (⟨p, fundamental B p A⟩ :
      TangentBundle 𝓘(ℝ, B.total.Model) B.total.Carrier)) := by
  obtain ⟨_, _, hSmooth, _⟩ := principal_ehresmann_connections B
  exact (hSmooth A).continuous

example (B : PrincipalBundle) (g : B.group.Carrier) :
    Function.Surjective (adjoint B g) := by
  obtain ⟨_, _, _, hAdjoint, _⟩ := principal_ehresmann_connections B
  obtain ⟨e, he⟩ := hAdjoint g
  intro a
  obtain ⟨x, hx⟩ := e.surjective a
  exact ⟨x, (he x).symm.trans hx⟩

example (B : PrincipalBundle)
    (H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p))
    (hH : IsHorizontal B H) (form other : OneForm B)
    (hf : IsConnection B form) (ho : IsConnection B other)
    (hfk : ∀ p, (form p).ker = H p) (hok : ∀ p, (other p).ker = H p) :
    form = other := by
  obtain ⟨_, _, _, _, _, _, _, hCorrespondence, _⟩ := principal_ehresmann_connections B
  obtain ⟨f, _, hu⟩ := (hCorrespondence H).mp hH
  exact (hu form ⟨hf, hfk⟩).trans (hu other ⟨ho, hok⟩).symm

example (B : PrincipalBundle)
    (H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p))
    (h : ∃! form : OneForm B, IsConnection B form ∧ ∀ p, (form p).ker = H p)
    (p : B.total.Carrier) (g : B.group.Carrier) :
    (H p).map (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model)
      (fun q => B.rightAction q g) p).toLinearMap = H (B.rightAction p g) := by
  obtain ⟨_, _, _, _, _, _, _, hCorrespondence, _⟩ := principal_ehresmann_connections B
  exact ((hCorrespondence H).mpr h).2.2 p g

example (B : PrincipalBundle) (U : TopologicalSpace.Opens B.base.Carrier)
    (s : ContMDiffMap 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) U B.total.Carrier ∞)
    (hs : ∀ x : U, B.projection (s x) = x.val) :
    ∃ (form : OneForm B) (A : LocalOneForm B U), IsConnection B form ∧
      ∀ x v, A x v = form (s x) (mfderiv 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) s x v) := by
  obtain ⟨_, _, _, _, _, _, _, _, hLocal, ⟨form, hf⟩, _⟩ := principal_ehresmann_connections B
  obtain ⟨A, hA⟩ := hLocal form hf U s hs
  exact ⟨form, A, hf, hA⟩

example (B : PrincipalBundle) (η : OneForm B) (hη : IsTensorial B η)
    (refForm : OneForm B) (hRef : IsConnection B refForm) : IsConnection B (η + refForm) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, V, hV, ⟨affine, haffine⟩, _⟩ :=
    principal_ehresmann_connections B
  let shifted := affine.vadd ⟨η, (hV η).mpr hη⟩ ⟨refForm, hRef⟩
  have h := haffine ⟨η, (hV η).mpr hη⟩ ⟨refForm, hRef⟩
  exact h ▸ shifted.property

example (B : PrincipalBundle) (η : OneForm B) (hη : IsTensorial B η) :
    ∃ (a : AdjointFormLift B), IsAdjointForm B a ∧
      (∃! descended : ∀ x : B.base.Carrier, TangentSpace 𝓘(ℝ, B.base.Model) x → AdjointFiber B x,
        ∀ p v, descended (B.projection p) v =
          (Quot.mk _ (⟨p, rfl⟩, a p v) : AdjointFiber B (B.projection p))) ∧
      ∀ p v, η p v = a p
        (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.base.Model) B.projection p v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, V, hV, _, W, hW, hDescend, pullback, hpullback⟩ :=
    principal_ehresmann_connections B
  obtain ⟨a, ha⟩ := pullback.surjective ⟨η, (hV η).mpr hη⟩
  refine ⟨a.val, (hW _).mp a.property, hDescend a, ?_⟩
  intro p v
  exact (congrArg (fun w : V => w.val p v) ha).symm.trans (hpullback a p v)
