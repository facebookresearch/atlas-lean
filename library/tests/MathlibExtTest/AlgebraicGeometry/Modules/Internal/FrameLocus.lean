/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus

/-! Tests for `MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus`. -/

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)

namespace FrameLocusTest

universe u

variable {X Z : Scheme.{u}}

/-- The unit section of the structure sheaf is a frame everywhere. -/
example : frameLocus (M := structureModule X) (1 : Γ(X, ⊤)) = ⊤ :=
  top_le_iff.1 (isFrameOn_one ⊤).le_frameLocus

/-- The zero section is a frame nowhere on a nonempty open. -/
example (M : X.Modules) : frameLocus (0 : Γ(M, ⊤)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have : Nonempty (frameLocus (0 : Γ(M, ⊤))) := ⟨⟨x, hx⟩⟩
  exact absurd ((isFrameOn_frameLocus (0 : Γ(M, ⊤))).eq_of_smul_res_eq le_rfl
    (a := (0 : Γ(X, frameLocus (0 : Γ(M, ⊤))))) (b := 1) (by simp)) zero_ne_one

/-- A frame cover stays one after pullback along any morphism. -/
example (ψ : Z ⟶ X) {M : X.Modules} {Λ : Type*} {S : Λ → Γ(M, ⊤)} (hS : IsFrameCover S) :
    IsFrameCover fun l => localPullback ψ M ⊤ (S l) :=
  isFrameCover_pullbackGlobal ψ fun z => hS (ψ z)

/-- For a frame cover the frame locus of a section commutes with pullback. -/
example (ψ : Z ⟶ X) {M : X.Modules} {Λ : Type*} {S : Λ → Γ(M, ⊤)} (hS : IsFrameCover S)
    (s : Γ(M, ⊤)) : frameLocus (localPullback ψ M ⊤ s) = ψ ⁻¹ᵁ frameLocus s :=
  le_antisymm (fun _ hz => mem_frameLocus_of_pullbackGlobal ψ hS s hz)
    ((isFrameOn_frameLocus s).pullbackGlobal ψ).le_frameLocus

end FrameLocusTest
