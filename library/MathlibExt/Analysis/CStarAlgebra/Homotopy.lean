/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.UnitInterval

public import MathlibExt.Analysis.CStarAlgebra.ContinuousMap.Hom
import Mathlib.Topology.Path
import MathlibExt.Analysis.CStarAlgebra.ContinuousMap.IntervalGluing

/-!
# Point-norm homotopies of nonunital star-algebra homomorphisms

A homotopy is one nonunital star-algebra homomorphism into the algebra of
continuous paths, with its two endpoint actions fixed. Continuity of that
homomorphism is automatic for complex C-star algebras and is therefore not
repeated as structure data.
-/

@[expose] public section

open scoped CStarAlgebra

universe uA uB uC uD

namespace NonUnitalStarAlgHom

variable {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

/-- **Point-norm homotopy of star homomorphisms.** Let `A,B` be nonunital complex C*-algebras. Two
nonunital complex star homomorphisms `φ,ψ : A → B` are homotopic when a path of such homomorphisms
joins them and is norm-continuous at every fixed element of `A`. -/
def Homotopic (φ ψ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∃ F : A →⋆ₙₐ[ℂ] C(unitInterval, B),
    (∀ a, F a 0 = φ a) ∧ ∀ a, F a 1 = ψ a

namespace Homotopic

open ContinuousMap.IntervalGluing

/-- **Reflexivity of point-norm homotopy.** Let `A,B` be nonunital complex C*-algebras. Every nonunital
complex star homomorphism `A → B` is point-norm homotopic to itself. -/
theorem refl (φ : A →⋆ₙₐ[ℂ] B) : φ.Homotopic φ :=
  ⟨(constantHom B).comp φ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Symmetry of point-norm homotopy.** Let `A,B` be nonunital complex C*-algebras. If `φ,ψ : A → B`
are point-norm homotopic nonunital complex star homomorphisms, then `ψ` is homotopic to `φ`. -/
theorem symm {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ) :
    ψ.Homotopic φ := by
  obtain ⟨F, h0, h1⟩ := h
  exact ⟨(reverseHom B).comp F, fun a ↦ (reverseHom_zero B (F a)).trans (h1 a),
    fun a ↦ (reverseHom_one B (F a)).trans (h0 a)⟩

/-- **Transitivity of point-norm homotopy.** Let `A,B` be nonunital complex C*-algebras. For nonunital
complex star homomorphisms `φ,ψ,χ : A → B`, homotopies from `φ` to `ψ` and from `ψ` to `χ` give a
homotopy from `φ` to `χ`. -/
theorem trans {φ ψ χ : A →⋆ₙₐ[ℂ] B}
    (hφψ : φ.Homotopic ψ) (hψχ : ψ.Homotopic χ) : φ.Homotopic χ := by
  obtain ⟨F, hF0, hF1⟩ := hφψ
  obtain ⟨K, hK0, hK1⟩ := hψχ
  let pair := NonUnitalCStarPullback.lift (evalAt B 1) (evalAt B 0) F K
    (NonUnitalStarAlgHom.ext fun a ↦ (hF1 a).trans (hK0 a).symm)
  exact ⟨(glueHom (B := B)).comp pair, fun a ↦ (glueHom_zero (pair a)).trans (hF0 a),
    fun a ↦ (glueHom_one (pair a)).trans (hK1 a)⟩

/-- **Precomposition preserves point-norm homotopy.** Let `A,B,C` be nonunital complex C*-algebras and
all maps below be nonunital complex star homomorphisms. If `φ,ψ : A → B` are point-norm homotopic
and `η : C → A` is a nonunital complex star homomorphism, then `φ ∘ η` and `ψ ∘ η` are point-norm
homotopic. -/
theorem precomp {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ)
    (η : C →⋆ₙₐ[ℂ] A) : (φ.comp η).Homotopic (ψ.comp η) := by
  obtain ⟨F, h0, h1⟩ := h
  refine ⟨F.comp η, ?_, ?_⟩
  · intro c
    exact h0 (η c)
  · intro c
    exact h1 (η c)

/-- **Postcomposition preserves point-norm homotopy.** Let `A,B,C` be nonunital complex C*-algebras and
all maps below be nonunital complex star homomorphisms. If `φ,ψ : A → B` are point-norm homotopic
and `η : B → C` is a nonunital complex star homomorphism, then `η ∘ φ` and `η ∘ ψ` are point-norm
homotopic. -/
theorem postcomp {φ ψ : A →⋆ₙₐ[ℂ] B} (h : φ.Homotopic ψ)
    (η : B →⋆ₙₐ[ℂ] C) : (η.comp φ).Homotopic (η.comp ψ) := by
  obtain ⟨F, h0, h1⟩ := h
  refine ⟨(ContinuousMap.compNonUnitalStarAlgHom unitInterval η).comp F, ?_, ?_⟩
  · intro a
    simpa only [NonUnitalStarAlgHom.comp_apply, ContinuousMap.compNonUnitalStarAlgHom_apply]
      using congrArg (fun b : B => η b) (h0 a)
  · intro a
    simpa only [NonUnitalStarAlgHom.comp_apply, ContinuousMap.compNonUnitalStarAlgHom_apply]
      using congrArg (fun b : B => η b) (h1 a)

/-- **Composition preserves point-norm homotopy.** Let `A,B,C` be nonunital complex C*-algebras and all
maps below be nonunital complex star homomorphisms. If `φ₀,φ₁ : A → B` are point-norm homotopic and
`ψ₀,ψ₁ : B → C` are point-norm homotopic, their composites `ψ₀ ∘ φ₀` and `ψ₁ ∘ φ₁` are point-norm
homotopic. -/
theorem comp
    {φ0 φ1 : A →⋆ₙₐ[ℂ] B} {ψ0 ψ1 : B →⋆ₙₐ[ℂ] C}
    (hφ : φ0.Homotopic φ1) (hψ : ψ0.Homotopic ψ1) :
    (ψ0.comp φ0).Homotopic (ψ1.comp φ1) :=
  (hφ.postcomp ψ0).trans (hψ.precomp φ1)

/-- **Point-norm homotopy is an equivalence relation.** Let `A,B` be nonunital complex C*-algebras.
Point-norm homotopy is an equivalence relation on the nonunital complex star homomorphisms from `A`
to `B`. -/
theorem equivalence (A : Type uA) (B : Type uB)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    Equivalence (Homotopic :
      (A →⋆ₙₐ[ℂ] B) → (A →⋆ₙₐ[ℂ] B) → Prop) :=
  { refl := fun φ ↦ NonUnitalStarAlgHom.Homotopic.refl φ
    symm := fun {φ ψ} h ↦
      NonUnitalStarAlgHom.Homotopic.symm (φ := φ) (ψ := ψ) h
    trans := fun {φ ψ χ} h₁ h₂ ↦
      NonUnitalStarAlgHom.Homotopic.trans
        (φ := φ) (ψ := ψ) (χ := χ) h₁ h₂ }

end Homotopic

end NonUnitalStarAlgHom

namespace ContinuousMap

/-- **Endpoint evaluations are point-norm homotopic.** For a nonunital complex C*-algebra `A`,
evaluation at `0` and evaluation at `1` are point-norm homotopic nonunital complex star
homomorphisms from `C([0,1],A)` to `A`. -/
theorem evalZero_homotopic_evalOne
    (A : Type uA) [NonUnitalCStarAlgebra A] :
    (evalNonUnitalStarAlgHom (A := A) (0 : unitInterval)).Homotopic
      (evalNonUnitalStarAlgHom (A := A) (1 : unitInterval)) := by
  refine ⟨NonUnitalStarAlgHom.id ℂ C(unitInterval, A), ?_, ?_⟩
  · intro f
    rfl
  · intro f
    rfl

end ContinuousMap
