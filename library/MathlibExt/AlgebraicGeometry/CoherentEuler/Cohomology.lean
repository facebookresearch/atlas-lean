/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt

/-!
# Cohomology of sheaves of modules over open subsets of a scheme

For an open subset `U` of a scheme `X` and a sheaf of modules `F` on `X`, `HOn U F n` is the group
`Ext` of degree `n` from the sheaf of modules `Zf U` that represents the sections over `U` to `F`.
In degree zero it is `Γ(F, U)`. The condition `IsQC F` says that, for every affine open subset `U`
and every function `f` on `U`, the sections of `F` over the locus `D(f)` where `f` does not vanish
are the localization at `f` of its sections over `U`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open SectionExt

universe u

variable {X : Scheme.{u}}

/-! ### Sections of exact sequences -/

theorem exists_app_eq_of_exact {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    (U : X.Opens) (x : Γ(S.X₂, U)) (hx : S.g.app U x = 0) : ∃ y : Γ(S.X₁, U), S.f.app U y = x := by
  obtain ⟨α, rfl⟩ := (secEquiv U S.X₂).surjective x
  rw [← secEquiv_comp] at hx
  have hα : α ≫ S.g = 0 := (secEquiv U S.X₃).injective (hx.trans (secEquiv_eq 0).symm)
  refine ⟨secEquiv U S.X₁ (hS.lift α hα), ?_⟩
  rw [← secEquiv_comp, hS.lift_f]

theorem app_comp_eq_zero (S : ShortComplex X.Modules) (U : X.Opens) (y : Γ(S.X₁, U)) :
    S.g.app U (S.f.app U y) = 0 := by
  have h := congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.app U y) S.zero
  exact h

/-! ### Cohomology over an open subset -/

-- The cohomology of `F` over `U`.
abbrev HOn (U : X.Opens) (F : X.Modules) (n : ℕ) : Type u := Ext (Zf U) F n

/-! ### Quasi-coherence on sections -/

-- The quasi-coherence condition on sections over affine open subsets: sections over `D(f)` are
-- the localization of the sections over `U` at `f`.
structure IsQC (F : X.Modules) : Prop where
  tors : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (s : Γ(F, U)),
    F.presheaf.map (homOfLE (X.basicOpen_le f)).op s = 0 → ∃ n : ℕ, f ^ n • s = 0
  ext : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
    ∃ (n : ℕ) (s : Γ(F, U)), F.presheaf.map (homOfLE (X.basicOpen_le f)).op s =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • t

theorem res_res (F : X.Modules) {U V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U)
    (s : Γ(F, U)) : F.presheaf.map j.op (F.presheaf.map i.op s) = F.presheaf.map k.op s :=
  (ConcreteCategory.congr_hom (F.presheaf.map_comp i.op j.op) s).symm

theorem res_res' {U V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U)
    (s : Γ(X, U)) : X.presheaf.map j.op (X.presheaf.map i.op s) = X.presheaf.map k.op s :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp i.op j.op) s).symm

theorem subsingleton_sections_bot (F : X.Modules) : Subsingleton Γ(F, (⊥ : X.Opens)) := by
  refine ⟨fun s t ↦ ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ (fun i : PEmpty.{u + 1} ↦ ⊥) ⊥
    (fun i ↦ i.elim) bot_le s t (fun i ↦ i.elim)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
