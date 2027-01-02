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

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import MathlibExt.Algebra.Homology.QuasiIsoElements

/-!
# Quasi-isomorphisms from cycle classes of module short complexes

Let R be an arbitrary ring and φ:S → T a morphism of short complexes of
R-modules. If every cycle y of T has a cycle x of S with
[φ₂(x)]=[y] in T₂/Im(T.f), the induced homology map is surjective.
If a cycle x of S whose image class vanishes also has [x]=0 in
S₂/Im(S.f), that homology map is injective.
Together these conditions make φ a quasi-isomorphism. The ring and
module-carrier universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {R : Type u} [Ring R]

/-- Let R be an arbitrary ring and φ:S → T a morphism of short complexes
of independently sized R-modules. Assume every y∈T₂ with T.g(y)=0
admits x∈S₂ with S.g(x)=0 and [φ₂(x)]=[y] in T₂/Im(T.f).
Assume also that S.g(x)=0 and [φ₂(x)]=0 imply [x]=0 in S₂/Im(S.f).
Then the canonical homology map of φ is an isomorphism, so φ is a
quasi-isomorphism of short complexes. -/
theorem moduleCat_quasiIso_of_cycle_classes {S T : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ T)
    (hLift : ∀ y : T.X₂, T.g.hom y = 0 →
      ∃ (x : S.X₂) (_hx : S.g.hom x = 0),
        T.pOpcycles.hom (φ.τ₂.hom x) = T.pOpcycles.hom y)
    (hDetect : ∀ x : S.X₂, S.g.hom x = 0 →
      T.pOpcycles.hom (φ.τ₂.hom x) = 0 → S.pOpcycles.hom x = 0) :
    ShortComplex.QuasiIso φ := by
  rw [← quasiIso_map_iff_of_preservesLeftHomology (forget₂ (ModuleCat.{v} R) AddCommGrpCat),
    ab_quasiIso_iff]
  constructor
  · intro x hx w hw
    exact (S.moduleCat_pOpcycles_eq_zero_iff x).mp
      (hDetect x hx ((T.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨w, hw⟩))
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hLift y hy
    obtain ⟨w, hw⟩ := (T.moduleCat_pOpcycles_eq_iff y (φ.τ₂.hom x)).mp hxy.symm
    exact ⟨x, w, hx, eq_sub_iff_add_eq'.mp hw⟩


end CategoryTheory.ShortComplex
