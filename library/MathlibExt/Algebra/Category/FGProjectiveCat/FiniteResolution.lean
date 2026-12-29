/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import MathlibExt.Algebra.Category.FGProjectiveCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import MathlibExt.Algebra.Category.FGModuleCat.ProjectiveResolution

/-!
# Finite resolutions by finitely generated projective modules

A finitely generated left module over a left Noetherian ring, in any universe in which the ring is
small, has projective dimension at most `n` if and only if it has a resolution of length `n` by
finitely generated projective modules (`ModuleCat.hasFiniteResolutionOfLength_isFGProjective_iff`).
For resolutions by arbitrary projective objects, in an abelian category with enough projectives,
this is Mathlib's
`CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE`.
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

/-- **Finite projective resolutions over a Noetherian ring.** Let $R$ be a left Noetherian ring, not
necessarily commutative, $M$ a finitely generated left $R$-module, in any universe in which $R$ is
small, and $n$ a natural number. Then $M$ has projective dimension at most $n$ if and only if there
is an exact sequence $0 \to P_n \to \cdots \to P_0 \to M \to 0$ with finitely generated projective
left $R$-modules $P_i$. -/
theorem hasFiniteResolutionOfLength_isFGProjective_iff {R : Type u} [Ring R] [IsNoetherianRing R]
    [Small.{v} R] (M : ModuleCat.{v} R) [Module.Finite R M] (n : ℕ) :
    (isFGProjective.{v} R).hasFiniteResolutionOfLength n M ↔ HasProjectiveDimensionLE M n := by
  refine ⟨fun h ↦ (ObjectProperty.hasFiniteResolutionOfLength.monotone (Q := isProjective _)
    (fun P ⟨_, _⟩ ↦ P.projective_of_categoryTheory_projective) M h).hasProjectiveDimensionLE,
    fun h ↦ ?_⟩
  induction n generalizing M with
  | zero =>
    have := (projective_iff_hasProjectiveDimensionLE_zero M).2 h
    exact .zero M ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨F, f, _, hf⟩ := FGModuleCat.exists_finiteFree_cover R (FGModuleCat.of R M)
    have hS := LinearMap.shortExact_shortComplexKer hf
    exact .succ _ n hS ⟨inferInstance, inferInstance⟩ (ih (of R (LinearMap.ker f.hom.hom))
      ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 h))

end ModuleCat
