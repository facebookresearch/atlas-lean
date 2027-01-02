/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Projective dimension under restriction to a subgroup

An exact functor preserving projectives transports each strict upper bound
on projective dimension. Restriction of representations to a subgroup satisfies
these hypotheses, as does the equivalence with modules over the group ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ThompsonHomology

/-- Exact functors that preserve projectives cannot increase projective dimension. -/
theorem map_dimension_bound {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughProjectives C] (F : C ⥤ D) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesProjectiveObjects] (X : C) (n : ℕ)
    (hX : HasProjectiveDimensionLT X n) : HasProjectiveDimensionLT (F.obj X) n := by
  induction n generalizing X with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero] at hX ⊢
    exact F.map_isZero hX
  | succ n ih =>
    cases n with
    | zero =>
      rw [← projective_iff_hasProjectiveDimensionLT_one] at hX ⊢
      exact Functor.PreservesProjectiveObjects.projective_obj hX
    | succ n =>
      let p := Projective.π X
      let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
      have hs : S.ShortExact := { exact := ShortComplex.exact_kernel p }
      have hP : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
      apply ((hs.map_of_exact F).hasProjectiveDimensionLT_X₃_iff n
        (Functor.PreservesProjectiveObjects.projective_obj hP)).mpr
      exact ih S.X₁ ((hs.hasProjectiveDimensionLT_X₃_iff n hP).mp hX)

/-- Restricting a group-ring dimension bound to the trivial representation of a subgroup. -/
theorem subgroup_dimension_bound {G : Type} [Group G] (S : Subgroup G) (n : ℕ)
    (h : HasProjectiveDimensionLT
      ((Rep.toModuleMonoidAlgebra (k := ℤ) (G := G)).obj (Rep.trivial ℤ G ℤ)) n) :
    HasProjectiveDimensionLT (Rep.trivial ℤ S ℤ) n := by
  have hc : HasProjectiveDimensionLT
      ((Rep.toModuleMonoidAlgebra ⋙ Rep.ofModuleMonoidAlgebra).obj (Rep.trivial ℤ G ℤ)) n :=
    map_dimension_bound Rep.ofModuleMonoidAlgebra _ n h
  have hr : HasProjectiveDimensionLT (Rep.trivial ℤ G ℤ) n :=
    hasProjectiveDimensionLT_of_iso (Rep.unitIso (Rep.trivial ℤ G ℤ)).symm n
  exact map_dimension_bound (Rep.resFunctor S.subtype) _ n hr

end ThompsonHomology
