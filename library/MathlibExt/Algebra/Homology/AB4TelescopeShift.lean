/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.AB4HomologyCoproduct

/-! A coproduct shift with zero component homology maps acts as zero on homology. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasCoproducts.{v} C] [AB4 C]

lemma homology_telescopeShift_zero
    (F : Discrete ℕ ⥤ ChainComplex C ℤ) [HasColimit F]
    (s : ∀ n : ℕ, F.obj ⟨n⟩ ⟶ F.obj ⟨n + 1⟩)
    (t : colimit F ⟶ colimit F)
    (ht : ∀ n : ℕ, colimit.ι F ⟨n⟩ ≫ t = s n ≫ colimit.ι F ⟨n + 1⟩)
    (i : ℤ) (hs : ∀ n : ℕ, homologyMap (s n) i = 0) :
    homologyMap t i = 0 := by
  apply (cancel_epi (homologyNatColimitIso F i).inv).1
  apply colimit.hom_ext
  intro n
  cases n with
  | mk n =>
    rw [← Category.assoc, ι_homologyNatColimitIso_inv,
      ← HomologicalComplex.homologyMap_comp, ht n,
      HomologicalComplex.homologyMap_comp, hs n,
      Limits.zero_comp, Limits.comp_zero]
    exact Eq.symm (by apply Limits.comp_zero)

end HomologicalComplex
