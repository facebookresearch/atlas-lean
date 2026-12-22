/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialComplexProductDifference
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

universe u v u' v' w

open CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D]
variable {ι : Type w} {c : ComplexShape ι}

section ZeroPreserving

variable [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
variable (K : ℕ → HomologicalComplex C c)
  (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
  (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
  (hs : ∀ n : ℕ, ∀ i : ι, s n i ≫ (b n).f i = 𝟙 ((K n).X i))
  (p : Fan K)
  (hpX : ∀ i : ι, IsLimit
    (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)))
  (δ : p.pt ⟶ p.pt)
  (hδ : ∀ n : ℕ, δ ≫ p.proj n =
    p.proj n - p.proj (n + 1) ≫ b n)

include b s hs hpX hδ
/-- A zero-preserving coefficient functor sends the recursive component
section to a section of the corresponding component of its mapped difference.
-/
theorem splitSequentialComplexProductTermSection_map_comp_difference (i : ι) :
    F.map (splitSequentialComplexProductTermSection K s p hpX i) ≫
        ((F.mapHomologicalComplex c).map δ).f i = 𝟙 (F.obj (p.pt.X i)) := by
  change F.map (splitSequentialComplexProductTermSection K s p hpX i) ≫
    F.map (δ.f i) = 𝟙 _
  rw [← F.map_comp,
    splitSequentialComplexProductTermSection_comp_difference K b s hs p hpX δ hδ i,
    F.map_id]

/-- The mapped product-difference morphism is epic because its component
sections are preserved by the coefficient functor.
-/
theorem splitSequentialComplexProductDifference_map_epi :
    Epi ((F.mapHomologicalComplex c).map δ) := by
  constructor
  intro Y u v huv
  apply HomologicalComplex.hom_ext
  intro i
  let R := F.map (splitSequentialComplexProductTermSection K s p hpX i)
  have hR : R ≫ ((F.mapHomologicalComplex c).map δ).f i =
      𝟙 (F.obj (p.pt.X i)) :=
    splitSequentialComplexProductTermSection_map_comp_difference
      F K b s hs p hpX δ hδ i
  have w := congrArg
    (fun a : (F.mapHomologicalComplex c).obj p.pt ⟶ Y => R ≫ a.f i) huv
  change R ≫ (((F.mapHomologicalComplex c).map δ).f i ≫ u.f i) =
    R ≫ (((F.mapHomologicalComplex c).map δ).f i ≫ v.f i) at w
  simpa only [← Category.assoc, hR, Category.id_comp] using w

end ZeroPreserving

section AbelianTarget

variable [Abelian D]

/-- In an Abelian target, the mapped product difference has its short-exact kernel sequence.
Degreewise sections supply epimorphy of the map.
-/
theorem sequentialComplexProductDifference_map_kernelSequence_shortExact
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
    (hs : ∀ n : ℕ, ∀ i : ι, s n i ≫ (b n).f i = 𝟙 ((K n).X i))
    (p : Fan K) (hp : IsLimit p)
    (hpX : ∀ i : ι, IsLimit
      (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i))) :
    (ShortComplex.kernelSequence
      ((F.mapHomologicalComplex c).map
        (sequentialComplexProductDifference K b p hp))).ShortExact := by
  let δ := sequentialComplexProductDifference K b p hp
  have hδ : ∀ n : ℕ, δ ≫ p.proj n =
      p.proj n - p.proj (n + 1) ≫ b n :=
    fun n => sequentialComplexProductDifference_projection K b p hp n
  letI : Epi ((F.mapHomologicalComplex c).map
      (sequentialComplexProductDifference K b p hp)) :=
    splitSequentialComplexProductDifference_map_epi F K b s hs p hpX δ hδ
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
    (by infer_instance)
    (inferInstanceAs (Epi ((F.mapHomologicalComplex c).map
      (sequentialComplexProductDifference K b p hp))))

end AbelianTarget

end CategoryTheory.Limits
