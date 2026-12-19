/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyKernelCokernelCharts

/-!
# Original family squares retain native homology kernel and cokernel charts

An actual original square of complex-valued families is mapped by the
native assembly and homology functors. The earned readout square then
retains the original kernel inclusions and cokernel projections.
Naturality follows from those characteristic equations, with no
expected kernel or cokernel comparison square as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G F' G' : J ⥤ HomologicalComplex D c}
  (a : F ⟶ G) (b : F' ⟶ G') (s : F ⟶ F') (t : G ⟶ G')
  (w : a ≫ t = s ≫ b) (i : ι)

/-- Mapping the original square earns the actual assembled homology square. -/
theorem ofFunctorMap_homology_original_square :
    homologyMap (ofFunctorMap a) i ≫ homologyMap (ofFunctorMap t) i =
      homologyMap (ofFunctorMap s) i ≫ homologyMap (ofFunctorMap b) i := by
  simpa only [Functor.map_comp] using congrArg
    (fun u => (functorToComplexOfFunctors ⋙ homologyFunctor (J ⥤ D) c i).map u) w

/-- Native postcomposition earns the original pointwise family homology square. -/
theorem originalFamily_homology_square :
    whiskerRight a (homologyFunctor D c i) ≫ whiskerRight t (homologyFunctor D c i) =
      whiskerRight s (homologyFunctor D c i) ≫ whiskerRight b (homologyFunctor D c i) := by
  simpa only [Functor.map_comp] using congrArg
    (fun u => ((Functor.whiskeringRight J (HomologicalComplex D c) D).obj
      (homologyFunctor D c i)).map u) w

/-- The earned kernel chart retains actual native maps of original family squares. -/
theorem ofFunctorHomologyKernelIso_naturality :
    kernel.map (homologyMap (ofFunctorMap a) i) (homologyMap (ofFunctorMap b) i)
        (homologyMap (ofFunctorMap s) i) (homologyMap (ofFunctorMap t) i)
        (ofFunctorMap_homology_original_square a b s t w i) ≫
          (ofFunctorHomologyKernelIso b i).hom =
      (ofFunctorHomologyKernelIso a i).hom ≫
        kernel.map (whiskerRight a (homologyFunctor D c i))
          (whiskerRight b (homologyFunctor D c i))
          (whiskerRight s (homologyFunctor D c i))
          (whiskerRight t (homologyFunctor D c i))
          (originalFamily_homology_square a b s t w i) := by
  let fa := homologyMap (ofFunctorMap a) i
  let fb := homologyMap (ofFunctorMap b) i
  let ga := whiskerRight a (homologyFunctor D c i)
  let gb := whiskerRight b (homologyFunctor D c i)
  let p := homologyMap (ofFunctorMap s) i
  let p' := whiskerRight s (homologyFunctor D c i)
  let u := kernel.map fa fb p (homologyMap (ofFunctorMap t) i)
    (ofFunctorMap_homology_original_square a b s t w i)
  let v := kernel.map ga gb p' (whiskerRight t (homologyFunctor D c i))
    (originalFamily_homology_square a b s t w i)
  have hu : u ≫ kernel.ι fb = kernel.ι fa ≫ p := kernel.lift_ι _ _ _
  have hv : v ≫ kernel.ι gb = kernel.ι ga ≫ p' := kernel.lift_ι _ _ _
  have hp : p ≫ (ofFunctorHomologyIso F' i).hom =
      (ofFunctorHomologyIso F i).hom ≫ p' := ofFunctorHomologyIso_hom_naturality s i
  apply (cancel_mono (kernel.ι gb)).mp
  change (u ≫ (ofFunctorHomologyKernelIso b i).hom) ≫ kernel.ι gb =
    ((ofFunctorHomologyKernelIso a i).hom ≫ v) ≫ kernel.ι gb
  calc
    (u ≫ (ofFunctorHomologyKernelIso b i).hom) ≫ kernel.ι gb =
        u ≫ (kernel.ι fb ≫ (ofFunctorHomologyIso F' i).hom) := by
          rw [Category.assoc, ofFunctorHomologyKernelIso_hom_ι]
    _ = (kernel.ι fa ≫ p) ≫ (ofFunctorHomologyIso F' i).hom := by
          rw [← Category.assoc, hu]
    _ = kernel.ι fa ≫ ((ofFunctorHomologyIso F i).hom ≫ p') := by
          rw [Category.assoc, hp]
    _ = ((ofFunctorHomologyKernelIso a i).hom ≫ kernel.ι ga) ≫ p' := by
          rw [← Category.assoc, ← ofFunctorHomologyKernelIso_hom_ι]
    _ = (ofFunctorHomologyKernelIso a i).hom ≫ (v ≫ kernel.ι gb) := by
          rw [Category.assoc, ← hv]
    _ = ((ofFunctorHomologyKernelIso a i).hom ≫ v) ≫ kernel.ι gb := by
          rw [Category.assoc]

/-- The earned cokernel chart retains actual native maps of original family squares. -/
theorem ofFunctorHomologyCokernelIso_naturality :
    cokernel.map (homologyMap (ofFunctorMap a) i) (homologyMap (ofFunctorMap b) i)
        (homologyMap (ofFunctorMap s) i) (homologyMap (ofFunctorMap t) i)
        (ofFunctorMap_homology_original_square a b s t w i) ≫
          (ofFunctorHomologyCokernelIso b i).hom =
      (ofFunctorHomologyCokernelIso a i).hom ≫
        cokernel.map (whiskerRight a (homologyFunctor D c i))
          (whiskerRight b (homologyFunctor D c i))
          (whiskerRight s (homologyFunctor D c i))
          (whiskerRight t (homologyFunctor D c i))
          (originalFamily_homology_square a b s t w i) := by
  let fa := homologyMap (ofFunctorMap a) i
  let fb := homologyMap (ofFunctorMap b) i
  let ga := whiskerRight a (homologyFunctor D c i)
  let gb := whiskerRight b (homologyFunctor D c i)
  let q := homologyMap (ofFunctorMap t) i
  let q' := whiskerRight t (homologyFunctor D c i)
  let u := cokernel.map fa fb (homologyMap (ofFunctorMap s) i) q
    (ofFunctorMap_homology_original_square a b s t w i)
  let v := cokernel.map ga gb (whiskerRight s (homologyFunctor D c i)) q'
    (originalFamily_homology_square a b s t w i)
  have hu : cokernel.π fa ≫ u = q ≫ cokernel.π fb := cokernel.π_desc _ _ _
  have hv : cokernel.π ga ≫ v = q' ≫ cokernel.π gb := cokernel.π_desc _ _ _
  have hq : q ≫ (ofFunctorHomologyIso G' i).hom =
      (ofFunctorHomologyIso G i).hom ≫ q' := ofFunctorHomologyIso_hom_naturality t i
  apply (cancel_epi (cokernel.π fa)).mp
  change cokernel.π fa ≫ (u ≫ (ofFunctorHomologyCokernelIso b i).hom) =
    cokernel.π fa ≫ ((ofFunctorHomologyCokernelIso a i).hom ≫ v)
  calc
    cokernel.π fa ≫ (u ≫ (ofFunctorHomologyCokernelIso b i).hom) =
        (q ≫ cokernel.π fb) ≫ (ofFunctorHomologyCokernelIso b i).hom := by
          rw [← Category.assoc, hu]
    _ = q ≫ ((ofFunctorHomologyIso G' i).hom ≫ cokernel.π gb) := by
          rw [Category.assoc, ofFunctorHomologyCokernelIso_π_hom]
    _ = ((ofFunctorHomologyIso G i).hom ≫ q') ≫ cokernel.π gb := by
          rw [← Category.assoc, hq]
    _ = (ofFunctorHomologyIso G i).hom ≫ (cokernel.π ga ≫ v) := by
          rw [Category.assoc, ← hv]
    _ = (cokernel.π fa ≫ (ofFunctorHomologyCokernelIso a i).hom) ≫ v := by
          rw [← Category.assoc, ← ofFunctorHomologyCokernelIso_π_hom]
    _ = cokernel.π fa ≫ ((ofFunctorHomologyCokernelIso a i).hom ≫ v) := by
          rw [Category.assoc]

end HomologicalComplex
