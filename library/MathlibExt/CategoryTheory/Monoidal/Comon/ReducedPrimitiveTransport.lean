/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Reduced primitive kernels under monoidal transport

The already public primitive comparison is compatible with the split reduction
isomorphism. Canonical maps exist without kernel preservation. Preserving precisely
the selected reduced-coproduct kernel makes its comparison invertible, and the
compatibility square then gives invertibility of the original primitive comparison.
No preservation of all kernels, flatness or comparison-isomorphism premise is added.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v u' v'

namespace CategoryTheory.ComonObj.Reduction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasKernels C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasKernels D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

attribute [local instance] ComonObj.instTensorUnit

attribute [local instance] Functor.obj.instComonObj

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]

/-- The image reduced primitive inclusion descends through the actual reduced
comparison. Its factorization follows from the transported coproduct equation. -/
def reducedKernelComparison :
    F.obj (kernel (comul X η)) ⟶ kernel (comul (F.obj X) (primitivePoint F η)) :=
  kernel.lift (comul (F.obj X) (primitivePoint F η))
    (F.map (kernel.ι (comul X η)) ≫ comparison F X) (by
      rw [Category.assoc, comparison_comul, ← Category.assoc,
        ← F.map_comp, kernel.condition, F.map_zero, zero_comp])

/-- The reduced primitive comparison retains the image kernel inclusion and
the actual reduced carrier comparison after target kernel inclusion. -/
@[reassoc (attr := simp)]
theorem reducedKernelComparison_ι :
    reducedKernelComparison F X η ≫ kernel.ι (comul (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (comul X η)) ≫ comparison F X := kernel.lift_ι _ _ _

/-- The reduced tensor comparison is the actual inverse monoidal tensor map
followed by the tensor of the split reduced carrier isomorphisms. -/
def reducedTensorIso :
    F.obj (reduced X ⊗ reduced X) ≅ reduced (F.obj X) ⊗ reduced (F.obj X) :=
  (Functor.Monoidal.μIso F (reduced X) (reduced X)).symm ≪≫
    tensorIso (comparisonIso F X η) (comparisonIso F X η)

/-- The actual reduced carrier and tensor isomorphisms identify the kernel of
the image coproduct with the target reduced-coproduct kernel. This comparison
uses no preservation premise because it is a native kernel map of isomorphisms. -/
def reducedKernelTargetIso :
    kernel (F.map (comul X η)) ≅ kernel (comul (F.obj X) (primitivePoint F η)) :=
  kernel.mapIso (F.map (comul X η)) (comul (F.obj X) (primitivePoint F η))
    (comparisonIso F X η) (reducedTensorIso F X η) (comparison_comul F X η).symm

private theorem reducedKernelTargetIso_hom_ι :
    (reducedKernelTargetIso F X η).hom ≫ kernel.ι (comul (F.obj X) (primitivePoint F η)) =
      kernel.ι (F.map (comul X η)) ≫ comparison F X := by
  change kernel.map (F.map (comul X η)) (comul (F.obj X) (primitivePoint F η))
      (comparison F X) (reducedTensorIso F X η).hom (comparison_comul F X η).symm ≫
    kernel.ι (comul (F.obj X) (primitivePoint F η)) = _
  exact kernel.lift_ι _ _ _

/-- Reduced primitive comparison factors through the ordinary native kernel
comparison and the actual target kernel identification. -/
@[reassoc]
theorem reducedKernelComparison_factor :
    kernelComparison (comul X η) F ≫ (reducedKernelTargetIso F X η).hom =
      reducedKernelComparison F X η := by
  apply (cancel_mono (kernel.ι (comul (F.obj X) (primitivePoint F η)))).mp
  rw [Category.assoc, reducedKernelTargetIso_hom_ι, ← Category.assoc, kernelComparison_comp_ι,
    reducedKernelComparison_ι]

/-- Preserving the selected reduced-coproduct kernel gives its native comparison
isomorphism, using actual source and target comparison isomorphisms. -/
def reducedKernelIso [PreservesLimit (parallelPair (comul X η) 0) F] :
    F.obj (kernel (comul X η)) ≅ kernel (comul (F.obj X) (primitivePoint F η)) :=
  PreservesKernel.iso F (comul X η) ≪≫ reducedKernelTargetIso F X η

/-- The invertible reduced primitive comparison is the already defined
canonical kernel descent, not a separately assumed isomorphism. -/
theorem reducedKernelIso_hom [PreservesLimit (parallelPair (comul X η) 0) F] :
    (reducedKernelIso F X η).hom = reducedKernelComparison F X η := by
  change (PreservesKernel.iso F (comul X η)).hom ≫ (reducedKernelTargetIso F X η).hom =
    reducedKernelComparison F X η
  rw [PreservesKernel.iso_hom, reducedKernelComparison_factor]

/-- The canonical reduced primitive comparison is invertible under preservation
of precisely the reduced-coproduct kernel. -/
theorem reducedKernelComparison_isIso [PreservesLimit (parallelPair (comul X η) 0) F] :
    IsIso (reducedKernelComparison F X η) := by
  rw [← reducedKernelIso_hom F X η]
  infer_instance

/-- The public primitive comparison commutes with the split reduction primitive
isomorphisms. This square requires no kernel-preservation assumption. -/
@[reassoc]
theorem primitiveComparison_square :
    F.map (primitiveToReduced X η) ≫ reducedKernelComparison F X η =
      ComonObj.primitiveComparison F X η ≫
        primitiveToReduced (F.obj X) (primitivePoint F η) := by
  let i : ComonObj.primitives X η ⟶ X := kernel.ι (ComonObj.primitiveEquation X η)
  let j : ComonObj.primitives (F.obj X) (primitivePoint F η) ⟶ F.obj X :=
    kernel.ι (ComonObj.primitiveEquation (F.obj X) (primitivePoint F η))
  let k := kernel.ι (comul (F.obj X) (primitivePoint F η))
  let sourceMap : F.obj (ComonObj.primitives X η) ⟶ F.obj (kernel (comul X η)) :=
    F.map (primitiveToReduced X η)
  let t : ComonObj.primitives (F.obj X) (primitivePoint F η) ⟶
      kernel (comul (F.obj X) (primitivePoint F η)) :=
    primitiveToReduced (F.obj X) (primitivePoint F η)
  let p := projection (F.obj X) (primitivePoint F η)
  let c := ComonObj.primitiveComparison F X η
  have hTo : t ≫ k = j ≫ p := primitiveToReduced_ι (F.obj X) (primitivePoint F η)
  have hCompare : c ≫ j = F.map i := ComonObj.primitiveComparison_ι F X η
  have hLeft : (sourceMap ≫ reducedKernelComparison F X η) ≫ k = F.map i ≫ p := by
    change (F.map (primitiveToReduced X η) ≫ reducedKernelComparison F X η) ≫
        kernel.ι (comul (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (ComonObj.primitiveEquation X η)) ≫
        projection (F.obj X) (primitivePoint F η)
    rw [Category.assoc, reducedKernelComparison_ι, ← Category.assoc,
      ← F.map_comp, primitiveToReduced_ι, F.map_comp, Category.assoc, projection_comparison]
  have hRight : (c ≫ t) ≫ k = F.map i ≫ p := by
    calc
      (c ≫ t) ≫ k = c ≫ (t ≫ k) := Category.assoc c t k
      _ = c ≫ (j ≫ p) :=
        congrArg (fun g : ComonObj.primitives (F.obj X) (primitivePoint F η) ⟶
          reduced (F.obj X) => c ≫ g) hTo
      _ = (c ≫ j) ≫ p := (Category.assoc c j p).symm
      _ = F.map i ≫ p :=
        congrArg (fun g : F.obj (ComonObj.primitives X η) ⟶ F.obj X => g ≫ p) hCompare
  exact (cancel_mono k).mp (hLeft.trans hRight.symm)

/-- Reduced-kernel preservation makes the already public primitive comparison
an isomorphism through the actual split primitive comparisons on both sides. -/
def primitiveIsoViaReduced [PreservesLimit (parallelPair (comul X η) 0) F] :
    F.obj (ComonObj.primitives X η) ≅
      ComonObj.primitives (F.obj X) (primitivePoint F η) :=
  F.mapIso (primitiveIso X η) ≪≫ reducedKernelIso F X η ≪≫
    (primitiveIso (F.obj X) (primitivePoint F η)).symm

/-- The composite isomorphism supplied by reduced-kernel preservation has exactly
the public primitive comparison as its forward map. -/
theorem primitiveIsoViaReduced_hom [PreservesLimit (parallelPair (comul X η) 0) F] :
    (primitiveIsoViaReduced F X η).hom = ComonObj.primitiveComparison F X η := by
  let a : ComonObj.primitives X η ≅ kernel (comul X η) := primitiveIso X η
  let b : ComonObj.primitives (F.obj X) (primitivePoint F η) ≅
      kernel (comul (F.obj X) (primitivePoint F η)) :=
    primitiveIso (F.obj X) (primitivePoint F η)
  let c := ComonObj.primitiveComparison F X η
  let r := reducedKernelComparison F X η
  have hSquare : F.map a.hom ≫ r = c ≫ b.hom := primitiveComparison_square F X η
  change F.map a.hom ≫ (reducedKernelIso F X η).hom ≫ b.inv = c
  calc
    F.map a.hom ≫ (reducedKernelIso F X η).hom ≫ b.inv =
      F.map a.hom ≫ r ≫ b.inv :=
        congrArg (fun g : F.obj (kernel (comul X η)) ⟶
          kernel (comul (F.obj X) (primitivePoint F η)) =>
            F.map a.hom ≫ g ≫ b.inv) (reducedKernelIso_hom F X η)
    _ = (F.map a.hom ≫ r) ≫ b.inv := (Category.assoc (F.map a.hom) r b.inv).symm
    _ = (c ≫ b.hom) ≫ b.inv :=
      congrArg (fun g : F.obj (ComonObj.primitives X η) ⟶
        kernel (comul (F.obj X) (primitivePoint F η)) => g ≫ b.inv) hSquare
    _ = c ≫ (b.hom ≫ b.inv) := Category.assoc c b.hom b.inv
    _ = c ≫ 𝟙 _ :=
      congrArg (fun g : ComonObj.primitives (F.obj X) (primitivePoint F η) ⟶
        ComonObj.primitives (F.obj X) (primitivePoint F η) => c ≫ g) b.hom_inv_id
    _ = c := Category.comp_id c

/-- No full left-exactness is needed: preserving the one reduced-coproduct kernel
already makes the public primitive comparison invertible. -/
theorem primitiveComparison_isIso_of_preservesReduced
    [PreservesLimit (parallelPair (comul X η) 0) F] :
    IsIso (ComonObj.primitiveComparison F X η) := by
  rw [← primitiveIsoViaReduced_hom F X η]
  infer_instance

/-- Preserving the selected original primitive kernel also identifies the
reduced primitive kernel through the same split comparison square. -/
def reducedKernelIsoViaPrimitive
    [PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F] :
    F.obj (kernel (comul X η)) ≅ kernel (comul (F.obj X) (primitivePoint F η)) :=
  (F.mapIso (primitiveIso X η)).symm ≪≫ ComonObj.primitiveIso F X η ≪≫
    primitiveIso (F.obj X) (primitivePoint F η)

/-- The isomorphism from original primitive-kernel preservation has the actual
reduced kernel comparison as its forward map. -/
theorem reducedKernelIsoViaPrimitive_hom
    [PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F] :
    (reducedKernelIsoViaPrimitive F X η).hom = reducedKernelComparison F X η := by
  let a : ComonObj.primitives X η ≅ kernel (comul X η) := primitiveIso X η
  let b : ComonObj.primitives (F.obj X) (primitivePoint F η) ≅
      kernel (comul (F.obj X) (primitivePoint F η)) :=
    primitiveIso (F.obj X) (primitivePoint F η)
  let c := ComonObj.primitiveComparison F X η
  let r := reducedKernelComparison F X η
  have hSquare : F.map a.hom ≫ r = c ≫ b.hom := primitiveComparison_square F X η
  have hInverse : F.map a.inv ≫ F.map a.hom = 𝟙 (F.obj (kernel (comul X η))) := by
    calc
      F.map a.inv ≫ F.map a.hom = F.map (a.inv ≫ a.hom) := (F.map_comp a.inv a.hom).symm
      _ = F.map (𝟙 (kernel (comul X η))) :=
        congrArg (fun g : kernel (comul X η) ⟶ kernel (comul X η) => F.map g) a.inv_hom_id
      _ = 𝟙 _ := F.map_id _
  change F.map a.inv ≫ (ComonObj.primitiveIso F X η).hom ≫ b.hom = r
  calc
    F.map a.inv ≫ (ComonObj.primitiveIso F X η).hom ≫ b.hom =
        F.map a.inv ≫ c ≫ b.hom :=
      congrArg (fun g : F.obj (ComonObj.primitives X η) ⟶
        ComonObj.primitives (F.obj X) (primitivePoint F η) =>
          F.map a.inv ≫ g ≫ b.hom) (ComonObj.primitiveIso_hom F X η)
    _ = F.map a.inv ≫ (F.map a.hom ≫ r) :=
      congrArg (fun g : F.obj (ComonObj.primitives X η) ⟶
        kernel (comul (F.obj X) (primitivePoint F η)) => F.map a.inv ≫ g) hSquare.symm
    _ = (F.map a.inv ≫ F.map a.hom) ≫ r := (Category.assoc (F.map a.inv) (F.map a.hom) r).symm
    _ = 𝟙 _ ≫ r :=
      congrArg (fun g : F.obj (kernel (comul X η)) ⟶ F.obj (kernel (comul X η)) =>
        g ≫ r) hInverse
    _ = r := Category.id_comp r

/-- Original primitive-kernel preservation implies preservation of the selected
reduced-coproduct kernel. The proof reflects its canonical kernel comparison
isomorphism; it does not assume an output comparison isomorphism. -/
theorem preservesReducedKernel_of_preservesPrimitive
    [PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F] :
    PreservesLimit (parallelPair (comul X η) 0) F := by
  have hr : IsIso (reducedKernelComparison F X η) := by
    rw [← reducedKernelIsoViaPrimitive_hom F X η]
    infer_instance
  letI := hr
  have h : kernelComparison (comul X η) F =
      reducedKernelComparison F X η ≫ (reducedKernelTargetIso F X η).inv := by
    rw [← reducedKernelComparison_factor, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hk : IsIso (kernelComparison (comul X η) F) := by
    rw [h]
    infer_instance
  letI := hk
  exact PreservesKernel.of_iso_comparison F (comul X η)

private def primitiveTargetIso :
    kernel (F.map (ComonObj.primitiveEquation X η)) ≅
      ComonObj.primitives (F.obj X) (primitivePoint F η) :=
  (kernelCompMono (F.map (ComonObj.primitiveEquation X η))
    (Functor.OplaxMonoidal.δ F X X)).symm ≪≫
      kernelIsoOfEq (ComonObj.primitiveEquation_transport F X η)

private theorem primitiveComparison_factor :
    kernelComparison (ComonObj.primitiveEquation X η) F ≫
      (primitiveTargetIso F X η).hom = ComonObj.primitiveComparison F X η := by
  let i : ComonObj.primitives X η ⟶ X := kernel.ι (ComonObj.primitiveEquation X η)
  let j : ComonObj.primitives (F.obj X) (primitivePoint F η) ⟶ F.obj X :=
    kernel.ι (ComonObj.primitiveEquation (F.obj X) (primitivePoint F η))
  haveI : Mono j := by
    change Mono (kernel.ι (ComonObj.primitiveEquation (F.obj X) (primitivePoint F η)))
    infer_instance
  have hCompare : ComonObj.primitiveComparison F X η ≫ j = F.map i :=
    ComonObj.primitiveComparison_ι F X η
  have hFactor : (kernelComparison (ComonObj.primitiveEquation X η) F ≫
      (primitiveTargetIso F X η).hom) ≫ j = F.map i := by
    change (kernelComparison (ComonObj.primitiveEquation X η) F ≫
        ((kernelCompMono (F.map (ComonObj.primitiveEquation X η))
          (Functor.OplaxMonoidal.δ F X X)).symm ≪≫
          kernelIsoOfEq (ComonObj.primitiveEquation_transport F X η)).hom) ≫
        kernel.ι (ComonObj.primitiveEquation (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (ComonObj.primitiveEquation X η))
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [kernelIsoOfEq_hom_comp_ι]
    have hk :
        (kernelCompMono (F.map (ComonObj.primitiveEquation X η))
          (Functor.OplaxMonoidal.δ F X X)).inv ≫
          kernel.ι (F.map (ComonObj.primitiveEquation X η) ≫ Functor.OplaxMonoidal.δ F X X) =
        kernel.ι (F.map (ComonObj.primitiveEquation X η)) := by
      change kernel.lift _ (kernel.ι (F.map (ComonObj.primitiveEquation X η))) _ ≫ kernel.ι _ = _
      exact kernel.lift_ι _ _ _
    rw [hk, kernelComparison_comp_ι]
  exact (cancel_mono j).mp (hFactor.trans hCompare.symm)

/-- Preserving the selected reduced-coproduct kernel implies preservation of
the original primitive kernel. Only the canonical kernel and inverse tensor
comparisons are reflected; no desired primitive comparison is assumed invertible. -/
theorem preservesPrimitiveKernel_of_preservesReduced
    [PreservesLimit (parallelPair (comul X η) 0) F] :
    PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F := by
  let a := primitiveIsoViaReduced F X η
  let b := primitiveTargetIso F X η
  let k : F.obj (ComonObj.primitives X η) ⟶ kernel (F.map (ComonObj.primitiveEquation X η)) :=
    kernelComparison (ComonObj.primitiveEquation X η) F
  have hFactor : k ≫ b.hom = a.hom :=
    (primitiveComparison_factor F X η).trans (primitiveIsoViaReduced_hom F X η).symm
  have h : k = (a ≪≫ b.symm).hom := by
    change k = a.hom ≫ b.inv
    calc
      k = k ≫ 𝟙 _ := (Category.comp_id k).symm
      _ = k ≫ (b.hom ≫ b.inv) :=
        congrArg (fun g : kernel (F.map (ComonObj.primitiveEquation X η)) ⟶
          kernel (F.map (ComonObj.primitiveEquation X η)) => k ≫ g)
          b.hom_inv_id.symm
      _ = (k ≫ b.hom) ≫ b.inv := (Category.assoc k b.hom b.inv).symm
      _ = a.hom ≫ b.inv :=
        congrArg (fun g : F.obj (ComonObj.primitives X η) ⟶
          ComonObj.primitives (F.obj X) (primitivePoint F η) => g ≫ b.inv) hFactor
  letI : IsIso (kernelComparison (ComonObj.primitiveEquation X η) F) := by
    change IsIso k
    exact h.symm ▸ (a ≪≫ b.symm).isIso_hom
  exact PreservesKernel.of_iso_comparison F (ComonObj.primitiveEquation X η)

/-- For a genuinely coaugmented comonoid, preserving its primitive kernel is
equivalent to preserving precisely its reduced-coproduct kernel. Both directions
come from the derived split comparison square. -/
theorem preservesPrimitiveKernel_iff_preservesReduced :
    PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F ↔
      PreservesLimit (parallelPair (comul X η) 0) F := by
  constructor
  · intro h
    letI := h
    exact preservesReducedKernel_of_preservesPrimitive F X η
  · intro h
    letI := h
    exact preservesPrimitiveKernel_of_preservesReduced F X η

/-- If both selected kernel-preservation descriptions are available, the two
primitive isomorphisms agree because their forward map is the public comparison. -/
theorem primitiveIsoViaReduced_eq
    [PreservesLimit (parallelPair (comul X η) 0) F]
    [PreservesLimit (parallelPair (ComonObj.primitiveEquation X η) 0) F] :
    primitiveIsoViaReduced F X η = ComonObj.primitiveIso F X η := by
  apply Iso.ext
  rw [primitiveIsoViaReduced_hom, ComonObj.primitiveIso_hom]

variable {X η} {Y : C} [ComonObj Y] (η' : 𝟙_ C ⟶ Y) [IsComonHom η']

/-- Reduced primitive comparison is natural for actual coaugmentation-preserving
comonoid maps, using the native kernel inclusions and reduced comparison naturality. -/
@[reassoc]
theorem reducedKernelComparison_naturality (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    F.map (reducedPrimitivesMap X η η' f hη) ≫ reducedKernelComparison F Y η' =
      reducedKernelComparison F X η ≫
        reducedPrimitivesMap (F.obj X) (primitivePoint F η) (primitivePoint F η')
          (F.map f) (ComonObj.primitivePoint_naturality F η η' f hη) := by
  apply (cancel_mono (kernel.ι (comul (F.obj Y) (primitivePoint F η')))).mp
  rw [Category.assoc, reducedKernelComparison_ι, ← Category.assoc,
    ← F.map_comp, reducedPrimitivesMap_ι, F.map_comp, Category.assoc,
    comparison_naturality, Category.assoc, reducedPrimitivesMap_ι, ← Category.assoc]
  let g := map (F.map f)
  have hi := reducedKernelComparison_ι F X η
  exact (congrArg (fun k : F.obj (kernel (comul X η)) ⟶ reduced (F.obj X) =>
    k ≫ g) hi.symm).trans
      (Category.assoc (reducedKernelComparison F X η)
        (kernel.ι (comul (F.obj X) (primitivePoint F η))) g)

end CategoryTheory.ComonObj.Reduction
