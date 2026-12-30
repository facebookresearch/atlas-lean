/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Splitting from projective homology and boundaries

The original map from an incoming degree to cycles corestricts to the
kernel of the homology projection. Native cokernel exactness proves
that this corestriction is epi. Projective boundary and homology
objects then split the two original short exact sequences. Their
retractions and the epi section give generalized inverses of the
original differentials, in the existing native splitting record.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original incoming differential corestricted to the original homology boundary. -/
def homologyBoundaryProjection (K : ChainComplex C ℤ) (i j : ℤ) :
    K.X i ⟶ kernel (K.homologyπ j) :=
  kernel.lift (K.homologyπ j) (K.toCycles i j) (K.toCycles_comp_homologyπ i j)

/-- The corestriction retains the original map to cycles. -/
@[reassoc]
theorem homologyBoundaryProjection_ι (K : ChainComplex C ℤ) (i j : ℤ) :
    homologyBoundaryProjection K i j ≫ kernel.ι (K.homologyπ j) = K.toCycles i j :=
  kernel.lift_ι _ _ _

/-- The corestriction retains the original differential in the original degree object. -/
@[reassoc]
theorem homologyBoundaryProjection_comp_iCycles (K : ChainComplex C ℤ) (i j : ℤ) :
    homologyBoundaryProjection K i j ≫ kernel.ι (K.homologyπ j) ≫ K.iCycles j =
      K.d i j := by
  rw [← Category.assoc, homologyBoundaryProjection_ι, K.toCycles_i]

/-- Native cokernel exactness earns the epi statement on an actual incoming edge. -/
theorem homologyBoundaryProjection_epi (K : ChainComplex C ℤ) (i j : ℤ)
    (hi : (ComplexShape.down ℤ).prev j = i) : Epi (homologyBoundaryProjection K i j) := by
  let S : ShortComplex C :=
    ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (K.toCycles_comp_homologyπ i j)
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel i j hi)
  exact S.exact_iff_epi_kernel_lift.mp hS

/-- The original boundary, cycles and homology form a native short complex. -/
def homologyBoundarySequence (K : ChainComplex C ℤ) (i : ℤ) : ShortComplex C :=
  ShortComplex.kernelSequence (K.homologyπ i)

/-- Its native kernel and epi projection give short exactness. -/
theorem homologyBoundarySequence_shortExact (K : ChainComplex C ℤ) (i : ℤ) :
    (homologyBoundarySequence K i).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by change Mono (kernel.ι (K.homologyπ i)); infer_instance
  epi_g := by change Epi (K.homologyπ i); infer_instance

/-- Projectivity of the actual homology splits the native boundary sequence. -/
def homologyBoundarySplitting (K : ChainComplex C ℤ) (i : ℤ)
    [Projective (K.homology i)] : (homologyBoundarySequence K i).Splitting := by
  haveI : Projective (homologyBoundarySequence K i).X₃ := by
    change Projective (K.homology i)
    infer_instance
  exact (homologyBoundarySequence_shortExact K i).splittingOfProjective

private theorem iCycles_comp_homologyBoundaryProjection (K : ChainComplex C ℤ) (i : ℤ) :
    K.iCycles i ≫ homologyBoundaryProjection K i (i - 1) = 0 := by
  apply (cancel_mono (kernel.ι (K.homologyπ (i - 1)))).mp
  apply (cancel_mono (K.iCycles (i - 1))).mp
  simp only [zero_comp]
  simpa only [Category.assoc, homologyBoundaryProjection_comp_iCycles] using
    K.iCycles_d i (i - 1)

/-- The cycles and original outgoing boundary form the other original short complex. -/
def cycleBoundarySequence (K : ChainComplex C ℤ) (i : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (homologyBoundaryProjection K i (i - 1))
    (by exact iCycles_comp_homologyBoundaryProjection K i)

/-- Its exactness is transported from the actual native differential-kernel sequence. -/
theorem cycleBoundarySequence_shortExact (K : ChainComplex C ℤ) (i : ℤ) :
    (cycleBoundarySequence K i).ShortExact := by
  let T : ShortComplex C := ShortComplex.mk (K.iCycles i) (K.d i (i - 1))
    (K.iCycles_d i (i - 1))
  let φ : cycleBoundarySequence K i ⟶ T :=
    { τ₁ := 𝟙 (K.cycles i)
      τ₂ := 𝟙 (K.X i)
      τ₃ := kernel.ι (K.homologyπ (i - 1)) ≫ K.iCycles (i - 1)
      comm₁₂ := by
        change 𝟙 (K.cycles i) ≫ K.iCycles i = K.iCycles i ≫ 𝟙 (K.X i)
        exact (Category.id_comp (K.iCycles i)).trans (Category.comp_id (K.iCycles i)).symm
      comm₂₃ := by
        change 𝟙 (K.X i) ≫ K.d i (i - 1) =
          homologyBoundaryProjection K i (i - 1) ≫
            kernel.ι (K.homologyπ (i - 1)) ≫ K.iCycles (i - 1)
        rw [Category.id_comp, homologyBoundaryProjection_comp_iCycles] }
  haveI : Epi φ.τ₁ := by change Epi (𝟙 (K.cycles i)); infer_instance
  haveI : IsIso φ.τ₂ := by change IsIso (𝟙 (K.X i)); infer_instance
  haveI : Mono φ.τ₃ := by
    change Mono (kernel.ι (K.homologyπ (i - 1)) ≫ K.iCycles (i - 1))
    infer_instance
  have hT : T.Exact :=
    ShortComplex.exact_of_f_is_kernel T (K.cyclesIsKernel i (i - 1) (by simp))
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hT
      mono_f := by
        change Mono (K.iCycles i)
        infer_instance
      epi_g := by
        change Epi (homologyBoundaryProjection K i (i - 1))
        exact homologyBoundaryProjection_epi K i (i - 1) (by simp) }

/-- Projectivity of the actual outgoing boundary splits this native short exact sequence. -/
def cycleBoundarySplitting (K : ChainComplex C ℤ) (i : ℤ)
    [Projective (kernel (K.homologyπ (i - 1)))] :
    (cycleBoundarySequence K i).Splitting := by
  haveI : Projective (cycleBoundarySequence K i).X₃ := by
    change Projective (kernel (K.homologyπ (i - 1)))
    infer_instance
  exact (cycleBoundarySequence_shortExact K i).splittingOfProjective

variable (K : ChainComplex C ℤ)
    [∀ i, Projective (K.homology i)] [∀ i, Projective (kernel (K.homologyπ i))]

/-- The backward-degree component assembled from the two native short exact splittings. -/
def projectiveHomologySplittingComponent (i : ℤ) : K.X i ⟶ K.X (i + 1) := by
  let e : K.X (i + 1) ⟶ kernel (K.homologyπ i) := homologyBoundaryProjection K (i + 1) i
  haveI : Epi e := homologyBoundaryProjection_epi K (i + 1) i (by simp)
  let s : K.X i ⟶ K.cycles i := (cycleBoundarySplitting K i).r
  let t : K.cycles i ⟶ kernel (K.homologyπ i) := (homologyBoundarySplitting K i).r
  let u : kernel (K.homologyπ i) ⟶ K.X (i + 1) :=
    Projective.factorThru (𝟙 (kernel (K.homologyπ i))) e
  exact s ≫ t ≫ u

/-- The component is an actual generalized inverse of the original differential. -/
theorem projectiveHomologySplittingComponent_d_h_d (i : ℤ) :
    K.d (i + 1) i ≫ projectiveHomologySplittingComponent K i ≫ K.d (i + 1) i =
      K.d (i + 1) i := by
  let e : K.X (i + 1) ⟶ kernel (K.homologyπ i) := homologyBoundaryProjection K (i + 1) i
  haveI : Epi e := homologyBoundaryProjection_epi K (i + 1) i (by simp)
  let s : K.X i ⟶ K.cycles i := (cycleBoundarySplitting K i).r
  let t : K.cycles i ⟶ kernel (K.homologyπ i) := (homologyBoundarySplitting K i).r
  let u : kernel (K.homologyπ i) ⟶ K.X (i + 1) :=
    Projective.factorThru (𝟙 (kernel (K.homologyπ i))) e
  have hs : K.iCycles i ≫ s = 𝟙 (K.cycles i) := (cycleBoundarySplitting K i).f_r
  have ht : kernel.ι (K.homologyπ i) ≫ t = 𝟙 (kernel (K.homologyπ i)) :=
    (homologyBoundarySplitting K i).f_r
  have hu : u ≫ e = 𝟙 (kernel (K.homologyπ i)) :=
    Projective.factorThru_comp (𝟙 (kernel (K.homologyπ i))) e
  have hProjection : e ≫ kernel.ι (K.homologyπ i) ≫ K.iCycles i = K.d (i + 1) i :=
    homologyBoundaryProjection_comp_iCycles K (i + 1) i
  have hd : K.d (i + 1) i ≫ s = e ≫ kernel.ι (K.homologyπ i) := by
    rw [← hProjection]
    simp only [Category.assoc, hs, Category.comp_id]
  have hB : K.d (i + 1) i ≫ (s ≫ t) = e := by
    rw [← Category.assoc, hd, Category.assoc, ht, Category.comp_id]
  have hLift : u ≫ K.d (i + 1) i = kernel.ι (K.homologyπ i) ≫ K.iCycles i := by
    rw [← hProjection, ← Category.assoc u e, hu, Category.id_comp]
  have hComponent : projectiveHomologySplittingComponent K i = s ≫ t ≫ u := rfl
  rw [hComponent]
  have hAssoc : K.d (i + 1) i ≫ (s ≫ t ≫ u) ≫ K.d (i + 1) i =
      (K.d (i + 1) i ≫ (s ≫ t)) ≫ (u ≫ K.d (i + 1) i) := by
    simp only [Category.assoc]
  exact hAssoc.trans (by rw [hB, hLift, hProjection])

/-- The existing splitting constructor now has earned original differential inverses. -/
def splittingOfProjectiveHomologyBoundaries : Splitting K :=
  splittingOfDegreeOneHom K (projectiveHomologySplittingComponent K)
    (fun i => (projectiveHomologySplittingComponent_d_h_d K i).symm)

end ChainComplex
