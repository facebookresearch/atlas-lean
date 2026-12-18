/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartInfinitySubobjects
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartInfinityImageIsos
public import MathlibExt.CategoryTheory.Abelian.SubobjectQuotientImageComparison
public import MathlibExt.CategoryTheory.Abelian.SubobjectQuotientPullbackComparison
public import MathlibExt.CategoryTheory.Abelian.SubobjectQuotientProjectionIsos

/-! # Actual finite-page-start invariance of the genuine native infinity page -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The genuine infinity page is invariant under the actual native finite-page restart.
The comparison uses the original epic stage projection and its earned fixed-kernel image laws. -/
def nativeInfinityRestrictStartIso (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    nativeInfinityPage E pq ≅
      nativeInfinityPage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let Z := nativeCycles E pq N
  let A := nativeInfinityCycles E pq
  let B := nativeInfinityBoundaries E pq
  let P := Subobject.pullback Z.arrow
  let p := nativeFinitePageProjection E pq N
  let e₀ := nativeRestartPageXIso E pq N 0
  let hBA : B ≤ A := nativeInfinityBoundaries_le_cycles E pq
  let hAZ : A ≤ Z := iInf_le (nativeCycles E pq) N
  let hPBA : P.obj B ≤ P.obj A := (Subobject.existsPullbackAdj Z.arrow).gc.monotone_u hBA
  let hRBA := nativeInfinityBoundaries_le_cycles R pq
  let hImP := (Subobject.existsPullbackAdj p).gc.monotone_l hPBA
  let hImR := (Subobject.existsPullbackAdj e₀.hom).gc.monotone_l hRBA
  let qP := Subobject.subobjectQuotientPullbackIso Z A B hBA hAZ
  let qI := Subobject.subobjectQuotientImageIso p (P.obj B) (P.obj A) hPBA
    (nativeRestartInfinityBoundaryInput_contains_kernel E pq N)
  have he₀ : kernelSubobject e₀.hom ≤ nativeInfinityBoundaries R pq := by
    rw [nativeKernelSubobject_eq_bot_of_isIso]
    exact bot_le
  let qR := Subobject.subobjectQuotientImageIso e₀.hom
    (nativeInfinityBoundaries R pq) (nativeInfinityCycles R pq) hRBA he₀
  have hEq :
      Subobject.ofLE ((Subobject.«exists» p).obj (P.obj B))
          ((Subobject.«exists» p).obj (P.obj A)) hImP ≫
        (nativeRestartInfinityCyclesImageIso E pq N).hom =
      (nativeRestartInfinityBoundariesImageIso E pq N).hom ≫
        Subobject.ofLE ((Subobject.«exists» e₀.hom).obj (nativeInfinityBoundaries R pq))
          ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq)) hImR := by
    apply (cancel_mono ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq)).arrow).1
    simp only [Category.assoc, nativeRestartInfinityCyclesImageIso_arrow,
      nativeRestartInfinityBoundariesImageIso_arrow, Subobject.ofLE_arrow,
      Subobject.ofLE_arrow_assoc]
  let qEq :
      cokernel (Subobject.ofLE ((Subobject.«exists» p).obj (P.obj B))
        ((Subobject.«exists» p).obj (P.obj A)) hImP) ≅
      cokernel (Subobject.ofLE
        ((Subobject.«exists» e₀.hom).obj (nativeInfinityBoundaries R pq))
        ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq)) hImR) :=
    cokernel.mapIso _ _ (nativeRestartInfinityBoundariesImageIso E pq N)
      (nativeRestartInfinityCyclesImageIso E pq N) hEq
  exact qP.symm ≪≫ qI ≪≫ qEq ≪≫ qR.symm

end CategoryTheory.SpectralSequence
