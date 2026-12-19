/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingExact
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FiniteDimensionCycleAcyclicity

/-!
# Acyclic unbounded complexes under finite derived dimension

Let \(F:C\to D\) be additive and left exact between abelian categories.
Suppose \(R^mF(X)=0\) for every object \(X\) and every \(m>d\), for a fixed
finite \(d\). If an acyclic cochain complex \(K\), indexed by all integers,
has \(F\)-acyclic terms, then the original mapped complex \(F(K)\) is acyclic.

The actual cycle sequences \(0\to Z^iK\to K^i\to Z^{i+1}K\to0\)
supply the proof. Finite dimension shifting makes every cycle \(F\)-acyclic.
The native degree-zero connecting map then makes each mapped cycle sequence
short exact. Explicit kernel lifts identify its cycle with the cycle of the
mapped complex; the preceding epimorphism proves exactness.

No term bound is imposed on \(K\). The source and target object, morphism
and derived-category universes are independent. Chosen injective resolutions
and derived-category models provide the native connecting constructions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C] [EnoughInjectives C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

private def cycleSequence (K : CochainComplex C ℤ) (i : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i (i + 1)) (by
    apply (cancel_mono (K.iCycles (i + 1))).mp
    rw [Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp])

private theorem cycleSequence_shortExact (K : CochainComplex C ℤ)
    (hK : K.Acyclic) (i : ℤ) : (cycleSequence K i).ShortExact := by
  let S := cycleSequence K i
  have hc : IsLimit (KernelFork.ofι (K.iCycles i) (K.iCycles_d i (i + 1))) :=
    K.cyclesIsKernel i (i + 1) (by simp)
  have hk : IsLimit (KernelFork.ofι S.f S.zero) :=
    isKernelOfComp (f := S.g) (K.iCycles (i + 1)) (K.d i (i + 1))
      hc S.zero (by exact K.toCycles_i i (i + 1))
  have he : S.Exact := ShortComplex.exact_of_f_is_kernel S hk
  have hf : Mono S.f := by
    change Mono (K.iCycles i)
    infer_instance
  have hg : Epi S.g := by
    change Epi (K.toCycles i (i + 1))
    have hprev : (ComplexShape.up ℤ).prev (i + 1) = i := by simp
    have hnext : (ComplexShape.up ℤ).next (i + 1) = (i + 1) + 1 := by simp
    let T := K.sc' i (i + 1) ((i + 1) + 1)
    have hT : T.Exact :=
      (K.exactAt_iff' i (i + 1) ((i + 1) + 1) hprev hnext).mp (hK (i + 1))
    letI : Epi T.toCycles := (ShortComplex.exact_iff_epi_toCycles T).mp hT
    let e : K.cycles (i + 1) ≅ T.cycles :=
      K.cyclesIsoSc' i (i + 1) ((i + 1) + 1) hprev hnext
    have hrel : K.toCycles i (i + 1) ≫ e.hom = T.toCycles :=
      K.toCycles_cyclesIsoSc'_hom i (i + 1) ((i + 1) + 1) hprev hnext
    have hfac : K.toCycles i (i + 1) = T.toCycles ≫ e.inv := by
      apply (cancel_mono e.hom).mp
      rw [hrel, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hfac]
    infer_instance
  exact { exact := he, mono_f := hf, epi_g := hg }

private theorem mapShortExactOfR1Zero (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex C) (hS : S.ShortExact)
    (h1 : IsZero ((F.rightDerived 1).obj S.X₁)) : (S.map F).ShortExact := by
  have he : (S.map F).Exact :=
    ShortComplex.map_of_mono_of_preservesKernel S hS.exact F hS.mono_f inferInstance
  have hδ : nativeRightDerivedZeroConnecting F S hS = 0 := h1.eq_of_tgt _ _
  have hg : Epi (F.map S.g) :=
    (epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero F S hS).mpr hδ
  have hf : Mono (F.map S.f) := by
    letI : Mono S.f := hS.mono_f
    infer_instance
  exact { exact := he, mono_f := hf, epi_g := hg }

private theorem acyclic_of_mapped_cycleSequences (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ)
    (hMap : ∀ i : ℤ, ((cycleSequence K i).map F).ShortExact) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hsucc : ∀ i : ℤ, L.ExactAt (i + 1) := by
    intro i
    let T := L.sc' i (i + 1) ((i + 1) + 1)
    let u := F.map (K.toCycles i (i + 1))
    let f := F.map (K.iCycles (i + 1))
    let g := F.map (K.toCycles (i + 1) ((i + 1) + 1))
    let v := F.map (K.iCycles ((i + 1) + 1))
    letI : Epi u := (hMap i).epi_g
    letI : Mono f := (hMap (i + 1)).mono_f
    letI : Mono v := (hMap ((i + 1) + 1)).mono_f
    have hfg : f ≫ g = 0 := ((cycleSequence K (i + 1)).map F).zero
    have ht_g : T.g = g ≫ v := by
      change F.map (K.d (i + 1) ((i + 1) + 1)) =
        F.map (K.toCycles (i + 1) ((i + 1) + 1)) ≫ F.map (K.iCycles ((i + 1) + 1))
      rw [← F.map_comp, K.toCycles_i]
    have ht_f : T.f = u ≫ f := by
      change F.map (K.d i (i + 1)) =
        F.map (K.toCycles i (i + 1)) ≫ F.map (K.iCycles (i + 1))
      rw [← F.map_comp, K.toCycles_i]
    have hk_g : IsLimit (KernelFork.ofι f hfg) := (hMap (i + 1)).exact.fIsKernel
    have hfT : f ≫ T.g = 0 := by
      rw [ht_g, ← Category.assoc, hfg, zero_comp]
    have hkT : IsLimit (KernelFork.ofι f hfT) :=
      isKernelCompMono (f := g) hk_g v ht_g
    let a : F.obj (K.cycles (i + 1)) ⟶ T.cycles :=
      T.cyclesIsKernel.lift (KernelFork.ofι f hfT)
    let b : T.cycles ⟶ F.obj (K.cycles (i + 1)) :=
      hkT.lift (KernelFork.ofι T.iCycles T.iCycles_g)
    have ha : a ≫ T.iCycles = f := Fork.IsLimit.lift_ι _ _
    have hb : b ≫ f = T.iCycles := Fork.IsLimit.lift_ι _ _
    let e : F.obj (K.cycles (i + 1)) ≅ T.cycles :=
      { hom := a
        inv := b
        hom_inv_id := by
          apply (cancel_mono f).mp
          rw [Category.assoc, hb, ha, Category.id_comp]
        inv_hom_id := by
          apply (cancel_mono T.iCycles).mp
          rw [Category.assoc, ha, hb, Category.id_comp] }
    have hto : T.toCycles = u ≫ e.hom := by
      apply (cancel_mono T.iCycles).mp
      rw [T.toCycles_i, Category.assoc, ha, ht_f]
    have hepi : Epi T.toCycles := by
      rw [hto]
      infer_instance
    have hex : T.Exact := (ShortComplex.exact_iff_epi_toCycles T).mpr hepi
    have hprev : (ComplexShape.up ℤ).prev (i + 1) = i := by simp
    have hnext : (ComplexShape.up ℤ).next (i + 1) = (i + 1) + 1 := by simp
    exact (L.exactAt_iff' i (i + 1) ((i + 1) + 1) hprev hnext).mpr hex
  intro j
  simpa only [sub_add_cancel] using hsucc (j - 1)

/-- **Finite derived dimension preserves acyclic complexes of acyclic terms.**
Let \(K\) be an acyclic cochain complex indexed by every integer. If all
\(K^i\) are \(F\)-acyclic and \(R^mF(X)=0\) for all objects \(X\) and \(m>d\),
then the actual mapped complex \(F(K)\) is acyclic. Every cycle is made
\(F\)-acyclic by dimension shifting through its original short exact sequence.

**Hypotheses.** \(C,D\) are abelian categories with the specified native
injective-resolution and derived-category models; \(F:C\to D\) is additive
and preserves finite limits. The integer index has no lower or upper bound.
The finite dimension \(d\) bounds the derived functor on all objects, and the
terms of \(K\) have vanishing positive derived images. No term bound on \(K\)
or preassigned isomorphism of complexes is required.

Source: derived here. -/
theorem map_acyclic_of_finiteCohomologicalDimension (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (d : ℕ)
    (hDim : ∀ (X : C) (m : ℕ), d < m → IsZero ((F.rightDerived m).obj X))
    (K : CochainComplex C ℤ) (hK : K.Acyclic)
    (hTerms : ∀ (i : ℤ) (m : ℕ),
      IsZero ((F.rightDerived (m + 1)).obj (K.X i))) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have hS : ∀ i : ℤ, (cycleSequence K i).ShortExact :=
    cycleSequence_shortExact K hK
  have hCycles : ∀ (i : ℤ) (m : ℕ),
      IsZero ((F.rightDerived (m + 1)).obj (K.cycles i)) :=
    rightDerived_cycles_isZero_of_finiteDimension F d hDim
      K.cycles (cycleSequence K) hS (fun _ => rfl) (fun _ => rfl)
      (fun i m => hTerms i m)
  have hMap : ∀ i : ℤ, ((cycleSequence K i).map F).ShortExact := by
    intro i
    exact mapShortExactOfR1Zero F (cycleSequence K i) (hS i) (hCycles i 0)
  exact acyclic_of_mapped_cycleSequences F K hMap

end CategoryTheory.Functor
