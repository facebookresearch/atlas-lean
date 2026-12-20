/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient comparison on cycles

The comparison from the image of the cycles to the cycles of the mapped complex
is the native map between kernel forks. Preserving the kernel of the outgoing
differential makes that comparison invertible. This condition concerns cycles,
and does not assert that the functor preserves homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {ι : Type*} {c : ComplexShape ι}
variable (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (i : ι)

/-- Coefficients send a cycle into a cycle of the mapped complex.

The map \(FZ_i(K)\to Z_i(FK)\) is the native kernel-fork map over the
identity square of \(F(d_i)\). -/
noncomputable def cycleCoefficientComparison :
    F.obj (K.cycles i) ⟶ ((F.mapHomologicalComplex c).obj K).cycles i :=
  ((KernelFork.ofι (K.iCycles i) (K.iCycles_d i (c.next i))).map F).mapOfIsLimit
    (((F.mapHomologicalComplex c).obj K).cyclesIsKernel i (c.next i) rfl)
    (Arrow.homMk (𝟙 _) (𝟙 _) (by simp))

/-- For abelian categories, an additive functor `F`, a complex `K`, and degree `i`,
the kernel comparison is \(\kappa:FZ_i(K)\to Z_i(FK)\).

Writing \(\iota_K:Z_i(K)\to K_i\) and \(\iota_{FK}:Z_i(FK)\to F(K_i)\)
for the cycle inclusions, it satisfies \(\kappa\gg\iota_{FK}=F(\iota_K)\). -/
@[reassoc (attr := simp)]
theorem cycleCoefficientComparison_iCycles :
    cycleCoefficientComparison F K i ≫
        ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (K.iCycles i) := by
  simpa only [cycleCoefficientComparison, KernelFork.map_ι, KernelFork.ι_ofι,
    Arrow.homMk_left, Arrow.mk_left, Category.comp_id] using
    KernelFork.mapOfIsLimit_ι
      ((KernelFork.ofι (K.iCycles i) (K.iCycles_d i (c.next i))).map F)
      (((F.mapHomologicalComplex c).obj K).cyclesIsKernel i (c.next i) rfl)
      (Arrow.homMk (𝟙 _) (𝟙 _) (by simp))

/-- Preserving the outgoing kernel gives the canonical cycle-comparison isomorphism.

Only the kernel of \(d_i:K_i\to K_{\operatorname{next}(i)}\) is required;
no cokernel-preservation or homology-comparison premise is used. -/
noncomputable def cycleCoefficientIso
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) F] :
    F.obj (K.cycles i) ≅ ((F.mapHomologicalComplex c).obj K).cycles i :=
  KernelFork.mapIsoOfIsLimit
    ((KernelFork.ofι (K.iCycles i) (K.iCycles_d i (c.next i))).mapIsLimit
      (K.cyclesIsKernel i (c.next i) rfl) F)
    (((F.mapHomologicalComplex c).obj K).cyclesIsKernel i (c.next i) rfl)
    (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by simp))

/-- For abelian categories, an additive functor `F`, a complex `K`, and degree `i`,
suppose `F` preserves the kernel of \(K_i\to K_{\operatorname{next}(i)}\).

The resulting isomorphism \(FZ_i(K)\simeq Z_i(FK)\) has the canonical kernel
comparison \(\kappa:FZ_i(K)\to Z_i(FK)\) as its forward map. With the
cycle inclusions \(\iota_K\) and \(\iota_{FK}\), it satisfies
\(\kappa\gg\iota_{FK}=F(\iota_K)\). -/
@[simp]
theorem cycleCoefficientIso_hom
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) F] :
    (cycleCoefficientIso F K i).hom = cycleCoefficientComparison F K i := rfl

/-- The coefficient cycle comparison is an isomorphism under outgoing-kernel preservation.

This records the instance supplied by the native kernel-fork isomorphism. -/
instance cycleCoefficientComparison_isIso
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) F] :
    IsIso (cycleCoefficientComparison F K i) := by
  rw [← cycleCoefficientIso_hom]
  infer_instance

variable {K} {L : HomologicalComplex C c}

/-- Chain maps commute with the coefficient cycle comparison.

Let \(C,D\) be abelian, \(F:C\to D\) additive, \(K,L\) complexes of shape \(c\),
\(i\) a degree, and \(f:K\to L\). Use \(F\) also for its native prolongation.
For \(M=K,L\), let
\(\kappa_{F,M,i}:=\mathrm{cycleCoefficientComparison}\ F\ M\ i:FZ_i(M)\to Z_i(FM)\)
be the outgoing-kernel comparison, characterized by
\(\kappa_{F,M,i};i_i(FM)=F(i_i(M))\), where \(i_i\) is the cycles inclusion.
The square is \(F(Z_i(f));\kappa_{F,L,i}=\kappa_{F,K,i};Z_i(Ff)\).
Both maps have source \(FZ_i(K)\) and target \(Z_i(FL)\).
No kernel-preservation or homology-preservation hypothesis is used. -/
@[reassoc]
theorem cycleCoefficientComparison_naturality (f : K ⟶ L) :
    F.map (HomologicalComplex.cyclesMap f i) ≫ cycleCoefficientComparison F L i =
      cycleCoefficientComparison F K i ≫
        HomologicalComplex.cyclesMap ((F.mapHomologicalComplex c).map f) i := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj L).iCycles i)).1
  simp only [Category.assoc, cycleCoefficientComparison_iCycles,
    HomologicalComplex.cyclesMap_i, cycleCoefficientComparison_iCycles_assoc]
  rw [← F.map_comp, HomologicalComplex.cyclesMap_i, F.map_comp]
  rfl

variable (G : C ⥤ D) [G.Additive] (K)

/-- Natural transformations of coefficients commute with the native cycle comparison.

Let \(C,D\) be abelian, \(F,G:C\to D\) additive, \(K\) a complex of shape \(c\),
\(i\) a degree, and \(\alpha:F\to G\) a natural transformation.
For \(T=F,G\), define
\(\kappa_{T,K,i}:=\mathrm{cycleCoefficientComparison}\ T\ K\ i:TZ_i(K)\to Z_i(TK)\),
the native outgoing-kernel comparison.
Let \(\alpha_K:=(\mathrm{NatTrans.mapHomologicalComplex}\ \alpha\ c).\mathrm{app}\ K\)
be the induced chain map \(FK\to GK\).
The square is
\(\alpha_{Z_i(K)};\kappa_{G,K,i}=\kappa_{F,K,i};Z_i(\alpha_K)\),
with source \(FZ_i(K)\) and target \(Z_i(GK)\).
Neither functor is assumed to preserve kernels or homology. -/
@[reassoc]
theorem cycleCoefficientComparison_natTrans (α : F ⟶ G) :
    α.app (K.cycles i) ≫ cycleCoefficientComparison G K i =
      cycleCoefficientComparison F K i ≫ HomologicalComplex.cyclesMap
        ((NatTrans.mapHomologicalComplex α c).app K) i := by
  apply (cancel_mono (((G.mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, cycleCoefficientComparison_iCycles,
    HomologicalComplex.cyclesMap_i, cycleCoefficientComparison_iCycles_assoc]
  exact (α.naturality (K.iCycles i)).symm

end HomologicalComplex
