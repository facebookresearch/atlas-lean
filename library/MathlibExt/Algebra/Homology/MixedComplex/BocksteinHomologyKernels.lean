/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointHomologyKernel
public import MathlibExt.Algebra.Homology.MixedComplex.Connecting

/-!
# Bockstein maps on the kernels of B

For a short exact sequence of underlying chain complexes, the connecting
map anticommutes with the induced mixed operator. It therefore maps the
kernel of B on the third term's homology to the kernel of B on the first
term's homology. No termwise splitting or exactness of the kernel sequence
is imposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex (MixedComplex C))
  (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ)

/-- A B-closed homology class remains B-closed after the Bockstein map. -/
lemma bocksteinHomologyKernel_condition :
    (kernel.ι (S.X₃.homologyB (n + 1)) ≫
        NonsplitConnecting.connecting S hS n) ≫ S.X₁.homologyB n = 0 := by
  rw [Category.assoc, NonsplitConnecting.connecting_homologyB_eq_neg,
    comp_neg, ← Category.assoc, kernel.condition, zero_comp, neg_zero]

/-- The Bockstein map restricted to the kernels of B on homology. -/
def bocksteinHomologyKernel :
    homologyBKernel S.X₃ (n + 1) ⟶ homologyBKernel S.X₁ n :=
  kernel.lift (S.X₁.homologyB n)
    (kernel.ι (S.X₃.homologyB (n + 1)) ≫
      NonsplitConnecting.connecting S hS n)
    (bocksteinHomologyKernel_condition S hS n)

/-- The restricted Bockstein projects to the connecting map. -/
@[reassoc (attr := simp)]
lemma bocksteinHomologyKernel_ι :
    bocksteinHomologyKernel S hS n ≫ kernel.ι (S.X₁.homologyB n) =
      kernel.ι (S.X₃.homologyB (n + 1)) ≫
        NonsplitConnecting.connecting S hS n := by
  simp only [bocksteinHomologyKernel, kernel.lift_ι]

/-- The map from the middle term is killed by the restricted Bockstein. -/
@[reassoc (attr := simp)]
lemma homologyBKernelMap_comp_bockstein :
    homologyBKernelMap S.g (n + 1) ≫ bocksteinHomologyKernel S hS n = 0 := by
  apply (cancel_mono (kernel.ι (S.X₁.homologyB n))).1
  rw [Category.assoc, bocksteinHomologyKernel_ι, ← Category.assoc,
    homologyBKernelMap_ι, Category.assoc,
    NonsplitConnecting.comp_connecting, comp_zero, zero_comp]

/-- The restricted Bockstein is killed by the map into the middle term. -/
@[reassoc (attr := simp)]
lemma bockstein_comp_homologyBKernelMap :
    bocksteinHomologyKernel S hS n ≫ homologyBKernelMap S.f n = 0 := by
  apply (cancel_mono (kernel.ι (S.X₂.homologyB n))).1
  rw [Category.assoc, homologyBKernelMap_ι, ← Category.assoc,
    bocksteinHomologyKernel_ι, Category.assoc,
    NonsplitConnecting.connecting_comp, comp_zero, zero_comp]

variable {S n}

/-- The restricted Bockstein is natural for morphisms of short exact mixed rows. -/
lemma bocksteinHomologyKernel_naturality
    {T : ShortComplex (MixedComplex C)}
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinHomologyKernel S hS n ≫ homologyBKernelMap φ.τ₁ n =
      homologyBKernelMap φ.τ₃ (n + 1) ≫ bocksteinHomologyKernel T hT n := by
  apply (cancel_mono (kernel.ι (T.X₁.homologyB n))).1
  calc
    (bocksteinHomologyKernel S hS n ≫ homologyBKernelMap φ.τ₁ n) ≫
        kernel.ι (T.X₁.homologyB n) =
      (kernel.ι (S.X₃.homologyB (n + 1)) ≫
        NonsplitConnecting.connecting S hS n) ≫
        HomologicalComplex.homologyMap φ.τ₁.underlying n := by
      rw [Category.assoc, homologyBKernelMap_ι, ← Category.assoc,
        bocksteinHomologyKernel_ι]
    _ = kernel.ι (S.X₃.homologyB (n + 1)) ≫
        (HomologicalComplex.homologyMap φ.τ₃.underlying (n + 1) ≫
          NonsplitConnecting.connecting T hT n) := by
      rw [Category.assoc, NonsplitConnecting.connecting_naturality]
    _ = homologyBKernelMap φ.τ₃ (n + 1) ≫
        (kernel.ι (T.X₃.homologyB (n + 1)) ≫
          NonsplitConnecting.connecting T hT n) := by
      rw [← Category.assoc, ← homologyBKernelMap_ι, Category.assoc]
    _ = (homologyBKernelMap φ.τ₃ (n + 1) ≫
        bocksteinHomologyKernel T hT n) ≫
        kernel.ι (T.X₁.homologyB n) := by
      rw [Category.assoc, bocksteinHomologyKernel_ι]

/-- The B-closed homology sequence around its Bockstein map. -/
def bocksteinHomologyKernelComplex
    (S : ShortComplex (MixedComplex C))
    (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (homologyBKernelMap S.g (n + 1))
    (bocksteinHomologyKernel S hS n) (homologyBKernelMap_comp_bockstein S hS n)

/-- A row morphism gives a morphism of B-closed homology complexes. -/
def bocksteinHomologyKernelComplexMap
    {S T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinHomologyKernelComplex S hS n ⟶
      bocksteinHomologyKernelComplex T hT n where
  τ₁ := homologyBKernelMap φ.τ₂ (n + 1)
  τ₂ := homologyBKernelMap φ.τ₃ (n + 1)
  τ₃ := homologyBKernelMap φ.τ₁ n
  comm₁₂ := by
    change homologyBKernelMap S.g (n + 1) ≫
        homologyBKernelMap φ.τ₃ (n + 1) =
      homologyBKernelMap φ.τ₂ (n + 1) ≫ homologyBKernelMap T.g (n + 1)
    rw [← homologyBKernelMap_comp, ← homologyBKernelMap_comp, φ.comm₂₃]
  comm₂₃ := bocksteinHomologyKernel_naturality hS hT φ n

end MixedComplex
