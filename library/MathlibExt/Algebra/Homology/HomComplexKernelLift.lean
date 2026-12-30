/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homogeneous cochains into a coefficient kernel

For an integer cochain complex map ε : A → B, a degree-n cochain f : P → A with
f followed by ε equal to zero factors uniquely through kernel ε. The construction uses
the native kernel of ε in the complex category and the kernel comparison of each evaluation
functor. It applies to homogeneous cochains without a cocycle or homology hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v

variable {E : Type u} [Category.{v} E]
  [Preadditive E] [HasFiniteLimits E]
variable {P A B : CochainComplex E ℤ} {n : ℤ}

/-- In a preadditive category with finite limits, lift a degree-n cochain annihilated by an actual
coefficient complex map ε through its native kernel. All integer components and f are retained. -/
def liftKernel (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) : Cochain P (kernel ε) n :=
  Cochain.mk fun p q hpq =>
    kernel.lift (ε.f q) (f.v p q hpq) (by
      have h := congrArg (fun z : Cochain P B n => z.v p q hpq) hf
      simpa only [comp_zero_cochain_v, ofHom_v, zero_v] using h) ≫
        (PreservesKernel.iso (eval E (ComplexShape.up ℤ) q) ε).inv

/-- The lifted cochain followed by the original kernel inclusion is exactly f, in every
integer degree. The equation is the native kernel lift equation after evaluation. -/
@[simp]
theorem liftKernel_comp_ι (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    (liftKernel ε f hf).comp (ofHom (kernel.ι ε)) (add_zero n) = f := by
  apply Cochain.ext
  intro p q hpq
  let F : CochainComplex E ℤ ⥤ E := eval E (ComplexShape.up ℤ) q
  have hι : (PreservesKernel.iso (eval E (ComplexShape.up ℤ) q) ε).inv ≫
      (kernel.ι ε).f q = kernel.ι (ε.f q) := by
    change (PreservesKernel.iso F ε).inv ≫ F.map (kernel.ι ε) = kernel.ι (F.map ε)
    exact PreservesKernel.iso_inv_ι F ε
  simp only [comp_zero_cochain_v, ofHom_v, liftKernel, mk_v, Category.assoc]
  rw [hι, kernel.lift_ι]

/-- The original kernel inclusion detects equality of homogeneous cochains. This uses the
native evaluated kernel comparison and monicity of its kernel inclusion, without an exactness
hypothesis on P or a cocycle hypothesis on the cochains. -/
theorem comp_ofHom_kernel_injective (ε : A ⟶ B) :
    Function.Injective (fun f : Cochain P (kernel ε) n =>
      f.comp (ofHom (kernel.ι ε)) (add_zero n)) := by
  intro f g h
  apply Cochain.ext
  intro p q hpq
  have hv := congrArg (fun z : Cochain P A n => z.v p q hpq) h
  simp only [comp_zero_cochain_v, ofHom_v] at hv
  let F : CochainComplex E ℤ ⥤ E := eval E (ComplexShape.up ℤ) q
  let e : F.obj (kernel ε) ≅ kernel (F.map ε) := PreservesKernel.iso F ε
  have hι : e.hom ≫ kernel.ι (F.map ε) = (kernel.ι ε).f q := by
    change (PreservesKernel.iso F ε).hom ≫ kernel.ι (F.map ε) = F.map (kernel.ι ε)
    exact (congrArg (fun k : F.obj (kernel ε) ⟶ kernel (F.map ε) => k ≫ kernel.ι (F.map ε))
      (PreservesKernel.iso_hom F ε)).trans (kernelComparison_comp_ι (f := ε) (G := F))
  have hcomp (k : P.X p ⟶ (kernel ε).X q) :
      (k ≫ e.hom) ≫ kernel.ι (F.map ε) = k ≫ (kernel.ι ε).f q :=
    (Category.assoc _ _ _).trans
      (congrArg (fun i : (kernel ε).X q ⟶ A.X q => k ≫ i) hι)
  apply (cancel_mono e.hom).1
  apply (cancel_mono (kernel.ι (F.map ε))).1
  exact (hcomp (f.v p q hpq)).trans (hv.trans (hcomp (g.v p q hpq)).symm)

/-- The native lift is the unique cochain whose composite with the kernel inclusion is f. -/
theorem liftKernel_unique (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) (g : Cochain P (kernel ε) n)
    (hg : g.comp (ofHom (kernel.ι ε)) (add_zero n) = f) : g = liftKernel ε f hf := by
  apply comp_ofHom_kernel_injective ε
  exact hg.trans (liftKernel_comp_ι ε f hf).symm

end CochainComplex.HomComplex.Cochain
