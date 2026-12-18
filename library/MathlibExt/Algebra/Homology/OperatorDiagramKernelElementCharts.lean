/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Original elements of native diagram operator kernels

Evaluation preserves the actual native kernel. Its native ModuleCat kernel
identification retains the original carrier element, for any diagram shape
and independently chosen ring, diagram and module universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]

/-- **The native diagram kernel has the original pointwise kernel chart.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For a diagram \(F:J\to\mathrm{Mod}_R\), a natural endomorphism \(b:F\to F\),
and \(j\in J\), evaluation and the native ModuleCat kernel give
\((\ker b)_j\simeq_R\ker(b_j)\). The target is the actual kernel submodule.

Source: derived here.
-/
def kernelElementChart (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F) (j : J) :
    (kernel b).obj j ≅ ModuleCat.of R (b.app j).hom.ker :=
  PreservesKernel.iso ((evaluation J (ModuleCat.{vM} R)).obj j) b ≪≫
    ModuleCat.kernelIsoKer (b.app j)

/-- **The kernel chart commutes with the original inclusion.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b,j\) as above, write \(\kappa_j\) for the pointwise kernel chart.
Then \(\kappa_j\iota_{\ker b_j}=(\iota_{\ker b})_j\), as actual module morphisms.

Source: derived here.
-/
theorem kernelElementChart_hom_subtype (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) :
    (kernelElementChart F b j).hom ≫ ModuleCat.ofHom (b.app j).hom.ker.subtype =
      (kernel.ι b).app j := by
  simp only [kernelElementChart, Iso.trans_hom, Category.assoc,
    ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

/-- **Reading the pointwise kernel chart keeps the original element.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(q\in(\ker b)_j\), the carrier of \(\kappa_j(q)\) is precisely
\((\iota_{\ker b})_j(q)\in F_j\), with its actual equation \(b_j(q)=0\).

Source: derived here.
-/
theorem kernelElementChart_value (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F)
    (j : J) (q : (kernel b).obj j) :
    ((kernelElementChart F b j).hom q : F.obj j) = (kernel.ι b).app j q := by
  exact congrArg (fun f : (kernel b).obj j ⟶ F.obj j => f q)
    (kernelElementChart_hom_subtype F b j)

/-- **The inverse chart retains each original kernel witness.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(q\in\ker b_j\), the original inclusion of \(\kappa_j^{-1}(q)\) is
the carrier \(q\in F_j\); no chosen image representative is introduced.

Source: derived here.
-/
theorem kernelElementChart_inverse_value (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) (q : (b.app j).hom.ker) :
    (kernel.ι b).app j ((kernelElementChart F b j).inv q) = (q : F.obj j) := by
  rw [← kernelElementChart_value F b j]
  have h := congrArg (fun f : ModuleCat.of R (b.app j).hom.ker ⟶
    ModuleCat.of R (b.app j).hom.ker => f q) (kernelElementChart F b j).inv_hom_id
  exact congrArg Subtype.val h

/-- **Every diagram arrow keeps its original restricted carrier map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(f:j\to k\) and \(q\in(\ker b)_j\), the element carried by the kernel
arrow is \(F(f)((\iota_{\ker b})_j(q))\). Thus the naturality square is an
actual restriction of the original diagram map, not an abstract replacement.

Source: derived here.
-/
theorem kernelElementChart_arrow_value (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F)
    {j k : J} (f : j ⟶ k) (q : (kernel b).obj j) :
    ((kernelElementChart F b k).hom ((kernel b).map f q) : F.obj k) =
      F.map f ((kernel.ι b).app j q) := by
  rw [kernelElementChart_value]
  exact congrArg (fun t : (kernel b).obj j ⟶ F.obj k => t q)
    ((kernel.ι b).naturality f)

end MathlibExt.OperatorDiagram
