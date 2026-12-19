/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormFactorizationSnakeInput

/-!
# The actual kernel chart of a composition block

The kernel of \(B_{f,g}(x,y)=(-fx+y,gy)\) is the kernel of \(f;g\),
with forward coordinate \(x\) and backward coordinate \((x,fx)\).
Both maps are constructed by native kernel lifts. Their identities
use the two original block equations, without a monicity or splitting
condition on either factor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

private theorem blockKernel_first (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel.ι (normFactorizationBlock f g) ≫ biprod.fst ≫ f =
      kernel.ι (normFactorizationBlock f g) ≫ biprod.snd := by
  have h := congrArg (fun a => a ≫ biprod.fst)
    (kernel.condition (normFactorizationBlock f g))
  have hn : -(kernel.ι (normFactorizationBlock f g) ≫ biprod.fst ≫ f) +
      kernel.ι (normFactorizationBlock f g) ≫ biprod.snd = 0 := by
    simpa only [Category.assoc, normFactorizationBlock_fst, biprod.desc_eq,
      Preadditive.comp_add, Preadditive.comp_neg, Category.comp_id, zero_comp] using h
  have hs : kernel.ι (normFactorizationBlock f g) ≫ biprod.snd -
      (kernel.ι (normFactorizationBlock f g) ≫ biprod.fst ≫ f) = 0 := by
    simpa only [sub_eq_add_neg, add_comm] using hn
  exact (sub_eq_zero.mp hs).symm

private theorem blockKernel_second (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel.ι (normFactorizationBlock f g) ≫ biprod.snd ≫ g = 0 := by
  have h := congrArg (fun a => a ≫ biprod.snd)
    (kernel.condition (normFactorizationBlock f g))
  simpa only [Category.assoc, normFactorizationBlock_snd, biprod.desc_eq,
    Preadditive.comp_add, comp_zero, zero_add, zero_comp] using h

/-- **The actual backward lift from the kernel of a composite.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}=\begin{pmatrix}-f&1_Y\\0&g\end{pmatrix}\).
The native kernel lift \(i_{f,g}:\ker(f;g)\to\ker B_{f,g}\)
has coordinate formula \(x\mapsto(x,fx)\). Its existence follows
from \(f;g\) annihilating its own kernel inclusion.

Source: derived here.
-/
def normFactorizationKernelLift (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (f ≫ g) ⟶ kernel (normFactorizationBlock f g) :=
  kernel.lift (normFactorizationBlock f g)
    (biprod.lift (kernel.ι (f ≫ g)) (kernel.ι (f ≫ g) ≫ f)) (by
      apply biprod.hom_ext
      · simp only [Category.assoc, normFactorizationBlock_fst, biprod.lift_desc,
          Preadditive.comp_neg, Category.comp_id, neg_add_cancel, zero_comp]
      · simpa only [Category.assoc, normFactorizationBlock_snd, biprod.lift_desc,
          comp_zero, zero_add, zero_comp] using kernel.condition (f ≫ g))

/-- **The backward kernel lift retains both original coordinates.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(i_{f,g}:\ker(f;g)\to\ker B_{f,g}\), the native inclusion satisfies
\(i_{f,g};\iota_B=\langle\iota_{f;g},\iota_{f;g};f\rangle\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelLift_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    normFactorizationKernelLift f g ≫ kernel.ι (normFactorizationBlock f g) =
      biprod.lift (kernel.ι (f ≫ g)) (kernel.ι (f ≫ g) ≫ f) := by
  simp only [normFactorizationKernelLift, kernel.lift_ι]

/-- **The actual forward composite-kernel coordinate.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}(x,y)=(-fx+y,gy)\). The block-kernel equations give \(y=fx\)
and \(gy=0\), so the actual first projection defines
\(p_{f,g}:\ker B_{f,g}\to\ker(f;g)\), with \(p_{f,g}(x,y)=x\).
No injectivity assumption on \(f\) or \(g\) is made.

Source: derived here.
-/
def normFactorizationKernelDesc (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (normFactorizationBlock f g) ⟶ kernel (f ≫ g) :=
  kernel.lift (f ≫ g) (kernel.ι (normFactorizationBlock f g) ≫ biprod.fst) (by
    calc
      (kernel.ι (normFactorizationBlock f g) ≫ biprod.fst) ≫ (f ≫ g) =
          (kernel.ι (normFactorizationBlock f g) ≫ biprod.fst ≫ f) ≫ g := by
            simp only [Category.assoc]
      _ = (kernel.ι (normFactorizationBlock f g) ≫ biprod.snd) ≫ g := by
        rw [blockKernel_first]
      _ = 0 := by simpa only [Category.assoc] using blockKernel_second f g)

/-- **The forward kernel coordinate retains the native first projection.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(p_{f,g}:\ker B_{f,g}\to\ker(f;g)\), one has
\(p_{f,g};\iota_{f;g}=\iota_B;\pi_X\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelDesc_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    normFactorizationKernelDesc f g ≫ kernel.ι (f ≫ g) =
      kernel.ι (normFactorizationBlock f g) ≫ biprod.fst := by
  simp only [normFactorizationKernelDesc, kernel.lift_ι]

/-- **The block kernel is the actual kernel of the composite.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
The constructed native isomorphism
\(K_{f,g}:\ker B_{f,g}\cong\ker(f;g)\)
has forward coordinate \((x,y)\mapsto x\) and inverse \(x\mapsto(x,fx)\).
The two original block equations prove both inverse identities;
no desired model isomorphism is assumed.

Source: derived here.
-/
def normFactorizationBlockKernelIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (normFactorizationBlock f g) ≅ kernel (f ≫ g) where
  hom := normFactorizationKernelDesc f g
  inv := normFactorizationKernelLift f g
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (normFactorizationBlock f g))).1
    apply biprod.hom_ext
    · simp only [Category.assoc, normFactorizationKernelLift_inclusion_assoc,
        biprod.lift_fst, normFactorizationKernelDesc_inclusion, Category.id_comp]
    · simp only [Category.assoc, normFactorizationKernelLift_inclusion_assoc,
        biprod.lift_snd, normFactorizationKernelDesc_inclusion_assoc,
        blockKernel_first, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (f ≫ g))).1
    simp only [Category.assoc, normFactorizationKernelDesc_inclusion,
      normFactorizationKernelLift_inclusion_assoc, biprod.lift_fst, Category.id_comp]

/-- **The constructed block-kernel chart retains the original first coordinate.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
the actual chart \(K_{f,g}:\ker B_{f,g}\cong\ker(f;g)\),
\(K_{f,g}.\mathrm{hom};\iota_{f;g}=\iota_B;\pi_X\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlockKernelIso_hom_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationBlockKernelIso f g).hom ≫ kernel.ι (f ≫ g) =
      kernel.ι (normFactorizationBlock f g) ≫ biprod.fst :=
  normFactorizationKernelDesc_inclusion f g

/-- **The actual block-kernel chart retains its second coordinate.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(K_{f,g}:\ker B_{f,g}\cong\ker(f;g)\), the original block equation gives
\(K_{f,g}.\mathrm{hom};\iota_{f;g};f=\iota_B;\pi_Y\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlockKernelIso_hom_second (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationBlockKernelIso f g).hom ≫ kernel.ι (f ≫ g) ≫ f =
      kernel.ι (normFactorizationBlock f g) ≫ biprod.snd := by
  rw [normFactorizationBlockKernelIso_hom_inclusion_assoc, blockKernel_first]

/-- **The constructed block-kernel chart inverse retains the original factor.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(K_{f,g}:\ker B_{f,g}\cong\ker(f;g)\),
\(K_{f,g}^{-1};\iota_B=\langle\iota_{f;g},\iota_{f;g};f\rangle\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlockKernelIso_inv_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationBlockKernelIso f g).inv ≫ kernel.ι (normFactorizationBlock f g) =
      biprod.lift (kernel.ι (f ≫ g)) (kernel.ι (f ≫ g) ≫ f) :=
  normFactorizationKernelLift_inclusion f g

end CategoryTheory.Abelian
