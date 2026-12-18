/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorNativeExactSequenceDiagrams

/-!
# Natural coefficient transport of the original exact-sequence diagrams

An actual natural operator intertwiner gives natural transformations
between the assembled native short exact sequence diagrams. Their middle
component is the original coefficient transformation, with no model change.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.PiOperatorExact

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **An actual natural intertwiner gives the native kernel/range diagram map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

Let \(b:F\to F\), \(c:G\to G\), and \(u:F\to G\) satisfy \(bu=uc\).
The component at \(j\) is the published original sequence map of \(u_j\),
and its naturality follows from the actual square of \(u\).

Source: derived here.
-/
def kernelRangeDiagramIntertwiner (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) :
    kernelRangeSequenceDiagram F b ⟶ kernelRangeSequenceDiagram G c where
  app j := operatorKernelRangeSequenceMap _ _ (u.app j).hom
    (intertwiner_component b c u h j)
  naturality j k f := by
    have hS := kernelRangeSequenceDiagram_shortExact F b j
    have hT := kernelRangeSequenceDiagram_shortExact G c k
    letI : Epi ((kernelRangeSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram G c).obj k).f := hT.mono_f
    apply sequenceMap_ext_middle
    change F.map f ≫ u.app k = u.app j ≫ G.map f
    exact u.naturality f

/-- **Kernel/range transport keeps the original coefficient component.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(b,c,u,h,j\) as above, the middle component of the natural sequence
map is exactly \(u_j:F_j\to G_j\), on the original carriers.

Source: derived here.
-/
theorem kernelRangeDiagramIntertwiner_middle (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) :
    ((kernelRangeDiagramIntertwiner b c u h).app j).τ₂ = u.app j := rfl

/-- **An actual natural intertwiner gives the native range/cokernel diagram map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For the same \(b,c,u,h\), the component is the published original map between
\(\ker(q_j)\to F_j\to F_j/\operatorname{range}b_j\) and its target sequence.
Naturality retains the actual quotient classes and carrier coefficient maps.

Source: derived here.
-/
def rangeCokernelDiagramIntertwiner (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) :
    rangeCokernelSequenceDiagram F b ⟶ rangeCokernelSequenceDiagram G c where
  app j := operatorRangeCokernelSequenceMap _ _ (u.app j).hom
    (intertwiner_component b c u h j)
  naturality j k f := by
    have hS := rangeCokernelSequenceDiagram_shortExact F b j
    have hT := rangeCokernelSequenceDiagram_shortExact G c k
    letI : Epi ((rangeCokernelSequenceDiagram F b).obj j).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram G c).obj k).f := hT.mono_f
    apply sequenceMap_ext_middle
    change F.map f ≫ u.app k = u.app j ≫ G.map f
    exact u.naturality f

/-- **Range/cokernel transport keeps the original coefficient component.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(b,c,u,h,j\), the middle component of the assembled natural sequence
map is \(u_j\), while the right component is the actual original quotient map.

Source: derived here.
-/
theorem rangeCokernelDiagramIntertwiner_middle (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) :
    ((rangeCokernelDiagramIntertwiner b c u h).app j).τ₂ = u.app j := rfl

end MathlibExt.OperatorDiagram
