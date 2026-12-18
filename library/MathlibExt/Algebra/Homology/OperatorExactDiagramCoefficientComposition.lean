/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorNativeExactDiagramIntertwiners

/-!
# Coherence of actual coefficient maps on native exact diagrams

Original natural operator intertwiners compose in their actual order.
Their kernel/cokernel maps and both assembled native exact-sequence
diagram maps retain identity and composition on the original carriers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G H : J ⥤ ModuleCat.{vM} R}

/-- **Actual natural operator intertwiners compose in their original order.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G,H:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G,
d:H\to H\). The coefficient maps are \(u:F\to G, v:G\to H\), satisfying the displayed actual
intertwining equations.

Let \(b:F\to F\), \(c:G\to G\), \(d:H\to H\), \(u:F\to G\), and
\(v:G\to H\) satisfy \(bu=uc\) and \(cv=vd\). Then \(b(uv)=(uv)d\),
where the categorical product \(uv\) means first \(u\), then \(v\).

Source: derived here.
-/
theorem naturalIntertwiner_comp (b : F ⟶ F) (c : G ⟶ G) (d : H ⟶ H)
    (u : F ⟶ G) (v : G ⟶ H) (hu : b ≫ u = u ≫ c) (hv : c ≫ v = v ≫ d) :
    b ≫ (u ≫ v) = (u ≫ v) ≫ d := by
  calc
    b ≫ (u ≫ v) = (b ≫ u) ≫ v := (Category.assoc _ _ _).symm
    _ = (u ≫ c) ≫ v := by rw [hu]
    _ = u ≫ (c ≫ v) := Category.assoc _ _ _
    _ = u ≫ (v ≫ d) := by rw [hv]
    _ = (u ≫ v) ≫ d := (Category.assoc _ _ _).symm

/-- **The native kernel transport composes on the actual diagram objects.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G,H:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G,
d:H\to H\). The coefficient maps are \(u:F\to G, v:G\to H\), satisfying the displayed actual
intertwining equations.

For \(b,c,d,u,v,h_u,h_v\) above, \(K(uv)=K(u)K(v)\) as native natural maps
\(\ker b\to\ker d\). The original kernel inclusions determine this equation.

Source: derived here.
-/
theorem kernelIntertwiner_comp (b : F ⟶ F) (c : G ⟶ G) (d : H ⟶ H)
    (u : F ⟶ G) (v : G ⟶ H) (hu : b ≫ u = u ≫ c) (hv : c ≫ v = v ≫ d) :
    kernel.map b d (u ≫ v) (u ≫ v) (naturalIntertwiner_comp b c d u v hu hv) =
      kernel.map b c u u hu ≫ kernel.map c d v v hv := by
  apply (cancel_mono (kernel.ι d)).mp
  simp [kernel.map, Category.assoc]

/-- **The native cokernel transport composes on the original classes.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G,H:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G,
d:H\to H\). The coefficient maps are \(u:F\to G, v:G\to H\), satisfying the displayed actual
intertwining equations.

For the same actual intertwiners, \(C(uv)=C(u)C(v)\) as native natural maps
\(\operatorname{coker}b\to\operatorname{coker}d\), in the original coefficient order.

Source: derived here.
-/
theorem cokernelIntertwiner_comp (b : F ⟶ F) (c : G ⟶ G) (d : H ⟶ H)
    (u : F ⟶ G) (v : G ⟶ H) (hu : b ≫ u = u ≫ c) (hv : c ≫ v = v ≫ d) :
    cokernel.map b d (u ≫ v) (u ≫ v) (naturalIntertwiner_comp b c d u v hu hv) =
      cokernel.map b c u u hu ≫ cokernel.map c d v v hv := by
  apply (cancel_epi (cokernel.π b)).mp
  simp [cokernel.map, Category.assoc]

/-- **The assembled kernel/range diagram maps retain actual coefficient composition.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G,H:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G,
d:H\to H\). The coefficient maps are \(u:F\to G, v:G\to H\), satisfying the displayed actual
intertwining equations.

For \(b,c,d,u,v\), the natural map of the native kernel/range sequence diagram
associated with \(uv\) equals the composition of those associated with \(u\) and \(v\).

Source: derived here.
-/
theorem kernelRangeDiagramIntertwiner_comp (b : F ⟶ F) (c : G ⟶ G) (d : H ⟶ H)
    (u : F ⟶ G) (v : G ⟶ H) (hu : b ≫ u = u ≫ c) (hv : c ≫ v = v ≫ d) :
    kernelRangeDiagramIntertwiner b d (u ≫ v) (naturalIntertwiner_comp b c d u v hu hv) =
      kernelRangeDiagramIntertwiner b c u hu ≫ kernelRangeDiagramIntertwiner c d v hv := by
  apply NatTrans.ext'
  funext j
  have hS := kernelRangeSequenceDiagram_shortExact F b j
  have hT := kernelRangeSequenceDiagram_shortExact H d j
  letI : Epi ((kernelRangeSequenceDiagram F b).obj j).g := hS.epi_g
  letI : Mono ((kernelRangeSequenceDiagram H d).obj j).f := hT.mono_f
  apply sequenceMap_ext_middle
  rfl

/-- **The assembled range/cokernel diagram maps retain actual coefficient composition.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G,H:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G,
d:H\to H\). The coefficient maps are \(u:F\to G, v:G\to H\), satisfying the displayed actual
intertwining equations.

For the same data, the natural native range/cokernel map of \(uv\) equals the
composition of the two original diagram maps, including their actual quotient components.

Source: derived here.
-/
theorem rangeCokernelDiagramIntertwiner_comp (b : F ⟶ F) (c : G ⟶ G) (d : H ⟶ H)
    (u : F ⟶ G) (v : G ⟶ H) (hu : b ≫ u = u ≫ c) (hv : c ≫ v = v ≫ d) :
    rangeCokernelDiagramIntertwiner b d (u ≫ v) (naturalIntertwiner_comp b c d u v hu hv) =
      rangeCokernelDiagramIntertwiner b c u hu ≫ rangeCokernelDiagramIntertwiner c d v hv := by
  apply NatTrans.ext'
  funext j
  have hS := rangeCokernelSequenceDiagram_shortExact F b j
  have hT := rangeCokernelSequenceDiagram_shortExact H d j
  letI : Epi ((rangeCokernelSequenceDiagram F b).obj j).g := hS.epi_g
  letI : Mono ((rangeCokernelSequenceDiagram H d).obj j).f := hT.mono_f
  apply sequenceMap_ext_middle
  rfl

end MathlibExt.OperatorDiagram
