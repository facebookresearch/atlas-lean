/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorExactDiagramCoefficientAdditivity
public import MathlibExt.Algebra.Homology.OperatorExactDiagramCoefficientComposition

/-!
# Actual invertible coefficients give and reflect native exact-diagram isomorphisms

Identity and inverse maps retain their original coefficient components.
The actual natural inverse intertwines the operators, earning the native
exact-diagram isomorphisms and their reflection through the middle component.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **The actual kernel/range diagram identity retains the original identity coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For a ring \(R\), a module diagram \(F:J\to\mathrm{Mod}_R\), and \(b:F\to F\),
the native sequence map of \(\mathrm{id}_F\) is \(\mathrm{id}_{\mathrm{KR}(F,b)}\).

Source: derived here.
-/
theorem kernelRangeDiagramIntertwiner_id (b : F ⟶ F) :
    kernelRangeDiagramIntertwiner b b (𝟙 F) (by simp) =
      𝟙 (kernelRangeSequenceDiagram F b) := by
  apply NatTrans.ext'
  funext j
  have hS := kernelRangeSequenceDiagram_shortExact F b j
  letI : Epi ((kernelRangeSequenceDiagram F b).obj j).g := hS.epi_g
  letI : Mono ((kernelRangeSequenceDiagram F b).obj j).f := hS.mono_f
  apply sequenceMap_ext_middle
  rfl

/-- **The actual range/cokernel diagram identity retains the original identity coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,b\), the native quotient-row map of \(\mathrm{id}_F\)
is \(\mathrm{id}_{\mathrm{RC}(F,b)}\), on all three original row objects.

Source: derived here.
-/
theorem rangeCokernelDiagramIntertwiner_id (b : F ⟶ F) :
    rangeCokernelDiagramIntertwiner b b (𝟙 F) (by simp) =
      𝟙 (rangeCokernelSequenceDiagram F b) := by
  apply NatTrans.ext'
  funext j
  have hS := rangeCokernelSequenceDiagram_shortExact F b j
  letI : Epi ((rangeCokernelSequenceDiagram F b).obj j).g := hS.epi_g
  letI : Mono ((rangeCokernelSequenceDiagram F b).obj j).f := hS.mono_f
  apply sequenceMap_ext_middle
  rfl

/-- **The actual inverse of an invertible coefficient intertwines the original operators.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

Let \(b:F\to F\), \(c:G\to G\), and invertible \(u:F\to G\) satisfy \(bu=uc\).
Then its native inverse satisfies \(c u^{-1}=u^{-1} b\); this is earned by actual cancellation.

Source: derived here.
-/
theorem inverseNaturalIntertwiner (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) [IsIso u] : c ≫ inv u = inv u ≫ b := by
  apply (cancel_mono u).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- **An actual invertible coefficient gives the native kernel/range diagram isomorphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(b,c,u,h\) above, \(\mathrm{KR}(u)\) and \(\mathrm{KR}(u^{-1})\) are
actual inverse sequence-diagram maps. No isomorphism of the target rows is assumed.

Source: derived here.
-/
def kernelRangeDiagramIso (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) [IsIso u] :
    kernelRangeSequenceDiagram F b ≅ kernelRangeSequenceDiagram G c where
  hom := kernelRangeDiagramIntertwiner b c u h
  inv := kernelRangeDiagramIntertwiner c b (inv u) (inverseNaturalIntertwiner b c u h)
  hom_inv_id := by
    rw [← kernelRangeDiagramIntertwiner_comp b c b u (inv u) h
      (inverseNaturalIntertwiner b c u h)]
    simp only [IsIso.hom_inv_id, kernelRangeDiagramIntertwiner_id]
  inv_hom_id := by
    rw [← kernelRangeDiagramIntertwiner_comp c b c (inv u) u
      (inverseNaturalIntertwiner b c u h) h]
    simp only [IsIso.inv_hom_id, kernelRangeDiagramIntertwiner_id]

/-- **An actual invertible coefficient gives the native range/cokernel diagram isomorphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same \(b,c,u,h\), the native maps \(\mathrm{RC}(u)\) and
\(\mathrm{RC}(u^{-1})\) preserve their original quotient classes and are inverse.

Source: derived here.
-/
def rangeCokernelDiagramIso (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) [IsIso u] :
    rangeCokernelSequenceDiagram F b ≅ rangeCokernelSequenceDiagram G c where
  hom := rangeCokernelDiagramIntertwiner b c u h
  inv := rangeCokernelDiagramIntertwiner c b (inv u) (inverseNaturalIntertwiner b c u h)
  hom_inv_id := by
    rw [← rangeCokernelDiagramIntertwiner_comp b c b u (inv u) h
      (inverseNaturalIntertwiner b c u h)]
    simp only [IsIso.hom_inv_id, rangeCokernelDiagramIntertwiner_id]
  inv_hom_id := by
    rw [← rangeCokernelDiagramIntertwiner_comp c b c (inv u) u
      (inverseNaturalIntertwiner b c u h) h]
    simp only [IsIso.inv_hom_id, rangeCokernelDiagramIntertwiner_id]

/-- **The native kernel/range diagram map is invertible exactly for an invertible coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For arbitrary \(R,J,F,G,b,c,u,h\), \(\mathrm{KR}(u)\) is an isomorphism
if and only if \(u\) is. The reverse implication reads the actual middle components.

Source: derived here.
-/
theorem kernelRangeDiagramIntertwiner_isIso_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) :
    IsIso (kernelRangeDiagramIntertwiner b c u h) ↔ IsIso u := by
  constructor
  · intro hφ
    letI := hφ
    letI : ∀ j, IsIso (u.app j) := fun j => by
      change IsIso (((kernelRangeDiagramIntertwiner b c u h).app j).τ₂)
      infer_instance
    exact NatIso.isIso_of_isIso_app u
  · intro hu
    letI := hu
    exact (kernelRangeDiagramIso b c u h).isIso_hom

/-- **The native range/cokernel diagram map reflects the actual coefficient isomorphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same actual \(b,c,u,h\), \(\mathrm{RC}(u)\) is invertible if and only if
\(u\) is. This characterizes the full map, not an expected-isomorphism hypothesis.

Source: derived here.
-/
theorem rangeCokernelDiagramIntertwiner_isIso_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) :
    IsIso (rangeCokernelDiagramIntertwiner b c u h) ↔ IsIso u := by
  constructor
  · intro hφ
    letI := hφ
    letI : ∀ j, IsIso (u.app j) := fun j => by
      change IsIso (((rangeCokernelDiagramIntertwiner b c u h).app j).τ₂)
      infer_instance
    exact NatIso.isIso_of_isIso_app u
  · intro hu
    letI := hu
    exact (rangeCokernelDiagramIso b c u h).isIso_hom

end MathlibExt.OperatorDiagram
