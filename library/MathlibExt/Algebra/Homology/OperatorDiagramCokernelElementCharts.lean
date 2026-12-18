/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramKernelElementCharts

/-!
# Original classes of native diagram operator cokernels

Native evaluation and the native quotient-by-range chart identify the
actual diagram cokernel classes. Arrow maps are read on original classes;
zero detection uses the actual operator range.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]

/-- **The native diagram cokernel has its actual pointwise quotient chart.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F:J\to\mathrm{Mod}_R\), \(b:F\to F\), and \(j\in J\), evaluation and
the native ModuleCat quotient give \((\operatorname{coker}b)_j\simeq_R
F_j/\operatorname{range}(b_j)\), with independent ring and carrier universes.

Source: derived here.
-/
def cokernelElementChart (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F) (j : J) :
    (cokernel b).obj j ≅ ModuleCat.of R (F.obj j ⧸ (b.app j).hom.range) :=
  PreservesCokernel.iso ((evaluation J (ModuleCat.{vM} R)).obj j) b ≪≫
    ModuleCat.cokernelIsoRangeQuotient (b.app j)

/-- **The actual diagram projection becomes the original quotient map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

Writing \(\chi_j\) for the preceding chart, the exact equation is
\((\pi_{\operatorname{coker}b})_j\chi_j=q_j\), where
\(q_j:F_j\to F_j/\operatorname{range}(b_j)\) is native `mkQ`.

Source: derived here.
-/
theorem cokernelElementChart_π_hom (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F)
    (j : J) :
    (cokernel.π b).app j ≫ (cokernelElementChart F b j).hom =
      ModuleCat.ofHom (b.app j).hom.range.mkQ := by
  simp only [cokernelElementChart, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

/-- **The original carrier element represents the native cokernel class.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(q\in F_j\), the native projection is read as its literal class
\(\chi_j((\pi_b)_j(q))=[q]\in F_j/\operatorname{range}(b_j)\).

Source: derived here.
-/
theorem cokernelElementChart_project_value (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) (j : J) (q : F.obj j) :
    (cokernelElementChart F b j).hom ((cokernel.π b).app j q) =
      (b.app j).hom.range.mkQ q := by
  exact congrArg (fun f : F.obj j ⟶
    ModuleCat.of R (F.obj j ⧸ (b.app j).hom.range) => f q)
      (cokernelElementChart_π_hom F b j)

/-- **Native cokernel zero detection is membership in the actual range.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(F,b,j\) and \(q\in F_j\), one has \((\pi_b)_j(q)=0\) if and only if
\(q\in\operatorname{range}(b_j)\). The chart is earned by evaluation; no
faithfulness, flatness or extra exactness assumption is required.

Source: derived here.
-/
theorem cokernel_project_eq_zero_iff (F : J ⥤ ModuleCat.{vM} R) (b : F ⟶ F)
    (j : J) (q : F.obj j) :
    (cokernel.π b).app j q = 0 ↔ q ∈ (b.app j).hom.range := by
  have hi : Function.Injective (cokernelElementChart F b j).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    have hq := congrArg (cokernelElementChart F b j).hom h
    rw [cokernelElementChart_project_value, map_zero] at hq
    exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro h
    apply hi
    rw [cokernelElementChart_project_value, map_zero]
    exact Submodule.Quotient.mk_eq_zero.mpr h

/-- **Every diagram arrow carries the original quotient representative.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For \(f:j\to k\) and \(q\in F_j\), the arrow of \(\operatorname{coker}b\)
has the exact reader \(\chi_k((\operatorname{coker}b)(f)(\pi_j(q)))=[F(f)q]\).

Source: derived here.
-/
theorem cokernelElementChart_arrow_value (F : J ⥤ ModuleCat.{vM} R)
    (b : F ⟶ F) {j k : J} (f : j ⟶ k) (q : F.obj j) :
    (cokernelElementChart F b k).hom ((cokernel b).map f ((cokernel.π b).app j q)) =
      (b.app k).hom.range.mkQ (F.map f q) := by
  have h := congrArg (fun t : F.obj j ⟶ (cokernel b).obj k => t q)
    ((cokernel.π b).naturality f)
  rw [← h]
  exact cokernelElementChart_project_value F b k (F.map f q)

end MathlibExt.OperatorDiagram
