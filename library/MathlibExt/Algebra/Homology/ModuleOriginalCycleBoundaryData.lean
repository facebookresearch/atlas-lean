/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.OriginalCycleHomologyGradeComparison
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual original cochain cycles and boundary classes for module coefficients

For the original cochain complex $K$ of $R$-modules, its degree-$n$ cycles are
the kernel of the actual differential $d^n$, and its boundaries are the range
of the actual preceding differential. The native square-zero equation puts
boundaries inside cycles. This supplies concrete original-cycle and boundary
modules for representative-lifting criteria, without assuming any spectral
sequence or convergence statement.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R] (K : CochainComplex (ModuleCat R) ℤ) (n : ℤ)

/-- **Actual original total-cycle submodule.** The degree-$n$ cycles are the
kernel of the original differential $K^n\to K^{n+1}$.

Source: derived here. -/
abbrev originalModuleCycles : Submodule R (K.X n) := LinearMap.ker (K.dFrom n).hom

/-- **Actual original total-boundary submodule.** The degree-$n$ boundaries are
the range of the original preceding differential $K^{n-1}\to K^n$.

Source: derived here. -/
abbrev originalModuleBoundaries : Submodule R (K.X n) :=
  LinearMap.range (K.dTo n).hom

/-- **Original boundaries are original cycles.** The original square-zero
cochain equation places the actual boundary range in the actual cycle kernel.
No boundary-in-cycle inclusion is supplied as a hypothesis.

Source: derived here. -/
lemma originalModuleBoundaries_le_cycles : originalModuleBoundaries K n ≤ originalModuleCycles K n
  := by
  rintro x ⟨y, rfl⟩
  rw [LinearMap.mem_ker]
  have h := congrArg (fun f : K.X ((ComplexShape.up ℤ).prev n) ⟶ K.X ((ComplexShape.up ℤ).next n)
    => f.hom y)
    (K.d_comp_d ((ComplexShape.up ℤ).prev n) n ((ComplexShape.up ℤ).next n))
  exact h

/-- **Actual boundary classes as a submodule of original cycles.** Pull the
original boundary range back along the actual cycle-submodule inclusion.

Source: derived here. -/
abbrev originalModuleBoundaryClasses : Submodule R (originalModuleCycles K n) :=
  (originalModuleBoundaries K n).comap (originalModuleCycles K n).subtype

/-- **Original cycle quotient by original boundaries.** This is the quotient
of the actual original total cycles by their original boundary classes.
It is a concrete module, rather than an expected model for a target.

Source: derived here. -/
abbrev originalModuleCycleHomology :=
  originalModuleCycles K n ⧸ originalModuleBoundaryClasses K n

/-- **The original cycle quotient projection.** An actual original total cycle
has its original homology class through the native module quotient map.

Source: derived here. -/
def originalModuleCycleHomologyProjection :
    originalModuleCycles K n →ₗ[R] originalModuleCycleHomology K n :=
  (originalModuleBoundaryClasses K n).mkQ

/-- **The original boundary-class kernel.** An actual total cycle projects to
zero exactly when its underlying value lies in the original boundary range.

Source: derived here. -/
lemma originalModuleCycleHomologyProjection_eq_zero (z : originalModuleCycles K n) :
    originalModuleCycleHomologyProjection K n z = 0 ↔
      (z : K.X n) ∈ originalModuleBoundaries K n := by
  change Submodule.Quotient.mk z = (0 : originalModuleCycleHomology K n) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- **Every original homology class has an original total-cycle representative.**
The native quotient projection is surjective, with no choice of a different
complex or abstract homology outcome.

Source: derived here. -/
lemma originalModuleCycleHomologyProjection_surjective :
    Function.Surjective (originalModuleCycleHomologyProjection K n) :=
  (originalModuleBoundaryClasses K n).mkQ_surjective

/-- **The native cycle-boundary range is the original boundary classes.** The
native short-complex map into cycles is the original preceding differential
with its square-zero proof. Its range is exactly the pullback of the original
boundary range to the original cycle kernel.

Source: derived here. -/
lemma nativeModuleCycleBoundaryRange_eq :
    LinearMap.range (K.sc n).moduleCatToCycles = originalModuleBoundaryClasses K n := by
  ext z
  constructor
  · rintro ⟨y, hy⟩
    change (z : K.X n) ∈ LinearMap.range (K.dTo n).hom
    refine ⟨y, ?_⟩
    exact congrArg Subtype.val hy
  · intro hz
    change (z : K.X n) ∈ LinearMap.range (K.dTo n).hom at hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨y, ?_⟩
    apply Subtype.ext
    exact hy

/-- **Actual native homology equals the original cycle quotient.** The native
module short-complex homology isomorphism identifies $K.H^n$ with the quotient
of the actual differential kernel by the actual boundary range. The equality
above retains the original cycle and boundary modules.

Source: derived here. -/
def originalModuleCycleHomologyIso :
    K.homology n ≅ ModuleCat.of R (originalModuleCycleHomology K n) :=
  (K.sc n).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (nativeModuleCycleBoundaryRange_eq K n)).toModuleIso

/-- **The native homology comparison preserves original cycle classes.**
The native homology projection followed by the computed module quotient
comparison sends a native cycle to its actual original differential-kernel
coordinate modulo the original total boundaries.

Source: derived here. -/
lemma originalModuleCycleHomologyIso_projection :
    K.homologyπ n ≫ (originalModuleCycleHomologyIso K n).hom =
      (K.sc n).moduleCatCyclesIso.hom ≫
        ModuleCat.ofHom (originalModuleCycleHomologyProjection K n) := by
  change (K.sc n).homologyπ ≫
    ((K.sc n).moduleCatHomologyIso.hom ≫
      (Submodule.quotEquivOfEq _ _ (nativeModuleCycleBoundaryRange_eq K n)).toModuleIso.hom) = _
  rw [← Category.assoc, (K.sc n).π_moduleCatCyclesIso_hom, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  ext z
  rfl

end HomologicalComplex
