/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FreeContraction
public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Images

/-!
# Convergence of the cyclic Hodge spectral sequence

For a smooth proper nonnegatively graded DG algebra over a field of
characteristic zero, a cohomological upper bound for the Hochschild total
gives a page threshold at each bidegree. From that page on, the term is
isomorphic to the corresponding graded piece of cyclic homology.
-/

public section

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels

universe u

-- Keep the stated grading hypothesis. The bound only needs properness and smoothness over a field.
set_option linter.unusedVariables false in
/-- Convergence of the Hodge-to-de Rham spectral sequence for DG algebras (Kaledin, Theorem 5.5):
let $k$ be a field of characteristic zero and $A$ a DG algebra over $k$ that is nonnegatively
graded, proper and homologically smooth (for the given model `D` of its diagonal bimodule). Then for
every mixed Hochschild model `M`, polynomial cyclic model `C` and Hodge filtration model `H`, and
all $p, q$, there is $r ≥ 1$ such that on every page $r' ≥ r$ the $(p, q)$-term of the spectral
sequence of the Hodge filtration is isomorphic to the graded piece $\mathrm{gr}_{-p} HC_{-(p+q)}$ of
the Hodge filtration on cyclic homology. Only the existence of an isomorphism is asserted, not a
particular comparison map. -/
theorem smooth_proper_nonnegative_dg_cyclic_hodge_convergence
    (k : Type u) [Field k] [CharZero k] (A : DGAlgebra k)
    (hdegree : IsNonnegativelyGraded A) (hproper : IsProperAlgebra A)
    (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hsmooth : IsHomologicallySmooth (algebraCategory A) D)
    (M : HochschildMixedModel A) (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) :
  ∀ p q : ℤ, ∃ r : ℤ, 1 ≤ r ∧ ∀ (r' : ℤ) (hr' : 1 ≤ r'), r ≤ r' →
    Nonempty (((hodgeSpectralSequence H).page r' hr').X (p,q) ≅
      gradedCyclicHomology H (-p) (-(p + q))) := by
  obtain ⟨b, hb⟩ := MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.bounded_hochschild
    A hproper D hsmooth M.total
  intro p q
  refine ⟨MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.threshold p q b,
    MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.threshold_pos p q b, ?_⟩
  intro r' hr' h
  exact ⟨MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.pageIso H hb p q r' hr' h⟩

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
