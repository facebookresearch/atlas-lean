/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels

/-!
# Wanted comparison, degeneration, and convergence for the cyclic Hodge filtration

`MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration` constructs `dg_cyclic_hodge_filtration`.
The remaining requests take a Hodge filtration model as input. The first asks for the normalized
associated-graded comparison used by `hodgeFirstPageIso`. The other two ask for degeneration
and convergence of the spectral sequence for nonnegatively graded, smooth, proper DG algebras
over a field of characteristic zero.

## References

* [D. Kaledin, *Non-commutative Hodge-to-de Rham degeneration via the method of Deligne-Illusie*
  (equation (1.17), Definition 5.1, and Theorem 5.5)][kaledin2007hodge]
-/

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels

universe u

/-- The actual associated-graded map is the fixed u^-j cone projection to Hochschild. -/
def_wanted dg_cyclic_associated_graded_comparison (k : Type u) [CommRing k]
    (A : DGAlgebra k) (M : HochschildMixedModel A)
    (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (j : ℕ) :
  AssociatedGradedComparison H j

/-- Degeneration of the Hodge-to-de Rham spectral sequence for DG algebras (Kaledin, Theorem 5.5):
let $k$ be a field of characteristic zero and $A$ a DG algebra over $k$ that is nonnegatively graded
($A^i = 0$ for $i < 0$), proper (its cohomology is bounded and finite-dimensional in each degree)
and homologically smooth (the given model `D` of its diagonal bimodule is perfect over the
enveloping category). Then for every mixed Hochschild model `M`, polynomial cyclic model `C` and
Hodge filtration model `H`, the spectral sequence of the Hodge filtration degenerates at $E_1$: its
differentials vanish on every page $r ≥ 1$. -/
theorem_wanted smooth_proper_nonnegative_dg_hodge_degeneration
    (k : Type u) [Field k] [CharZero k] (A : DGAlgebra k)
    (hdegree : IsNonnegativelyGraded A) (hproper : IsProperAlgebra A)
    (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hsmooth : IsHomologicallySmooth (algebraCategory A) D)
    (M : HochschildMixedModel A) (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) :
  IsE1Degenerate H

/-- Convergence of the Hodge-to-de Rham spectral sequence for DG algebras (Kaledin, Theorem 5.5):
let $k$ be a field of characteristic zero and $A$ a DG algebra over $k$ that is nonnegatively
graded, proper and homologically smooth (for the given model `D` of its diagonal bimodule). Then for
every mixed Hochschild model `M`, polynomial cyclic model `C` and Hodge filtration model `H`, and
all $p, q$, there is $r ≥ 1$ such that on every page $r' ≥ r$ the $(p, q)$-term of the spectral
sequence of the Hodge filtration is isomorphic to the graded piece $\mathrm{gr}_{-p} HC_{-(p+q)}$ of
the Hodge filtration on cyclic homology. Only the existence of an isomorphism is asserted, not a
particular comparison map. -/
theorem_wanted smooth_proper_nonnegative_dg_cyclic_hodge_convergence
    (k : Type u) [Field k] [CharZero k] (A : DGAlgebra k)
    (hdegree : IsNonnegativelyGraded A) (hproper : IsProperAlgebra A)
    (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hsmooth : IsHomologicallySmooth (algebraCategory A) D)
    (M : HochschildMixedModel A) (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) :
  ∀ p q : ℤ, ∃ r : ℤ, 1 ≤ r ∧ ∀ (r' : ℤ) (hr' : 1 ≤ r'), r ≤ r' →
    Nonempty (((hodgeSpectralSequence H).page r' hr').X (p,q) ≅
      gradedCyclicHomology H (-p) (-(p + q)))

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
