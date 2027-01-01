/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntegralCohomology.FiniteType
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic

/-! # Finite generation and ordinary integral singular cohomology -/

noncomputable section

open CategoryTheory Limits AddCommGrpCat HomologicalComplex Opposite
open scoped Simplicial

namespace AlgebraicTopology.FiniteTypeCohomology

private instance singularChainsProjective (X : TopCat.{0}) (i : ℕ) :
    Projective ((singularIntegralChainFunctor.obj X).X i) :=
  inferInstanceAs (Projective (∐ fun _ : (TopCat.toSSet.obj X) _⦋i⦌ ↦ singularIntegralCoefficients))

/-- **Integral singular cohomology of finite type.**

In positive degree, ordinary integral singular cohomology is isomorphic to the product of
the torsion-free quotient of homology in the same degree and the torsion one degree below.
Only these two homology groups must be finitely generated. The space need not be a finite CW
complex or connected. The isomorphism is not asserted to be natural.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, specialization of Corollary 3.3, printed p. 196, to
the free abelian singular chain groups. -/
public def decomposition (X : TopCat.{0}) (n : ℕ)
    [Module.Finite ℤ (singularIntegralHomology (n + 1) X)]
    [Module.Finite ℤ (singularIntegralHomology n X)] :
    (singularCohomologyFunctor (of ℤ) (n + 1)).obj (op X) ≃+
      (singularIntegralHomology (n + 1) X ⧸
        AddCommGroup.torsion (singularIntegralHomology (n + 1) X)) ×
        AddCommGroup.torsion (singularIntegralHomology n X) := by
  let K := singularIntegralChainFunctor.obj X
  let _ : Module.Finite ℤ (K.homology (n + 1)) :=
    inferInstanceAs (Module.Finite ℤ (singularIntegralHomology (n + 1) X))
  let _ : Module.Finite ℤ (K.homology n) :=
    inferInstanceAs (Module.Finite ℤ (singularIntegralHomology n X))
  exact IntegralCohomology.decomposition K n

/-- **Degree-zero integral cohomology of finite type.**

If zeroth integral homology is finitely generated, its torsion-free quotient is isomorphic
to zeroth integral cohomology, with no preceding homology term.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, degree-zero case of Corollary 3.3, printed p. 196,
specialized to singular chains. -/
public def decompositionZero (X : TopCat.{0}) [Module.Finite ℤ (singularIntegralHomology 0 X)] :
    (singularCohomologyFunctor (of ℤ) 0).obj (op X) ≃+
      (singularIntegralHomology 0 X ⧸ AddCommGroup.torsion (singularIntegralHomology 0 X)) :=
  (singularCohomologyZeroIsoHom (of ℤ) X).addCommGroupIsoToAddEquiv.trans
    (IntegralCohomology.dualEquivFreeQuotient _)

end AlgebraicTopology.FiniteTypeCohomology
