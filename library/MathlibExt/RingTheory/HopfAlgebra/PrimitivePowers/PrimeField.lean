/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePowers.Coordinates
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The prime-field polynomial algebra in symmetric-algebra coordinates
-/

@[expose] public noncomputable section
open Polynomial SymmetricAlgebra
namespace Polynomial.PrimitivePowers

-- Use the native primitive bialgebra, without installing any instance on polynomials.
def rankOne (K : Type*) [Field K] : K[X] ≃ₐ[K] SymmetricAlgebra K K :=
  (MvPolynomial.uniqueAlgEquiv K Unit).symm.trans
    (SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit K)).symm

lemma rankOne_X (K : Type*) [Field K] : rankOne K X = ι K K 1 := by
  change (SymmetricAlgebra.equivMvPolynomial _).symm
    ((MvPolynomial.uniqueAlgEquiv K Unit).symm X) = _
  rw [show (MvPolynomial.uniqueAlgEquiv K Unit).symm X = MvPolynomial.X () by
    simp [MvPolynomial.uniqueAlgEquiv_symm_apply]]
  simp [SymmetricAlgebra.equivMvPolynomial_symm_X]

lemma rankOne_primitive (K : Type*) [Field K] : Bialgebra.IsPrimitiveElem K (rankOne K X) := by
  rw [rankOne_X, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, SymmetricAlgebra.comul_ι]
  exact add_comm ..

/-- **Over the prime field the primitives are finite sums of powers of Frobenius.**
In the ordinary polynomial Hopf algebra on one primitive generator $x$ over $\mathbb F_p$,
a polynomial is primitive exactly when it is a finite linear combination of the monomials $x^{p^i}$.
The scalars in this expression are unique. There is no maximum allowed exponent and no
relation identifying $x^p$ with $x$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284. -/
theorem primeField (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) f) ↔
      ∃! a : ℕ →₀ ZMod p, assemble p a = f := by
  rw [primitive_iff p _ (rankOne_primitive _), ← range_assemble p,
    (assemble_injective p).existsUnique_iff_exists]; rfl

lemma primeField_sum (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) f) ↔
      ∃! a : ℕ →₀ ZMod p, a.sum (fun i k => C k * X ^ (p ^ i)) = f := by
  simpa only [← assemble_sum] using primeField p f

end Polynomial.PrimitivePowers
