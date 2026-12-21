/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.MvRatFunc.Rank

/-!
# Positive coordinate powers as a transcendence basis

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  Example 6.9.7, p. 30.
-/

namespace MetaMathlibExt
open MvPolynomial

/-- **Positive powers of the coordinates form a transcendence basis.**
Let $K$ be a field, $X_1,\ldots,X_n$ independent indeterminates and $u_i$ positive integers.
In the rational function field $K(X_1,\ldots,X_n)$, the elements $X_i^{u_i}$ form a
transcendence basis over $K$. In particular this applies even when the characteristic
divides one of the exponents.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
Example 6.9.7, p. 30, gives the result for arbitrary positive exponents. -/
public theorem coordinate_powers_transcendence_basis (K : Type*) [Field K] (n : ℕ)
    (u : Fin n → ℕ) (hu : ∀ i, 0 < u i) :
    IsTranscendenceBasis K (fun i ↦ (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (X i)) ^ u i) := by
  let P := MvPolynomial (Fin n) K
  let w (i : Fin n) : P := X i ^ u i
  let A := Algebra.adjoin K (Set.range w)
  have coeInt {x : P} (h : x ∈ A) : IsIntegral A x :=
    @isIntegral_algebraMap A P _ _ _ ⟨x,h⟩
  have iv (i : Fin n) : IsIntegral A (X i : P) := IsIntegral.of_pow (hu i)
    (coeInt (Algebra.subset_adjoin (Set.mem_range_self i)))
  have alg : Algebra.IsAlgebraic A P := by
    constructor; intro x; apply IsIntegral.isAlgebraic
    induction x using MvPolynomial.induction_on with
    | C c => exact coeInt (A.algebraMap_mem c)
    | add _ _ hp hq => exact hp.add hq
    | mul_X _ i hp => exact hp.mul (iv i)
  have hb : IsTranscendenceBasis K w :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K w
      (IsTranscendenceBasis.mvPolynomial (Fin n) K).lift_cardinalMk_eq_trdeg.le
  have : Algebra.IsAlgebraic P (FractionRing P) :=
    IsLocalization.isAlgebraic (FractionRing P) (nonZeroDivisors P)
  simpa [Function.comp_def,w] using (hb.algebraMap_comp (A := FractionRing P))

end MetaMathlibExt
