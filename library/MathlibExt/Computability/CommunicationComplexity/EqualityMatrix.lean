/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic

/-!
# Communication matrix of equality

Over every field `K`, the communication matrix `Protocol.commMatrix K (eqFn n)` of the `n`-bit
equality function is the identity matrix on `Fin n → Bool`, so its rank is `2 ^ n`.

## Main results

* `MathlibExt.Computability.CommunicationComplexity.commMatrix_eqFn`: the matrix is `1` and
  has rank `2 ^ n`.

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
  1997, Section 1.4.
* A. Rao and A. Yehudayoff, *Communication Complexity* (early draft), Chapter 2, Equality
  example after Theorem 2.11, <https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>,
  which states it over the reals; the form over every field is proved here.
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol

/-- **Communication matrix of equality is the identity matrix.** For every $n \ge 0$ and every
field $K$, the communication matrix $M_{\mathrm{EQ}_n}$ of the $n$-bit equality function over
$K$ is the identity matrix on $\{0,1\}^n$, that is the $2^n \times 2^n$ identity matrix
$I_{2^n}$, and hence has rank $2^n$.

Sources: E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
1997, Section 1.4, https://doi.org/10.1017/CBO9780511574948; A. Rao and A. Yehudayoff,
*Communication Complexity* (early draft), Chapter 2, Equality example after Theorem 2.11,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, which states that the matrix is the
identity, of rank $2^n$ over the reals; the statement over every field $K$ is proved here. -/
theorem commMatrix_eqFn (n : ℕ) (K : Type*) [Field K] :
    commMatrix K (eqFn n) = 1 ∧ (commMatrix K (eqFn n)).rank = 2 ^ n := by
  have h : commMatrix K (eqFn n) = 1 := by
    ext x y
    by_cases hxy : x = y <;> simp [commMatrix, eqFn, Matrix.one_apply, hxy]
  refine ⟨h, ?_⟩
  rw [h, Matrix.rank_one]
  simp

end MathlibExt.Computability.CommunicationComplexity
