/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# The quotient by a monic irreducible polynomial

For a field `F` and a monic irreducible polynomial `f : F[X]`, the quotient ring `F[X] ⧸ (f)` is a
field, and its dimension as an `F`-vector space is the degree of `f`.
-/

@[expose] public section

namespace Polynomial

variable {F : Type*} [Field F]

/-- **The quotient by a monic irreducible polynomial is a field of degree equal to its degree.**
Let `F` be a field and let `f : F[X]` be a monic irreducible polynomial. Then the quotient ring
`F[X] ⧸ Ideal.span {f}` is a field, and its dimension as an `F`-vector space, the degree of the
extension, is `f.natDegree`.

This is a corollary of `AdjoinRoot.isField_iff_irreducible` and
`finrank_quotient_span_eq_natDegree`. The proof does not use that `f` is monic.

Source: [J. S. Milne, *Fields and Galois Theory* (Chapter 1, "Construction of some extensions",
1.25, p. 17)][milne2022fields]. -/
theorem isField_quotient_span_and_finrank_eq_natDegree {f : F[X]} (_hm : f.Monic)
    (hf : Irreducible f) :
    IsField (F[X] ⧸ Ideal.span {f}) ∧
      Module.finrank F (F[X] ⧸ Ideal.span {f}) = f.natDegree :=
  ⟨AdjoinRoot.isField_iff_irreducible.mpr hf, finrank_quotient_span_eq_natDegree⟩

end Polynomial
