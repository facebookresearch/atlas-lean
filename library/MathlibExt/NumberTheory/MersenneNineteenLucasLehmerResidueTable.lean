/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Data.Fin.VecNotation

/-! # The Lucas–Lehmer residue table for the nineteenth exponent -/

namespace MetaMathlibExt
open LucasLehmer

/-- **The Lucas–Lehmer residue table for the Mersenne prime 524287.**
For exponent $19$, the recurrence $S_{k+1}=S_k^2-2$ with $S_0=4$, reduced modulo $2^{19}-1=524287$,
gives the residues $S_2,\ldots,S_{17}$, in order:

$$194,\ 37634,\ 218767,\ 510066,\ 386344,\ 323156,\ 218526,\ 504140,\
103469,\ 417706,\ 307417,\ 382989,\ 275842,\ 85226,\ 523263,\ 0.$$

The last entry, $S_{17}$, is zero, certifying primality of $2^{19}-1$.

Source: K. Conrad, [*The Lucas–Lehmer test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/lucas-lehmer-test.pdf),
Example 2.3, p. 3. -/
public theorem mersenne_nineteen_lucas_lehmer_residue_table :
    (∀ i : Fin 16, sMod 19 (i.val + 2) =
      (![194,37634,218767,510066,386344,323156,218526,504140,
         103469,417706,307417,382989,275842,85226,523263,0] : Fin 16 → ℤ) i) ∧
    mersenne 19 = 524287 ∧ Nat.Prime 524287 := by
  have T : ∀ i : Fin 16, sMod 19 (i.val + 2) =
      (![194,37634,218767,510066,386344,323156,218526,504140,
         103469,417706,307417,382989,275842,85226,523263,0] : Fin 16 → ℤ) i := by decide +kernel
  refine ⟨T,by decide,lucas_lehmer_sufficiency 19 (by decide) ?_⟩
  exact (residue_eq_zero_iff_sMod_eq_zero 19 (by decide)).mpr (T 15)

end MetaMathlibExt
