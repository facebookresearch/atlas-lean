/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldHardness
import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TENSOR RANK OVER GF(p) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

/-- **TENSOR RANK OVER GF(p) is NP-complete.** For every prime number `p`, this decision problem
over bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it. An instance is a three-dimensional array of natural numbers less than `p`, read as
elements of the field `ZMod p` with `p` elements, and a natural number `r`, and the question is
whether the array is a sum of at most `r` rank-one tensors `u ⊗ v ⊗ w` over that field; bitstrings
that encode no such instance are rejected.

Source: J. Håstad, "Tensor rank is NP-complete", Journal of Algorithms 11(4) (1990), 644-654,
doi:10.1016/0196-6774(90)90014-6 (the rank of a three-dimensional tensor over any finite field is
NP-complete to decide; over the rationals it is NP-hard); C. J. Hillar and L.-H. Lim, "Most tensor
problems are NP-hard", Journal of the ACM 60(6) (2013), 1-39, doi:10.1145/2512329, Section 8. -/
public theorem tensorRankPrimeField_npComplete (p : ℕ) (hp : p.Prime) :
    Cslib.Complexity.NPComplete (tensorRankPrimeFieldDec p) :=
  Cslib.Complexity.NPComplete.mk (tensorRankPrimeField_mem_NP p hp)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_tensorRankPrimeField p hp))

end MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField
