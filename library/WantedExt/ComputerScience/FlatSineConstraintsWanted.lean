/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.SineArithmetic

/-!
# Flat sine constraints capture existential sine arithmetic

$E_{\sin}$ (`eSinDec`) is the decision problem of the true existential sentences of
$(\mathbb R, +, \times, <, =, 0, 1, \sin)$, and $F_{\sin}$ (`fSinDec`) that of real feasibility of
finite systems of constraints of the forms $x = 1$, $x + y + z = 0$, $xy + 1 = 0$ and
$x + \sin(y) = 0$; both are defined, with their encodings as bitstrings, in
`CSLibExt.Complexity.SineArithmetic`. The target states that the two problems are polynomial-time
many-one equivalent, in the repository's sense `Cslib.Complexity.PolyManyOneRed` of a reduction
that runs in polynomial time on bitstrings and preserves the answer on every bitstring, malformed
encodings included.

## References

* [T. Hankala, M. Hannula, J. Kontinen and J. Virtema, *Complexity of Neural Network Training and
  ETR: Extensions with Effectively Continuous Functions*][hankala2024training], Proceedings of the
  AAAI Conference on Artificial Intelligence 38 (2024) (not read; unverified); read in
  arXiv:2305.11833v1, whose numbering and pages are used: §II, the definition of the classes
  $\exists\mathbb R_\tau$ (p. 3); §IV, Definition 21 and Lemma 22 (pp. 9–10).
-/

public section

namespace CSLibExt.Complexity.SineArithmetic

/-- **Flat sine constraints capture existential sine arithmetic.** The decision problems
$E_{\sin}$ (`eSinDec`) and $F_{\sin}$ (`fSinDec`) are polynomial-time many-one equivalent: each
has a polynomial-time many-one reduction to the other.

Source: the ATLAS roadmap page *Flat sine constraints capture existential sine arithmetic*;
[Hankala, Hannula, Kontinen and Virtema (arXiv v1, §IV, Lemma 22 for Definition 21 with sine as
the only function symbol, pp. 9–10, and §II, the definition of $\exists\mathbb R_\tau$,
p. 3)][hankala2024training]. -/
theorem_wanted eSinDec_fSinDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed eSinDec fSinDec ∧
      Cslib.Complexity.PolyManyOneRed fSinDec eSinDec

end CSLibExt.Complexity.SineArithmetic
