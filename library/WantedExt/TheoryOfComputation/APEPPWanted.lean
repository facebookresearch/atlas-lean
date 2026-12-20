/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.TFSigma2P
public import WantedExt.TheoryOfComputation.KortenHardTruthTableWanted

/-!
# Range avoidance and APEPP

A total version of Avoid for explicit gate lists, the definition of APEPP and the target
statement placing this version of Avoid in `TFSigma2P`.
-/

@[expose] public section

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.KortenHardTruthTableWanted Cslib.SearchProblemsWanted
open MetaMathlibExt.BitstringEncoding

/-- **Avoid on encoded gate lists.** Decode the input bitstring as a gate-list description
using the canonical pair and list encodings. The description specifies a De Morgan circuit
(constants, negation, binary conjunction and disjunction) with $n$ inputs and $m$ outputs by
listing the two counts, the gates in order and the output wires, using binary numerals with
low bits first. For a valid circuit $C$ with $m>n$, the answers are the strings $y$ of length
$m$ such that $C(u)\ne y$ for every $n$-bit input $u$, in output-wire order. This includes
$n=0$, with one possible input. For a decoding error, an invalid description or $m\le n$,
the only answer is the one-bit string $1$, as for a zero-input circuit outputting $0$.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Definition 3, p. 8)][korten2021hardest], called Empty there. The encoding and the convention
outside the instance domain are fixed here. -/
noncomputable def totalAvoid : SearchRel := by
  classical
  exact fun s y =>
    match (bitDecode (α := CircuitDescription) s).bind ofDescription with
    | some I => if I.n < I.m then decide (ValidAnswer Boolean.interpretation I y)
      else decide (y = [true])
    | none => decide (y = [true])

/-- **The total function class TFΣ₂P and the explicit-construction class APEPP.**
Within $\mathrm{TF}\Sigma_2\mathrm{P}$, APEPP consists of the bitstring relations $R$ admitting
a polynomial-time search reduction to `totalAvoid`. Thus $R$ must itself have a short answer
on every input and a polynomial-time universal verifier as in `TFSigma2P`. In addition, two
polynomial-time maps $A,B$ must send each input $x$ to an Avoid instance $A(x)$ and each
pair $(x,y)$ with $y$ an answer to $A(x)$ to a present answer $B(x,y)$ satisfying $R$ at $x$.
The target allows every $m>n$, including $m=n+1$, and uses the fixed fallback on invalid codes.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §1, p. 2 and
§2, p. 8 following Observation 2)][korten2021hardest]. The ambient class is explicit here,
not inferred from the reduction. -/
def APEPP : Set SearchRel :=
  {R | R ∈ TFSigma2P ∧ SearchRed R totalAvoid}

/-- **Avoid belongs to TFΣ₂P.** On the gate-list encoding with the fixed one-bit answer for
invalid instances, every input has a polynomially short answer. For some common polynomial
$p$ bounding the length of such an answer, validity of any candidate $y$ on input $x$ is
equivalent to acceptance by a polynomial-time test on $(x,y,z)$ for every $z$ of length
$p(|x|)$.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Observation 1, p. 8)][korten2021hardest], with the encoding conventions of `totalAvoid`. -/
public theorem_wanted totalAvoid_mem_tfSigma2P : totalAvoid ∈ TFSigma2P

end Cslib.RangeAvoidanceWanted
