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

Definitions of one-bit-stretch Avoid and APEPP, and a target statement about Avoid.
-/

public section

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.KortenHardTruthTableWanted Cslib.SearchProblemsWanted
open Cslib.Complexity MetaMathlibExt.BitstringEncoding

/-- **Avoid on encoded gate lists.** Decode the input bitstring as a gate-list description
using the canonical pair and list encodings. The description specifies a De Morgan circuit
(constants, negation, binary conjunction and disjunction) with $n$ inputs and $m$ outputs by
listing the two counts, the gates in order and the output wires, using binary numerals with
low bits first. For a valid circuit $C$ with $m=n+1$, the answers are the strings $y$ of length
$m$ such that $C(u)\ne y$ for every $n$-bit input $u$, in output-wire order. This includes
$n=0$, with one possible input. For a decoding error, an invalid description or $m\ne n+1$,
the only answer is the one-bit string $1$, as for a zero-input circuit outputting $0$.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Definition 3, p. 8)][korten2021hardest], restricted here to one extra output bit. The encoding
and the convention outside the instance domain are fixed here. -/
noncomputable def totalAvoid : SearchRel := by
  classical
  exact fun s y =>
    match (bitDecode (α := CircuitDescription) s).bind ofDescription with
    | some I => if I.m = I.n + 1 then decide (ValidAnswer Boolean.interpretation I y)
      else decide (y = [true])
    | none => decide (y = [true])

/-- **The explicit-construction class APEPP.** A bitstring relation $R$ belongs to APEPP
if every input has an answer and there are polynomial-time maps $A$ and $g$ with the
following property. For every input $x$, $A(x)$ describes a valid De Morgan circuit with
$n$ inputs and $n+1$ outputs for some $n\ge 0$. For every missing output $y$ of this circuit,
$R(x,g(x,y))$ holds. The maps use the canonical encodings of gate lists and bitstrings.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, p. 8,
Definition 3 and discussion following Observation 2)][korten2021hardest] for the reduction
framework. Here the target has one extra output bit and the domain is all total relations. -/
def APEPP : Set SearchRel :=
  {R | (∀ x, ∃ y, R x y = true) ∧
    ∃ A : List Bool → CircuitDescription, ∃ g : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime g ∧ ∀ x, ∃ I : AvoidInstance Boolean.signature,
        ofDescription (A x) = some I ∧ I.m = I.n + 1 ∧
        ∀ y, totalAvoid (bitEncode (A x)) y = true → R x (g (x, y)) = true}

/-- **Avoid belongs to TFΣ₂P.** For one-bit-stretch Avoid on encoded gate lists, including
its fixed answer on invalid inputs, every input has a solution, one polynomial in the input
length bounds the lengths of all solutions, and the language of canonically encoded valid
input-answer pairs belongs to $\mathrm{coNP}$. Malformed pair encodings are rejected.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Observation 1, p. 8)][korten2021hardest] for the short-witness version. The source does not
address this encoding or the convention on invalid inputs. -/
public theorem_wanted totalAvoid_mem_tfSigma2P : totalAvoid ∈ TFSigma2P

end Cslib.RangeAvoidanceWanted
