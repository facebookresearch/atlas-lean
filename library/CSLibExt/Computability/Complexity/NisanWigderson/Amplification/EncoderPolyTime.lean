/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Encoder
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Machine

/-!
# The hardness-amplifying encoder runs in polynomial time

The encoder of the hardness amplification is computable in time polynomial in the length of its
input truth table: it finds the prime field by search, tabulates the mild-hardness function
(each of its $2^{n_1}$ values a sum of $2^\ell$ products in a field of $O(\ell)$-bit elements),
computes the greedy design, and evaluates the derandomized XOR at every point; all of this takes
time $2^{O(\ell)}$.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open MetaMathlibExt.ComplexityTheory

set_option autoImplicit false

/-- **The encoder is polynomial-time.** -/
theorem isPolyTime_ampFun (c : ℕ) : IsPolyTime (ampFun c) :=
  (EncoderSpec.re_ampFun c).isPolyTime

end Cslib.Complexity.NisanWigderson.Amplification
