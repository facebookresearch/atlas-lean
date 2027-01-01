/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Complexity.NPComplete.ReLUVerificationDefs

/-!
# ReLU-VERIFICATION is NP-complete

Deciding whether a feedforward ReLU network with rational weights and biases has an input
`x ∈ ℝ^{d₀}` satisfying rational linear input constraints `A_in x ≤ b_in` and rational linear
output constraints `A_out f(x) ≤ b_out` is NP-complete. The instances, their encoding and the
decision problem `reluVerificationDec` are those of
`CSLibExt/Complexity/NPComplete/ReLUVerificationDefs`: the network is main's `ReLUNet` over `ℝ`
(hidden ReLU layers followed by an affine output layer), the input is real, and undecodable or
malformed bitstrings are no-instances.

NP-completeness is stated as two targets: membership in `Cslib.Complexity.NP`
(`reluVerificationDec_mem_NP`), and a polynomial-time many-one reduction from 3SAT
(`Cslib.Complexity.Karp.sat3Dec`, proved NP-complete as
`Cslib.Complexity.Karp.sat3Dec_npComplete`) to ReLU-VERIFICATION
(`sat3Dec_polyManyOneRed_reluVerification`). Together, by
`Cslib.Complexity.NPHard.of_polyManyOneRed` and `Cslib.Complexity.NPComplete.mk`, they give
`Cslib.Complexity.NPComplete reluVerificationDec`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ReLUVerification

/-- **ReLU-VERIFICATION is in NP.** The problem `reluVerificationDec`, which asks whether a
feedforward ReLU network `f` with rational weights and biases has an input `x ∈ ℝ^{d₀}` with
`A_in x ≤ b_in` and `A_out f(x) ≤ b_out` for given rational linear systems, belongs to
`Cslib.Complexity.NP`.

Source: [G. Katz, C. Barrett, D. L. Dill, K. Julian and M. J. Kochenderfer, "Reluplex: an
efficient SMT solver for verifying deep neural networks", *CAV 2017*, LNCS 10426, Springer,
2017, 97–117, Appendix I, Theorem 1](https://doi.org/10.1007/978-3-319-63387-9_5) (not read;
unverified). -/
public theorem_wanted reluVerificationDec_mem_NP : reluVerificationDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to ReLU-VERIFICATION.** There is a polynomial-time many-one reduction from
3SAT (`Cslib.Complexity.Karp.sat3Dec`, which accepts exactly the bit strings encoding a
satisfiable CNF formula with at most three literals per clause) to `reluVerificationDec`; it
preserves the answer on every bit string, malformed encodings included.

Source: [G. Katz, C. Barrett, D. L. Dill, K. Julian and M. J. Kochenderfer, "Reluplex: an
efficient SMT solver for verifying deep neural networks", *CAV 2017*, LNCS 10426, Springer,
2017, 97–117, Appendix I, Theorem 1](https://doi.org/10.1007/978-3-319-63387-9_5) (not read;
unverified). -/
public theorem_wanted sat3Dec_polyManyOneRed_reluVerification :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.sat3Dec reluVerificationDec

end MetaMathlibExt.Complexity.NPComplete.ReLUVerification
