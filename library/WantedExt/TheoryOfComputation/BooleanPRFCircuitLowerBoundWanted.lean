/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Full
public import CSLibExt.Crypto.SymmetricKey.SeveralIndependentKeys.RAM

/-!
# Circuit size of Boolean pseudorandom functions

We use the security experiment underlying `Cslib.Crypto.PRF.PRFSecure` with one change:
the real oracle is drawn directly from a distribution, not necessarily induced by a uniform
key on a finite set. A one-bit output is a vector of length one in both the oracle machine
and the circuit model.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Circuits Cslib.Crypto.Framework Cslib.Crypto.SeveralIndependentKeys
open Cslib.Probability.PMF

/-- **Circuit lower bound for Boolean pseudorandom functions.** Let $F_n$ be any distribution
on functions from $n$ bits to one bit, with no efficiency requirement on sampling or evaluation.
Suppose every uniform probabilistic polynomial-time oracle program has negligible absolute
difference in acceptance probabilities between a single oracle drawn from $F_n$ and a uniformly
random function. The program may query adaptively; `SinglePPT` bounds both its running time
on every oracle and coin tape and the number of independent uniform coin bits polynomially in $n$.
Then for every sufficiently large $n$, some function of positive probability under $F_n$ has
minimum circuit size at least $2n-2$ over the full binary basis $B_2$. Every binary Boolean
operation and each constant cost one gate; inputs, wiring and fan-out are free.

Source: ATLAS, *Boolean pseudorandom functions require circuits of size at least 2n − 2*,
statement. The page credits Z. Fan, J. Li and T. Yang, *The Exact Complexity of Pseudorandom
Functions and the Black-Box Natural Proof Barrier for Bootstrapping Results in Computational
Complexity*, Proceedings of the 54th Annual ACM Symposium on Theory of Computing (STOC),
2022 (not read; unverified). -/
theorem_wanted boolean_prf_circuit_lower_bound (F : (n : ℕ) → PMF (Bits n → Bits 1))
    (hF : ∀ r : ℕ → ℕ, AsymptoticallySecure
      (fun n (D : Bits (r n) → OracleComp (Bits n) (Bits 1) Bool) =>
        advantage ((uniformOfFintype (Bits (r n))).bind fun s => (F n).map (D s).run)
          (prfRand D))
      (SinglePPT id (fun _ => 1) r)) :
    ∀ᶠ n in Filter.atTop, ∃ f ∈ (F n).support,
      2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) f

end Cslib.Crypto.PRF
