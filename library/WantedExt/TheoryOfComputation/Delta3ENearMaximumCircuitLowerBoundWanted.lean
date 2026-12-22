/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ExponentialTimeWithOracle

/-!
# A language in Δ₃E of circuit complexity above 2^n/n

The class $\Delta_3\mathrm{E} = \mathrm{E}^{\Sigma_2\mathrm{P}}$ (`Delta3E`) and the statement
that it contains a language whose slices have circuit complexity above $2^n/n$ for all large input
lengths $n$ (`exists_mem_delta3E_eventually_lt_circuitComplexity`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Delta3ENearMaximumCircuitLowerBoundWanted

open Cslib.Complexity.Classes Cslib.KortenHardTruthTableWanted Cslib.CircuitComplexityWanted
open MetaMathlibExt.ComplexityTheory

/-- **The class Δ₃E.** The class $\Delta_3\mathrm{E} = \mathrm{E}^{\Sigma_2\mathrm{P}}$ consists
of the decision problems $L$ for which some oracle $A$ in $\Sigma_2^{\mathrm{p}}$, the second
existential level of the polynomial hierarchy, has $L$ in $\mathrm{E}^A$, the class of decision
problems decided in time $2^{O(n)}$ with oracle $A$ on inputs of length $n$.

Source: as defined on the repository page [Miltersen–Vinodchandran–Watanabe: E^Σ2P contains a
language of circuit complexity at least 2^n/n](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/circuit-complexity/symmetric-exponential-time-circuit-lower-bounds/delta3e-near-maximum-circuit-lower-bound.md). -/
def Delta3E : DecisionComplexityClass :=
  {L | ∃ A ∈ SigmaK 2, L ∈ EWithOracle A}

/-- **Miltersen–Vinodchandran–Watanabe: a language in Δ₃E of circuit complexity above $2^n/n$.**
For a decision problem $L$ and a natural number $n$, the slice of $L$ at length $n$ is the Boolean
function on $n$ input bits $x_0, \dots, x_{n-1}$ whose value is $L$ on the bitstring
$x_0 x_1 \cdots x_{n-1}$; its circuit complexity is the least number of gates of a De Morgan circuit
(binary AND and OR, NOT and the two constants) that computes it. The repository page states that
$\Delta_3\mathrm{E} = \mathrm{E}^{\Sigma_2\mathrm{P}}$ contains a language $L$ such that, for all
large $n$, the slice of $L$ at length $n$ has no circuit of size $2^n/n$, that is, its circuit
complexity exceeds $\lfloor 2^n/n \rfloor$.

Source: as stated on the repository page [Miltersen–Vinodchandran–Watanabe: E^Σ2P contains a
language of circuit complexity at least 2^n/n](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/circuit-complexity/symmetric-exponential-time-circuit-lower-bounds/delta3e-near-maximum-circuit-lower-bound.md),
which gives no full reference for its first source and credits Peter Bro Miltersen,
N. V. Vinodchandran and Osamu Watanabe, *Super-polynomial versus half-exponential circuit size in
the exponential hierarchy*, COCOON (1999) (not read; unverified), and [Lijie Chen, Shuichi Hirahara
and Hanlin Ren, *Symmetric Exponential Time Requires Near-Maximum Circuit Size*][chen2024symmetric]
(not read; unverified). -/
public theorem_wanted exists_mem_delta3E_eventually_lt_circuitComplexity :
    ∃ L ∈ Delta3E, ∀ᶠ n in Filter.atTop,
      2 ^ n / n < (circuitComplexity n).complexity (fun x : Fin n → Bool => L (List.ofFn x))

end Cslib.Delta3ENearMaximumCircuitLowerBoundWanted
