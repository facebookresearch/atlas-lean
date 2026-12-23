/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Immerman: FO + transitive closure is NL on ordered structures

References:
- N. Immerman, "Languages That Capture Complexity Classes", SIAM J. Comput. 16(4) (1987),
  760-778 (§3, Theorem 3.1).
- N. Immerman, "Nondeterministic Space is Closed Under Complementation", SIAM J. Comput.
  17(5) (1988), 935-938 (Theorem 1, Corollary 3(1)).
- R. Szelepcsényi, "The Method of Forcing for Nondeterministic Automata", Bull. European
  Association Theor. Comp. Sci. (Oct. 1987), 96-100 (not read; unverified), listed as
  reference [16] in the author's copy of Immerman (1988), p. 7.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.FOTCDefs
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NLToFOTC
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.FOTCToNL

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.FOTC

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Immerman: FO + transitive closure is NL on ordered structures

A class `K` of finite ordered graphs is in `NL` (the set of its bitstring encodings is in
`NL`) iff it is definable in first-order logic with the transitive-closure operator
(`FO + TC`). Ordered graphs are graphs on the domain `Fin n` with the numeric order as a
distinguished relation: relation symbol `0` is `<`, symbol `1` is the edge relation.
`TC φ (xs, ys)` holds when the tuple `ys` is reachable from the tuple `xs` along
`φ`-steps, where `φ` defines a binary relation on tuples of arity `a = |xs| = |ys|`:
in the body, de Bruijn variables `0, …, a - 1` are the source-tuple components,
variables `a, …, 2 * a - 1` are the target-tuple components, and variables
`≥ 2 * a` are outer variables shifted by `2 * a` (index `j` in the body is outer
variable `j - 2 * a`). Reachability includes the length-zero path, and
mismatched endpoint-tuple lengths evaluate to `False`. Tuple closure is
essential for the `NL` characterization: configurations with `n ^ d` states
are represented by `d`-tuples, so a binary relation on single domain elements
(with paths of at most `n` vertices) would give only a restricted unary-arity
fragment, and the order does not provide an injection of all fixed-length
tuples back into an `n`-element domain. As with `FO + LFP`, the order
rigidifies the structures, so no isomorphism-closure hypothesis is needed.
Encodings are canonical: the edge table has length exactly `n * n`, so
trailing bits cannot encode extra information invisible to `tcEval`; the
empty structure (`n = 0`) is handled by a separate Boolean in the
definability clause.

## References

- `NL = (FO + pos TC)` and the tuple transitive-closure operator `TC`:
  [N. Immerman, *Languages That Capture Complexity Classes*
  (§3, Theorem 3.1, pp. 6-7)][immerman1987languages].
- `NL = (FO + TC)` with unrestricted negation over `TC`:
  [N. Immerman, *Nondeterministic Space is Closed Under Complementation*
  (Corollary 3(1), from Theorem 1, pp. 2-4)][immerman1988nondeterministic].
- Independent complementation proof: R. Szelepcsényi, "The Method of Forcing for
  Nondeterministic Automata", Bull. European Association Theor. Comp. Sci. (Oct. 1987),
  96-100 (not read; unverified), listed as reference [16] in
  [N. Immerman, *Nondeterministic Space is Closed Under Complementation*
  (p. 7)][immerman1988nondeterministic].

The restriction to ordered graphs with one binary edge relation, the bitstring encoding
`tcEncodings`, and the separate empty-structure Boolean in `tcDefinable` are fixed here.
-/

/-- **Immerman: FO + transitive closure is NL on ordered structures.** For every set $K$ of
finite ordered graphs, the decision problem of the encodings of $K$ (the bitstrings that decode
to a member $(n, T)$ of $K$ whose edge table $T$ has length exactly $n^2$) belongs to
$\mathrm{NL}$ if and only if $K$ is definable in first-order logic with transitive closure.

Source: N.
Immerman, "Languages that capture complexity classes", SIAM Journal on Computing 16
(1987), 760-778 (STOC 1983). -/
public theorem fo_tc_eq_nl :
    ∀ K : Set TCOrderedGraph,
      (tcEncodings K ∈ NL ↔ tcDefinable K) :=
  fun _ =>
    ⟨Cslib.Complexity.FOTC.Internal.tcDefinable_of_mem_NL,
     Cslib.Complexity.FOTC.Internal.mem_NL_of_tcDefinable⟩

end MetaMathlibExt.Complexity.KeyTheorems.FOTC
