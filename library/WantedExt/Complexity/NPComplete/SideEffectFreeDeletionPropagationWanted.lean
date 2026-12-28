/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) is NP-complete

Source:
P. Buneman, S. Khanna and W.-C. Tan, "On propagation of deletions and annotations through
views", Proceedings of the 21st ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database
Systems (PODS 2002), 150-158, doi:10.1145/543613.543633 (Section 2.1.1, Theorem 2.1: deciding
whether there is a side-effect-free deletion is NP-hard for the project-join query
`Π_{A,C}(R₁(A, B) ⋈ R₂(B, C))`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Databases.RelationalAlgebra
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

open Cslib.Databases

/-!
# SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) is NP-complete

The view is the fixed project-join query `V = Π_{A,C}(R₁ ⋈ R₂)` over two binary relations
`R₁(A, B)` and `R₂(B, C)`.
INSTANCE: a source database, that is, relations `R₁` over `(A, B)` and `R₂` over `(B, C)`, and a
tuple `t` of the view `V(R₁, R₂)`.
QUESTION: is there a set of source tuples `T₁ ⊆ R₁`, `T₂ ⊆ R₂` whose deletion is
side-effect-free: it removes `t` from the view and no other view tuple, i.e.
`V(R₁ \ T₁, R₂ \ T₂) = V(R₁, R₂) \ {t}`?

Buneman, Khanna and Tan prove this NP-hard by a reduction from monotone 3SAT that uses exactly
this query ("The result is true even when the query is of constant size and only involves two
relations"); for a fixed query the problem is in NP, since the view is computed in polynomial
time.

Representation: the relational algebra of `CSLibExt.Databases.RelationalAlgebra` (named model,
tuples `Fin 3 → Option ℕ`, `join` the natural join, `project` the projection), with attributes
`A = 0`, `B = 1`, `C = 2` and values in `ℕ`. A relation is given as a list of pairs without
repetitions: `(a, b)` in `R₁` is the tuple with `A = a`, `B = b`, and `(b, c)` in `R₂` the tuple
with `B = b`, `C = c`; the view tuple `t = (a, c)` is the tuple with `A = a`, `C = c`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`sideEffectFreeDeletionPropagation_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_sideEffectFreeDeletionPropagation`.
`Cslib.Complexity.NPHard.of_polyManyOneRed`, applied to
`Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into NP-hardness, and
`Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted sideEffectFreeDeletionPropagation_mem_NP :
    sideEffectFreeDeletionPropagationDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
