/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.SwapSerializability
public import Mathlib.Computability.Language

/-!
# Commutation closure for quiescent sequential consistency

Events belong to processes, and a special symbol `δ` marks quiescence. Two symbols are independent
when both are events and they belong to different processes; the commutation closure of a language
consists of the words obtained from its words by swapping adjacent independent symbols any number
of times (B. Dongol and R. M. Hierons, *Decidability and complexity for quiescent consistency and
its variations*, §2.3 and §6).

## Main definitions

* `qscClosure owner L`: the commutation closure `Cl_R(L)` of a language `L` of finite words over
  the event alphabet extended by `δ`, for the independence relation `R` of quiescent sequential
  consistency.

## Implementation notes

* The event alphabet `Σ` is a type `E`, and the alphabet `Σ ∪ {δ}` is `Option E`, with `none` the
  quiescence marker `δ`.
* The owner of each event is given by a function `owner : E → P`. The source asks for finitely many
  processes and events; no definition here needs this, so `P` and `E` are arbitrary types.
* A single swap is `Cslib.Databases.SwapStep` (`CSLibExt.Databases.SwapSerializability`), and the
  closure takes its reflexive transitive closure (`Relation.ReflTransGen`).

## References

* [B. Dongol and R. M. Hierons, *Decidability and complexity for quiescent consistency and its
  variations* (arXiv:1511.08447v1: §2.2, p. 4; §2.3, p. 5; §3.2, p. 7; §6,
  p. 17)][dongol2015decidability], published in Information and Computation 257 (2017), 1–21 (not
  read; unverified).
-/

public section

namespace Cslib.Distributed.QuiescentConsistency

variable {P E : Type*}

/-- **Commutation closure for quiescent sequential consistency.** Let `P` be a set of processes,
let `Σ` be an event alphabet with an owner `p(a) ∈ P` for each event `a ∈ Σ`, and let `δ ∉ Σ` mark
quiescence. Two symbols `x, y ∈ Σ ∪ {δ}` are independent exactly when both are events, `x = a` and
`y = b` with `a, b ∈ Σ`, and their owners are distinct, `p(a) ≠ p(b)`; call this independence
relation `R`. For a language `L` of finite words over `Σ ∪ {δ}`, its commutation closure `Cl_R(L)`
consists of the words obtained from a word of `L` by zero or more swaps of two adjacent symbols that
are independent: a swap rewrites `u x y v` into `u y x v` when `x` and `y` are independent. In
particular no swap involves `δ`.

The source defines the closure of the language of a finite automaton over a finite alphabet `Σ`,
with boundedly many processes, a special case: here `L` is any language and `P` and the event
alphabet, the type `E`, are arbitrary types. In Lean the alphabet `Σ ∪ {δ}` is `Option E`: the
event `a` is `some a` and `δ` is `none`; the owner map is `owner : E → P`. One swap is
`Cslib.Databases.SwapStep` for the relation `R`, and zero or more swaps are its reflexive transitive
closure (`Relation.ReflTransGen`).

Source: [B. Dongol and R. M. Hierons, *Decidability and complexity for quiescent consistency and its
variations* (arXiv:1511.08447v1: §2.2, Definition 1 and Assumption 1, p. 4, the finite alphabet,
the process of each event and the bounded number of processes; §2.3, p. 5, swaps of adjacent
independent symbols and the closure `L_I(M)` of the language of an automaton `M`; §3.2, p. 7, the
quiescence marker `δ`; §6, p. 17, the independence relation `R` and the closure
`L_R(M)`)][dongol2015decidability], published in Information and Computation 257 (2017), 1–21
(not read; unverified). -/
def qscClosure (owner : E → P) (L : Language (Option E)) : Language (Option E) :=
  {w | ∃ u ∈ L, Relation.ReflTransGen
    (Cslib.Databases.SwapStep fun x y ↦ ∃ a b, x = some a ∧ y = some b ∧ owner a ≠ owner b) u w}

end Cslib.Distributed.QuiescentConsistency
