/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.HereditaryUndecidability

/-!
# A recursively inseparable pair of recursively enumerable sets

There are two disjoint recursively enumerable sets of natural numbers that no recursive set
separates: no recursive set contains the first and is disjoint from the second.

## Main statements

* `Cslib.Logic.SentenceFragments.exists_tm2Recognizable_recursivelyInseparable`: the existence of
  such a pair.

## Implementation notes

Recursively enumerable sets are those recognized by multi-stack machines
(`Cslib.Decidability.TM2Recognizable`: some machine halts exactly on the codes of the members),
and recursive sets are those decided by multi-stack machines (`Cslib.Decidability.TM2Decidable`),
the notion used in `Cslib.Logic.SentenceFragments.RecursivelyInseparable`. Both match the
classical notions: `Cslib.Decidability.tm2Recognizable_iff_rePred` and
`Cslib.Decidability.tm2Decidable_iff_computablePred` relate them to Mathlib's `REPred` and
`ComputablePred`.

## References

* G. Badia, P. Cintula, P. Hájek and A. Tedder, "How Much Propositional Logic Suffices for Rosser's
  Essential Undecidability Theorem?", arXiv:2006.12275v1: Section 2, the first sentence of the
  proof of Theorem 2.5 (PDF p. 4), which recalls the fact from recursion theory and refers to
  J. D. Monk, *Mathematical Logic*, Springer, 1976, Theorem 6.24 (not read; unverified).
-/

public section

set_option autoImplicit false

namespace Cslib.Logic.SentenceFragments

open Cslib.Decidability

/-- **Existence of a recursively inseparable enumerable pair.** There are sets `P` and `Q` of
natural numbers, each recognized by a multi-stack machine (`TM2Recognizable`), that are
recursively inseparable (`RecursivelyInseparable P Q`): they are disjoint, and every set `R`
decided by a multi-stack machine (`TM2Decidable`) with `P ⊆ R` meets `Q`.

Source: the ATLAS roadmap page *Existence of a recursively inseparable enumerable pair*;
G. Badia, P. Cintula, P. Hájek and A. Tedder, "How Much Propositional Logic Suffices for Rosser's
Essential Undecidability Theorem?", arXiv:2006.12275v1: Section 2, the first sentence of the
proof of Theorem 2.5 (PDF p. 4), which refers to J. D. Monk, *Mathematical Logic*, Springer,
1976, Theorem 6.24 (not read; unverified). -/
public theorem_wanted exists_tm2Recognizable_recursivelyInseparable :
    ∃ P Q : Set ℕ, TM2Recognizable (· ∈ P) ∧ TM2Recognizable (· ∈ Q) ∧
      RecursivelyInseparable P Q

end Cslib.Logic.SentenceFragments
