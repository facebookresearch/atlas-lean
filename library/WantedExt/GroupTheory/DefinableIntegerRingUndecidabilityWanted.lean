/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.ModelTheory.Definability
public import MathlibExt.ModelTheory.GroupLanguage
public import MathlibExt.ModelTheory.GroupSentenceCode

@[expose] public section

set_option autoImplicit false

namespace WantedExt.GroupTheory.DefinableIntegerRingUndecidabilityWanted

open FirstOrder.Language

universe u

attribute [local instance] groupLanguageStructure

/-- **A definable copy of the integer ring implies undecidability.** Let $H$ be a group
and let $D\subseteq H^n$ for a positive integer $n$. Suppose $D$ carries a ring structure
isomorphic to $\mathbb Z$. Suppose that $D$, the singletons consisting of its zero and its
one, and the graphs of its addition and multiplication are all first-order definable in
the group $H$ with parameters from $H$. Then no multi-stack Turing machine decides the
set of Gödel codes of true sentences of $H$ in the pure group language. In particular,
the input sentences have no constant symbols naming the parameters.

Source: N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,”
Duke Mathematical Journal 172 (2023), 2537–2590; the deduction from Theorem 5.1 to Corollary 1.4
through §2, items 1–2 (locations in arXiv:2008.01793v2). -/
theorem_wanted not_tm2Decidable_completeTheory_of_definableIntRing
    (H : Type u) [_group : Group H] {n : ℕ} (_hn : 0 < n)
    (D : Set (Fin n → H)) [_ring : Ring D]
    (_hD : (Set.univ : Set H).Definable groupLanguage D)
    (_hzero : (Set.univ : Set H).Definable groupLanguage
      ({(0 : D).val} : Set (Fin n → H)))
    (_hone : (Set.univ : Set H).Definable groupLanguage
      ({(1 : D).val} : Set (Fin n → H)))
    (_hadd : (Set.univ : Set H).Definable groupLanguage
      (Set.range fun p : D × D ↦ Sum.elim p.1.val (Sum.elim p.2.val (p.1 + p.2).val)))
    (_hmul : (Set.univ : Set H).Definable groupLanguage
      (Set.range fun p : D × D ↦ Sum.elim p.1.val (Sum.elim p.2.val (p.1 * p.2).val)))
    (_hiso : Nonempty (D ≃+* ℤ)) :
    ¬ Cslib.Decidability.TM2Decidable (fun c : ℕ ↦
      ∃ σ : groupLanguage.Sentence, sentenceCode σ = c ∧ σ ∈ groupLanguage.completeTheory H)

end WantedExt.GroupTheory.DefinableIntegerRingUndecidabilityWanted
