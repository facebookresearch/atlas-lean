/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.PDL.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Lattice.Indexed

@[expose] public section

namespace WantedExt.Logic.PDLVocabularyWanted

open Cslib.PDL

/-- **Vocabulary of PDL formulas and programs.** For arbitrary atom and atomic action label
sets $A$ and $B$, vocabulary consists of functions $V_F$, $V_P$, and $V_\Gamma$ assigning
subsets of the disjoint union $A \sqcup B$ to formulas, programs, and finite sets of formulas,
respectively. Write $\iota_A$ and $\iota_B$ for the two inclusions, so atoms and action labels
are distinguished even when $A = B$. The defining conditions are
$V_F(p) = \{\iota_A(p)\}$, $V_F(\bot) = \varnothing$,
$V_F(\varphi \to \psi) = V_F(\varphi) \cup V_F(\psi)$, and
$V_F([\alpha]\varphi) = V_P(\alpha) \cup V_F(\varphi)$;
$V_P(a) = \{\iota_B(a)\}$,
$V_P(\alpha;\beta) = V_P(\alpha) \cup V_P(\beta)$,
$V_P(\alpha \cup \beta) = V_P(\alpha) \cup V_P(\beta)$,
$V_P(\alpha^*) = V_P(\alpha)$, and $V_P(\varphi?) = V_F(\varphi)$;
and $V_\Gamma(\Gamma) = \bigcup_{\varphi \in \Gamma} V_F(\varphi)$ with
$V_\Gamma(\varnothing) = \varnothing$. Thus occurrences inside tests are included, and
falsity contributes no symbol.

Source: M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and
Y. Venema, *Propositional dynamic logic has Craig interpolation: a tableau-based proof*,
Logical Methods in Computer Science 22(4:23), 2026,
[arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4)
(Definition 7.1, p. 23:59, and Section 10.1, p. 23:81). -/
def_wanted vocabulary (Atom Label : Type*) :
    { voc : (Formula Atom Label → Set (Sum Atom Label)) ×
        (Program Atom Label → Set (Sum Atom Label)) ×
        (Finset (Formula Atom Label) → Set (Sum Atom Label)) //
      (∀ p : Atom, voc.1 (.atom p) = {Sum.inl p}) ∧
      (voc.1 .bot = ∅) ∧
      (∀ φ ψ : Formula Atom Label, voc.1 (.imp φ ψ) = voc.1 φ ∪ voc.1 ψ) ∧
      (∀ (α : Program Atom Label) (φ : Formula Atom Label),
        voc.1 (.box α φ) = voc.2.1 α ∪ voc.1 φ) ∧
      (∀ a : Label, voc.2.1 (.atomic a) = {Sum.inr a}) ∧
      (∀ α β : Program Atom Label, voc.2.1 (.seq α β) = voc.2.1 α ∪ voc.2.1 β) ∧
      (∀ α β : Program Atom Label, voc.2.1 (.choice α β) = voc.2.1 α ∪ voc.2.1 β) ∧
      (∀ α : Program Atom Label, voc.2.1 (.star α) = voc.2.1 α) ∧
      (∀ φ : Formula Atom Label, voc.2.1 (.test φ) = voc.1 φ) ∧
      (∀ Γ : Finset (Formula Atom Label), voc.2.2 Γ = ⋃ φ ∈ Γ, voc.1 φ) ∧
      (voc.2.2 ∅ = ∅) }

end WantedExt.Logic.PDLVocabularyWanted
