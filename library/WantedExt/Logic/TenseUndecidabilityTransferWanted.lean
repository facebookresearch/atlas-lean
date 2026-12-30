/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Modal.TransitiveTense

/-!
# Undecidability of a property passes from a finitely axiomatized extension to its base

Proposition 2.2 of Chen and Takahashi, stated over the tense logics of
`CSLibExt.Logics.Modal.TransitiveTense` and decidability by multi-stack machines
(`Cslib.Decidability.TM2Decidable`), and registered as a `theorem_wanted`.

* `not_tm2Decidable_extend_of_not_tm2Decidable_extend_range`: if the formulas `ψ` with
  `L ⊕ {φ₁, …, φᵣ} ⊕ ψ` in a class `P` of tense logics form an undecidable set, so do the
  formulas `ψ` with `L ⊕ ψ` in `P`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Modal.Tense

/-- **Undecidability of a property passes from a finitely axiomatized extension to its base.**
Let $L$ be a tense logic, let $\varphi_1, \dots, \varphi_r$ be tense formulas, let
$L' = L \oplus \{\varphi_1, \dots, \varphi_r\}$, and let $P$ be a class of tense logics. If the
set $\{\psi \in \mathcal{L}_t : L' \oplus \psi \in P\}$ is undecidable, then the set
$\{\psi \in \mathcal{L}_t : L \oplus \psi \in P\}$ is undecidable. Here $L \oplus \Sigma$ is the
least tense logic containing $L \cup \Sigma$, and a set of formulas is decidable when the set of
the codes of its members, under the fixed coding `code` of formulas by natural numbers, is
decidable by a multi-stack machine, and undecidable otherwise.

Source: as stated on the repository page
`graph/roadmap/Logic/modal-logic/undecidable-modal-logics/`
`decidability-of-properties-of-tense-logics/undecidability-passes-to-weaker-base-logics.md`,
which credits [Q. Chen and T. Takahashi, *Most Properties are Undecidable for Transitive Tense
Logics* (Section 2.2, Definition 2.1 and Proposition 2.2 with its proof, p. 192)][chen2026most]
(not read; unverified). -/
public theorem_wanted not_tm2Decidable_extend_of_not_tm2Decidable_extend_range (L : Logic)
    {r : ℕ} (φ : Fin r → Formula) (P : Set Logic) :
    (¬Cslib.Decidability.TM2Decidable fun n : ℕ ↦
      ∃ ψ : Formula, code ψ = n ∧ (L.extend (Set.range φ)).extend {ψ} ∈ P) →
    ¬Cslib.Decidability.TM2Decidable fun n : ℕ ↦ ∃ ψ : Formula, code ψ = n ∧ L.extend {ψ} ∈ P

end Cslib.Modal.Tense
