/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Basic

/-!
# Announcement-free epistemic formulas

An epistemic formula is announcement-free when no public announcement occurs in it. The
announcement-free formulas are those built from the atoms and falsity by implication, the knowledge
operators $K_i$ and the common-knowledge operators $C_G$.

## Main definitions

* `Cslib.Epistemic.Formula.AnnouncementFree`: announcement-free epistemic formulas.

## Implementation notes

The predicate is defined by recursion on `Cslib.Epistemic.Formula`, one clause per constructor.

## References

* [A. Baltag, L. S. Moss and S. Solecki, *Logics for Epistemic Actions: Completeness,
  Decidability, Expressivity* (Section 3.1, p. 110, Figure 1 and the abbreviations; Section 6.2,
  p. 139, the language $\mathcal L_1$)][baltag2023logics] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Epistemic

/-- **Announcement-free epistemic formulas.** An epistemic formula is announcement-free when
no public announcement $[\varphi!]\psi$ occurs in it. By recursion on formulas: every atom is
announcement-free, and so is $\bot$; an implication $\varphi \to \psi$ is announcement-free when
$\varphi$ and $\psi$ are; for an agent $i$ and a set $G$ of agents, $K_i\varphi$ and $C_G\varphi$
are announcement-free when $\varphi$ is; and no announcement $[\varphi!]\psi$ is
announcement-free.

Source: [A. Baltag, L. S. Moss and S. Solecki, *Logics for Epistemic Actions: Completeness,
Decidability, Expressivity* (Section 3.1, p. 110, Figure 1 and the abbreviations; Section 6.2,
p. 139, the language $\mathcal L_1$)][baltag2023logics] (not read; unverified). -/
def Formula.AnnouncementFree {Atom Agent : Type*} : Formula Atom Agent → Prop
  | .atom _ => True
  | .bot => True
  | .imp φ ψ => φ.AnnouncementFree ∧ ψ.AnnouncementFree
  | .know _ φ => φ.AnnouncementFree
  | .common _ φ => φ.AnnouncementFree
  | .announce _ _ => False

end Cslib.Epistemic
