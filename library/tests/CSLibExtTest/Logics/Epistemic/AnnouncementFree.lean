/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.AnnouncementFree
import CSLibExt.Logics.Epistemic.Translation

namespace AnnouncementFreeTest

open Cslib.Epistemic

variable {Atom Agent : Type*}

/-- Atoms and falsity are announcement-free. -/
example (a : Atom) : (Formula.atom a : Formula Atom Agent).AnnouncementFree ∧
    (Formula.bot : Formula Atom Agent).AnnouncementFree :=
  ⟨trivial, trivial⟩

/-- An implication is announcement-free exactly when both sides are. -/
example (φ ψ : Formula Atom Agent) :
    (Formula.imp φ ψ).AnnouncementFree ↔ φ.AnnouncementFree ∧ ψ.AnnouncementFree :=
  Iff.rfl

/-- Knowledge and common knowledge of a formula are announcement-free exactly when the formula
is. -/
example (i : Agent) (G : Set Agent) (φ : Formula Atom Agent) :
    ((Formula.know i φ).AnnouncementFree ↔ φ.AnnouncementFree) ∧
      ((Formula.common G φ).AnnouncementFree ↔ φ.AnnouncementFree) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- No announcement is announcement-free. -/
example (φ ψ : Formula Atom Agent) : ¬ (Formula.announce φ ψ).AnnouncementFree :=
  fun h => h

/-- An announcement under a knowledge operator is not announcement-free. -/
example (i : Agent) (a b : Atom) :
    ¬ (Formula.know i (.announce (.atom a) (.atom b)) : Formula Atom Agent).AnnouncementFree :=
  fun h => h

/-- The page's reading of the source's connectives keeps formulas announcement-free: negation. -/
theorem announcementFree_not {φ : Formula Atom Agent} (h : φ.AnnouncementFree) :
    φ.not.AnnouncementFree :=
  ⟨h, trivial⟩

/-- Main's conjunction is the page's reading $\neg(\varphi \to \neg\psi)$. -/
example (φ ψ : Formula Atom Agent) : φ.and ψ = (Formula.imp φ ψ.not).not :=
  rfl

/-- Conjunction keeps formulas announcement-free. -/
theorem announcementFree_and {φ ψ : Formula Atom Agent} (hφ : φ.AnnouncementFree)
    (hψ : ψ.AnnouncementFree) : (φ.and ψ).AnnouncementFree :=
  ⟨⟨hφ, hψ, trivial⟩, trivial⟩

/-- The reading of $\mathsf{true}$ as $\neg\bot$ is announcement-free. -/
example : (Formula.not (Formula.bot : Formula Atom Agent)).AnnouncementFree :=
  announcementFree_not trivial

/-- A formula free of announcements and of common knowledge is announcement-free. -/
theorem announcementFree_of_annCommonFree (φ : Formula Atom Agent) (h : φ.AnnCommonFree) :
    φ.AnnouncementFree := by
  induction φ with
  | atom _ => trivial
  | bot => trivial
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | know _ φ ih => exact ih h
  | common _ _ _ => exact h.elim
  | announce _ _ _ _ => exact h.elim

/-- The converse fails: common knowledge of an atom is announcement-free, but it is not free of
common knowledge. -/
example (G : Set Agent) (a : Atom) :
    (Formula.common G (.atom a) : Formula Atom Agent).AnnouncementFree ∧
      ¬ (Formula.common G (.atom a) : Formula Atom Agent).AnnCommonFree :=
  ⟨trivial, fun h => h⟩

end AnnouncementFreeTest
