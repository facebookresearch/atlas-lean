/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.VoterParticipation

namespace MathlibExtTest.GameTheory.SocialChoice.VoterParticipation

open MathlibExt.GameTheory.SocialChoice.VoterParticipation

-- An old score tie, a new winner, and genuine indifference of the scoring vector across ranks.
private def revTwo := (Equiv.swap (0 : Fin 2) 1)
private def rankings : Multiset (Equiv.Perm (Fin 2)) := [Equiv.refl _, revTwo]

example : let top := fun j : Fin 2 => if j = 0 then 1 else 0
    let borda := fun j : Fin 2 => 2 - j.val
    positional top rankings = 0 ∧ positional top (revTwo ::ₘ rankings) = 1 ∧
    positional borda rankings = 0 ∧ positional borda (revTwo ::ₘ rankings) = 1 ∧
    positional (fun _ => 4) (revTwo ::ₘ rankings) = 0 := by decide

-- With rank 0 preferred to rank 1, approving just 1 is not an initial segment. If this
-- unsupported ballot were allowed, participation relative to that ranking could fail.
private def approvals : Multiset (Finset (Fin 2)) := ({0, 1} : Finset (Fin 2)) ::ₘ 0

example : approval approvals = 0 ∧ approval (({1} : Finset (Fin 2)) ::ₘ approvals) = 1 ∧
    approval ((∅ : Finset (Fin 2)) ::ₘ approvals) = 0 ∧
    approval ((Finset.univ : Finset (Fin 2)) ::ₘ approvals) = 0 := by decide

-- Check the entire path of the no-show example directly on the anonymous profiles. Only the
-- added ballot changes; first-round totals and final majority counts are derived from rankings.
private abbrev R := Equiv.Perm (Fin 3)
private def voter : R := (finRotate 3).symm
private def before : Multiset R := [Equiv.refl _, Equiv.refl _, voter, finRotate 3, finRotate 3]
private def after := voter ::ₘ before
private def first (P : Multiset R) (a : Fin 3) := P.countP (fun r => r a = 0)
private def over (P : Multiset R) (a b : Fin 3) := P.countP (fun r => r a < r b)

example : (first before 0, first before 1, first before 2) = (2, 1, 2) ∧
    (first after 0, first after 1, first after 2) = (2, 2, 2) ∧
    (over before 2 0, over before 0 2) = (3, 2) ∧ (over after 0 1, over after 1 0) = (4, 2) ∧
    runoff before = 2 ∧ runoff after = 0 ∧ voter 2 < voter 0 := by decide

end MathlibExtTest.GameTheory.SocialChoice.VoterParticipation
