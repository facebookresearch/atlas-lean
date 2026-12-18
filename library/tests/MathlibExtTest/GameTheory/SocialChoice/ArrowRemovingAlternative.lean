/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Cardinal.NatCard
import MathlibExt.GameTheory.SocialChoice.ArrowRemovingAlternative

/-! # Tests for removing an alternative in counterexamples to Arrow's theorem -/

namespace MathlibExt.GameTheory.SocialChoice.ArrowWanted

-- The page's form: the `m + 1 ≥ 4` alternatives `Fin (m + 1)` and the `m` alternatives `Fin m`.
example {Voter : Type*} (m : ℕ) (hm : 3 ≤ m)
    (h : ∃ F : SocialWelfareFunction (Fin (m + 1)) Voter,
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) :
    ∃ G : SocialWelfareFunction (Fin m) Voter, IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G :=
  exists_isPareto_isIIA_not_isDictatorial_of_card_eq_add_one (by simpa using hm) (by simp) h

-- One alternative added to a finite type of at least three, and removed again.
example {Alt Voter : Type*} [Finite Alt] (hm : 3 ≤ Nat.card Alt)
    (h : ∃ F : SocialWelfareFunction (Option Alt) Voter,
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) :
    ∃ G : SocialWelfareFunction Alt Voter, IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G :=
  exists_isPareto_isIIA_not_isDictatorial_of_card_eq_add_one hm Finite.card_option h

-- Iterated, as in the inductive proof: a counterexample for `m + 3` alternatives gives one for
-- three.
private theorem exists_three_alternatives {Voter : Type*} :
    ∀ m : ℕ, (∃ F : SocialWelfareFunction (Fin (m + 3)) Voter,
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) →
      ∃ G : SocialWelfareFunction (Fin 3) Voter, IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G
  | 0, h => h
  | m + 1, h => exists_three_alternatives m
      (exists_isPareto_isIIA_not_isDictatorial_of_card_eq_add_one (by simp) (by simp) h)

-- So Arrow's theorem for three alternatives gives it for every number of alternatives from three
-- on, for the same voters.
example {Voter : Type*}
    (h₃ : ∀ G : SocialWelfareFunction (Fin 3) Voter, IsPareto G → IsIIA G → IsDictatorial G)
    (m : ℕ) (F : SocialWelfareFunction (Fin (m + 3)) Voter) (hP : IsPareto F) (hI : IsIIA F) :
    IsDictatorial F := by
  by_contra hD
  obtain ⟨G, hGP, hGI, hGD⟩ := exists_three_alternatives m ⟨F, hP, hI, hD⟩
  exact hGD (h₃ G hGP hGI)

end MathlibExt.GameTheory.SocialChoice.ArrowWanted
