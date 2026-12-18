/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.GameTheory.SocialChoice.ArrowMergingVoters

/-! # Tests for merging two voters in counterexamples to Arrow's theorem -/

namespace MathlibExt.GameTheory.SocialChoice.ArrowWanted

-- The page's form: `n + 1` voters, `n ≥ 2`, and the `m ≥ 3` alternatives `Fin m`.
example (n m : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (h : ∃ F : SocialWelfareFunction (Fin m) (Fin (n + 1)),
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) :
    ∃ G : SocialWelfareFunction (Fin m) (Fin n), IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G :=
  exists_isPareto_isIIA_not_isDictatorial_of_succ hn
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩ h

-- Iterated, as in the inductive proof: a counterexample for `n + 2` voters gives one for two.
private theorem exists_two_voters {Alt : Type*} [Finite Alt]
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∀ n : ℕ, (∃ F : SocialWelfareFunction Alt (Fin (n + 2)),
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) →
      ∃ G : SocialWelfareFunction Alt (Fin 2), IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G
  | 0, h => h
  | n + 1, h => exists_two_voters hAlt n
      (exists_isPareto_isIIA_not_isDictatorial_of_succ (n := n + 2) (by omega) hAlt h)

-- So Arrow's theorem for two voters gives it for every number of voters from two on.
example {Alt : Type*} [Finite Alt] (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h₂ : ∀ G : SocialWelfareFunction Alt (Fin 2), IsPareto G → IsIIA G → IsDictatorial G)
    (n : ℕ) (F : SocialWelfareFunction Alt (Fin (n + 2))) (hP : IsPareto F) (hI : IsIIA F) :
    IsDictatorial F := by
  by_contra hD
  obtain ⟨G, hGP, hGI, hGD⟩ := exists_two_voters hAlt n ⟨F, hP, hI, hD⟩
  exact hGD (h₂ G hGP hGI)

end MathlibExt.GameTheory.SocialChoice.ArrowWanted
