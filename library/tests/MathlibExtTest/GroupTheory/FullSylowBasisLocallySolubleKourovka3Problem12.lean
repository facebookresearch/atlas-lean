/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FullSylowBasisLocallySolubleKourovka3Problem12
import MathlibExt.GroupTheory.FullSylowBasis.SplitTower

open MathlibExt.GroupTheory.FullSylowBasisLocallySolubleKourovka3Problem12Wanted
open FullSylowBasis

/-- Unpack the refutation: even a finite subgroup can witness failure of local solubility. -/
example : ∃ (G : Type) (_ : Group G) (P : (p : Nat.Primes) → Sylow p G) (K : Subgroup G),
    (∀ H : Subgroup G, H.FG → Finite H) ∧ IsFullSylowBasis P ∧ Finite K ∧
      ¬ Group.IsSolvable K := by
  by_contra hn
  apply fullSylowBasisLocallySoluble_refuted
  rintro G inst hfin ⟨P, hp⟩ K hK
  by_contra h
  exact hn ⟨G, inst, P, K, hfin, hp, hfin K hK, h⟩

/-- A finite mark need not be Sylow. Start with trivial marks in a nontrivial 2-group:
a step at `(2,3)` excludes every nonidentity old element from any 2-group extending the mark. -/
example : ∃ (A B : Stage) (s : Step A B ⟨2, by decide⟩ ⟨3, by decide⟩),
    Nontrivial A.G ∧ IsPGroup 2 A.G ∧
    ∀ K : Subgroup B.G, IsPGroup 2 K → B.mark ⟨2, by decide⟩ ≤ K → K.comap s.emb = ⊥ := by
  let A : Stage := {
    G := Multiplicative (ZMod 2)
    avoid := fun _ => ⊥
    free := fun _ _ hx _ => Subgroup.mem_bot.mp hx }
  obtain ⟨B, ⟨s⟩⟩ := exists_step A ⟨2, by decide⟩ ⟨3, by decide⟩
    (fun he => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val he))
  refine ⟨A, B, s, ?_, IsPGroup.of_card (n := 1) ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (Multiplicative (ZMod 2)))
  · exact Nat.card_zmod 2
  · intro K hK hle
    exact bot_unique (fun x hx => s.separate K hK hle x hx)
