/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchings
public import Mathlib.Tactic.FinCases
public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyLattice

/-! # A stable-matching lattice that is not a chain

Two independent copies of the week-4 market (A: x, y; B: y, x; x: B, A; y: A, B). Agents `0, 1`
form the first copy and `2, 3` the second; every agent ranks the other copy below their own.
Each copy has the straight (`S`) and the crossed (`C`) stable matching, so the market has the four
stable matchings `SS`, `SC`, `CS`, `CC`. `SC` and `CS` are incomparable, their join is `SS`
(proposer-proposing deferred acceptance, the top) and their meet `CC` (receiver-proposing, the
bottom).
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice

/-- A ranking of `Fin 4` from its list of choices `f` (`f k` is the choice of rank `k`) and the
inverse list `g`. -/
def ranking (f g : Fin 4 → Fin 4) (h₁ : ∀ x, g (f x) = x) (h₂ : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 4) :=
  ⟨f, g, h₁, h₂⟩

/-- Proposers (applicants): `0` = A, `1` = B, `2` = A', `3` = B'. -/
def men : Fin 4 → Equiv.Perm (Fin 4) := ![
  ranking ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide),
  ranking ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
  ranking ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide),
  ranking ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)]

/-- Receivers (programs): `0` = x, `1` = y, `2` = x', `3` = y'. -/
def women : Fin 4 → Equiv.Perm (Fin 4) := ![
  ranking ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
  ranking ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide),
  ranking ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide),
  ranking ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)]

theorem isStable_iff_ranks (μ : Equiv.Perm (Fin 4)) :
    IsStable (mprefs men) (wprefs women) μ ↔ ∀ m w : Fin 4,
      ¬ ((men m).symm w < (men m).symm (μ m) ∧ (women w).symm m < (women w).symm (μ.symm w)) :=
  Iff.rfl

theorem isStable_SS : IsStable (mprefs men) (wprefs women) (Equiv.refl (Fin 4)) :=
  (isStable_iff_ranks _).2 (by decide +kernel)

theorem isStable_SC : IsStable (mprefs men) (wprefs women) (Equiv.swap 2 3) :=
  (isStable_iff_ranks _).2 (by decide +kernel)

theorem isStable_CS : IsStable (mprefs men) (wprefs women) (Equiv.swap 0 1) :=
  (isStable_iff_ranks _).2 (by decide +kernel)

theorem isStable_CC :
    IsStable (mprefs men) (wprefs women) ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) :=
  (isStable_iff_ranks _).2 (by decide +kernel)

/-- Negative check: the matching `0-2, 1-3, 2-0, 3-1` across the copies is blocked. -/
theorem not_isStable_across :
    ¬ IsStable (mprefs men) (wprefs women) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) := by
  rw [isStable_iff_ranks]
  decide +kernel

abbrev SS : StableMatching (mprefs men) (wprefs women) := ⟨Equiv.refl (Fin 4), isStable_SS⟩
abbrev SC : StableMatching (mprefs men) (wprefs women) := ⟨Equiv.swap 2 3, isStable_SC⟩
abbrev CS : StableMatching (mprefs men) (wprefs women) := ⟨Equiv.swap 0 1, isStable_CS⟩
abbrev CC : StableMatching (mprefs men) (wprefs women) :=
  ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), isStable_CC⟩

/-- `SC` and `CS` are incomparable: A prefers x (his `SC` partner) to y, and A' prefers x' (his
`CS` partner) to y'. The order on stable matchings need not be total. -/
theorem not_SC_le_CS : ¬ SC ≤ CS := by
  rw [le_iff_menWeaklyPrefer]
  intro h
  exact h 0 (by decide +kernel)

theorem not_CS_le_SC : ¬ CS ≤ SC := by
  rw [le_iff_menWeaklyPrefer]
  intro h
  exact h 2 (by decide +kernel)

/-- The join of the incomparable pair is `SS`, every proposer's first choice. -/
theorem SC_sup_CS : SC ⊔ CS = SS := by
  apply StableMatching.ext
  apply Equiv.ext
  intro m
  rw [sup_apply]
  revert m
  unfold MathlibExt.GameTheory.Matching.StableMatchingLattice.menJoinFun
  decide +kernel

/-- The meet of the incomparable pair is `CC`, every receiver's first choice. -/
theorem SC_inf_CS : SC ⊓ CS = CC := by
  apply StableMatching.ext
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro w
  rw [inf_symm_apply]
  revert w
  unfold MathlibExt.GameTheory.Matching.StableMatchingLattice.menJoinFun
  decide +kernel

/-- Deferred acceptance computes the two ends. -/
theorem gsMatching_men_women : gsMatching men women = Equiv.refl (Fin 4) := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, gsMatching men women i = Equiv.refl (Fin 4) i)

theorem gsMatching_women_men_symm :
    (gsMatching women men).symm = (Equiv.swap 0 1).trans (Equiv.swap 2 3) := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, (gsMatching women men).symm i =
    ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) i)

theorem top_eq_SS : (⊤ : StableMatching (mprefs men) (wprefs women)) = SS := by
  rw [top_eq_gsMatching]
  exact StableMatching.ext gsMatching_men_women

theorem bot_eq_CC : (⊥ : StableMatching (mprefs men) (wprefs women)) = CC := by
  rw [bot_eq_gsMatching_symm]
  exact StableMatching.ext gsMatching_women_men_symm

/-- On this market the join of the incomparable pair is the top and the meet the bottom. -/
example : SC ⊔ CS = ⊤ ∧ SC ⊓ CS = ⊥ := by
  rw [top_eq_SS, bot_eq_CC]
  exact ⟨SC_sup_CS, SC_inf_CS⟩

/-- Distributivity instantiated on the four stable matchings. -/
example : SC ⊓ (CS ⊔ CC) = (SC ⊓ CS) ⊔ (SC ⊓ CC) := by
  rw [inf_sup_left]

#print axioms top_eq_gsMatching
#print axioms bot_eq_gsMatching_symm
#print axioms SC_sup_CS
#print axioms SC_inf_CS
#print axioms not_SC_le_CS
#print axioms top_eq_SS
#print axioms bot_eq_CC


open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MetaMathlibExt.StableMatchingSequences

/-- The entire stable set of this four-person market, not merely four witnesses. -/
theorem four_classification (v : Equiv.Perm (Fin 4)) :
    IsStable (mprefs men) (wprefs women) v ↔ v = SS.matching ∨ v = SC.matching ∨ v = CS.matching ∨ v = CC.matching := by
  constructor
  · intro hv
    let f : Fin 4 → Fin 4 := ![v 0,v 1,v 2,v 3]
    have hf : ∀ i, f i = v i := by intro i; fin_cases i <;> rfl
    have stable : ∀ i k, ¬ ((men i).symm (f k) < (men i).symm (f i) ∧
        (women (f k)).symm i < (women (f k)).symm k) := by
      intro i k; simpa only [hf,Equiv.symm_apply_apply] using (isStable_iff_ranks _).mp hv i (v k)
    have inj : Function.Injective f := by intro i j h; exact v.injective (by simpa only [←hf] using h)
    have tab : ∀ (a b c d : Fin 4), let v' : Fin 4 → Fin 4 := ![a,b,c,d];
      Function.Injective v' → (∀ i k, ¬ ((men i).symm (v' k) < (men i).symm (v' i) ∧
        (women (v' k)).symm i < (women (v' k)).symm k)) →
      (∀ i, v' i = SS.matching i) ∨ (∀ i, v' i = SC.matching i) ∨ (∀ i, v' i = CS.matching i) ∨ (∀ i, v' i = CC.matching i) := by
      decide +kernel
    rcases tab _ _ _ _ inj stable with h | h | h | h
    · exact Or.inl (Equiv.ext fun i => (hf i).symm.trans (h i))
    · exact Or.inr (Or.inl (Equiv.ext fun i => (hf i).symm.trans (h i)))
    · exact Or.inr (Or.inr (Or.inl (Equiv.ext fun i => (hf i).symm.trans (h i))))
    · exact Or.inr (Or.inr (Or.inr (Equiv.ext fun i => (hf i).symm.trans (h i))))
  · rintro (rfl | rfl | rfl | rfl) <;> first | exact SS.isStable | exact SC.isStable | exact CS.isStable | exact CC.isStable

/-- Four (not merely at least four) stable matchings on the two identical disjoint blocks. -/
theorem four_stable_count : stableMatchingCount (men,women) = 4 := by
  let S : Finset (Equiv.Perm (Fin 4)) := {SS.matching, SC.matching, CS.matching, CC.matching}
  have hm (v : Equiv.Perm (Fin 4)) : IsStableMatching (men,women) v ↔ v ∈ S := by
    change IsStable (mprefs men) (wprefs women) v ↔ v ∈ S
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    exact four_classification v
  let e : {v // IsStableMatching (men,women) v} ≃ ↥S := Equiv.subtypeEquivRight (fun x => hm x)
  calc
    stableMatchingCount (men,women) = Nat.card ↥S := Nat.card_congr e
    _ = S.card := by simp [Nat.card_eq_fintype_card]
    _ = 4 := by decide +kernel

end CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice
