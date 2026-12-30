/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-! # Votes for a candidate after withdrawals -/

@[expose] public section
namespace MathlibExt.GameTheory.WithdrawalDeckAmbiguity
open Finset

/-- **Plurality support after a specified set of rivals withdraws.** Group voters
by the labeled set of rivals whom they rank above a distinguished candidate. Each
voter ranks the candidates strictly. It votes for that candidate after precisely
those rivals, and possibly others, have gone. For an integer table of group sizes,
sum the cells indexed by subsets of the withdrawal set. Nonnegative entries have
the interpretation of actual ballot counts. An empty withdrawal set gives the
original plurality tally, not the total size of the electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
rules on profiles. The partial observation and the labeled groups are specified here. -/
def votes {A : Type*} (f : Finset A → ℤ) (D : Finset A) : ℤ := ∑ S ∈ D.powerset, f S

/-- **All nonempty withdrawals leave exactly one alternating ambiguity in plurality.**
Fix a finite set of rivals, a nonnegative integer table of counts grouped by which
rivals rank above the candidate, and an integer change $d$ in the original tally.
An alternative nonnegative table giving the same tally after every nonempty set of
rivals withdraws must add $d$ to each even-sized cell and subtract $d$ from each
odd-sized cell. Conversely these are exactly the compatible changes: every even
cell must have at least $-d$ votes and every odd cell at least $d$. Thus the
unperturbed tally and the entire grouped table are forced exactly when at least one
even and one odd cell are empty.
Only cells inside the specified rival set are considered; rankings within a group
are neither observed nor identified.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
from ranked ballots. The withdrawal observations and their ambiguity are derived here. -/
theorem compatible {A : Type*} (R : Finset A) (f : Finset A → ℤ) (d : ℤ)
    (counts : ∀ S ⊆ R, 0 ≤ f S) :
    let fits := fun e (g : Finset A → ℤ) => (∀ S ⊆ R, 0≤g S) ∧ g ∅=f ∅+e ∧
      ∀ D ⊆ R, D.Nonempty → votes g D=votes f D
    let alt := fun e (S : Finset A) => (-1:ℤ) ^ S.card * e
    ((∃ g, fits d g) ↔ (∀ S ⊆ R, Even S.card → -d≤f S) ∧ ∀ S ⊆ R, Odd S.card → d≤f S) ∧
      (∀ g, fits d g → ∀ S ⊆ R, g S=f S + alt d S) ∧
      ((∀ e, (∃ g, fits e g) → e=0) ↔
        (∃ S ⊆ R, Even S.card ∧ f S=0) ∧ ∃ S ⊆ R, Odd S.card ∧ f S=0) := by
  classical
  intro fits alt
  have allCases (e : ℤ) :
      ((∃ g, fits e g) ↔ (∀ S ⊆ R, Even S.card → -e≤f S) ∧ ∀ S ⊆ R, Odd S.card → e≤f S) ∧
      ∀ g, fits e g → ∀ S ⊆ R, g S=f S + alt e S := by
    have cancel (D : Finset A) (ne : D.Nonempty) : ∑ S ∈ D.powerset, alt e S=0 := by
      obtain ⟨i, h⟩ := ne; let T := D.erase i; have absent : i ∉ T := by simp [T]
      have eqD : insert i T=D := insert_erase h
      rw [← eqD, sum_powerset_insert absent,← sum_add_distrib]; apply sum_eq_zero
      intro s hs; have ni : i ∉ s := fun mem => absent (mem_powerset.mp hs mem)
      dsimp [alt]; rw [card_insert_of_notMem ni, pow_succ]; ring
    let G := fun s => f s + alt e s
    have same (D : Finset A) (ne : D.Nonempty) : votes G D=votes f D := by
      dsimp [votes, G]; rw [sum_add_distrib, cancel D ne, add_zero]
    have unique g (h : fits e g) (S : Finset A) : S ⊆ R → g S=G S := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        intro sub; rcases S.eq_empty_or_nonempty with rfl|non
        · simpa [G, alt] using h.2.1
        · have e := (h.2.2 S sub non).trans (same _ non).symm
          have mem : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
          have proper : ∀ T ∈ S.powerset.erase S, g T=G T := by
            intro T hT; have t := mem_erase.mp hT; have ts := mem_powerset.mp t.2
            exact ih T (ssubset_of_subset_of_ne ts t.1) (ts.trans sub)
          have p := sum_congr rfl proper; dsimp [votes] at e
          have eg := sum_erase_add S.powerset g mem; have eG := sum_erase_add S.powerset G mem
          linarith only [p, e, eg, eG]
    have ev (S : Finset A) (p : Even S.card) : alt e S=e := by
      dsimp [alt]; rw [p.neg_one_pow, one_mul]
    have od (S : Finset A) (p : Odd S.card) : alt e S= -e := by
      dsimp [alt]; rw [p.neg_one_pow, neg_one_mul]
    refine ⟨?_, fun g hg S hs => unique g hg S hs⟩
    constructor
    · rintro ⟨g, h⟩; constructor <;> intro S hs par
      · have z := h.1 S hs; rw [unique g h S hs] at z; dsimp [G] at z; rw [ev S par] at z; omega
      · have z := h.1 S hs; rw [unique g h S hs] at z; dsimp [G] at z; rw [od S par] at z; omega
    · rintro ⟨even, odd⟩; refine ⟨G, ?_, by simp [G, alt], fun _ _ ne => same _ ne⟩
      intro S hs; dsimp [G]; rcases Nat.even_or_odd S.card with e|o
      · rw [ev S e]; linarith only [even S hs e]
      · rw [od S o]; linarith only [odd S hs o]
  refine ⟨(allCases d).1, (allCases d).2, ?_, ?_⟩
  · intro id; constructor
    · by_contra no; push Not at no
      have law := (allCases (-1)).1.2 ⟨fun S sub par => by
        have z := no S sub par; have n := counts S sub; omega, fun S sub _ => by
        have n := counts S sub; omega⟩
      have z := id (-1) law; omega
    · by_contra no; push Not at no
      have law := (allCases 1).1.2 ⟨fun S sub _ => by have n := counts S sub; omega,
        fun S sub par => by have z := no S sub par; have n := counts S sub; omega⟩
      have z := id 1 law; omega
  · rintro ⟨⟨S, s, p, x⟩,⟨T, t, q, y⟩⟩ k hk; have rules := (allCases k).1.1 hk
    have lo := rules.1 S s p; have hi := rules.2 T t q; omega

end MathlibExt.GameTheory.WithdrawalDeckAmbiguity
