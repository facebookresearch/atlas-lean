/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Three-candidate rankings with prescribed first and last totals -/

@[expose] public section
namespace MathlibExt.GameTheory.FirstLastBallotFibers

open Finset

/-- **Anonymous three-candidate ballot table.** The six entries count ballots in the orders
ABC, ACB, BAC, BCA, CAB, CBA. For an actual profile all entries are nonnegative integers.
Giving the first and last candidates specifies the entire order because the third candidate
must lie between them. Voter identities are not distinguished in this table.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, uses first places for
plurality. This joint first/last profile representation is defined here. -/
structure Ballots where
  abc : ℤ
  acb : ℤ
  bac : ℤ
  bca : ℤ
  cab : ℤ
  cba : ℤ
  deriving DecidableEq

/-- **Compatibility with reported positional totals.** For candidates A, B and C, $a,b,c$
are the first-place counts and $u,v,w$ the last-place counts in that order. Compatibility
means all six ballot counts are nonnegative and their corresponding sums reproduce the
six reports. The input totals are integer quantities; feasibility detects impossible totals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 222–223, considers positional voting
rules. This compatibility test is defined here. -/
def Fits (a b c u v w : ℤ) (P : Ballots) :=
  0 ≤ P.abc ∧ 0 ≤ P.acb ∧ 0 ≤ P.bac ∧ 0 ≤ P.bca ∧ 0 ≤ P.cab ∧ 0 ≤ P.cba ∧
  P.abc + P.acb=a ∧ P.bac + P.bca=b ∧ P.cab + P.cba=c ∧
  P.bca + P.cba=u ∧ P.acb + P.cab=v ∧ P.abc + P.bac=w

/-- **Sharp integer interval and number of compatible ballot tables.** The first and last
totals must sum to the same number of voters. Subject to this condition, let
$L=\max(0,w-b,a-v)$ and $H=\min(a,w,c+a-v)$. Each integer $t$ between them occurs as the
number of ABC ballots in exactly one compatible table; every table occurs once. The counts
in the displayed order are $t,a-t,w-t,b-w+t,v-a+t,c+a-v-t$. Thus the fiber has exactly
$\max(0,H-L+1)$ elements, including when ties or zero frequencies occur.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, explains plurality and
ranked ballots. This positional-marginal reconstruction and count are proved here. -/
theorem fiber (a b c u v w : ℤ) :
    let L := max 0 (max (w - b) (a - v)); let H := min a (min w (c + a - v))
    let make := fun t : ℤ => Ballots.mk t (a - t) (w - t) (b - w + t) (v - a + t) (c + a - v - t)
    (∀ P, Fits a b c u v w P ↔ a + b + c = u + v + w ∧ P.abc ∈ Set.Icc L H ∧ P=make P.abc) ∧
      (a + b + c = u + v + w → ∃ S : Finset Ballots, S.card=(H + 1 - L).toNat ∧
        ∀ P, P ∈ S ↔ Fits a b c u v w P) := by
  intro L H make
  have eq (P) : Fits a b c u v w P ↔ a + b + c = u + v + w ∧
      P.abc ∈ Set.Icc L H ∧ P=make P.abc := by
    obtain ⟨p, q, r, s, x, y⟩ := P; dsimp only [Fits, make, L, H]
    simp only [Set.mem_Icc, max_le_iff, le_min_iff, Ballots.mk.injEq, true_and]
    constructor <;> intro h <;>
      repeat' apply And.intro <;> omega
  refine ⟨eq, ?_⟩; intro same; let S := (Icc L H).image make
  have inj : Function.Injective make := fun _ _ h => congrArg Ballots.abc h
  refine ⟨S, ?_, ?_⟩
  · dsimp [S]; rw [card_image_of_injective _ inj, Int.card_Icc]
  · intro P; rw [eq]; constructor
    · intro mem; obtain ⟨t, ht, rfl⟩ := mem_image.mp mem; exact ⟨same, mem_Icc.mp ht, rfl⟩
    · rintro ⟨_, ht, h⟩; exact mem_image.mpr ⟨_, mem_Icc.mpr ht, h.symm⟩

/-- **All cyclic pairwise totals move together.** Given equal grand totals, the possible
numbers supporting A over B, B over C and C over A form exactly the integer triples
$(v+t,b+t,b+c-w+t)$ for $L≤t≤H$. Hence any one of these additional pairwise counts pins
down the entire six-ranking frequency table. A table need not exist for an arbitrary
specified pairwise count; the same interval test must hold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, compares candidates pairwise.
The conditional spectrum and uniqueness result are proved here. -/
theorem cyclic (a b c u v w : ℤ) (same : a + b + c = u + v + w) :
    let A := fun P : Ballots => P.abc + P.acb + P.cab
    let B := fun P : Ballots => P.abc + P.bac + P.bca
    let C := fun P : Ballots => P.bca + P.cab + P.cba
    ∀ x y z, (∃ P, Fits a b c u v w P ∧ A P=x ∧ B P=y ∧ C P=z) ↔
      ∃ t ∈ Set.Icc (max 0 (max (w - b) (a - v))) (min a (min w (c + a - v))),
        x=v + t ∧ y=b + t ∧ z=b + c - w + t := by
  intro A B C x y z; have h := (fiber a b c u v w).1
  constructor
  · rintro ⟨P, ok, rfl, rfl, rfl⟩; obtain ⟨_, box, eq⟩ := (h P).1 ok
    refine ⟨P.abc, box, ?_, ?_, ?_⟩ <;> dsimp [A, B, C] <;> rw [eq] <;> dsimp <;> ring
  · rintro ⟨t, box, rfl, rfl, rfl⟩
    let P := Ballots.mk t (a - t) (w - t) (b - w + t) (v - a + t) (c + a - v - t)
    refine ⟨P, (h P).2 ⟨same, box, rfl⟩, ?_, ?_, ?_⟩ <;> dsimp [A, B, C, P] <;> ring

end MathlibExt.GameTheory.FirstLastBallotFibers
