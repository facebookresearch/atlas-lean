/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # How much overlap makes expanding an approval committee drop its winner? -/

@[expose] public section
namespace MathlibExt.GameTheory.CommitteeExpansionExpulsion

/-- **Satisfaction of four approval blocs.** There are $a$ voters approving zero and
one, $a$ approving zero and two, $x$ approving only one and $x$ approving only two.
The first selected approved representative contributes one, the second contributes $t$.
A committee is its membership predicate on the three candidates. No voter approves
three names, so no higher increment is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, asks about minority
representation under cumulative voting. The approval blocs and their score are defined here. -/
def score (t : ℝ) (a x : ℕ) (S : Fin 3 → Bool) :=
  let hit := fun b : Bool => if b then (1 : ℝ) else 0
  let pair := fun b c : Bool => hit (b || c) + t * hit (b && c)
  (a : ℝ) * (pair (S 0) (S 1) + pair (S 0) (S 2)) + (x : ℝ) * (hit (S 1) + hit (S 2))

/-- **Every strict discount can expel the unique one-seat winner.** Let $0≤t<1$ be the
second-seat increment. With $a$ voters in each overlap bloc and $x$ in each exclusive
bloc, candidate zero is the unique optimal singleton and the pair excluding zero is
the unique optimal two-seat committee exactly when $ta<x<a$. For a given integer $a$
some integer $x$ works exactly when $(1-t)a>1$; equality is not enough for uniqueness.
Such a profile exists for every $t<1$ in the stated range, even arbitrarily close to
undiscounted approval. When feasible one may use $x=\max(a-1,0)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, concerns representation.
The strict expulsion window for approval committees is proved here. -/
theorem threshold (t : ℝ) (rate : t ∈ Set.Ico 0 1) :
    let single := fun a x i => score t a x (fun j => decide (j=i))
    let pair := fun a x i => score t a x (fun j => decide (j≠i))
    let lose := fun a x => (∀ i : Fin 3, i≠0 → single a x i < single a x 0) ∧
      (∀ i : Fin 3, i≠0 → pair a x i < pair a x 0)
    (∀ a x, lose a x ↔ t * (a : ℝ)<x ∧ x<a) ∧
      (∀ a, (∃ x, lose a x) ↔ 1<(1 - t) * (a : ℝ)) ∧
      ∃ a : ℕ, lose a (a - 1) := by
  intro single pair lose
  have law a x : lose a x ↔ t * (a : ℝ)<x ∧ x<a := by
    constructor
    · rintro ⟨s, p⟩; have h := s 1 (by decide); have j := p 1 (by decide)
      norm_num [single, pair, score] at h j; refine ⟨by linarith only [j], ?_⟩
      exact_mod_cast (show (x : ℝ)<a by linarith only [h])
    · rintro ⟨l, u⟩; have hi : (x : ℝ)<a := by exact_mod_cast u
      constructor <;> intro i ne <;> fin_cases i <;>
        first | exact (ne rfl).elim | norm_num [single, pair, score]; linarith only [hi, l]
  have witness (a : ℕ) (h : 1<(1 - t) * (a : ℝ)) : lose a (a - 1) := by
    have pos : 1 ≤ a := by
      by_contra! z; have e : a=0 := by omega
      rw [e] at h; norm_num at h
    apply (law a (a - 1)).2; rw [Nat.cast_sub pos, Nat.cast_one]; constructor
    · linarith only [h]
    · omega
  refine ⟨law, ?_, ?_⟩
  · intro a; constructor
    · rintro ⟨x, ok⟩; obtain ⟨l, u⟩ := (law a x).1 ok
      have n : x + 1 ≤ a := u; have nr : (x : ℝ) + 1 ≤ a := by exact_mod_cast n
      linarith only [l, nr]
    · intro h; exact ⟨_, witness a h⟩
  · obtain ⟨a, ha⟩ := exists_nat_gt (1 / (1 - t)); refine ⟨a, witness a ?_⟩
    linarith only [(div_lt_iff₀ (sub_pos.mpr rate.2)).1 ha]

end MathlibExt.GameTheory.CommitteeExpansionExpulsion
