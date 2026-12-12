/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Four-key collision partitions under audit thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses and collisions, pp. 66–67. Vadhan discusses dictionary addressing and
collisions. The thinning curve and added paired-collision audit are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FourResidentPartitionReadout

/-- **Expected number of occupied buckets after four keys are thinned.** List
the shape probabilities in the order four, three plus one, two plus two, one pair plus two
singletons, and four singletons. A block with $k$ original keys is missed with probability
$t^k$ when, conditional on the realised partition, each key is independently discarded
with chance $t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses and collisions, pp. 66–67. Vadhan places keys at hash addresses. The
four-resident shape mixture and thinning audit are defined here. -/
def curve (p : Fin 5 → ℝ) (t : ℝ) := p 0*(1-t^4)+p 1*(2-t^3-t)+p 2*(2-2*t^2)+
  p 3*(3-t^2-2*t)+p 4*(4-4*t)

/-- **Four thinning settings leave one ambiguity, resolved by a paired collision test.**
For normalized shape masses the thinning readings at zero and three interior settings identify
the masses of the first two shapes. Every invisible change adds $s$ to the two-pair and
all-singleton shapes and subtracts $2s$ from the pair-with-two-singletons shape. The interval
below gives precisely the allowed changes for nonnegative masses. A pairing sampled
uniformly conditional on the realised key partition has both pairs collide with
probability one in the single-block shape and one third in the two-pair shape;
this one extra reading identifies all five probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses and collisions, pp. 66–67. Vadhan discusses hashing collisions. The
occupancy-shape fiber and its resolution by a disjoint-pair audit are proved here. -/
theorem identify (p q : Fin 5 → ℝ) (np : ∀ i, 0 ≤ p i) :
    let tune := fun (s : ℝ) ↦ ![p 0,p 1,p 2+s,p 3-2*s,p 4+s]
    let same := curve p 0=curve q 0 ∧ curve p (1/4)=curve q (1/4) ∧
      curve p (1/2)=curve q (1/2) ∧ curve p (3/4)=curve q (3/4)
    let pairTest := fun r : Fin 5 → ℝ ↦ r 0+r 2/3
    (same ↔ ∃ s,q=tune s) ∧ (same ↔ ∀ t,curve p t=curve q t) ∧
      (∀ s,(∀ i,0 ≤ tune s i) ↔ max (-p 2) (-p 4) ≤ s ∧ s ≤ p 3/2) ∧
      ((same ∧ pairTest p=pairTest q) ↔ p=q) := by
  intro tune same pairTest
  have shift s t : curve (tune s) t=curve p t := by simp [tune,curve]; ring
  have fiber : same ↔ ∃ s,q=tune s := by
    constructor
    · rintro ⟨h0,h1,h2,h3⟩; refine ⟨q 2-p 2,?_⟩
      norm_num [curve] at h0 h1 h2 h3
      funext i; fin_cases i <;> simp [tune] <;> linarith only [h0,h1,h2,h3]
    · rintro ⟨t,rfl⟩; exact ⟨(shift ..).symm,(shift ..).symm,(shift ..).symm,(shift ..).symm⟩
  refine ⟨fiber,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩
  · intro h; obtain ⟨s,rfl⟩ := fiber.mp h; exact fun _ ↦ (shift ..).symm
  · intro h; exact ⟨h _,h _,h _,h _⟩
  · intro s; constructor
    · intro h; have a := h 2; have b := h 3; have c := h 4; simp [tune] at a b c
      exact ⟨max_le (by linarith) (by linarith),by linarith⟩
    · rintro ⟨lo,hi⟩; obtain ⟨a,b⟩ := max_le_iff.mp lo; intro i; fin_cases i <;>
        simp [tune] <;> linarith only [a,b,hi,np 0,np 1]
  · rintro ⟨h,eq⟩; obtain ⟨s,rfl⟩ := fiber.mp h; dsimp [pairTest,tune] at eq
    have zero : s=0 := by linarith
    subst s; funext i; fin_cases i <;> simp [tune]
  · rintro rfl; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

end MathlibExt.Combinatorics.FourResidentPartitionReadout
