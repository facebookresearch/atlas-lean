/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # The first hit in a doubling checkpoint schedule -/

@[expose] public section
namespace CheckpointClock

/-- **Window $k$ saves the configuration at position $2^k-1$ and tests the next $2^k$ positions.**
Offsets are one-based. Offsets beyond the current width are not tested in this window;
the next window uses a new saved configuration.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.1, deterministic configuration repetition, p. 77,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source notes that a repeated
deterministic configuration loops. R. P. Brent, *An improved Monte Carlo factorization
algorithm*, BIT 20 (1980), 176–184, §2, gives this doubling-window schedule; the checkpoint
indexing here (position $2^k-1$) differs from the paper's. -/
def hit {Q : Type*} (x : Nat → Q) (k j : Nat) :=
  0<j ∧ j≤2^k ∧ x (2^k-1)=x (2^k-1+j)

/-- **The first successful checkpoint is the first wide enough window beginning on the cycle.**
Suppose the trajectory has tail length $a$ and positive primitive period $p$: two entries
in strictly increasing positions agree precisely when the earlier one is on the cycle
and their distance is a multiple of $p$. The first hit has offset $p$ in the first window
with width at least $\max(a+1,p)$. Its absolute position is strictly below twice this
threshold plus $p$. Only tested positions, not transition evaluations or memory allocations,
are counted by this clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.1, deterministic configuration repetition, p. 77,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source notes that a repeated
deterministic configuration loops. R. P. Brent, *An improved Monte Carlo factorization
algorithm*, BIT 20 (1980), 176–184, §§2–3, shows that this schedule first matches at offset
equal to the period, in the first window past the tail and at least one period wide; the
checkpoint indexing here differs from the paper's. -/
theorem firstHit {Q : Type*} (x : Nat → Q) (a p : Nat) (hp : 0 < p)
    (sig : ∀ i j : Nat, i < j → (x i = x j ↔ a ≤ i ∧ p ∣ j-i)) :
    let threshold := max (a+1) p
    ∃ k : Nat, (∀ h, (∃ j, hit x h j) ↔ threshold≤2^h) ∧
      IsLeast {h | ∃ j, hit x h j} k ∧ hit x k p ∧
      IsLeast {z | ∃ h j, hit x h j ∧ z=2^h-1+j} (2^k-1+p) ∧ 2^k-1+p<2*threshold+p := by
  intro threshold
  have law (h j : Nat) : hit x h j ↔ 0<j ∧ j≤2^h ∧ a+1≤2^h ∧ p ∣ j := by
    have pos : 0<2^h := by positivity
    unfold hit; constructor
    · rintro ⟨hj,le,e⟩; obtain ⟨ai,dv⟩ := (sig _ _ (by omega)).1 e
      exact ⟨hj,le,by omega,by simpa using dv⟩
    · rintro ⟨hj,le,ai,dv⟩; exact ⟨hj,le,(sig _ _ (by omega)).2 ⟨by omega,by simpa using dv⟩⟩
  have win (h : Nat) : (∃ j, hit x h j) ↔ threshold≤2^h := by
    constructor
    · rintro ⟨j,e⟩; obtain ⟨hj,le,ai,dv⟩ := (law ..).1 e
      exact max_le ai ((Nat.le_of_dvd hj dv).trans le)
    · intro e; have t : a+1≤2^h ∧ p≤2^h := max_le_iff.mp e
      exact ⟨p,(law ..).2 ⟨hp,t.2,t.1,dvd_refl _⟩⟩
  have ex : ∃ k : Nat, threshold≤2^k := ⟨threshold,Nat.lt_two_pow_self.le⟩
  let k := Nat.find ex; have kk : threshold≤2^k := Nat.find_spec ex
  have least (h : Nat) (ok : ∃ j,hit x h j) : k≤h := Nat.find_min' ex ((win h).1 ok)
  have hitP : hit x k p :=
    (law ..).2 ⟨hp,(le_max_right _ _).trans kk,(le_max_left _ _).trans kk,dvd_refl _⟩
  refine ⟨k,win,⟨⟨p,hitP⟩,least⟩,hitP,⟨⟨k,p,hitP,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨h,j,e,rfl⟩; have le := least h ⟨j,e⟩
    have pow : 2^k≤2^h := Nat.pow_le_pow_right (by decide) le
    obtain ⟨hj,_,_,dv⟩ := (law ..).1 e; have := Nat.le_of_dvd hj dv; omega
  · cases z : k with
    | zero => simp; dsimp [threshold]; omega
    | succ h => have prev : ¬threshold≤2^h := Nat.find_min ex (by change h<k; omega)
                rw [pow_succ]; omega

end CheckpointClock
