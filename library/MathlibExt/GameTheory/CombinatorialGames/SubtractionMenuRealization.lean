/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! # Inverse finite-prefix outcome tables for impartial subtraction games -/

@[expose] public section
namespace MathlibExt.GameTheory.SubtractionMenuRealization

open Finset

/-- **Realizing a losing-position table.** A menu of positive removals and a maximum heap
$N$ specify a finite acyclic normal-play subtraction game. The table $P$ lists precisely
the proposed losing heaps among $0,\ldots,N$. Realization requires the usual backward
recursion: a heap is losing exactly when every affordable menu move goes to a heap not in
$P$. In particular a heap from which no move is possible must be listed as losing.
Removals larger than the heap bound are excluded from the candidate menu universe.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, and Definition 1.1.4,
p. 14, concern normal-play subtraction and losing positions. Inverse realization is defined here. -/
def Realizes (N : ℕ) (P M : Finset ℕ) := ∀ h ≤ N,
  (h ∈ P ↔ ∀ d ∈ M, d ≤ h → h - d ∉ P)

/-- **Largest realizing menu and moves forced in every realization.** Start with a finite
universe $D$ of allowed positive removals. Its safe subset $S$ excludes every difference
between two proposed losing heaps. For a heap $h$, write $C_h$ for its safe removals leading
to a listed losing heap. A menu $M⊆D$ realizes the table exactly when it is contained in
$S$ and intersects $C_h$ for every unlisted heap $h≤N$. Hence realization is possible if
and only if the entire safe menu realizes the table. In this case a safe removal $d$ is
forced in every realization exactly when some unlisted heap has $C_h=\{d\}$. These tests
also recognize tables with missing terminal heaps, including a missing zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, gives the losing-position
recursion. The inverse maximal menu and forced-move certificates are proved here. -/
theorem recover (N : ℕ) (P D : Finset ℕ) (table : ∀ h ∈ P, h ≤ N)
    (legal : ∀ d ∈ D, 0 < d ∧ d ≤ N) :
    let S := D.filter fun d => ∀ h ∈ P, d ≤ h → h - d ∉ P
    let C := fun h => S.filter fun d => d ≤ h ∧ h - d ∈ P
    (∀ M ⊆ D, Realizes N P M ↔ M ⊆ S ∧ ∀ h ≤ N, h ∉ P → (M ∩ C h).Nonempty) ∧
      ((∃ M ⊆ D, Realizes N P M) ↔ Realizes N P S) ∧
      (Realizes N P S → ∀ d ∈ S, (∀ M ⊆ D, Realizes N P M → d ∈ M) ↔
        ∃ h ≤ N, h ∉ P ∧ C h={d}) ∧ (Realizes N P S → (0 ∈ P)) := by
  classical
  intro S C
  have sd : S ⊆ D := filter_subset ..
  have rule (M : Finset ℕ) (md : M ⊆ D) : Realizes N P M ↔
      M ⊆ S ∧ ∀ h ≤ N, h ∉ P → (M ∩ C h).Nonempty := by
    constructor
    · intro real
      have safe : M ⊆ S :=
        fun d dm => mem_filter.mpr ⟨md dm, fun h hp => (real h (table h hp)).1 hp d dm⟩
      refine ⟨safe, ?_⟩; intro h hn hp; have fail := mt (real h hn).2 hp; push Not at fail
      obtain ⟨d, dm, le, hit⟩ := fail
      exact ⟨d, mem_inter.mpr ⟨dm, mem_filter.mpr ⟨safe dm, le, hit⟩⟩⟩
    · rintro ⟨safe, cover⟩ h hn; constructor
      · intro hp d dm; exact (mem_filter.mp (safe dm)).2 h hp
      · intro out; by_contra hp; obtain ⟨d, mem⟩ := cover h hn hp
        obtain ⟨dm, dc⟩ := mem_inter.mp mem; obtain ⟨_, le, hit⟩ := mem_filter.mp dc
        exact out d dm le hit
  refine ⟨rule,⟨?_, fun r => ⟨S, sd, r⟩⟩, ?_, ?_⟩
  · rintro ⟨M, md, ok⟩; obtain ⟨safe, cover⟩ := (rule M md).1 ok; apply (rule S sd).2
    refine ⟨Subset.rfl, ?_⟩; intro h hn hp; obtain ⟨d, dm⟩ := cover h hn hp
    obtain ⟨inM, inC⟩ := mem_inter.mp dm; exact ⟨d, mem_inter.mpr ⟨safe inM, inC⟩⟩
  · intro good d ds; constructor
    · intro forced; by_contra! no
      have all := ((rule S sd).1 good).2
      have works : Realizes N P (S.erase d) := by
        apply (rule _ ((erase_subset ..).trans sd)).2; refine ⟨erase_subset .., ?_⟩
        intro h hn hp; obtain ⟨v, vm⟩ := all h hn hp
        by_contra empty
        have subset : C h ⊆ {d} := by
          intro j jc; by_contra out; have ne : j ≠ d := by simpa using out
          exact empty ⟨j, mem_inter.mpr ⟨mem_erase.mpr ⟨ne, (mem_filter.mp jc).1⟩, jc⟩⟩
        have vd : v=d := mem_singleton.mp (subset (mem_inter.mp vm).2)
        have eq : C h={d} :=
          Subset.antisymm subset (singleton_subset_iff.mpr (vd ▸ (mem_inter.mp vm).2))
        exact no h hn hp eq
      exact notMem_erase d S (forced _ ((erase_subset ..).trans sd) works)
    · rintro ⟨h, hn, hp, eq⟩ M md ok; obtain ⟨j, mem⟩ := ((rule M md).1 ok).2 h hn hp
      obtain ⟨jm, jc⟩ := mem_inter.mp mem; rw [eq, mem_singleton] at jc; exact jc ▸ jm
  · intro good; apply (good 0 (Nat.zero_le _)).2; intro d ds le
    have h := (legal d (sd ds)).1; omega

end MathlibExt.GameTheory.SubtractionMenuRealization
