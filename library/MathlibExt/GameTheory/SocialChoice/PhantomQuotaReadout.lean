/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Reading grade quotas from elections with only extreme ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.PhantomQuotaReadout
open Finset

/-- **Outcome under a grade-dependent supporting quota.** Grades range from zero to $G$.
For each positive boundary $j$, $a(j)$ counts ballots at or above it, and $q(j)$ is the
number required to reach it. The outcome is the greatest reached boundary, defaulting to
zero. For a median with $n$ voters and $n-1$ fixed phantom ballots, the real-voter quota
is $n$ minus the number of phantoms at or above the boundary (a nonnegative difference).
A polarized profile with $k$ highest ballots and all others lowest has $a(j)=k$ at every
positive boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, defines a voting
rule. The grade quota and extreme-ballot readout are defined here. -/
def result (G : ℕ) (q a : ℕ → ℕ) := ((Icc 1 G).filter fun j => q j ≤ a j).sup id

/-- **Polarized ballots identify the rule and attain its largest grade discrepancy.**
Consider two nondecreasing quota schedules taking values from one through $n$ on all
positive grades up to $G$. The first schedule's quota at $j$ is the least number of
highest ballots needed for its polarized outcome to reach $j$. The two schedules agree
on every boundary exactly when their outcomes agree at the $n+1$ polarized profiles.
More sharply, for any nonincreasing support profile with counts at most $n$, some
polarized profile has at least as large an absolute grade gap. Hence the maximum gap
over arbitrary profiles equals the maximum over the polarized ones, including at ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
from reports. The identification and exact extreme-profile comparison are proved here. -/
theorem extreme (n G : ℕ) (q r : ℕ → ℕ) (qm : Monotone q) (rm : Monotone r)
    (qb : ∀ j ∈ Icc 1 G, q j ∈ Icc 1 n) (rb : ∀ j ∈ Icc 1 G, r j ∈ Icc 1 n) :
    let C := fun k (_ : ℕ) => k
    let D := fun a => (result G q a - result G r a) + (result G r a - result G q a)
    (∀ j ∈ Icc 1 G, IsLeast {k | k ≤ n ∧ j ≤ result G q (C k)} (q j)) ∧
      ((∀ j ∈ Icc 1 G, q j=r j) ↔ ∀ k ≤ n, result G q (C k)=result G r (C k)) ∧
      (∀ a : ℕ → ℕ, Antitone a → (∀ j ∈ Icc 1 G, a j ≤ n) → ∃ k ≤ n, D a ≤ D (C k)) ∧
      IsGreatest {d | ∃ a : ℕ → ℕ, Antitone a ∧ (∀ j ∈ Icc 1 G, a j ≤ n) ∧ D a=d}
        ((range (n + 1)).sup fun k => D (C k)) := by
  intro C D
  have bound Q a : result G Q a ≤ G := by
    apply Finset.sup_le; intro j hv; exact (mem_Icc.mp (mem_filter.mp hv).1).2
  have reach (Q a : ℕ → ℕ) (up : Monotone Q) (down : Antitone a) j (hj : j ∈ Icc 1 G) :
      j ≤ result G Q a ↔ Q j ≤ a j := by
    constructor
    · intro hi; have pos : 0 < result G Q a := by have := (mem_Icc.mp hj).1; omega
      have nz : ((Icc 1 G).filter fun x => Q x ≤ a x).Nonempty := by
        by_contra! h; simp [result, h] at pos
      obtain ⟨k, hk, eq⟩ := exists_mem_eq_sup _ nz id
      change result G Q a=k at eq; rw [eq] at hi
      exact (up hi).trans (((mem_filter.mp hk).2).trans (down hi))
    · intro h; exact le_sup (f := id) (mem_filter.mpr ⟨hj, h⟩)
  have const k : Antitone (C k) := fun _ _ _ => le_rfl
  have least Q (m : Monotone Q) (b : ∀ j ∈ Icc 1 G, Q j ∈ Icc 1 n) j (hj : j ∈ Icc 1 G) :
      IsLeast {k | k ≤ n ∧ j ≤ result G Q (C k)} (Q j) := by
    refine ⟨⟨(mem_Icc.mp (b j hj)).2, (reach _ _ m (const _) _ hj).2 le_rfl⟩, ?_⟩
    intro k hk; exact (reach _ _ m (const _) _ hj).1 hk.2
  have side Q R (m : Monotone Q) (v : Monotone R) a (down : Antitone a)
      (cap : ∀ j ∈ Icc 1 G, a j ≤ n) (lt : result G R a < result G Q a) :
      ∃ k ≤ n, result G Q a ≤ result G Q (C k) ∧ result G R (C k) ≤ result G R a := by
    let i := result G Q a; let j := result G R a + 1
    have ji : j ≤ i := lt
    have hi : i ∈ Icc 1 G := mem_Icc.mpr ⟨by omega, bound _ _⟩
    have hj : j ∈ Icc 1 G := mem_Icc.mpr ⟨by dsimp [j]; omega, ji.trans (bound _ _)⟩
    refine ⟨a i, cap i hi, (reach _ _ m (const _) _ hi).2 ((reach _ _ m down _ hi).1 le_rfl), ?_⟩
    by_contra! h; have p := (reach R (C (a i)) v (const _) j hj).1 h
    have t : j ≤ result G R a := (reach _ _ v down _ hj).2 (p.trans (down ji)); omega
  have worst a (down : Antitone a) (cap : ∀ j ∈ Icc 1 G, a j ≤ n) : ∃ k ≤ n, D a ≤ D (C k) := by
    rcases lt_trichotomy (result G r a) (result G q a) with h | h|h
    · obtain ⟨k, hk, s, t⟩ := side q r qm rm a down cap h
      exact ⟨k, hk, by dsimp [D]; omega⟩
    · exact ⟨0, Nat.zero_le _, by simp [D, h]⟩
    · obtain ⟨k, hk, s, t⟩ := side r q rm qm a down cap h
      exact ⟨k, hk, by dsimp [D]; omega⟩
  refine ⟨least q qm qb,⟨?_, ?_⟩, worst, ?_⟩
  · intro same k _; dsimp [result]; congr 1; ext i; simp only [mem_filter]; grind
  · intro same j hj; have s := least q qm qb j hj; have t := least r rm rb j hj
    exact le_antisymm (s.2 ⟨t.1.1, by rw [same _ t.1.1]; exact t.1.2⟩)
      (t.2 ⟨s.1.1, by rw [← same _ s.1.1]; exact s.1.2⟩)
  · obtain ⟨k, hk, eq⟩ := exists_mem_eq_sup (range (n + 1)) (by simp) (fun k => D (C k))
    refine ⟨⟨C k, const k, fun _ _ => by dsimp [C]; simpa using hk, eq.symm⟩, ?_⟩
    rintro _ ⟨a, down, cap, rfl⟩; obtain ⟨i, hi, z⟩ := worst a down cap
    exact z.trans (le_sup (f := fun k => D (C k)) (mem_range.mpr (by omega)))

end MathlibExt.GameTheory.PhantomQuotaReadout
