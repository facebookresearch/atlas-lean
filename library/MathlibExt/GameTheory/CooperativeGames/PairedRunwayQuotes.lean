/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Quoting runway access to one carrier and then to a pair -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedRunwayQuotes
open Finset

/-- **One entrant's runway bill when equally demanding entrants join together.**
A carrier needing the first $j$ extensions contributes to each of them. For extension
$i$, the cost is $c_i$ and $h_i$ incumbents already require it. If $s$ identical
new carriers enter, each pays $c_i/(h_i+s)$ on this extension. Add only the layers
the entrant needs. In the two quote experiments $s$ is one or two; the reported
paired quote is the charge to one carrier, not their combined fee.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, considers symmetric
shares and dummy participants. The nested cost and quote experiment are specified here. -/
def bill (c : ℕ → ℝ) (h : ℕ → ℕ) (s j : ℕ) := ∑ i ∈ range j, c i / ((h i : ℝ) + s)

/-- **A paired entry quote distinguishes expansion costs from the incumbent fleet size.**
Over any $N$ nested extensions with nonnegative costs and nonincreasing incumbent
counts, observe the solo and paired charge schedules through requirement $N$.
At a positive-cost extension let $u,v$ be successive increments in those two
schedules. The incumbent count is $v/(u-v)-1$ and the cost is $uv/(u-v)$.
Two models have identical schedules precisely when their costs coincide and their
counts coincide at every positive-cost extension; zero-cost layers add no count
information of their own. By contrast one may add arbitrarily many full-length
incumbents and change the cost schedule to preserve all solo bills, maintaining
nonnegative costs and nonincreasing counts. No positive lower bound on costs is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, explains equality
of shares for symmetric contributors. The fleet identification is derived here. -/
theorem compareQuotes (N : ℕ) (c d : ℕ → ℝ) (h H : ℕ → ℕ)
    (costs : ∀ i < N, 0 ≤ c i ∧ 0 ≤ d i) (fleet : AntitoneOn h (Set.Iio N)) :
    let equal := fun s => ∀ j≤N, bill c h s j=bill d H s j
    let inc := fun s i => bill c h s (i + 1) - bill c h s i
    (∀ i < N, 0 < c i →
      let u := inc 1 i; let v := inc 2 i
      0 < u - v ∧ (h i : ℝ) = v / (u - v) - 1 ∧ c i=u * v / (u - v)) ∧
      ((equal 1 ∧ equal 2) ↔ ∀ i < N, c i=d i ∧ (0<c i → h i=H i)) ∧
      ∀ m : ℕ,∃ C : ℕ → ℝ, (∀ i < N, 0≤C i) ∧ AntitoneOn (fun i => h i + m) (Set.Iio N) ∧
        ∀ j≤N, bill C (fun i => h i + m) 1 j=bill c h 1 j := by
  intro equal inc
  have step (f : ℕ → ℝ) (n : ℕ → ℕ) (s i : ℕ) :
      bill f n s (i + 1) - bill f n s i=f i / ((n i : ℝ) + s) := by simp [bill, sum_range_succ]
  have recover (k : ℕ) (a : ℝ) (p : 0<a) : let u := a / ((k : ℝ) + 1); let v := a / ((k : ℝ) + 2)
      0 < u - v ∧ (k : ℝ)=v / (u - v) - 1 ∧ a=u * v / (u - v) := by
    intro u v; have D : 0<((k : ℝ) + 1) * (k + 2) := by positivity
    have sub : u - v=a / (((k : ℝ) + 1) * (k + 2)) := by dsimp [u, v]; field_simp; ring
    have pos : 0<u - v := sub ▸ div_pos p D
    refine ⟨pos, ?_, ?_⟩
    · rw [eq_sub_iff_add_eq, eq_div_iff pos.ne', sub]; dsimp [v]; field_simp
    · rw [eq_div_iff pos.ne', sub]; dsimp [u, v]; field_simp
  have dif (s : ℕ) (same : equal s) i (hi : i<N) :
      c i / ((h i : ℝ) + s)=d i / ((H i : ℝ) + s) := by
    rw [← step c h s i,← step d H s i, same _ (by omega), same _ hi.le]
  refine ⟨?_, ?_, ?_⟩
  · intro i _ pos; dsimp [inc]; simp only [step, Nat.cast_one, Nat.cast_ofNat]
    exact recover _ _ pos
  · constructor
    · rintro ⟨one, two⟩ i hi; have a := dif _ one i hi; have b := dif _ two i hi
      norm_num at a b; by_cases z : c i=0
      · rw [z, zero_div] at a
        have zero : d i=0 := (div_eq_zero_iff.mp a.symm).resolve_right (by positivity)
        exact ⟨z.trans zero.symm, by simp [z]⟩
      · have p := lt_of_le_of_ne (costs _ hi).1 (Ne.symm z)
        have q : 0<d i := by
          by_contra bad; have e := le_antisymm (le_of_not_gt bad) (costs _ hi).2
          rw [e, zero_div] at a; exact (div_pos p (by positivity)).ne' a
        obtain ⟨_, h1, c1⟩ := recover (h i) _ p; obtain ⟨_, h2, c2⟩ := recover (H i) _ q
        rw [a, b] at h1 c1
        exact ⟨c1.trans c2.symm, fun _ => by exact_mod_cast h1.trans h2.symm⟩
    · intro lim; have both (s : ℕ) : equal s := by
        intro j hj; apply sum_congr rfl; intro i hi
        obtain ⟨e, hc⟩ := lim i ((mem_range.mp hi).trans_le hj)
        rcases eq_or_lt_of_le (costs i ((mem_range.mp hi).trans_le hj)).1 with z|p
        · rw [← e,← z, zero_div, zero_div]
        · rw [hc p, e]
      exact ⟨both 1, both 2⟩
  · intro m; let C := fun i => c i * ((h i : ℝ) + m + 1) / (h i + 1)
    have nn i (hi : i<N) : 0≤C i :=
      div_nonneg (mul_nonneg (costs _ hi).1 (by positivity)) (by positivity)
    refine ⟨C, nn, fun i hi j hj ij => Nat.add_le_add_right (fleet hi hj ij) m, ?_⟩
    intro j _; apply sum_congr rfl; intro i _; dsimp [C]; push_cast; field_simp

end MathlibExt.GameTheory.PairedRunwayQuotes
