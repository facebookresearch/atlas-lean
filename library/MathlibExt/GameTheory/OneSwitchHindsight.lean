/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Improving the best fixed expert by one hindsight switch -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OneSwitchHindsight

open Finset

/-- **Saved loss by switching between two experts at a cut.** Write $A,B$ for total losses
through the horizon, and $a,b$ for their prefixes before the cut. The two ordered switches
cost $a+B-b$ and $b+A-a$. Compare the cheaper of those paths and the best constant path to
the best constant loss. A switch can be omitted, so saved loss is nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, pp. 317–318, uses the best
fixed action. This single-switch improvement over the book's benchmark is defined here. -/
def saving (A B a b : ℝ) := min A B - min (min A B) (min (a + B - b) (b + A - a))

/-- **Exact excursion formula.** The best saving at a cut is the distance of the prefix
loss gap $a-b$ from the closed interval whose endpoints are zero and $A-B$. Over any finite
nonempty set of cuts its maximum is the larger of the deepest excursion below that interval
and the highest excursion above it, or zero if there is no excursion. Every endpoint gap and
all the prefixes may be real, with no sign restriction on this algebraic identity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, pp. 317–318, defines fixed-action
regret. The prefix extrema and the exact savings for one optional switch are proved here. -/
theorem excursion {K : Type*} (S : Finset K) (A B : ℝ) (a b : K → ℝ) (lo hi : K)
    (ml : lo ∈ S) (mh : hi ∈ S)
    (bounds : ∀ i ∈ S, a lo - b lo ≤ a i - b i ∧ a i - b i ≤ a hi - b hi) :
    let D := A - B; let L := min 0 D; let H := max 0 D
    let M := max 0 (max (L - (a lo - b lo)) ((a hi - b hi) - H))
    IsGreatest ((fun i => saving A B (a i) (b i)) '' (S : Set K)) M := by
  intro D L H M
  have eq (i : K) : saving A B (a i) (b i) = max 0 (max (L - (a i - b i)) ((a i - b i) - H)) := by
    dsimp [saving, L, H, D]; simp only [max_def, min_def]; split_ifs <;> linarith
  have upper (i) (h : i ∈ S) : saving A B (a i) (b i) ≤ M := by
    rw [eq]; apply max_le_max_left; apply max_le_max <;> linarith [(bounds i h).1, (bounds i h).2]
  constructor
  · by_cases which : (a hi - b hi) - H ≤ L - (a lo - b lo)
    · refine ⟨lo, ml, le_antisymm (upper lo ml) ?_⟩
      change M ≤ saving A B (a lo) (b lo); rw [eq]; dsimp only [M]; rw [max_eq_left which]
      apply max_le_max_left; exact le_max_left ..
    · refine ⟨hi, mh, le_antisymm (upper hi mh) ?_⟩
      change M ≤ saving A B (a hi) (b hi); rw [eq]; dsimp only [M]
      rw [max_eq_right (le_of_not_ge which)]
      apply max_le_max_left; exact le_max_right ..
  · rintro _ ⟨i, h, rfl⟩; exact upper i h

/-- **A unit-loss horizon limits the switching advantage.** For two loss streams and a cut
with $k$ rounds before it and $l$ after it, let $a,b∈[0,k]$ and $c,d∈[0,l]$ be the block
totals. One optional switch saves at most $\min(k,l)$ versus the best constant comparator,
so no more than $\lfloor(k+l)/2\rfloor$. The bound $\min(k,l)$ is attained at each cut: use
losses zero and one on the prefix and exchange their roles on the suffix. This includes empty
blocks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definitions 18.3.2 and 18.3.4, pp. 317–318, use
unit-bounded losses and a fixed comparator. The tight one-switch bound is proved here. -/
theorem horizon_bound (k l : ℕ) (a b c d : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) k)
    (hb : b ∈ Set.Icc (0 : ℝ) k) (hc : c ∈ Set.Icc (0 : ℝ) l) (hd : d ∈ Set.Icc (0 : ℝ) l) :
    saving (a + c) (b + d) a b ≤ (min k l : ℕ) ∧ min k l ≤ (k + l) / 2 ∧
      saving (l : ℝ) (k : ℝ) 0 k = (min k l : ℕ) := by
  obtain ⟨ha, hak⟩ := ha; obtain ⟨hb, hbk⟩ := hb; obtain ⟨hc, hcl⟩ := hc; obtain ⟨hd, hdl⟩ := hd
  constructor
  · rw [Nat.cast_min]; unfold saving; simp only [min_def]; split_ifs <;> linarith
  constructor
  · omega
  · rw [Nat.cast_min]; unfold saving; simp only [min_def]; split_ifs <;>
      linarith [Nat.cast_nonneg k (α := ℝ), Nat.cast_nonneg l (α := ℝ)]

end MathlibExt.GameTheory.OneSwitchHindsight
