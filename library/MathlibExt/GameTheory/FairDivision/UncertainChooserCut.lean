/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # A cutter's security level against an interval of chooser thresholds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UncertainChooserCut

/-- **Cutter's share on a cut grid.** At cut $k$, the cutter values the left part at
$F(k)$ and the right at $1-F(k)$. A chooser with threshold $j$ takes the right piece for
$k<j$ and the left otherwise, including at equality. The cutter receives the remaining
piece. The uncertainty is a set of possible choices, not a law over chooser preferences.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.1, p. 194, describes cut and choose.
This discrete chooser switch convention is defined here. -/
def share (F : ℕ → ℝ) (k j : ℕ) := if k<j then F k else 1 - F k

/-- **Worst share at one cut.** For a nonempty interval of integer chooser thresholds
$[l,u]$, the cutter gets $F(k)$ throughout if $k<l$, and $1-F(k)$ throughout if $u≤k$.
Between those regions, both orientations are possible and the worst share is the smaller
piece by the cutter's valuation. Some endpoint threshold always realizes the worst payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.1, p. 194, describes the roles of cutter
and chooser. The sharp threshold-uncertainty bound is proved here. -/
theorem at_cut (F : ℕ → ℝ) (l u k : ℕ) (ord : l ≤ u) :
    let v := if k<l then F k else if u ≤ k then 1 - F k else min (F k) (1 - F k)
    IsLeast {y : ℝ | ∃ j, l ≤ j ∧ j ≤ u ∧ share F k j=y} v ∧
      (share F k l=v ∨ share F k u=v) := by
  intro v; have id : v = min (share F k l) (share F k u) := by
    dsimp [v, share]; split_ifs <;> grind
  rw [id]; have pick : share F k l=min (share F k l) (share F k u) ∨
      share F k u=min (share F k l) (share F k u) := by
    rcases le_total (share F k l) (share F k u) with h | h <;> grind
  refine ⟨⟨?_, ?_⟩, pick⟩
  · rcases pick with h | h
    · exact ⟨l, le_rfl, ord, h⟩
    · exact ⟨u, ord, le_rfl, h⟩
  · rintro _ ⟨j, lo, hi, rfl⟩; dsimp [share]; split_ifs <;> grind

/-- **Four candidate cuts suffice.** Use cuts $0,\ldots,n$ and thresholds $1≤l≤u≤n$.
Let the cutter's cumulative value be nondecreasing, and suppose $F(m)≤1/2≤F(m+1)$ with
$m<n$. The highest guaranteed share is attained among: the last entirely left-safe cut
$l-1$, the first entirely right-safe cut $u$, and $m,m+1$ each clipped to $[l,u-1]$ when
that interval is nonempty. If $l=u$, only the two safe cuts are needed. The bound optimizes
the cutter's payoff, not envy of the chooser. It allows atoms and ties in the cutter values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.1, p. 194, states the classical safe share.
The four-candidate robust optimizer is proved here. -/
theorem optimum (F : ℕ → ℝ) (mono : Monotone F) (n l u m : ℕ) (lo : 0 < l) (ord : l ≤ u)
    (cap : u ≤ n) (median : F m ≤ 1 / 2 ∧ 1 / 2 ≤ F (m + 1)) :
    let clip := fun k => min (u - 1) (max l k)
    let C : Finset ℕ := {l - 1, u, clip m, clip (m + 1)}
    let v := fun k => min (share F k l) (share F k u)
    ∃ k ∈ C, k ≤ n ∧ ∀ j ≤ n, v j ≤ v k := by
  intro clip C v
  have left (k) (h : k<l) : v k=F k := by dsimp [v, share]; simp [h, lt_of_lt_of_le h ord]
  have right (k) (h : u ≤ k) : v k=1 - F k := by
    dsimp [v, share]; simp [not_lt.mpr h, not_lt.mpr (ord.trans h)]
  have mid (k) (a : l ≤ k) (b : k<u) : v k=min (F k) (1 - F k) := by
    dsimp [v, share]; simp [not_lt.mpr a, b, min_comm]
  have candidates (j : ℕ) : ∃ k ∈ C, v j ≤ v k := by
    by_cases jl : j<l
    · refine ⟨l - 1, by simp [C], ?_⟩; rw [left j jl, left (l - 1) (by omega)]
      exact mono (by omega)
    by_cases uj : u ≤ j
    · refine ⟨u, by simp [C], ?_⟩; rw [right j uj, right u le_rfl]; linarith [mono uj]
    have a : l ≤ j := by omega
    have b : j < u := by omega
    by_cases jm : j ≤ m
    · let k := clip m
      have jk : j ≤ k := by dsimp [k, clip]; omega
      have km : k ≤ m := by dsimp [k, clip]; omega
      have ku : k < u := by dsimp [k, clip]; omega
      refine ⟨k, by simp [k, C], ?_⟩; rw [mid j a b, mid k (a.trans jk) ku]
      have h := (mono km).trans median.1; grind [mono jk]
    · let k := clip (m + 1)
      have kj : k ≤ j := by dsimp [k, clip]; omega
      have mk : m + 1 ≤ k := by dsimp [k, clip]; omega
      have lk : l ≤ k := by dsimp [k, clip]; omega
      refine ⟨k, by simp [k, C], ?_⟩; rw [mid j a b, mid k lk (lt_of_le_of_lt kj b)]
      have h := median.2.trans (mono mk); grind [mono kj]
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image C v (by exact ⟨l - 1, by simp [C]⟩)
  refine ⟨k, hk, ?_, ?_⟩
  · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hk; dsimp [clip] at hk; omega
  · intro j _; obtain ⟨i, hi, le⟩ := candidates j; exact le.trans (top i hi)

end MathlibExt.GameTheory.UncertainChooserCut
