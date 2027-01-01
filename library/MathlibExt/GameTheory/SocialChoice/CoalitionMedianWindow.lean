/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Reachable medians under coordinated reports -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoalitionMedianWindow

open Finset

/-- **Median test with a reporting bloc.** An odd electorate has $2h+1$ members. Of them
$k≤h$ may report freely, while the remaining $n=2h+1-k$ honest locations are fixed in
nondecreasing order $b_0,\ldots,b_{n-1}$. A real location is the median when at most $h$
reports lie strictly on either side. Counts include ties at the location on neither side.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.4.1, p. 220, describes preference
misreports. This location-reporting bloc model is defined here. -/
def IsMedian (h k : ℕ) (b : ℕ → ℝ) (g : Fin k → ℝ) (x : ℝ) :=
  let H := range (2 * h + 1 - k)
  (H.filter fun j => b j<x).card + (univ.filter fun j => g j<x).card ≤ h ∧
    (H.filter fun j => x<b j).card + (univ.filter fun j => x<g j).card ≤ h

/-- **Exact attainable interval.** When $k≤h$ and $b$ is nondecreasing,
free reports can make $x$ the median of the
$2h+1$ locations precisely when $b_{h-k}≤x≤b_h$, with honest ranks starting at zero.
Every location in this closed interval is attained by setting every bloc report to that
location. Outside it, fixed honest reports alone put more than half of the electorate on
one side. This covers repeated honest locations and a bloc of size zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.4.1, p. 220, concerns reports
of preferences. The exact attainable median interval is proved here. -/
theorem window (h k : ℕ) (hk : k ≤ h) (b : ℕ → ℝ) (order : Monotone b) (x : ℝ) :
    (∃ g, IsMedian h k b g x) ↔ x ∈ Set.Icc (b (h - k)) (b h) := by
  let n := 2 * h + 1 - k
  have nh : h<n := by dsimp [n]; omega
  have len : n - (h - k)=h + 1 := by dsimp [n]; omega
  constructor
  · rintro ⟨g, lo, hi⟩; constructor
    · by_contra! e
      have sub : Ico (h - k) n ⊆ (range n).filter fun i => x<b i := by
        intro i m; obtain ⟨l, r⟩ := mem_Ico.mp m
        exact mem_filter.mpr ⟨mem_range.mpr r, e.trans_le (order l)⟩
      have z := card_le_card sub; rw [Nat.card_Ico, len] at z
      change ((range n).filter fun i => x<b i).card + _ ≤ h at hi; omega
    · by_contra! e
      have sub : range (h + 1) ⊆ (range n).filter fun i => b i<x := by
        intro i m; have l : i ≤ h := by simpa using mem_range.mp m
        exact mem_filter.mpr ⟨mem_range.mpr (l.trans_lt nh), (order l).trans_lt e⟩
      have z := card_le_card sub; rw [card_range] at z
      change ((range n).filter fun i => b i<x).card + _ ≤ h at lo; omega
  · rintro ⟨l, u⟩; refine ⟨fun _ => x, ?_⟩; dsimp [IsMedian]; simp only [lt_self_iff_false,
      filter_false, card_empty, add_zero]; constructor
    · have sub : ((range n).filter fun i => b i<x) ⊆ range h := by
        intro i m; apply mem_range.mpr; by_contra! e
        exact (not_lt_of_ge (u.trans (order e))) (mem_filter.mp m).2
      simpa using card_le_card sub
    · have sub : ((range n).filter fun i => x<b i) ⊆ Ico (h - k + 1) n := by
        intro i m; obtain ⟨v, w⟩ := mem_filter.mp m
        refine mem_Ico.mpr ⟨?_, mem_range.mp v⟩; by_contra! e
        have bad := (order (show i ≤ h - k by omega)).trans l; linarith
      have z := card_le_card sub; rw [Nat.card_Ico] at z
      change ((range n).filter fun i => x<b i).card ≤ h; omega

/-- **Best attainable median for the bloc's total travel cost.** Assume $k=2s+1\le h$, with the
honest reports sorted as above. Suppose the bloc has one central ideal point $M$ and pairs of
other ideal points lying on opposite sides of $M$, where pairs may touch $M$, so $M$ is its
median. The cost is the sum of absolute distances to the chosen location. Projecting $M$ onto the
attainable interval gives the unique attainable cost-minimizing location. This is an aggregate
criterion, not an assertion that every bloc member individually gains. The other members of the
bloc form $s$ pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.4.1, p. 220, introduces reporting
incentives. The bloc objective and projection comparison are proved here. -/
theorem best {I : Type*} [Fintype I] (h : ℕ) (b : ℕ → ℝ) (order : Monotone b)
    (l u : I → ℝ) (M : ℝ) (sides : ∀ i, l i ≤ M ∧ M ≤ u i) :
    let k := 2 * Fintype.card I + 1; let z := max (b (h - k)) (min (b h) M)
    let cost := fun x : ℝ => |x - M|+∑ i, (|x - l i|+|x - u i|)
    k ≤ h → (∃ g, IsMedian h k b g z) ∧ ∀ x, (∃ g, IsMedian h k b g x) →
      cost z+|x - z| ≤ cost x ∧ (cost z=cost x ↔ x=z) := by
  intro k z cost hk
  have bound : b (h - k) ≤ b h := order (Nat.sub_le ..)
  have ok : z ∈ Set.Icc (b (h - k)) (b h) := ⟨le_max_left .., max_le bound (min_le_left ..)⟩
  refine ⟨(window h k hk b order z).2 ok, ?_⟩; intro x hx
  obtain ⟨xl, xu⟩ := (window h k hk b order x).1 hx
  have middle : M ≤ z ∧ z ≤ x ∨ x ≤ z ∧ z ≤ M := by dsimp [z]; grind
  have center : |z - M|+|x - z|=|x - M| := by
    rcases middle with m|m <;> grind [abs_of_nonneg, abs_of_nonpos]
  have pairs (i) : |z - l i|+|z - u i| ≤ |x - l i|+|x - u i| := by
    obtain ⟨low, high⟩ := sides i
    rcases middle with m|m <;> simp only [abs_eq_max_neg] <;> grind
  have total := sum_le_sum (s := univ) fun i _ => pairs i
  have gap : cost z+|x - z| ≤ cost x := by dsimp [cost]; linarith
  exact ⟨gap,⟨fun e => sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith : |x - z| ≤ 0)),
    fun e => by rw [e]⟩⟩

end MathlibExt.GameTheory.CoalitionMedianWindow
