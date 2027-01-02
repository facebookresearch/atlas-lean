/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Security loss from discretizing a betting game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BettingGrid

/-- **Expected payoff in the betting game.** Row plays its first action with probability $x$ and
column plays its first action with probability $y$, independently. The rows of the payment matrix
are $(0,2)$ and $(5,1)$, and the value is $2x(1-y) + (1-x)(5y + (1-y)) = 1 + x + 4y - 6xy$, for
all real $x$ and $y$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.a, p. 36, gives the four entries;
the expected-payoff polynomial is defined here. -/
def payoff (x y : ℝ) := x * (2 * (1 - y)) + (1 - x) * (5 * y + (1 - y))

private def lower (x : ℝ) := min (5 - 5 * x) (1 + x)
private def upper (y : ℝ) := max (2 - 2 * y) (1 + 4 * y)

private theorem row_min (x : ℝ) : IsLeast {v : ℝ | ∃ y ∈ Set.Icc (0 : ℝ) 1, payoff x y = v}
    (lower x) := by
  have e (y : ℝ) : payoff x y = y * (5 - 5 * x) + (1 - y) * (1 + x) := by unfold payoff; ring
  constructor
  · rcases le_total (5 - 5 * x) (1 + x) with h | h
    · exact ⟨1, by constructor <;> norm_num, by simp [lower, e, min_eq_left h]⟩
    · exact ⟨0, by constructor <;> norm_num, by simp [lower, e, min_eq_right h]⟩
  · rintro _ ⟨y, hy, rfl⟩; rw [e]; have a := min_le_left (5 - 5 * x) (1 + x)
    have b := min_le_right (5 - 5 * x) (1 + x); unfold lower
    nlinarith only [mul_le_mul_of_nonneg_left a hy.1,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hy.2)]

private theorem col_max (y : ℝ) : IsGreatest {v : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, payoff x y = v}
    (upper y) := by
  have e (x : ℝ) : payoff x y = x * (2 - 2 * y) + (1 - x) * (1 + 4 * y) := by unfold payoff; ring
  constructor
  · rcases le_total (2 - 2 * y) (1 + 4 * y) with h | h
    · exact ⟨0, by constructor <;> norm_num, by simp [upper, e, max_eq_right h]⟩
    · exact ⟨1, by constructor <;> norm_num, by simp [upper, e, max_eq_left h]⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [e]; have a := le_max_left (2 - 2 * y) (1 + 4 * y)
    have b := le_max_right (2 - 2 * y) (1 + 4 * y); unfold upper
    nlinarith only [mul_le_mul_of_nonneg_left a hx.1,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx.2)]

/-- **All approximate security strategies.** For a row probability $x$ and a column probability
$y$ in $[0,1]$, the guarantee shortfall and payment excess above the value $5/3$ have different
slopes on either side of the optimal probabilities. Against every opposing lottery, row is
within $ε$ precisely on $[2/3-ε,2/3+ε/5]$, and column on $[1/6-ε/2,1/6+ε/4]$, intersected
with the unit interval. In particular zero tolerance gives unique optimal play on either side.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.a, p. 36, and Appendix D, pp. 348–349,
Figure D.1, give the worst-case lines, optimizing probabilities and value. The exact tolerance
intervals for arbitrary opposing mixtures are proved here. -/
theorem tolerance (x y ε : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ q ∈ Set.Icc (0 : ℝ) 1, 5 / 3 - ε ≤ payoff x q) ↔
      x ∈ Set.Icc (max 0 (2 / 3 - ε)) (min 1 (2 / 3 + ε / 5))) ∧
    ((∀ p ∈ Set.Icc (0 : ℝ) 1, payoff p y ≤ 5 / 3 + ε) ↔
      y ∈ Set.Icc (max 0 (1 / 6 - ε / 2)) (min 1 (1 / 6 + ε / 4))) := by
  have ⟨⟨q, hq, eq⟩, rq⟩ := row_min x
  have ⟨⟨p, hp, ep⟩, cq⟩ := col_max y
  constructor
  · constructor
    · intro h; have a := h q hq; rw [eq] at a; obtain ⟨a, b⟩ := le_min_iff.mp a
      exact ⟨max_le hx.1 (by linarith), le_min hx.2 (by linarith)⟩
    · intro h z hz; obtain ⟨a, b⟩ := h; rw [max_le_iff] at a; rw [le_min_iff] at b
      exact (le_min (by linarith [b.2]) (by linarith [a.2]) : _ ≤ lower x).trans (rq ⟨z, hz, rfl⟩)
  · constructor
    · intro h; have a := h p hp; rw [ep] at a; obtain ⟨a, b⟩ := max_le_iff.mp a
      exact ⟨max_le hy.1 (by linarith), le_min hy.2 (by linarith)⟩
    · intro h z hz; obtain ⟨a, b⟩ := h; rw [max_le_iff] at a; rw [le_min_iff] at b
      exact (cq ⟨z, hz, rfl⟩).trans (max_le (by linarith [a.2]) (by linarith [b.2]) : upper y ≤ _)

/-- **Sharp row security on a uniform probability grid.** If $N≥1$ and the row
player must choose a probability $k/N$, $0≤k≤N$, while column is unrestricted, there is a
unique best numerator: round $2N/3$ down, even when the higher integer is closer. The exact
value lost is the remainder of $2N$ modulo three divided by $3N$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Appendix D, pp. 348–349, solves Exercise 2.a for
unrestricted lotteries. The grid optimum, unique numerator and exact loss are proved here. -/
theorem grid_security (N : ℕ) (hn : 0 < N) :
    let j := 2 * N / 3
    let v := 5 / 3 - ((2 * N % 3 : ℕ) : ℝ) / (3 * N)
    j ≤ N ∧ IsGreatest {t : ℝ | ∃ k : ℕ, k ≤ N ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
      t ≤ payoff (k / N) q} v ∧
    ∀ k : ℕ, k ≤ N → ((∀ q ∈ Set.Icc (0 : ℝ) 1, v ≤ payoff (k / N) q) ↔ k = j) := by
  intro j v
  have npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have jN : j ≤ N := by dsimp [j]; omega
  have divrem : 3 * (j : ℝ) + ((2 * N % 3 : ℕ) : ℝ) = 2 * N := by
    exact_mod_cast (by dsimp [j]; omega : 3 * j + 2 * N % 3 = 2 * N)
  have rem : (((2 * N % 3 : ℕ) : ℝ)) ≤ 2 := by exact_mod_cast (by omega : 2 * N % 3 ≤ 2)
  have jr : (j : ℝ) / N ≤ 2 / 3 := by
    apply (div_le_iff₀ npos).2
    linarith [show (0 : ℝ) ≤ ((2 * N % 3 : ℕ) : ℝ) by positivity]
  have eq : v = 1 + (j : ℝ) / N := by dsimp [v]; field_simp; linarith
  have opt : lower ((j : ℝ) / N) = v := by rw [eq, lower, min_eq_right (by linarith)]
  have other (k : ℕ) (hk : k ≠ j) : lower ((k : ℝ) / N) < v := by
    rcases lt_or_gt_of_ne hk with h | h
    · apply lt_of_le_of_lt (min_le_right ..); rw [eq]; gcongr
    · apply lt_of_le_of_lt (min_le_left ..); rw [eq]; field_simp
      have gap : (j : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
      linarith
  have cert : ∀ q ∈ Set.Icc (0 : ℝ) 1, v ≤ payoff (j / N) q :=
    fun q hq => opt ▸ (row_min _).2 ⟨q, hq, rfl⟩
  refine ⟨jN,⟨⟨j, jN, cert⟩, ?_⟩, ?_⟩
  · rintro t ⟨k, _, h⟩; obtain ⟨q, hq, e⟩ := (row_min ((k : ℝ) / N)).1
    have ht := h q hq; rw [e] at ht; by_cases same : k = j
    · simpa [same, opt] using ht
    · exact ht.trans (other k same).le
  · intro k _; constructor
    · intro h; by_contra neq; obtain ⟨q, hq, e⟩ := (row_min ((k : ℝ) / N)).1
      have := h q hq; rw [e] at this; exact (other k neq).not_ge this
    · rintro rfl; exact cert

end MathlibExt.GameTheory.BettingGrid
