/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Debt voting and inefficient liquidation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DebtVoteLiquidation
open Finset

/-- **Investor receipt at a realized firm value.** At firm value $x$, senior debt of face $f$
receives $\min(f, x)$ and equity receives the rest, $x - \min(f, x)$. An investor holding
fraction $d$ of the debt and fraction $e$ of the equity receives
$d \min(f, x) + e\,(x - \min(f, x))$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes voting by
shares. The cash flows and two security classes are specified here. -/
def receipt (f d e x : ℝ) := d * min f x + e * (x - min f x)

/-- **One quarter is the sharp safe debt fraction of the franchise.** A firm has senior debt of
face $f \in [0, 2]$ and equity. Liquidation realizes firm value $1$; continuation realizes $0$
or $4$ with equal chances. At firm value $x$, an investor holding fractions $d$ of the debt
and $e$ of the equity receives $d \min(f, x) + e\,(x - \min(f, x))$, and it strictly prefers
liquidation when its receipt at $x = 1$ exceeds the average of its receipts at $x = 0$ and
$x = 4$. Debt carries voting weight $v \in [0, 1/2]$ and equity $1 - v$, so an investor's
weight is $v d + (1 - v) e$. Call $f$ bad for $n$ investors when some nonnegative holdings
$(d_i, e_i)_{i < n}$ with $\sum_i d_i = \sum_i e_i = 1$ admit a set of investors of total
weight greater than $1/2$, each of whom strictly prefers liquidation. Then, for every
$f \in [0, 2]$, $f$ is bad for some $n$ exactly when $2 - 4v < f < 4v$, and exactly when it
is bad for two investors. Some $f \in [0, 2]$ is bad for some $n$ exactly when $v > 1/4$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, gives a weighted-vote
setting. The liquidation window and its two-investor realizations are derived here. -/
theorem control (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let bad := fun (n : ℕ) (f : ℝ) => ∃ d e : Fin n → ℝ, (∀ i, 0≤d i ∧ 0≤e i) ∧
      (∑ i, d i)=1 ∧ (∑ i, e i)=1 ∧ ∃ S : Finset (Fin n),
        (∀ i ∈ S, (receipt f (d i) (e i) 0 + receipt f (d i) (e i) 4) / 2<receipt f (d i) (e i) 1) ∧
        1 / 2<∑ i ∈ S, (v * d i + (1 - v) * e i)
    (∀ f ∈ Set.Icc (0 : ℝ) 2, ((∃ n, bad n f) ↔ 2 - 4 * v<f ∧ f<4 * v) ∧
      ((∃ n, bad n f) ↔ bad 2 f)) ∧ ((∃ f ∈ Set.Icc (0 : ℝ) 2,∃ n, bad n f) ↔ 1 / 4<v) := by
  intro bad; have vp := hv.1; have vu := hv.2; have wp : 0<1 - v := by linarith
  have window f (hf : f ∈ Set.Icc (0 : ℝ) 2) :
      ((∃ n, bad n f) → 2 - 4 * v<f ∧ f<4 * v) ∧ ((2 - 4 * v<f ∧ f<4 * v) → bad 2 f) := by
    let g := min f (2 - f) / 2
    have fn := hf.1; have fu := hf.2
    have gn : 0≤g := by dsimp [g]; simp only [min_def]; split_ifs <;> linarith
    have gp : 0<1 + g := by linarith
    have vote d e : (receipt f d e 0 + receipt f d e 4) / 2<receipt f d e 1 ↔
        (1 + g) * e<g * d := by
      dsimp [receipt, g]; rw [min_eq_right fn, min_eq_left (by linarith : f≤4)]
      by_cases lo : f≤1
      · rw [min_eq_left lo, min_eq_left (by linarith)]
        constructor <;> intro h <;> nlinarith only [h]
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        constructor <;> intro h <;> nlinarith only [h]
    have test : 1 - 2 * v<g ↔ 2 - 4 * v<f ∧ f<4 * v := by
      dsimp [g]; rw [lt_div_iff₀ (by norm_num), lt_min_iff]; constructor <;> grind
    constructor
    · rintro ⟨n, d, e, ok, sd, _, S, h, win⟩; apply test.mp
      have hsum := sum_le_sum fun i (hi : i ∈ S) => ((vote _ _).1 (h i hi)).le
      rw [← mul_sum,← mul_sum] at hsum
      rw [sum_add_distrib,← mul_sum,← mul_sum] at win
      have cap : (∑ i ∈ S, d i)≤1 := by
        rw [← sd]; exact sum_le_univ_sum_of_nonneg fun i => (ok i).1
      nlinarith only [mul_lt_mul_of_pos_left win gp, mul_le_mul_of_nonneg_left hsum wp.le,
        mul_le_mul_of_nonneg_left cap (add_nonneg vp gn)]
    · intro inWindow; have hi := test.mpr inWindow
      let l := (1 / 2 - v) / (1 - v); let u := g / (1 + g); let z := (l + u) / 2
      have lu : l<u := (div_lt_div_iff₀ wp gp).2 (by nlinarith only [hi])
      have ln : 0≤l := div_nonneg (by linarith) wp.le
      have uu : u<1 := (div_lt_one gp).2 (by linarith)
      have zl : l<z := by dsimp [z]; linarith
      have zu : z<u := by dsimp [z]; linarith
      refine ⟨![1, 0],![z, 1 - z], ?_, by norm_num [Fin.sum_univ_two], ?_,{0}, ?_, ?_⟩
      · intro i; fin_cases i <;> dsimp <;> constructor <;> linarith
      · simp [Fin.sum_univ_two]
      · intro i ix; simp only [mem_singleton] at ix; subst i; apply (vote _ _).2
        dsimp; nlinarith only [(lt_div_iff₀ gp).1 zu]
      · simp; nlinarith only [(div_lt_iff₀ wp).1 zl]
  refine ⟨?_, ?_⟩
  · intro f hf; obtain ⟨l, h⟩ := window f hf
    exact ⟨⟨l, fun p => ⟨2, h p⟩⟩, fun p => h (l p), fun p => ⟨2, p⟩⟩
  · constructor
    · rintro ⟨f, hf, n, hit⟩; obtain ⟨a, b⟩ := (window _ hf).1 ⟨n, hit⟩; linarith
    · intro hi; exact ⟨1, by constructor <;> norm_num, 2, (window 1 (by constructor <;> norm_num)).2
        ⟨by linarith, by linarith⟩⟩

end MathlibExt.GameTheory.DebtVoteLiquidation
