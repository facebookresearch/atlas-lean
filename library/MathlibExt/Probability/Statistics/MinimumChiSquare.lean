/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modified minimum chi-square equations for independence

Use two blocks of free coordinates. In each, `none` denotes the last category, with mass
one minus the sum of the free coordinates. The same derivative calculation applies to the
column equations by transposing the table. No positivity restriction on a trial parameter
is needed beyond the requirement that all denominators be nonzero.

## References

* [H. Cramér, *Mathematical Methods of Statistics*
  (§30.3, equation (30.3.3), p. 426; §30.5, pp. 442–443)][cramer1946methods].
-/

@[expose] public section

open Finset MetaMathlibExt

namespace ProbabilityTheory.MinimumChiSquare

variable {r s : ℕ}

/-- Complete a block of `r` free marginal coordinates by its residual category. -/
noncomputable def margin (p : Fin r → ℝ) : Option (Fin r) → ℝ
  | none => 1 - ∑ i, p i
  | some i => p i

/-- The completed coordinates sum to one, even for signed parameters. -/
theorem sum_margin (p : Fin r → ℝ) : ∑ i, margin p i = 1 := by
  rw [Fintype.sum_option]
  simp [margin]

/-- The free empirical marginal frequencies of a table, omitting the last row. -/
noncomputable def frequencies (N : Option (Fin r) → Option (Fin s) → ℕ) (k : Fin r) : ℝ :=
  (∑ j, (N (some k) j : ℝ)) / ∑ i, ∑ j, (N i j : ℝ)

/-- At positive sample size the residual frequency too is its row total over the sample size. -/
theorem margin_frequencies (N : Option (Fin r) → Option (Fin s) → ℕ)
    (hn : (∑ i, ∑ j, (N i j : ℝ)) ≠ 0) (i : Option (Fin r)) :
    margin (frequencies N) i = (∑ j, (N i j : ℝ)) / ∑ a, ∑ j, (N a j : ℝ) := by
  cases i with
  | some k => rfl
  | none =>
    rw [margin, sub_eq_iff_eq_add]
    unfold frequencies
    simp only [div_eq_mul_inv, ← sum_mul, ← add_mul]
    rw [← Fintype.sum_option (fun a => ∑ j, (N a j : ℝ)), mul_inv_cancel₀ hn]

/-- The modified minimum chi-square score in free coordinate `k` of the first block.
The product of the two completed margins is the cell probability for nonnegative completed
margins, extended algebraically to signed trials.

Source: [H. Cramér, *Mathematical Methods of Statistics*
(§30.3, equation (30.3.3), p. 426; §30.5, pp. 442–443)][cramer1946methods]. -/
noncomputable def marginScore (N : Option (Fin r) → Option (Fin s) → ℕ)
    (p : Fin r → ℝ) (q : Fin s → ℝ) (k : Fin r) : ℝ :=
  let n := ∑ i, ∑ j, (N i j : ℝ)
  ∑ i, ∑ j, ((N i j : ℝ) - n * (margin p i * margin q j)) / (margin p i * margin q j) *
    partialDeriv (fun x => margin x i * margin q j) k p

private theorem partial_cell (p : Fin r → ℝ) (b : ℝ) (k : Fin r) (i : Option (Fin r)) :
    partialDeriv (fun x => margin x i * b) k p =
      match i with
      | none => -b
      | some l => if l = k then b else 0 := by
  rw [partialDeriv_spec]
  cases i with
  | none =>
    have h : (fun t : ℝ => margin (p + t • Pi.single k (1 : ℝ)) none * b) =
        fun t => (1 - ((∑ l, p l) + t)) * b := by
      funext t
      simp [margin, Pi.single_apply, sum_add_distrib]
    rw [h]
    simp
  | some l =>
    by_cases hl : l = k
    · subst l
      simp [margin]
    · simp [margin, hl]

private theorem column_contribution (a : Option (Fin r) → ℕ) (p : Fin r → ℝ) (b n : ℝ)
    (hp : ∀ i, margin p i ≠ 0) (hb : b ≠ 0) (k : Fin r) :
    (∑ i, ((a i : ℝ) - n * (margin p i * b)) / (margin p i * b) *
      partialDeriv (fun x => margin x i * b) k p) =
      (a (some k) : ℝ) / margin p (some k) - (a none : ℝ) / margin p none := by
  rw [Fintype.sum_option]
  simp only [partial_cell, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h₀ := hp none
  have hk := hp (some k)
  field_simp
  ring

/-- Each first-block score is a sum of differences against the last row. Apply the same
identity to `Function.swap N` with `q, p` for the column equations. All marginal coordinates
must be nonzero, but need not be positive.

Source: [H. Cramér, *Mathematical Methods of Statistics*
(§30.5, pp. 442–443)][cramer1946methods]. -/
theorem marginScore_eq (N : Option (Fin r) → Option (Fin s) → ℕ)
    (p : Fin r → ℝ) (q : Fin s → ℝ) (hp : ∀ i, margin p i ≠ 0) (hq : ∀ j, margin q j ≠ 0)
    (k : Fin r) : marginScore N p q k =
      ∑ j, ((N (some k) j : ℝ) / margin p (some k) - (N none j : ℝ) / margin p none) := by
  unfold marginScore
  dsimp only
  rw [sum_comm]
  exact sum_congr rfl fun j _ => column_contribution (fun i => N i j) p _ _ hp (hq j) k

private theorem ratios_eq_iff (a : Option (Fin r) → ℝ) (p : Fin r → ℝ)
    (hp : ∀ i, margin p i ≠ 0) (ha : (∑ i, a i) ≠ 0) :
    (∀ k, a (some k) / margin p (some k) = a none / margin p none) ↔
      ∀ i, margin p i = a i / ∑ l, a l := by
  constructor
  · intro h
    have he (i) : a i = a none / margin p none * margin p i := by
      apply (div_eq_iff (hp i)).mp
      cases i with
      | none => rfl
      | some k => exact h k
    have hc : ∑ i, a i = a none / margin p none := by
      calc
        _ = ∑ i, a none / margin p none * margin p i := sum_congr rfl fun i _ => he i
        _ = _ := by rw [← mul_sum, sum_margin, mul_one]
    intro i
    rw [eq_div_iff ha, hc, mul_comm]
    exact (he i).symm
  · intro h k
    have he (i) : a i / margin p i = ∑ l, a l := by
      rw [div_eq_iff (hp i), mul_comm]
      exact ((eq_div_iff ha).mp (h i)).symm
    rw [he, he]

private theorem solve_block (N : Option (Fin r) → Option (Fin s) → ℕ)
    (p : Fin r → ℝ) (q : Fin s → ℝ) (hp : ∀ i, margin p i ≠ 0) (hq : ∀ j, margin q j ≠ 0)
    (hn : (∑ i, ∑ j, (N i j : ℝ)) ≠ 0) :
    (∀ k, marginScore N p q k = 0) ↔ p = frequencies N := by
  simp only [marginScore_eq N p q hp hq, sum_sub_distrib, sub_eq_zero, div_eq_mul_inv,
    ← sum_mul]
  simp only [← div_eq_mul_inv]
  rw [ratios_eq_iff (fun i => ∑ j, (N i j : ℝ)) p hp hn]
  constructor
  · exact fun h => funext fun k => h (some k)
  · rintro rfl
    exact margin_frequencies N hn

/-- Both blocks of the modified minimum chi-square equations, on their domain of definition.
In the second block, transposition exchanges the roles of the independent margins. -/
def Solves (N : Option (Fin r) → Option (Fin s) → ℕ) (p : Fin r → ℝ) (q : Fin s → ℝ) : Prop :=
  (∀ i, margin p i ≠ 0) ∧ (∀ j, margin q j ≠ 0) ∧
    (∀ k, marginScore N p q k = 0) ∧ (∀ l, marginScore (Function.swap N) q p l = 0)

/-- **Margin frequencies solve the modified minimum chi-square equations of independence.**
For a table with `r + 1` rows and `s + 1` columns and positive row and column totals, the
observed marginal frequencies solve the equations. We derive uniqueness here even among
signed trial margins with no zero coordinate. The final coordinates are recovered by
`margin_frequencies`.

Source: [H. Cramér, *Mathematical Methods of Statistics*
(§30.3, equation (30.3.3), p. 426; §30.5, pp. 442–443)][cramer1946methods]. -/
theorem solves_iff (N : Option (Fin r) → Option (Fin s) → ℕ)
    (hr : ∀ i, 0 < ∑ j, (N i j : ℝ)) (hc : ∀ j, 0 < ∑ i, (N i j : ℝ))
    (p : Fin r → ℝ) (q : Fin s → ℝ) :
    Solves N p q ↔ p = frequencies N ∧ q = frequencies (Function.swap N) := by
  have hn := (sum_pos (fun i _ => hr i) univ_nonempty).ne'
  have hm := (sum_pos (fun j _ => hc j) univ_nonempty).ne'
  constructor
  · rintro ⟨hp, hq, h₁, h₂⟩
    exact ⟨(solve_block N p q hp hq hn).mp h₁,
      (solve_block (Function.swap N) q p hq hp hm).mp h₂⟩
  · rintro ⟨rfl, rfl⟩
    have hp (i) : margin (frequencies N) i ≠ 0 := by
      rw [margin_frequencies N hn]
      exact div_ne_zero (hr i).ne' hn
    have hq (j) : margin (frequencies (Function.swap N)) j ≠ 0 := by
      rw [margin_frequencies _ hm]
      exact div_ne_zero (hc j).ne' hm
    exact ⟨hp, hq, (solve_block N _ _ hp hq hn).mpr rfl,
      (solve_block (Function.swap N) _ _ hq hp hm).mpr rfl⟩

end ProbabilityTheory.MinimumChiSquare
