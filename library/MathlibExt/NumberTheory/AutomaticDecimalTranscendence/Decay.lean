/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Real evaluation of the auxiliary series

Keep the evaluated values with the formal series. The Cauchy product preserves these pairs,
so the auxiliary vector can be formed without evaluating arbitrary Laurent series.
-/

open scoped PowerSeries

namespace AutomaticDecimalTranscendence

variable {K : Type} [Field K] [Algebra K ℝ]

/-- The real terms of a formal power series at `x` for the given embedding of `K` in `ℝ`. -/
@[expose] public noncomputable def terms (F : K⟦X⟧) (x : ℝ) (n : ℕ) : ℝ :=
  algebraMap K ℝ (PowerSeries.coeff n F) * x ^ n

private theorem hasSum_mul {F G : K⟦X⟧} {x a b : ℝ} (hf : HasSum (terms F x) a)
    (hg : HasSum (terms G x) b) : HasSum (terms (F * G) x) (a * b) := by
  have hF : Summable fun n => ‖terms F x n‖ := by
    simpa only [Real.norm_eq_abs] using hf.summable.abs
  have hG : Summable fun n => ‖terms G x n‖ := by
    simpa only [Real.norm_eq_abs] using hg.summable.abs
  rw [← hf.tsum_eq, ← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).of_norm.hasSum.congr_fun
  intro n
  rw [terms, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul, ← Finset.mem_antidiagonal.mp hij, pow_add, terms, terms]
  ring

private theorem hasSum_add {F G : K⟦X⟧} {x a b : ℝ} (hf : HasSum (terms F x) a)
    (hg : HasSum (terms G x) b) : HasSum (terms (F + G) x) (a + b) := by
  exact (hf.add hg).congr_fun fun n => by simp only [terms, map_add, add_mul]

private theorem hasSum_const (a : K) (x : ℝ) :
    HasSum (terms (PowerSeries.C a) x) (algebraMap K ℝ a) := by
  apply (hasSum_ite_eq 0 (algebraMap K ℝ a)).congr_fun
  intro n
  by_cases hn : n = 0 <;> simp [terms, PowerSeries.coeff_C, hn]

/-- Pairs of a power series over `K` summable at `1 / 2` in the given real embedding and a
sequence of real values given by summing that series at each point `z n`. -/
public noncomputable def seriesPairs (K : Type) [Field K] [Algebra K ℝ] (z : ℕ → ℝ) :
    Subalgebra K (K⟦X⟧ × (ℕ → ℝ)) where
  carrier := {v | Summable (terms v.1 (1 / 2)) ∧ ∀ n, HasSum (terms v.1 (z n)) (v.2 n)}
  add_mem' := fun hf hg => ⟨(hasSum_add hf.1.hasSum hg.1.hasSum).summable,
    fun n => hasSum_add (hf.2 n) (hg.2 n)⟩
  mul_mem' := fun hf hg => ⟨(hasSum_mul hf.1.hasSum hg.1.hasSum).summable,
    fun n => hasSum_mul (hf.2 n) (hg.2 n)⟩
  algebraMap_mem' := fun a => ⟨(hasSum_const a _).summable, fun n => hasSum_const a (z n)⟩

/-- Membership of a pair means summability at `1 / 2` and the stated real sums at every `z n`. -/
public theorem mem_seriesPairs {z : ℕ → ℝ} {f : K⟦X⟧ × (ℕ → ℝ)} :
    f ∈ seriesPairs K z ↔ Summable (terms f.1 (1 / 2)) ∧ ∀ n, HasSum (terms f.1 (z n)) (f.2 n) := by
  rfl

/-- The formal indeterminate together with the sequence of evaluation points belongs to
`seriesPairs K z` for every sequence `z`. -/
public theorem indeterminate_mem (K : Type) [Field K] [Algebra K ℝ] (z : ℕ → ℝ) :
    (PowerSeries.X, z) ∈ seriesPairs K z := by
  have hx (x : ℝ) : HasSum (terms (PowerSeries.X : K⟦X⟧) x) x := by
    apply (hasSum_ite_eq 1 x).congr_fun
    intro n
    by_cases hn : n = 1 <;> simp [terms, PowerSeries.coeff_X, hn]
  exact mem_seriesPairs.mpr ⟨(hx _).summable, fun n => hx (z n)⟩

private theorem series_bound {F : K⟦X⟧} (N : ℕ) (h : ∀ k < N, PowerSeries.coeff k F = 0)
    (x : ℝ) (hx : 0 ≤ x) (h' : x ≤ 1 / 2) (n : ℕ) :
    |terms F x n| ≤ (2 * x) ^ N * |terms F (1 / 2) n| := by
  rcases lt_or_ge n N with hn | hn
  · simp [terms, h n hn]
  have he : terms F x n = (2 * x) ^ n * terms F (1 / 2) n := by
    unfold terms
    rw [mul_left_comm, ← mul_pow, show 2 * x * (1 / 2) = x by ring]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * x) ^ n)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by linarith) hn) (abs_nonneg _)

/-- For a sequence `z` in `[0, 1/2]` and a pair in `seriesPairs K z`, if the formal series
has zero coefficients below `N`, there exists a nonnegative constant `C` such that the absolute
value of the real sum at every `z n` is at most `C * z n ^ N`. -/
public theorem decay {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n ∧ z n ≤ 1 / 2) (f : seriesPairs K z)
    (N : ℕ) (h : ∀ k < N, PowerSeries.coeff k f.val.1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f.val.2 n| ≤ C * z n ^ N := by
  let B := ∑' i, |terms f.val.1 (1 / 2) i|
  have hB : 0 ≤ B := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨2 ^ N * B, by positivity, fun n => ?_⟩
  have he := f.property.2 n
  have hs := f.property.1.abs
  rw [← he.tsum_eq]
  calc
    _ ≤ ∑' i, |terms f.val.1 (z n) i| := by
      simp only [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using he.summable.abs)
    _ ≤ ∑' i, (2 * z n) ^ N * |terms f.val.1 (1 / 2) i| :=
      he.summable.abs.tsum_le_tsum (series_bound N h _ (hz n).1 (hz n).2) (hs.mul_left _)
    _ = (2 * z n) ^ N * B := hs.tsum_mul_left _
    _ = _ := by rw [mul_pow]; ring

end AutomaticDecimalTranscendence
