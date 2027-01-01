/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Transient growth of powers of a two-dimensional Jordan block

For a positive diagonal entry below one, the powers tend to zero, but their maximum absolute
row sum initially grows. The first peak and all ties can be found from a single threshold.
-/

public section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Operator
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace JordanTransientPeak

private theorem pow_entries (r : ℝ) (n : ℕ) : (jordanBlock 2 r) ^ (n+1) =
    !![r^(n+1), (n+1 : ℝ)*r^n; 0, r^(n+1)] := by
  have base : jordanBlock 2 r = !![r, 1; 0, r] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock_apply]
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, base]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring

private theorem row_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) ℝ)‖ = a+b := by
  rw [Matrix.linfty_opNorm_def]
  simp [Finset.univ_fin2, Finset.sup_insert, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Exact power norms and decay of a stable Jordan block.**
For $0<r<1$, let $J$ be the two-by-two Jordan block with diagonal $r$ and superdiagonal $1$.
For every integer $n\ge0$, its induced infinity operator norm satisfies
$\|J^n\|_\infty=(r+n)r^n/r$. The powers converge to the zero matrix in this norm.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.18(a–c), p. 34, asks for spectral radius bounds and a necessary condition for power decay.
The exact norm profile of this particular stable family is derived here. -/
theorem norm_profile {r : ℝ} (hr : 0 < r) (h₁ : r < 1) :
    (∀ n : ℕ, ‖jordanBlock 2 r ^ n‖ = (r+n) * r^n / r) ∧
      Tendsto (fun n : ℕ => jordanBlock 2 r ^ n) atTop (𝓝 0) := by
  have he (n : ℕ) : ‖jordanBlock 2 r ^ n‖ = (r+n) * r^n / r := by
    cases n with
    | zero => simp [hr.ne']
    | succ n =>
      rw [pow_entries, row_norm (by positivity) (by positivity), Nat.cast_succ, pow_succ]
      field_simp
  refine ⟨he, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h₁
  have hm := tendsto_self_mul_const_pow_of_abs_lt_one (r := r) (by rwa [abs_of_pos hr])
  have H := (((hg.const_mul r).add hm).div_const r)
  simpa only [he, add_mul, mul_zero, add_zero, zero_div] using H

/-- **All maximizing exponents for the infinity norm of a stable Jordan block.**
For the two-by-two Jordan block $J$ with diagonal $0<r<1$ and superdiagonal $1$, write
$c=r^2/(1-r)$. The induced infinity operator norm $\|J^k\|_\infty$ is maximal among all
nonnegative integer powers exactly when $c\le k\le c+1$. Thus the first maximizer is the
ceiling of $c$; there are two consecutive maximizers if $c$ is an integer.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.18, p. 34, concerns spectral radius bounds for matrix powers. The peak location and the
tie criterion for this Jordan family are derived here. -/
theorem peak_iff {r : ℝ} (hr : 0 < r) (h₁ : r < 1) (k : ℕ) :
    (∀ n : ℕ, ‖jordanBlock 2 r ^ n‖ ≤ ‖jordanBlock 2 r ^ k‖) ↔
      r^2/(1-r) ≤ k ∧ (k : ℝ) ≤ r^2/(1-r) + 1 := by
  let f (n : ℕ) := ‖jordanBlock 2 r ^ n‖
  let c := r^2/(1-r)
  have hp : 0 < 1-r := sub_pos.mpr h₁
  have delta (n : ℕ) : f (n+1) - f n = (r^n/r*(1-r)) * (c-n) := by
    simp only [f, (norm_profile hr h₁).1, Nat.cast_succ, pow_succ, c]
    field_simp; ring
  have up (n : ℕ) : f n ≤ f (n+1) ↔ (n : ℝ) ≤ c := by
    rw [← sub_nonneg, delta, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  have down (n : ℕ) : f (n+1) ≤ f n ↔ c ≤ n := by
    have hd := delta n
    have hpos : 0 < r^n/r*(1-r) := by positivity
    constructor
    · intro h; by_contra! hn; linarith [mul_pos hpos (sub_pos.mpr hn)]
    · intro h; linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)]
  change (∀ n, f n ≤ f k) ↔ c ≤ k ∧ (k : ℝ) ≤ c+1
  constructor
  · intro hx; refine ⟨(down k).mp (hx (k+1)), ?_⟩
    cases k with
    | zero => rw [Nat.cast_zero]; dsimp only [c]; positivity
    | succ k => have H := (up k).mp (hx k); push_cast; linarith
  · rintro ⟨hlo, hhi⟩ n
    rcases le_total n k with h | h
    · clear hlo
      induction k, h using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        have hk : (k : ℝ) ≤ c := by push_cast at hhi; linarith
        exact (ih (by linarith)).trans ((up k).mpr hk)
    · induction n, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ((down j).mpr (hlo.trans (by exact_mod_cast hj))).trans ih

/-- **Unbounded transient amplification within a family of decaying two-by-two matrices.**
For every real bound $B$ there are $0<r<1$ and a positive integer $n$ such that the Jordan
block $J$ with diagonal $r$ and superdiagonal $1$ satisfies $\|J^n\|_\infty>B$, although
$\|J\|_\infty<2$ and its powers tend to zero. All norms here are induced by the vector
infinity norm.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.18(c), p. 34, asks what power decay implies about the spectral radius. Unbounded transient
amplification across this fixed-size family is derived here. -/
theorem unbounded_transient (B : ℝ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ‖jordanBlock 2 r‖ < 2 ∧ Tendsto (fun n : ℕ => jordanBlock 2 r ^ n) atTop (𝓝 0) ∧
    ∃ n : ℕ, 0 < n ∧ B < ‖jordanBlock 2 r ^ n‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
  have hf : ContinuousAt (fun r : ℝ => (r+n) * r^n / r) 1 := by fun_prop (disch := norm_num)
  have ht := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hp : B < (1+(n : ℝ)) * (1 : ℝ)^n / 1 := by
    simp only [one_pow, mul_one, div_one]; linarith [le_max_left B 0]
  have hl : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have hz : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hlt, hpos, hb⟩ := (hl.and (hz.and (ht.eventually (lt_mem_nhds hp)))).exists
  obtain ⟨h, hlim⟩ := norm_profile hpos (show r < 1 from hlt)
  refine ⟨r, hpos, hlt, ?_, hlim, n, ?_, by rwa [h]⟩
  · have H := h 1; simp only [pow_one, Nat.cast_one, mul_div_cancel_right₀ _ hpos.ne'] at H
    linarith [show r < 1 from hlt]
  · exact_mod_cast (le_max_right B 0).trans_lt hn

end JordanTransientPeak
