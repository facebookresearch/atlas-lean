/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor

/-!
# Orthogonality of martingale increments

For a real martingale `N` with square-integrable values on a finite measure space and bounded
weights `w k` known at the grid times `u k`, the increments `w k (N (u (k + 1)) - N (u k))` are
orthogonal in `L²`, and
`E[(∑_{k < n} w k ΔN_k)²] ≤ C² E[(N (u n) - N (u 0))²] ≤ C² E[N (u n)²]`
(`integral_sum_weight_increment_sq_le`, `integral_increment_sq_le`).

As `N s` is the conditional expectation of `N t` for `s ≤ t`, the orthogonality of `N t - N s` to
the past and the bound `integral_increment_sq_le` are corollaries of
`MeasureTheory.integral_sub_condExp_mul_eq_zero` and `MeasureTheory.integral_sq_sub_condExp_le` in
`MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor`. For discrete time, the
orthogonality of the increments is in `MathlibExt.Probability.MartingaleOrthogonality`. The proof of
`integral_sum_sq_eq_of_orthogonal` closely follows the private lemma `orthogonal_sum_bound` of
`MathlibExt.Probability.BrownianQuadraticVariation`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}

/-- On a finite measure space, a square-integrable `F s`-measurable factor is orthogonal to a later
increment of a square-integrable martingale. -/
private theorem integral_mul_increment_eq_zero (hN : Martingale N F P) (hN2 : ∀ s, MemLp (N s) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) {X : Ω → ℝ} (hXm : StronglyMeasurable[F s] X)
    (hX2 : MemLp X 2 P) :
    ∫ ω, X ω * (N t ω - N s ω) ∂P = 0 := by
  refine (integral_congr_ae ?_).trans
    (integral_sub_condExp_mul_eq_zero (F.le s) (hN2 t) hX2 hXm)
  filter_upwards [hN.condExp_ae_eq hst] with ω hω
  rw [hω, mul_comm]

omit [IsFiniteMeasure P] in
/-- The sum of pairwise orthogonal square-integrable functions has second moment equal to the
sum of their second moments. -/
theorem integral_sum_sq_eq_of_orthogonal (f : ℕ → Ω → ℝ) (hf : ∀ k, MemLp (f k) 2 P)
    (hc : ∀ j k, j < k → ∫ ω, f j ω * f k ω ∂P = 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, f k ω) ^ 2 ∂P = ∑ k ∈ Finset.range m, ∫ ω, f k ω ^ 2 ∂P := by
  have hS (m : ℕ) : MemLp (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) 2 P :=
    memLp_finsetSum _ (fun k _ ↦ hf k)
  induction m with
  | zero => simp
  | succ m ih =>
    have hcross : (∫ ω, (∑ k ∈ Finset.range m, f k ω) * f m ω ∂P) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun k _ ↦ ?_)]
      · apply Finset.sum_eq_zero
        intro k hk
        exact hc k m (Finset.mem_range.1 hk)
      · convert (hf k).integrable_mul (hf m) using 1
    have hexp : (fun ω ↦ (∑ k ∈ Finset.range (m + 1), f k ω) ^ 2) =
        fun ω ↦ (∑ k ∈ Finset.range m, f k ω) ^ 2 + f m ω ^ 2 +
          2 * ((∑ k ∈ Finset.range m, f k ω) * f m ω) := by
      ext ω
      rw [Finset.sum_range_succ]
      ring
    have hi : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, f k ω) * f m ω) P := by
      convert (hS m).integrable_mul (hf m) using 1
    have his : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, f k ω) ^ 2 + f m ω ^ 2) P := by
      convert (hS m).integrable_sq.add (hf m).integrable_sq using 1
    rw [hexp, integral_add his (hi.const_mul 2),
      integral_add (hS m).integrable_sq (hf m).integrable_sq, integral_const_mul, hcross, ih,
      Finset.sum_range_succ]
    ring

/-- **Weighted sums of martingale increments.** On a finite measure space, for a square-integrable
martingale `N`, a monotone grid `u` and weights `w k` that are `F (u k)`-measurable and bounded by
`C`, `E[(∑_{k < n} w k (N (u (k + 1)) - N (u k)))²] ≤ C² E[(N (u n) - N (u 0))²]`. -/
theorem integral_sum_weight_increment_sq_le (hN : Martingale N F P)
    (hN2 : ∀ s, MemLp (N s) 2 P) (u : ℕ → ℝ≥0) (hu : Monotone u) (w : ℕ → Ω → ℝ)
    (hw : ∀ k, StronglyMeasurable[F (u k)] (w k)) {C : ℝ} (hwC : ∀ k ω, |w k ω| ≤ C)
    (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range n, w k ω * (N (u (k + 1)) ω - N (u k) ω)) ^ 2 ∂P ≤
      C ^ 2 * ∫ ω, (N (u n) ω - N (u 0) ω) ^ 2 ∂P := by
  set D : ℕ → Ω → ℝ := fun k ω ↦ N (u (k + 1)) ω - N (u k) ω with hDdef
  have hD2 (k : ℕ) : MemLp (D k) 2 P := (hN2 _).sub (hN2 _)
  have hNm (s : ℝ≥0) : StronglyMeasurable[F s] (N s) := hN.1 s
  have hDm {j k : ℕ} (hjk : j < k) : StronglyMeasurable[F (u k)] (D j) := by
    have h1 : StronglyMeasurable[F (u k)] (N (u (j + 1))) :=
      (hNm _).mono (F.mono (hu (Nat.succ_le_of_lt hjk)))
    have h2 : StronglyMeasurable[F (u k)] (N (u j)) := (hNm _).mono (F.mono (hu hjk.le))
    exact h1.sub h2
  have hwm (k : ℕ) : Measurable (w k) := ((hw k).mono (F.le _)).measurable
  have hw2 (k : ℕ) : MemLp (w k) 2 P :=
    memLp_of_bounded (a := -C) (b := C)
      (Eventually.of_forall fun ω ↦ abs_le.1 (hwC k ω)) (hwm k).aestronglyMeasurable 2
  have hwD2 (k : ℕ) : MemLp (fun ω ↦ w k ω * D k ω) 2 P := by
    refine ((hD2 k).const_mul |C|).of_le ((hwm k).aestronglyMeasurable.mul
      (hD2 k).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right ((hwC k ω).trans (le_abs_self C)) (abs_nonneg _)
  -- orthogonality of the weighted increments
  have hc (j k : ℕ) (hjk : j < k) :
      ∫ ω, (w j ω * D j ω) * (w k ω * D k ω) ∂P = 0 := by
    have hXm : StronglyMeasurable[F (u k)] (fun ω ↦ w j ω * D j ω * w k ω) :=
      (((hw j).mono (F.mono (hu hjk.le))).mul (hDm hjk)).mul (hw k)
    have hX2 : MemLp (fun ω ↦ w j ω * D j ω * w k ω) 2 P := by
      refine ((hwD2 j).const_mul |C|).of_le (hXm.mono (F.le _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_abs]
      rw [mul_comm (|C|)]
      exact mul_le_mul_of_nonneg_left ((hwC k ω).trans (le_abs_self C))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h := integral_mul_increment_eq_zero hN hN2 (hu (Nat.le_succ k)) hXm hX2
    rw [← h]
    congr 1
    ext ω
    simp only [hDdef]
    ring
  have hcD (j k : ℕ) (hjk : j < k) : ∫ ω, D j ω * D k ω ∂P = 0 := by
    have h := integral_mul_increment_eq_zero hN hN2 (hu (Nat.le_succ k)) (hDm hjk) (hD2 j)
    simpa [hDdef] using h
  have hsum := integral_sum_sq_eq_of_orthogonal (fun k ω ↦ w k ω * D k ω) hwD2 hc n
  have hsumD := integral_sum_sq_eq_of_orthogonal D hD2 hcD n
  have htel (ω : Ω) : ∑ k ∈ Finset.range n, D k ω = N (u n) ω - N (u 0) ω := by
    simp only [hDdef]
    exact Finset.sum_range_sub (fun k ↦ N (u k) ω) n
  simp only [htel] at hsumD
  rw [hsum, hsumD, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono (hwD2 k).integrable_sq ((hD2 k).integrable_sq.const_mul _) fun ω ↦ ?_
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hwC k ω).trans (le_abs_self C)))
    (sq_nonneg _)

/-- On a finite measure space, the second moments of the increments of a square-integrable
martingale along a monotone grid add up to the second moment of the total increment. -/
theorem sum_integral_increment_sq (hN : Martingale N F P) (hN2 : ∀ s, MemLp (N s) 2 P)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ ω, (N (u (k + 1)) ω - N (u k) ω) ^ 2 ∂P =
      ∫ ω, (N (u n) ω - N (u 0) ω) ^ 2 ∂P := by
  have hD2 (k : ℕ) : MemLp (fun ω ↦ N (u (k + 1)) ω - N (u k) ω) 2 P := (hN2 _).sub (hN2 _)
  have hc (j k : ℕ) (hjk : j < k) :
      ∫ ω, (N (u (j + 1)) ω - N (u j) ω) * (N (u (k + 1)) ω - N (u k) ω) ∂P = 0 :=
    integral_mul_increment_eq_zero hN hN2 (hu (Nat.le_succ k))
      (((hN.1 _).mono (F.mono (hu (Nat.succ_le_of_lt hjk)))).sub
        ((hN.1 _).mono (F.mono (hu hjk.le)))) (hD2 j)
  rw [← integral_sum_sq_eq_of_orthogonal _ hD2 hc n]
  congr 1
  ext ω
  rw [Finset.sum_range_sub (fun k ↦ N (u k) ω) n]

/-- On a finite measure space, `E[(N t - N s)²] ≤ E[N t²]` for a square-integrable martingale `N`
and `s ≤ t`. -/
theorem integral_increment_sq_le (hN : Martingale N F P) (hN2 : ∀ s, MemLp (N s) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (N t ω - N s ω) ^ 2 ∂P ≤ ∫ ω, N t ω ^ 2 ∂P := by
  have h := integral_sq_sub_condExp_le (F.le s) (hN2 t) MemLp.zero stronglyMeasurable_zero
  have he : ∫ ω, (N t ω - P[N t | F s] ω) ^ 2 ∂P = ∫ ω, (N t ω - N s ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hN.condExp_ae_eq hst] with ω hω
    rw [hω]
  simpa only [he, Pi.zero_apply, sub_zero] using h

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
