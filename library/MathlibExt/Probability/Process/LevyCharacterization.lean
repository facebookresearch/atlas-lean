/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic

import MathlibExt.Probability.ContinuousDoob
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ExpIMulTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability

/-!
# Lévy's characterisation of Brownian motion

`Martingale.isBrownianReal_of_martingale_sq_sub` characterises Brownian motion by the
martingale properties of the process and its time-compensated square. The proof identifies
the characteristic function of each increment along uniform partitions, then repeats the
argument under the probability measure conditioned on an event in the past filtration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MathlibExt.Probability.LevyCharacterizationWanted

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma squareIntegrable [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) (t : ℝ≥0) : MemLp (M t) 2 P := by
  apply (memLp_two_iff_integrable_sq (hM.integrable t).aestronglyMeasurable).2
  convert (hM2.integrable t).add (integrable_const (t : ℝ)) using 1
  ext ω
  simp

private lemma condExpIncrementSq [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (M t ω - M s ω) ^ 2 | F s] =ᵐ[P] fun _ ↦ (t : ℝ) - s := by
  have hs := squareIntegrable hM hM2 s
  have ht := squareIntegrable hM hM2 t
  have hprod := ht.integrable_mul hs
  have hm := condExp_mul_of_stronglyMeasurable_right (hM.stronglyMeasurable s) hprod
    (hM.integrable t)
  have hcomp : (fun ω ↦ (M t ω - M s ω) ^ 2) =
      (fun ω ↦ M t ω ^ 2 - (t : ℝ)) + (fun _ ↦ (t : ℝ)) -
      (2 : ℝ) • (M t * M s) + (fun ω ↦ M s ω ^ 2) := by
    ext ω
    simp
    ring
  rw [hcomp]
  filter_upwards [condExp_add
      (((hM2.integrable t).add (integrable_const (t : ℝ))).sub (hprod.smul (2 : ℝ)))
      hs.integrable_sq (F s),
    condExp_sub ((hM2.integrable t).add (integrable_const (t : ℝ))) (hprod.smul (2 : ℝ))
      (F s),
    condExp_add (hM2.integrable t) (integrable_const (t : ℝ)) (F s),
    condExp_smul (2 : ℝ) (M t * M s) (F s), hm, hM.condExp_ae_eq hst,
    hM2.condExp_ae_eq hst] with ω e1 e2 e3 e4 e5 e6 e7
  rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.add_apply, e4, Pi.smul_apply, e5,
    Pi.mul_apply, e6, e7, condExp_const (F.le s),
    condExp_of_stronglyMeasurable (F.le s) (show StronglyMeasurable[F s] (fun ω ↦ M s ω ^ 2) from
      (hM.stronglyMeasurable s).pow 2) hs.integrable_sq]
  simp
  ring

private lemma lindeberg_of_small_increments [IsProbabilityMeasure P]
    {G : ℕ → Filtration ℕ m} {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ n k, StronglyMeasurable[G n (k + 1)] (X n k))
    (hL2 : ∀ n k, MemLp (X n k) 2 P)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) {C : ℝ} (hC : ∀ n, n * d n ≤ C)
    (hv : ∀ n k, k < n → P[fun ω ↦ X n k ω ^ 2 | G n k] =ᵐ[P] fun _ ↦ d n)
    {D : Ω → ℝ} (hD : Integrable D P)
    (hbound : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ ∀ n k, X n k ω ^ 2 ≤ D ω)
    (hsmall : ∀ ε > (0 : ℝ), ∀ ω, ∀ᶠ n in atTop, ∀ k < n, |X n k ω| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      ∫ ω, X n k ω ^ 2 * {ω' | ε < |X n k ω'|}.indicator 1 ω ∂P) atTop (𝓝 0) := by
  classical
  intro ε hε
  -- The first large increment has an integrable bound. The subsequent squared increments
  -- are controlled by their conditional expectations on the event of an earlier large increment.
  let jump (n k : ℕ) : Set Ω := {ω | ε < |X n k ω|}
  let past (n k : ℕ) : Set Ω := {ω | ∃ j < k, ω ∈ jump n j}
  let first (n k : ℕ) : Set Ω := jump n k \ past n k
  let sq (n k : ℕ) (ω : Ω) := X n k ω ^ 2
  let firstSum (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range n, (first n k).indicator (sq n k) ω
  have hjump (n k : ℕ) : MeasurableSet[G n (k + 1)] (jump n k) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX n k).measurable)
  have hpast (n k : ℕ) : MeasurableSet[G n k] (past n k) := by
    have heq : past n k = ⋃ j : {j : ℕ // j < k}, jump n j := by
      ext ω
      simp [past]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ (G n).mono (Nat.succ_le_of_lt j.2) _ (hjump n j)
  have hfirst n k : MeasurableSet (first n k) :=
    ((G n).le _ _ (hjump n k)).diff ((G n).le _ _ (hpast n k))
  have hsq n k : Integrable (sq n k) P := (hL2 n k).integrable_sq
  have hpast' n k : MeasurableSet (past n k) := (G n).le k _ (hpast n k)
  have hfirstInt n : Integrable (firstSum n) P :=
    integrable_finsetSum _ fun k _ ↦ (hsq n k).indicator (hfirst n k)
  have hfirstBound : ∀ᵐ ω ∂P, ∀ n, ‖firstSum n ω‖ ≤ D ω := by
    filter_upwards [hbound] with ω hω n
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    change (∑ k ∈ Finset.range n, (first n k).indicator (sq n k) ω) ≤ D ω
    generalize n = r
    have hsum : ∀ l, (∑ k ∈ Finset.range l, (first r k).indicator (sq r k) ω) ≤ D ω := by
      intro l
      induction l with
      | zero => simpa using hω.1
      | succ l ih =>
        rw [Finset.sum_range_succ]
        by_cases hl : ω ∈ first r l
        · rw [indicator_of_mem hl, Finset.sum_eq_zero, zero_add]
          · exact hω.2 r l
          · intro k hk
            apply indicator_of_notMem
            exact fun hk' ↦ hl.2 ⟨k, Finset.mem_range.mp hk, hk'.1⟩
        · rwa [indicator_of_notMem hl, add_zero]
    exact hsum r
  have hfirstLim : Tendsto (fun n ↦ ∫ ω, firstSum n ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) D
      (Eventually.of_forall fun n ↦ (hfirstInt n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ hfirstBound.mono fun _ h ↦ h n) hD
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hsmall ε hε ω] with n hn
        exact (Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem
          (s := first n k) (fun h ↦ (not_lt_of_ge (hn k (Finset.mem_range.mp hk))) h.1) _).symm)
  have hpastLim : Tendsto (fun n ↦ P.real (past n n)) atTop (𝓝 0) := by
    simp_rw [← integral_indicator_one (hpast' _ _)]
    simpa only [Pi.one_def, integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ ((measurable_const (a := (1 : ℝ))).indicator
        (hpast' n n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ by
        by_cases h : ω ∈ past n n <;> simp [h])
      (integrable_const _)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hsmall ε hε ω] with n hn
        exact (indicator_of_notMem (s := past n n)
          (fun ⟨k, hk, h⟩ ↦ (not_lt_of_ge (hn k hk)) h) _).symm)
  have hafter n k (hk : k < n) :
      ∫ ω, (past n k).indicator (sq n k) ω ∂P = d n * P.real (past n k) := by
    rw [integral_indicator (hpast' n k), ← setIntegral_condExp ((G n).le k) (hsq n k)
      (hpast n k)]
    calc
      _ = ∫ _ in past n k, d n ∂P :=
        setIntegral_congr_ae (hpast' n k) ((hv n k hk).mono fun _ h _ ↦ h)
      _ = _ := by simp [mul_comm]
  have hle n : (∑ k ∈ Finset.range n,
      ∫ ω, X n k ω ^ 2 * (jump n k).indicator 1 ω ∂P) ≤
      (∫ ω, firstSum n ω ∂P) + C * P.real (past n n) := by
    rw [show (∫ ω, firstSum n ω ∂P) = ∑ k ∈ Finset.range n,
      ∫ ω, (first n k).indicator (sq n k) ω ∂P from
        integral_finsetSum _ fun k _ ↦ (hsq n k).indicator (hfirst n k)]
    calc
      _ ≤ ∑ k ∈ Finset.range n,
          ((∫ ω, (first n k).indicator (sq n k) ω ∂P) + d n * P.real (past n k)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← hafter n k (Finset.mem_range.mp hk), ← integral_add
          ((hsq n k).indicator (hfirst n k)) ((hsq n k).indicator (hpast' n k))]
        rw [show (fun ω ↦ X n k ω ^ 2 * (jump n k).indicator 1 ω) =
            (jump n k).indicator (sq n k) by
          ext ω
          by_cases h : ω ∈ jump n k <;> simp [h, sq]]
        apply integral_mono ((hsq n k).indicator ((G n).le _ _ (hjump n k)))
          (((hsq n k).indicator (hfirst n k)).add ((hsq n k).indicator (hpast' n k)))
        intro ω
        by_cases hj : ω ∈ jump n k <;> by_cases hp : ω ∈ past n k <;>
          simp [first, hj, hp, sq, sq_nonneg]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        gcongr
        calc
          _ ≤ ∑ _k ∈ Finset.range n, d n * P.real (past n n) := by
            apply Finset.sum_le_sum
            intro k hk
            apply mul_le_mul_of_nonneg_left _ (hd n)
            exact measureReal_mono fun ω ⟨j, hj, hω⟩ ↦
              ⟨j, hj.trans (Finset.mem_range.mp hk), hω⟩
          _ = (n * d n) * P.real (past n n) := by simp [nsmul_eq_mul, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hC n) ENNReal.toReal_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hfirstLim.add (hpastLim.const_mul C)) (fun n ↦ ?_) hle
  exact Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦
    mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private noncomputable def grid (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s + (t - s) * (min k n : ℝ≥0) / n

private lemma grid_mono (s t : ℝ≥0) (n : ℕ) : Monotone (grid s t n) := by
  intro i j hij
  unfold grid
  gcongr

private lemma grid_zero (s t : ℝ≥0) (n : ℕ) : grid s t n 0 = s := by
  simp [grid]

private lemma grid_end {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0) :
    grid s t n n = t := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  rw [grid, min_self, mul_div_cancel_right₀ _ hn', add_tsub_cancel_of_le hst]

private lemma grid_le {s t : ℝ≥0} (hst : s ≤ t) (n k : ℕ) : grid s t n k ≤ t := by
  by_cases hn : n = 0
  · simpa [hn, grid] using hst
  calc
    grid s t n k = grid s t n (min k n) := by simp [grid]
    _ ≤ grid s t n n := grid_mono s t n (min_le_right _ _)
    _ = t := grid_end hst hn

private lemma grid_step {s t : ℝ≥0} (hst : s ≤ t) {n k : ℕ} (hk : k < n) :
    (grid s t n (k + 1) : ℝ) - grid s t n k = (↑(t - s) : ℝ) / n := by
  have h1 : min ((k : ℝ≥0) + 1) (n : ℝ≥0) = (k : ℝ≥0) + 1 :=
    min_eq_left (by exact_mod_cast Nat.succ_le_of_lt hk)
  have h2 : min (k : ℝ≥0) (n : ℝ≥0) = (k : ℝ≥0) := min_eq_left (by exact_mod_cast hk.le)
  simp only [grid, Nat.cast_succ, h1, h2]
  push_cast [NNReal.coe_sub hst]
  ring

private noncomputable def phase (u x : ℝ) : ℂ := Complex.exp ((↑(u * x) : ℂ) * Complex.I)

private noncomputable def remainder (u x : ℝ) : ℂ :=
  phase u x - 1 - (↑(u * x) : ℂ) * Complex.I - ((↑(u * x) : ℂ) * Complex.I) ^ 2 / 2

private lemma phase_continuous (u : ℝ) : Continuous (phase u) := by
  unfold phase
  fun_prop

private lemma remainder_continuous (u : ℝ) : Continuous (remainder u) := by
  unfold remainder
  have := phase_continuous u
  fun_prop

private lemma remainder_bound (u x : ℝ) : ‖remainder u x‖ ≤ (4 * |u| ^ 2) * x ^ 2 := by
  refine (Complex.norm_exp_ofReal_mul_I_sub_taylor_two_le_min (u * x)).trans ?_
  calc
    _ ≤ 4 * |u * x| ^ 2 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    _ = _ := by simp only [abs_mul, mul_pow, sq_abs, mul_assoc]

private lemma remainder_bound_small (u x ε : ℝ) (hx : |x| ≤ ε) :
    ‖remainder u x‖ ≤ (4 * |u| ^ 3 * ε) * x ^ 2 := by
  refine (Complex.norm_exp_ofReal_mul_I_sub_taylor_two_le_min (u * x)).trans ?_
  calc
    _ ≤ 4 * |u * x| ^ 3 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = (4 * |u| ^ 3 * |x|) * x ^ 2 := by
      rw [abs_mul, mul_pow, show |x| ^ 3 = |x| * |x| ^ 2 by ring, sq_abs]
      ring
    _ ≤ _ := by gcongr

private lemma tendsto_remainder_sum {X : ℕ → ℕ → Ω → ℝ} {u v : ℝ}
    (hL2 : ∀ n k, MemLp (X n k) 2 P) (hXm : ∀ n k, Measurable (X n k))
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      ∫ ω, X n k ω ^ 2 * {ω' | ε < |X n k ω'|}.indicator 1 ω ∂P) atTop (𝓝 0))
    (hV : ∀ n, (∑ k ∈ Finset.range n, ∫ ω, X n k ω ^ 2 ∂P) ≤ v) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ∫ ω, ‖remainder u (X n k ω)‖ ∂P) atTop (𝓝 0) := by
  let C : ℝ := 4 * |u| ^ 3
  let K : ℝ := 4 * |u| ^ 2
  have hv : 0 ≤ v := by simpa using hV 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η / (2 * (C * v + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεC : C * ε * v ≤ η / 2 := by
    have hle : C * v ≤ C * v + 1 := le_add_of_nonneg_right zero_le_one
    calc
      _ = ε * (C * v) := by ring
      _ ≤ ε * (C * v + 1) := mul_le_mul_of_nonneg_left hle hε.le
      _ = _ := by dsimp [ε]; field_simp
  have htailLim := (hLind ε hε).const_mul K
  rw [mul_zero] at htailLim
  filter_upwards [htailLim.eventually (gt_mem_nhds (half_pos hη))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ norm_nonneg _)]
  have hsum : (∑ k ∈ Finset.range n, ∫ ω, ‖remainder u (X n k ω)‖ ∂P) ≤
      C * ε * v + K * (∑ k ∈ Finset.range n,
        ∫ ω, X n k ω ^ 2 * {ω' | ε < |X n k ω'|}.indicator 1 ω ∂P) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (C * ε * (∫ ω, X n k ω ^ 2 ∂P) +
          K * (∫ ω, X n k ω ^ 2 * {ω' | ε < |X n k ω'|}.indicator 1 ω ∂P)) := by
        apply Finset.sum_le_sum
        intro k _
        let A : Set Ω := {ω | ε < |X n k ω|}
        have hA : MeasurableSet A :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hXm n k))
        have hsq := (hL2 n k).integrable_sq
        have htail : Integrable (fun ω ↦ X n k ω ^ 2 * A.indicator 1 ω) P := by
          convert hsq.indicator hA using 1
          ext ω
          by_cases hω : ω ∈ A <;> simp [hω]
        have hnorm : Integrable (fun ω ↦ ‖remainder u (X n k ω)‖) P :=
          (hsq.const_mul K).mono'
            (((remainder_continuous u).measurable.comp (hXm n k)).norm.aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact remainder_bound u (X n k ω))
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hsq.const_mul _)
          (htail.const_mul _)]
        apply integral_mono hnorm ((hsq.const_mul _).add (htail.const_mul _))
        intro ω
        change ‖remainder u (X n k ω)‖ ≤
          C * ε * X n k ω ^ 2 + K * (X n k ω ^ 2 * A.indicator 1 ω)
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]
          simp only [Pi.one_apply, mul_one]
          exact (remainder_bound u (X n k ω)).trans (le_add_of_nonneg_left (by positivity))
        · rw [indicator_of_notMem hω, mul_zero, mul_zero, add_zero]
          exact remainder_bound_small u (X n k ω) ε (le_of_not_gt hω)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hV n) (mul_nonneg hC hε.le)) _
  exact hsum.trans_lt (by linarith)

private lemma integral_smul_of_condExp [IsProbabilityMeasure P]
    {m' : MeasurableSpace Ω} (hm : m' ≤ m) {f : Ω → ℝ} {g : Ω → ℂ} {c : ℝ}
    (hf : Integrable f P) (hg : StronglyMeasurable[m'] g) (hfg : Integrable (f • g) P)
    (hc : P[f | m'] =ᵐ[P] fun _ ↦ c) :
    (∫ ω, (f • g) ω ∂P) = c • ∫ ω, g ω ∂P := by
  have h := condExp_smul_of_aestronglyMeasurable_right hf hfg hg.aestronglyMeasurable
  rw [← integral_smul]
  calc
    _ = ∫ ω, P[f • g | m'] ω ∂P := (integral_condExp hm).symm
    _ = _ := integral_congr_ae (by
      filter_upwards [h, hc] with ω hω hω'
      exact hω.trans (by change (P[f | m'] ω) • g ω = _; rw [hω']))

private lemma phase_step [IsProbabilityMeasure P] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {S X : Ω → ℝ} (hS : StronglyMeasurable[m'] S) (hXm : @Measurable Ω ℝ m _ X)
    (hX : Integrable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) {d : ℝ}
    (hmean : P[X | m'] =ᵐ[P] fun _ ↦ 0) (hvar : P[fun ω ↦ X ω ^ 2 | m'] =ᵐ[P] fun _ ↦ d)
    (u : ℝ) :
    ‖(∫ ω, phase u (S ω + X ω) ∂P) -
      (↑(1 - u ^ 2 * d / 2 : ℝ) : ℂ) * (∫ ω, phase u (S ω) ∂P)‖ ≤
      ∫ ω, ‖remainder u (X ω)‖ ∂P := by
  let Z (ω : Ω) := phase u (S ω)
  let c₁ : ℂ := (u : ℂ) * Complex.I
  let c₂ : ℂ := -((u ^ 2 / 2 : ℝ) : ℂ)
  let R (ω : Ω) := remainder u (X ω)
  have hZ : StronglyMeasurable[m'] Z := (phase_continuous u).comp_stronglyMeasurable hS
  have hZn (ω : Ω) : ‖Z ω‖ = 1 := Complex.norm_exp_ofReal_mul_I (u * S ω)
  have hZi : Integrable Z P :=
    Integrable.of_bound (hZ.mono hm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (hZn ω).le)
  have hZR : @Measurable Ω ℂ m _ (Z * R) :=
    (hZ.mono hm).measurable.mul ((remainder_continuous u).measurable.comp hXm)
  have hRi : Integrable (Z * R) P :=
    (hX2.const_mul (4 * |u| ^ 2)).mono' hZR.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        change ‖Z ω * R ω‖ ≤ _
        rw [norm_mul, hZn, one_mul]
        exact remainder_bound u (X ω))
  have hmul {f : Ω → ℝ} (hf : Integrable f P) (c : ℂ) :
      Integrable (f • (fun ω ↦ c * Z ω)) P :=
    (hf.norm.const_mul ‖c‖).mono'
      (hf.aestronglyMeasurable.smul
        (stronglyMeasurable_const.mul (hZ.mono hm)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        change ‖f ω • (c * Z ω)‖ ≤ _
        rw [norm_smul, norm_mul, hZn, mul_one, mul_comm])
  have hdecomp : (fun ω ↦ phase u (S ω + X ω)) =
      Z + X • (fun ω ↦ c₁ * Z ω) + (fun ω ↦ X ω ^ 2) • (fun ω ↦ c₂ * Z ω) + Z * R := by
    ext ω
    change phase u (S ω + X ω) =
      Z ω + X ω • (c₁ * Z ω) + X ω ^ 2 • (c₂ * Z ω) + Z ω * R ω
    have hphase : phase u (S ω + X ω) = Z ω * phase u (X ω) := by
      simp only [phase, Z, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hphase]
    simp only [c₁, c₂, R, Complex.real_smul, remainder, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_ofNat, mul_pow, Complex.I_sq, mul_neg, mul_one]
    ring
  rw [hdecomp, integral_add' ((hZi.add (hmul hX c₁)).add (hmul hX2 c₂)) hRi,
    integral_add' (hZi.add (hmul hX c₁)) (hmul hX2 c₂), integral_add' hZi (hmul hX c₁)]
  have h₁ : StronglyMeasurable[m'] (fun ω ↦ c₁ * Z ω) := stronglyMeasurable_const.mul hZ
  have h₂ : StronglyMeasurable[m'] (fun ω ↦ c₂ * Z ω) := stronglyMeasurable_const.mul hZ
  rw [integral_smul_of_condExp hm hX h₁ (hmul hX c₁) hmean,
    integral_smul_of_condExp hm hX2 h₂ (hmul hX2 c₂) hvar,
    zero_smul, add_zero, integral_const_mul]
  have heq : (∫ ω, Z ω ∂P) + d • (c₂ * ∫ ω, Z ω ∂P) + (∫ ω, (Z * R) ω ∂P) -
      (↑(1 - u ^ 2 * d / 2 : ℝ) : ℂ) * (∫ ω, phase u (S ω) ∂P) =
      ∫ ω, (Z * R) ω ∂P := by
    change _ - _ * (∫ ω, Z ω ∂P) = _
    simp only [c₂, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    change ‖Z ω * R ω‖ = ‖R ω‖
    rw [norm_mul, hZn, one_mul]

private lemma incrementLaw [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ M t ω - M s ω) (gaussianReal 0 (t - s)) P := by
  let G (n : ℕ) : Filtration ℕ m :=
    ⟨fun k ↦ F (grid s t n k), fun _ _ hij ↦ F.mono (grid_mono s t n hij), fun _ ↦ F.le _⟩
  let X (n k : ℕ) (ω : Ω) := M (grid s t n (k + 1)) ω - M (grid s t n k) ω
  let d (n : ℕ) : ℝ := (↑(t - s) : ℝ) / n
  have hL := squareIntegrable hM hM2
  have hX n k : StronglyMeasurable[G n (k + 1)] (X n k) :=
    (hM.stronglyMeasurable _).sub
      ((hM.stronglyMeasurable _).mono (F.mono (grid_mono s t n (Nat.le_succ k))))
  have hL2 n k : MemLp (X n k) 2 P := (hL _).sub (hL _)
  have hv n k (hk : k < n) :
      P[fun ω ↦ X n k ω ^ 2 | G n k] =ᵐ[P] fun _ ↦ d n := by
    simpa only [X, G, d, grid_step hst hk] using
      condExpIncrementSq hM hM2 (grid_mono s t n (Nat.le_succ k))
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have htotal {n : ℕ} (hn : n ≠ 0) : (n : ℝ) * d n = (↑(t - s) : ℝ) := by
    dsimp [d]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  -- The countable supremum over grid increments has finite integral by Doob's inequality.
  let B (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ⨆ k : ℕ, ENNReal.ofReal (X n k ω ^ 2)
  have hB : Measurable B :=
    Measurable.iSup fun n ↦ Measurable.iSup fun k ↦
      ((((hX n k).mono ((G n).le _)).measurable).pow_const 2).ennreal_ofReal
  have hB_le (ω : Ω) :
      B ω ≤ 4 * (⨆ u : Icc (0 : ℝ≥0) t, ENNReal.ofReal |M u ω|) ^ 2 := by
    refine iSup_le fun n ↦ iSup_le fun k ↦ ?_
    let a : Icc (0 : ℝ≥0) t := ⟨grid s t n (k + 1), (by positivity), grid_le hst _ _⟩
    let b : Icc (0 : ℝ≥0) t := ⟨grid s t n k, (by positivity), grid_le hst _ _⟩
    have hle : |X n k ω| ≤ 2 * max |M a ω| |M b ω| := by
      change |M a ω - M b ω| ≤ _
      calc
        _ ≤ |M a ω| + |M b ω| := abs_sub _ _
        _ ≤ max |M a ω| |M b ω| + max |M a ω| |M b ω| :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = _ := (two_mul _).symm
    have hle' : ENNReal.ofReal |X n k ω| ≤
        2 * (⨆ u : Icc (0 : ℝ≥0) t, ENNReal.ofReal |M u ω|) := by
      calc
        _ ≤ ENNReal.ofReal (2 * max |M a ω| |M b ω|) := ENNReal.ofReal_le_ofReal hle
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          gcongr
          rw [ENNReal.ofReal_max]
          exact max_le (le_iSup (fun u : Icc (0 : ℝ≥0) t ↦ ENNReal.ofReal |M u ω|) a)
            (le_iSup (fun u : Icc (0 : ℝ≥0) t ↦ ENNReal.ofReal |M u ω|) b)
    calc
      _ = ENNReal.ofReal |X n k ω| ^ 2 := by rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ (2 * (⨆ u : Icc (0 : ℝ≥0) t, ENNReal.ofReal |M u ω|)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow]; norm_num
  have hBfin : (∫⁻ ω, B ω ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono hB_le)
    rw [lintegral_const_mul' _ _ (by norm_num)]
    apply ENNReal.mul_ne_top (by norm_num)
    refine ne_top_of_le_ne_top ?_ (hM.lintegral_iSup_sq_le_of_continuous hcont hL t)
    rw [← ofReal_integral_eq_lintegral_ofReal (hL t).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hBbound : ∀ᵐ ω ∂P, 0 ≤ (B ω).toReal ∧ ∀ n k, X n k ω ^ 2 ≤ (B ω).toReal := by
    filter_upwards [ae_lt_top hB hBfin] with ω hω
    refine ⟨ENNReal.toReal_nonneg, fun n k ↦ ?_⟩
    rw [← ENNReal.toReal_ofReal (sq_nonneg (X n k ω))]
    exact ENNReal.toReal_mono hω.ne (le_iSup_of_le n (le_iSup_of_le k le_rfl))
  have hsmall (ε : ℝ) (hε : 0 < ε) (ω : Ω) :
      ∀ᶠ n in atTop, ∀ k < n, |X n k ω| ≤ ε := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hcont ω).continuousOn
        (s := Icc (0 : ℝ≥0) t)) ε hε
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (↑(t - s) : ℝ)).eventually
      (gt_mem_nhds hδ)] with n hn k hk
    have h := hclose (grid s t n (k + 1)) ⟨by positivity, grid_le hst _ _⟩
      (grid s t n k) ⟨by positivity, grid_le hst _ _⟩ (by
        rw [NNReal.dist_eq, abs_of_nonneg (by
          exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (grid_mono s t n (Nat.le_succ k)))),
          grid_step hst hk]
        exact hn)
    simpa only [Real.dist_eq, X] using h.le
  have hLind := lindeberg_of_small_increments hX hL2 hd
    (C := (↑(t - s) : ℝ)) (fun n ↦ by
      by_cases hn : n = 0
      · subst n
        simp
      · exact (htotal hn).le)
    hv (integrable_toReal_of_lintegral_ne_top hB.aemeasurable hBfin) hBbound hsmall
  have hmeas : Measurable (fun ω ↦ M t ω - M s ω) :=
    ((hM.stronglyMeasurable t).mono (F.le t)).measurable.sub
      ((hM.stronglyMeasurable s).mono (F.le s)).measurable
  refine ⟨hmeas.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop), charFun_gaussianReal]
  have hphase : (∫ ω, Complex.exp ((u : ℂ) * ((M t ω - M s ω : ℝ) : ℂ) * Complex.I) ∂P) =
      ∫ ω, phase u (M t ω - M s ω) ∂P := by simp only [phase, Complex.ofReal_mul]
  rw [hphase]
  let v : ℝ := ↑(t - s)
  let a (n : ℕ) : ℝ := 1 - u ^ 2 * d n / 2
  let Z (n k : ℕ) : ℂ := ∫ ω, phase u (M (grid s t n k) ω - M s ω) ∂P
  have herr := tendsto_remainder_sum (u := u) (v := v) hL2 (fun n k ↦
    (((hX n k).mono ((G n).le _)).measurable)) hLind (fun n ↦ by
      by_cases hn : n = 0
      · subst n
        simp [v]
      have hterm k (hk : k ∈ Finset.range n) : ∫ ω, X n k ω ^ 2 ∂P = d n := by
        rw [← integral_condExp ((G n).le k), integral_congr_ae (hv n k (Finset.mem_range.mp hk))]
        simp
      rw [Finset.sum_congr rfl hterm]
      simpa [v, nsmul_eq_mul] using (htotal hn).le)
  have hstep (n k : ℕ) (hk : k < n) :
      ‖Z n (k + 1) - (a n : ℂ) * Z n k‖ ≤ ∫ ω, ‖remainder u (X n k ω)‖ ∂P := by
    have hMss : StronglyMeasurable[G n k] (M s) :=
      (hM.stronglyMeasurable s).mono (F.mono (by
        simpa only [grid_zero] using grid_mono s t n (Nat.zero_le k)))
    have hmean : P[X n k | G n k] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      refine (condExp_sub (hM.integrable _) (hM.integrable _) _).trans ?_
      rw [condExp_of_stronglyMeasurable ((G n).le k) (hM.stronglyMeasurable _)
        (hM.integrable _)]
      filter_upwards [hM.condExp_ae_eq (grid_mono s t n (Nat.le_succ k))] with ω hω
      exact sub_eq_zero.mpr hω
    have h := phase_step ((G n).le k)
      ((hM.stronglyMeasurable (grid s t n k)).sub hMss)
      (((hX n k).mono ((G n).le _)).measurable)
      ((hM.integrable _).sub (hM.integrable _)) (hL2 n k).integrable_sq hmean (hv n k hk) u
    have heq (ω : Ω) :
        M (grid s t n k) ω - M s ω + X n k ω =
          M (grid s t n (k + 1)) ω - M s ω := by
      dsimp [X]
      ring
    simpa only [Pi.sub_apply, heq, Z, a] using h
  have hlimA : Tendsto (fun n : ℕ ↦ ((a n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat v).const_mul (u ^ 2 / 2)
    have hlim' : Tendsto a atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub hlim using 1
      · ext n
        simp only [a, d, v]
        ring
      · simp
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim'
  let q : ℝ := -(v * u ^ 2 / 2)
  have ha (n : ℕ) : a n = 1 + q / n := by
    dsimp [a, d, v, q]
    ring
  have hpow : Tendsto (fun n : ℕ ↦ ((a n : ℝ) : ℂ) ^ n) atTop
      (𝓝 (Complex.exp (q : ℂ))) := by
    simpa only [ha, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast] using Complex.tendsto_one_add_div_pow_exp (q : ℂ)
  have haevent : ∀ᶠ n in atTop, ‖((a n : ℝ) : ℂ)‖ ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hlimA) 1 one_pos] with n hn
    have hbelow : a n ≤ 1 := sub_le_self _ (by dsimp [d]; positivity)
    have habove : 0 ≤ a n := by
      rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hn
      linarith [neg_abs_le (a n - 1)]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg habove] using hbelow
  have htotalError : ∀ᶠ n in atTop, ‖Z n n - ((a n : ℝ) : ℂ) ^ n‖ ≤
      ∑ k ∈ Finset.range n, ∫ ω, ‖remainder u (X n k ω)‖ ∂P := by
    filter_upwards [haevent] with n hn
    have hbound (k : ℕ) (hk : k ≤ n) : ‖Z n k - ((a n : ℝ) : ℂ) ^ k‖ ≤
        ∑ j ∈ Finset.range k, ∫ ω, ‖remainder u (X n j ω)‖ ∂P := by
      induction k with
      | zero => simp [Z, phase, grid_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        calc
          _ = ‖(Z n (k + 1) - (a n : ℂ) * Z n k) +
              (a n : ℂ) * (Z n k - (a n : ℂ) ^ k)‖ := by
            congr 1
            rw [pow_succ']
            ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            rw [norm_mul, add_comm]
            exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hn).trans
              (ih (Nat.le_of_succ_le hk))) (hstep n k (Nat.lt_of_succ_le hk)))
    exact hbound n le_rfl
  have hzero : Tendsto (fun n ↦ ‖Z n n - (a n : ℂ) ^ n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (Eventually.of_forall fun _ ↦ norm_nonneg _) htotalError
  have hZ : Tendsto (fun n ↦ Z n n) atTop (𝓝 (∫ ω, phase u (M t ω - M s ω) ∂P)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [Z]
    rw [grid_end hst hn.ne']
  have hzero' := (hZ.sub hpow).norm
  have he := tendsto_nhds_unique hzero' hzero
  rw [norm_eq_zero, sub_eq_zero] at he
  simpa [q, v, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    using he

private noncomputable def shiftFiltration (F : Filtration ℝ≥0 m) (s : ℝ≥0) :
    Filtration ℝ≥0 m :=
  ⟨fun u ↦ F (s + u), fun _ _ h ↦ F.mono (add_le_add_right h s), fun _ ↦ F.le _⟩

private lemma martingale_shift_cond [IsProbabilityMeasure P]
    (hM : Martingale M F P) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[F s] A) (hPA : P A ≠ 0) :
    Martingale (fun u ↦ M (s + u)) (shiftFiltration F s) (ProbabilityTheory.cond P A) := by
  let : IsProbabilityMeasure (ProbabilityTheory.cond P A) := cond_isProbabilityMeasure hPA
  have hint u : Integrable (M u) (ProbabilityTheory.cond P A) :=
    (hM.integrable u).restrict.smul_measure (ENNReal.inv_ne_top.mpr hPA)
  refine ⟨fun _ ↦ hM.stronglyMeasurable _, fun u v huv ↦ ?_⟩
  change _ =ᵐ[ProbabilityTheory.cond P A] M (s + u)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le (s + u)) (hint (s + v))
    (fun _ _ _ ↦ (hint _).integrableOn) (fun E hE _ ↦ ?_)
    (hM.stronglyMeasurable _).aestronglyMeasurable
  have hE' : MeasurableSet E := F.le _ _ hE
  have hAu : MeasurableSet[F (s + u)] A := F.mono le_self_add _ hA
  have he := hM.setIntegral_eq (add_le_add_right huv s) (hE.inter hAu)
  simp_rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hE',
    integral_smul_measure, he]

private lemma incrementIndep [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (F s) P := by
  apply (indep_iff_forall_indepSet P).2
  intro E A hE hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have hmeas : Measurable (fun ω ↦ M t ω - M s ω) :=
    ((hM.stronglyMeasurable t).mono (F.le t)).measurable.sub
      ((hM.stronglyMeasurable s).mono (F.le s)).measurable
  apply (indepSet_iff_measure_inter_eq_mul (hmeas hB) (F.le _ _ hA) P).mpr
  by_cases hPA : P A = 0
  · rw [hPA, mul_zero]
    exact measure_mono_null inter_subset_right hPA
  let : IsProbabilityMeasure (ProbabilityTheory.cond P A) := cond_isProbabilityMeasure hPA
  have hsM := martingale_shift_cond hM hA hPA
  have hsM2 := martingale_shift_cond hM2 hA hPA
  have hsconst : Martingale (fun (_ : ℝ≥0) (_ : Ω) ↦ (s : ℝ))
      (shiftFiltration F s) (ProbabilityTheory.cond P A) :=
    martingale_const_fun _ _ stronglyMeasurable_const (integrable_const _)
  have hcomp : Martingale (fun u ω ↦ M (s + u) ω ^ 2 - (u : ℝ))
      (shiftFiltration F s) (ProbabilityTheory.cond P A) := by
    refine (hsM2.add hsconst).congr
      (fun u ↦ ((hM.stronglyMeasurable (s + u)).pow 2).sub stronglyMeasurable_const)
      (fun u ↦ ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, NNReal.coe_add]
    ring
  have hlaw := incrementLaw hsM (fun ω ↦ (hcont ω).comp (continuous_const.add continuous_id))
    hcomp (show 0 ≤ t - s from (by positivity))
  simp only [add_zero, add_tsub_cancel_of_le hst, tsub_zero] at hlaw
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν B)
    (hlaw.map_eq.trans (incrementLaw hM hcont hM2 hst).map_eq.symm)
  simp_rw [Measure.map_apply hmeas hB] at hmap
  rw [inter_comm, ← cond_mul_eq_inter (F.le _ _ hA), hmap]

private lemma indepIncrements [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hi : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (F s) P) :
    HasIndepIncrements M P := by
  intro n u hu
  rw [iIndepFun_iff]
  intro S E hE
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hlt ih =>
    have hiS : i ∉ S := fun hiS ↦ (hlt i hiS).false
    have hsub (j : Fin n) (hj : j ∈ S) : u j.succ ≤ u i.castSucc :=
      hu (Fin.le_castSucc_iff.mpr (Fin.strictMono_succ (hlt j hj)))
    have hpast : MeasurableSet[F (u i.castSucc)] (⋂ j ∈ S, E j) := by
      refine S.finite_toSet.measurableSet_biInter fun j hj ↦ ?_
      obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp
        (hE j (Finset.mem_insert_of_mem hj))
      rw [← hEq]
      exact (((hM.stronglyMeasurable _).mono (F.mono (hsub j hj))).measurable.sub
        ((hM.stronglyMeasurable _).mono
          (F.mono ((hu (Fin.castSucc_le_succ j)).trans (hsub j hj)))).measurable) hB
    rw [Finset.set_biInter_insert, Finset.prod_insert hiS]
    rw [((indep_iff_forall_indepSet P).mp (hi _ _ (hu (Fin.castSucc_le_succ i))) _ _
      (hE i (Finset.mem_insert_self _ _)) hpast).measure_inter_eq_mul]
    rw [ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj)]

private lemma levy [IsProbabilityMeasure P] (hM : Martingale M F P)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) :
    IsBrownianReal M P ∧ ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (F s) P := by
  have hi : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (F s) P :=
    fun _ _ hst ↦ incrementIndep hM hcont hM2 hst
  refine ⟨⟨(indepIncrements hM hi).isPreBrownianReal_of_hasLaw (fun t ↦ ?_),
    ae_of_all _ hcont⟩, hi⟩
  have h := incrementLaw hM hcont hM2 (show 0 ≤ t by positivity)
  rw [tsub_zero] at h
  apply h.congr
  filter_upwards [h0] with ω hω
  simp [hω]

end Helpers

/-- **Lévy's characterisation of Brownian motion** (square-integrable martingale form). If `M` is
an `F`-martingale with continuous paths and `M 0 = 0`, and `M_t² - t` is also an `F`-martingale,
then `M` is a Brownian motion and each increment `M t - M s` (`s ≤ t`) is independent of `F s`.
Le Gall, GTM 274, Chapter 5, section "Lévy's characterization of Brownian motion", states the
result for continuous local martingales with quadratic variation `⟨M, M⟩_t = t`; this is its
special case for martingales, where `⟨M, M⟩_t = t` means that `M_t² - t` is a martingale. -/
public theorem Martingale.isBrownianReal_of_martingale_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hM2 : Martingale (fun t ω ↦ M t ω ^ 2 - t) F P) :
    IsBrownianReal M P ∧
      ∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (F s) P
    := by
  exact levy hM hcont h0 hM2

end MathlibExt.Probability.LevyCharacterizationWanted
