/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.PathwiseError
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.MartingaleMoments

/-!
# The strong error of the semi-discrete scheme

The pathwise bound `errBound` for the error of the scheme is `O(Δ)` in all moments, uniformly in
the step size `Δ ∈ (0, 1)` and in the solution (`momentO_errBound`): the maximum absolute value of
the error martingale by `momentO_sup_martingale`, the other terms because the envelope has all
exponential moments and `sup |B_u - B_{t_n}|` over a cell is `O(√Δ)`. This gives the strong error
bound `strong`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

omit [IsProbabilityMeasure P] in
/-- A random variable with all moments, as a constant family. -/
private theorem AllMoments.momentO {ι : Type*} {X : Ω → ℝ} (hX : AllMoments X P) :
    MomentO (fun _ : ι ↦ X) (fun _ ↦ 1) P :=
  ⟨fun _ ↦ hX.meas, fun j ↦ ⟨∫ ω, X ω ^ (2 * j) ∂P,
    integral_nonneg fun _ ↦ (even_two_mul j).pow_nonneg _, fun _ ↦
      ⟨hX.integrable_pow _, by simp⟩⟩⟩

/-! ### The increments of the error martingale -/

private theorem gridPt_mono (Δ : ℝ≥0) : Monotone (gridPt Δ) := fun i j hij ↦ by
  simp only [gridPt]
  gcongr

/-- The filtration `F` along the grid. -/
private noncomputable def gridFilt (F : Filtration ℝ≥0 mΩ) (Δ : ℝ≥0) : Filtration ℕ mΩ where
  seq n := F (gridPt Δ n)
  mono' _ _ hij := F.mono (gridPt_mono Δ hij)
  le' _ := F.le _

private theorem measurable_logOdds (K : ℝ) : Measurable (logOdds K) :=
  Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

/-- The weight `σK g'(y_t)` is known at time `t`. -/
private theorem measurable_weight (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    Measurable[F t] fun ω ↦ σ * K * logDriftD1 K b γ σ (logOdds K (I t ω)) :=
  ((continuous_logDriftD1 K b γ σ).measurable.comp
    ((measurable_logOdds K).comp (hI.adapted t))).const_mul _

/-- Almost surely, the weight at a time `t ≤ T` is at most a multiple of `e^U`, `U = envU`. -/
private theorem abs_weight_le (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {t T : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, |σ * K * logDriftD1 K b γ σ (logOdds K (I t ω))| ≤
      |σ * K * driftBd K β b γ σ * Real.exp (1 * envU K β b γ σ I₀ B T ω)| := by
  filter_upwards [abs_logOdds_le hB hp hI T] with ω hω
  have h1 := abs_logDriftD1_le hp ((le_abs_self _).trans (hω t ht)) (envU_nonneg hp B T ω)
  have h2 := driftBd_pos hp
  rw [abs_mul, mul_assoc (σ * K), abs_mul (σ * K), one_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (abs_nonneg _)

private theorem allMoments_weight (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    AllMoments (fun ω ↦ σ * K * logDriftD1 K b γ σ (logOdds K (I t ω))) P :=
  ((allMoments_exp_envU hB K β b γ σ I₀ (T := t + 1) (by positivity) 1).const_mul
    (σ * K * driftBd K β b γ σ)).of_abs_le
      ((measurable_weight hI t).mono (F.le t) le_rfl).aestronglyMeasurable
      (abs_weight_le hB hp hI (le_add_of_nonneg_right zero_le_one))

private theorem allMoments_errInc (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {Δ : ℝ≥0} (hΔ : 0 < Δ) (n : ℕ) :
    AllMoments (errInc B I K b γ σ Δ n) P :=
  (allMoments_weight hB hp hI (gridPt Δ n)).mul
    ((momentO_cellInt hB).allMoments (⟨Δ, hΔ⟩, gridPt Δ n))

private theorem measurable_errInc (hB : BM P F B) (hI : IsSISSolution P F B K β b γ σ I₀ I)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) {k n : ℕ} (hkn : k < n) :
    Measurable[F (gridPt Δ n)] (errInc B I K b γ σ Δ k) := by
  have hle : gridPt Δ k + Δ ≤ gridPt Δ n := by
    rw [← gridPt_succ]
    exact gridPt_mono Δ hkn
  exact ((measurable_weight hI (gridPt Δ k)).mono
    (F.mono ((le_add_of_nonneg_right bot_le).trans hle)) le_rfl).mul
      ((measurable_cellInt hB (gridPt Δ k) hΔ).mono (F.mono hle) le_rfl)

private theorem measurable_sum_errInc (hB : BM P F B) (hI : IsSISSolution P F B K β b γ σ I₀ I)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (n : ℕ) :
    Measurable[F (gridPt Δ n)] fun ω ↦ ∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω :=
  Finset.measurable_fun_sum _ fun _ hk ↦ measurable_errInc hB hI hΔ (Finset.mem_range.1 hk)

/-- Everything known at time `t_n` that has all moments is orthogonal to the `n`-th increment. -/
private theorem integral_mul_errInc (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {Δ : ℝ≥0} (hΔ : 0 < Δ) (n : ℕ) {X : Ω → ℝ}
    (hX : Measurable[F (gridPt Δ n)] X) (hXm : AllMoments X P) :
    ∫ ω, X ω * errInc B I K b γ σ Δ n ω ∂P = 0 := by
  have h := integral_mul_cellInt hB (gridPt Δ n) hΔ (hX.mul (measurable_weight hI (gridPt Δ n)))
    (hXm.mul (allMoments_weight hB hp hI (gridPt Δ n)))
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [errInc, Pi.mul_apply]
  ring

/-- The partial sums of the increments `errInc` are a martingale along the grid. -/
private theorem martingale_errInc (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω) (gridFilt F Δ) P := by
  have hint (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω) P :=
    (AllMoments.sum fun k _ ↦ allMoments_errInc hB hp hI hΔ k).integrable
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (measurable_sum_errInc hB hI hΔ n).stronglyMeasurable) hint fun n s hs ↦ ?_
  have hs' : MeasurableSet s := (gridFilt F Δ).le n s hs
  have hinc := allMoments_errInc hB hp hI hΔ n
  have h1 : ∫ ω in s, errInc B I K b γ σ Δ n ω ∂P = 0 := by
    have hXm : Measurable[F (gridPt Δ n)] (s.indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator hs
    have h := integral_mul_errInc hB hp hI hΔ n hXm
      ((AllMoments.const (P := P) 1).of_abs_le
        (hXm.mono (F.le _) le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s <;> simp [hω]))
    rw [← integral_indicator hs', ← h]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  simp only [Finset.sum_range_succ]
  rw [integral_add (hint n).integrableOn hinc.integrable.integrableOn, h1, add_zero]

/-! ### The error bound is of order `Δ` -/

/-- A step size in `(0, 1)` together with a solution: the constants are uniform over these. -/
private structure ErrIdx (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (K β b γ σ I₀ : ℝ) where
  step : ℝ≥0
  step_pos : 0 < step
  step_lt : step < 1
  sol : ℝ≥0 → Ω → ℝ
  isSol : IsSISSolution P F B K β b γ σ I₀ sol

/-- **The error bound is `O(Δ)`** in all moments, uniformly in the step size and the solution, if
the `N i` steps end by time `T`. -/
private theorem momentO_errBound (hB : BM P F B) (hp : Params K β b γ σ I₀) {T : ℝ≥0} (hT : 0 < T)
    (N : ErrIdx P F B K β b γ σ I₀ → ℕ) (hN : ∀ i, gridPt i.step (N i) ≤ T) :
    MomentO (fun i ↦ errBound B i.sol K β b γ σ I₀ i.step T (N i))
      (fun i ↦ (i.step : ℝ)) P := by
  have hΔ0 (i : ErrIdx P F B K β b γ σ I₀) : (0 : ℝ) < i.step := NNReal.coe_pos.2 i.step_pos
  have hΔ1 (i : ErrIdx P F B K β b γ σ I₀) : (i.step : ℝ) ≤ 1 := by exact_mod_cast i.step_lt.le
  have hNT (i : ErrIdx P F B K β b γ σ I₀) : (N i : ℝ) * i.step ≤ T := by
    have := NNReal.coe_le_coe.2 (hN i)
    rwa [gridPt, NNReal.coe_mul, NNReal.coe_natCast] at this
  have hexp (ι : Type _) (l : ℝ) : MomentO (fun (_ : ι) ω ↦
      Real.exp (l * envU K β b γ σ I₀ B T ω)) (fun _ ↦ 1) P :=
    (allMoments_exp_envU hB K β b γ σ I₀ hT l).momentO
  have hdet := MomentO.of_deterministic (P := P)
    fun i : ErrIdx P F B K β b γ σ I₀ ↦ (i.step : ℝ)
  -- the error martingale
  have hmart : MomentO (fun i ↦ errMax B i.sol K b γ σ i.step (N i))
      (fun i : ErrIdx P F B K β b γ σ I₀ ↦ (i.step : ℝ)) P := by
    refine momentO_sup_martingale (Δ := fun i ↦ (i.step : ℝ)) hΔ0 hΔ1 (N := N) hNT
      (𝒢 := fun i ↦ gridFilt F i.step) (h := fun i ↦ errInc B i.sol K b γ σ i.step)
      (fun i ↦ martingale_errInc hB hp i.isSol i.step_pos)
      (fun i ↦ allMoments_errInc hB hp i.isSol i.step_pos)
      (fun i j n ↦ integral_mul_errInc hB hp i.isSol i.step_pos n
        ((measurable_sum_errInc hB i.isSol i.step_pos n).pow_const j)
        ((AllMoments.sum fun k _ ↦ allMoments_errInc hB hp i.isSol i.step_pos k).pow j)) ?_
    have h1 := ((hexp {x : ErrIdx P F B K β b γ σ I₀ × ℕ // x.2 < N x.1} 1).const_mul
      (σ * K * driftBd K β b γ σ)).mul ((momentO_cellInt hB).reindex
        fun x : {x : ErrIdx P F B K β b γ σ I₀ × ℕ // x.2 < N x.1} ↦
          (⟨x.1.1.step, x.1.1.step_pos⟩, gridPt x.1.1.step x.1.2)) (fun _ ↦ zero_lt_one)
        (fun x ↦ mul_pos (hΔ0 x.1.1) (Real.sqrt_pos.2 (hΔ0 x.1.1)))
    refine (h1.of_abs_le (fun x ↦ (allMoments_errInc hB hp x.1.1.isSol x.1.1.step_pos _).meas)
      fun x ↦ ?_).mono (a := 1) (fun x ↦ ?_) fun x ↦ ?_
    · have hle : gridPt x.1.1.step x.1.2 ≤ T := (gridPt_mono _ x.2.le).trans (hN x.1.1)
      filter_upwards [abs_weight_le hB hp x.1.1.isSol hle] with ω hω
      rw [errInc, abs_mul _ (cellInt B _ _ ω), abs_mul _ (cellInt B _ _ ω)]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
    · exact mul_nonneg zero_le_one (mul_nonneg (hΔ0 x.1.1).le (Real.sqrt_nonneg _))
    · exact le_of_eq (by ring)
  -- the sum of the squared oscillations
  have hosc : MomentO (fun (i : ErrIdx P F B K β b γ σ I₀) ω ↦
      ∑ k ∈ Finset.range (N i), cellSup B (gridPt i.step k) i.step ω ^ 2) (fun _ ↦ 1) P := by
    have h1 := ((momentO_cellSup hB).reindex fun x : ErrIdx P F B K β b γ σ I₀ × ℕ ↦
      (⟨x.1.step, x.1.step_pos⟩, gridPt x.1.step x.2)).sq
        (fun x ↦ Real.sqrt_pos.2 (hΔ0 x.1))
    refine (MomentO.sum (δ := fun i : ErrIdx P F B K β b γ σ I₀ ↦ Real.sqrt (i.step : ℝ) ^ 2)
      h1 N).mono (a := T) (fun i ↦ by positivity) fun i ↦ ?_
    rw [Real.sq_sqrt (hΔ0 i).le, mul_one]
    exact hNT i
  -- the second-order terms
  have hsecond : MomentO (fun (i : ErrIdx P F B K β b γ σ I₀) ω ↦
      (T : ℝ) * i.step + i.step * ∑ k ∈ Finset.range (N i),
        cellSup B (gridPt i.step k) i.step ω ^ 2) (fun i ↦ (i.step : ℝ)) P :=
    (hdet.const_mul T).add ((hdet.mul hosc hΔ0 fun _ ↦ zero_lt_one).mono (a := 1)
      (fun i ↦ by have := (hΔ0 i).le; positivity) fun i ↦ le_of_eq (by ring))
  have hdefect := ((hexp (ErrIdx P F B K β b γ σ I₀) 3).mul hsecond (fun _ ↦ zero_lt_one)
    hΔ0).mono (ε := fun i ↦ (i.step : ℝ)) (a := 1)
      (fun i ↦ by have := (hΔ0 i).le; positivity) fun i ↦ le_rfl
  have hbad := (hdet.mul (hexp (ErrIdx P F B K β b γ σ I₀) 1) hΔ0 fun _ ↦ zero_lt_one).mono
    (ε := fun i ↦ (i.step : ℝ)) (a := 1)
      (fun i ↦ by have := (hΔ0 i).le; positivity) fun i ↦ le_of_eq (by ring)
  exact ((hmart.add (hdefect.const_mul (defectC K β b γ σ))).const_mul
    (K * (2 * Real.exp (2 * (σ ^ 2 * K ^ 2) * T)))).add (hbad.const_mul (K * (b + γ)))

omit [IsProbabilityMeasure P] in
private theorem errBound_nonneg (hp : Params K β b γ σ I₀) (B I : ℝ≥0 → Ω → ℝ) (Δ T : ℝ≥0) (N : ℕ)
    (ω : Ω) : 0 ≤ errBound B I K β b γ σ I₀ Δ T N ω := by
  have h1 := hp.K_pos
  have h2 : 0 < b + γ := by linarith [hp.γ_pos, hp.b_nonneg]
  have h3 := defectC_nonneg hp
  have h4 := errMax_nonneg B I K b γ σ Δ N ω
  have h5 : 0 ≤ ∑ k ∈ Finset.range N, cellSup B (gridPt Δ k) Δ ω ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6 := T.coe_nonneg
  have h7 := Δ.coe_nonneg
  unfold errBound
  positivity

/-- **The strong error bound.** Let `B` be as in `BM`, the parameters as in `Params`, and
`q, T > 0`. The `q`-th power of the maximal error over the grid points `t_0, …, t_⌈T / Δ⌉` has
expectation at most `C Δ^q`, with `C` independent of the step size `Δ ∈ (0, 1)` and of the SIS
solution driven by `B`. -/
theorem strong (hB : BM P F B) (hp : Params K β b γ σ I₀) {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    ∃ C : ℝ, ∀ (Δ : ℝ≥0) (_ : 0 < Δ) (_ : Δ < 1) (I : ℝ≥0 → Ω → ℝ),
      IsSISSolution P F B K β b γ σ I₀ I →
      ∫ ω, ((Finset.range (⌈T / (Δ : ℝ)⌉₊ + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le _))⟩
        (fun n => |schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω| ^ q)) ∂P
        ≤ C * (Δ : ℝ) ^ q := by
  set T' : ℝ≥0 := ⟨T + 1, by linarith⟩ with hT'
  have hT'0 : 0 < T' := by
    rw [← NNReal.coe_pos]
    change 0 < T + 1
    linarith
  have hN (i : ErrIdx P F B K β b γ σ I₀) : gridPt i.step ⌈T / (i.step : ℝ)⌉₊ ≤ T' := by
    have hΔ0 : (0 : ℝ) < i.step := NNReal.coe_pos.2 i.step_pos
    have hΔ1 : (i.step : ℝ) ≤ 1 := by exact_mod_cast i.step_lt.le
    rw [← NNReal.coe_le_coe, gridPt, NNReal.coe_mul, NNReal.coe_natCast]
    change _ ≤ T + 1
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hT.le hΔ0.le)).le
    calc (⌈T / (i.step : ℝ)⌉₊ : ℝ) * i.step ≤ (T / i.step + 1) * i.step :=
          mul_le_mul_of_nonneg_right h1 hΔ0.le
      _ = T + i.step := by
          rw [add_mul, div_mul_cancel₀ _ hΔ0.ne', one_mul]
      _ ≤ T + 1 := by linarith
  obtain ⟨C, hC⟩ := (momentO_errBound hB hp hT'0 (fun i ↦ ⌈T / (i.step : ℝ)⌉₊) hN).rpow
    (fun i ↦ NNReal.coe_pos.2 i.step_pos)
    (fun i ↦ Eventually.of_forall fun ω ↦ errBound_nonneg hp _ _ _ _ _ _) hq
  refine ⟨C, fun Δ hΔ0 hΔ1 I hI ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC ⟨Δ, hΔ0, hΔ1, I, hI⟩
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ ?_) hint ?_) hle
  · exact (Real.rpow_nonneg (abs_nonneg _) q).trans (Finset.le_sup' (fun n ↦
      |schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω| ^ q)
        (Finset.mem_range.2 (Nat.succ_pos _)))
  · filter_upwards [pathwise_error hB hp hI hΔ1.le (hN ⟨Δ, hΔ0, hΔ1, I, hI⟩)] with ω hω
    exact Finset.sup'_le _ _ fun n hn ↦ Real.rpow_le_rpow (abs_nonneg _)
      (hω n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) hq.le

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
