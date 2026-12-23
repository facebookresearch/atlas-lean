/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Summing Berger–Coburn blocks: the conjecture is false

In the normalization of `FockBergerCoburn` (`dμ = (2π)^{-1} e^{-|z|²/2} dA`,
`H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`), we sum translated, truncated and weighted copies
of the blocks `g_R` of `BergerCoburnBlock` into one admissible symbol `g` whose Toeplitz form is
bounded on the span of the coherent states while `H_{1/4} g` is unbounded. This refutes the
Berger–Coburn conjecture (Looi, arXiv:2601.20859v1, Theorem 1.2), in the direction
"Toeplitz bounded ⇏ heat transform bounded".

## Construction

Given blocks `h_k` (measurable, `|h_k| ≤ M_k`, Toeplitz constant `T_k` with `(k+1) T_k ≤ 2^{-k}`,
`Re H h_k ≥ 0`, `H h_k(0) = 1`, `h_k → 0` at infinity), put `c_k = k + 1` and pick `r_k` with
`|h_k| ≤ ε_k = 2^{-k}/(k+1)` off `B(0, r_k)` (Riemann–Lebesgue for `g_R`). Place disjoint disks
`A_k = B(x_k, r_k)` on the positive real axis with `x_k - r_k ≥ D_k = 4 √(c_k M_k)`, and set
`g = ∑_k 1_{A_k} c_k h_k(· - x_k)`.

* **Growth.** On `A_k`, `|g| ≤ c_k M_k ≤ e^{D_k²/16} ≤ e^{|w|²/16}`, so `g` is admissible and
  every integral below converges absolutely.
* **Toeplitz form.** The disks are disjoint, so
  `∫ g f φ̄ dμ = ∑_k c_k ∫_{A_k} h_k(· - x_k) f φ̄ dμ`.
  The full integral of the translate is at most `T_k ‖f‖ ‖φ‖` by Weyl covariance, and the part off
  `A_k` at most `ε_k ‖f‖ ‖φ‖`; so the whole form is at most `∑ 2 · 2^{-k} = 4` times `‖f‖ ‖φ‖`.
* **Heat transform.** The same splitting gives `H g = ∑_k c_k (H h_k(· - x_k) - e_k)` with
  `|e_k| ≤ ε_k`. Each `Re H h_k ≥ 0`, so no separation between the disks is needed:
  `Re H g(x_k) ≥ c_k - 2 = k - 1`.

## Main results

* `tendsto_blockSymbol_cocompact` : `g_R(z) → 0` as `|z| → ∞` (Riemann–Lebesgue on `ℂ × ℂ`).
* `exists_counterexample_of_blocks` : the summation step for any block sequence as above.
* `exists_counterexample` : an admissible symbol with bounded Toeplitz form and unbounded
  `H_{1/4}`.
* `MathlibExt.Analysis.BergerCoburnHeatFlowWanted.conjecture_refuted` : `¬ conjecture`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BergerCoburnSum

open MeasureTheory Complex Filter Topology
open MathlibExt.Analysis.BergerCoburnHeatFlowWanted
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
open scoped ComplexOrder

/-! ### Decay of the block (Riemann–Lebesgue) -/

/-- The frequency functional `(ξ, η) ↦ -⟨ξ - η, z⟩ / (2π)`, so that
`𝐞(-ℓ_z(ξ, η)) = e^{i⟨ξ - η, z⟩}`. -/
noncomputable def freqFunctional (z : ℂ) : StrongDual ℝ (ℂ × ℂ) :=
  (-(2 * Real.pi)⁻¹) • ((innerSL ℝ z).comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ - ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem freqFunctional_apply (z : ℂ) (p : ℂ × ℂ) :
    freqFunctional z p = -(2 * Real.pi)⁻¹ * inner ℝ z (p.1 - p.2) := by
  simp [freqFunctional]; ring

theorem norm_le_two_pi_mul_norm_freqFunctional (z : ℂ) :
    ‖z‖ ≤ 2 * Real.pi * ‖freqFunctional z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [norm_zero]; positivity
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h := (freqFunctional z).le_opNorm (z, 0)
  rw [freqFunctional_apply] at h
  simp only [sub_zero, real_inner_self_eq_norm_sq, Prod.norm_mk, norm_zero] at h
  rw [max_eq_left (norm_nonneg z), norm_mul, norm_neg, norm_inv, Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.norm_of_nonneg (by positivity)] at h
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [inv_mul_le_iff₀ hpi] at h
  nlinarith [norm_nonneg (freqFunctional z)]

theorem tendsto_freqFunctional :
    Tendsto freqFunctional (cocompact ℂ) (cocompact (StrongDual ℝ (ℂ × ℂ))) := by
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  have hpi : 0 < 2 * Real.pi := by positivity
  refine tendsto_atTop_mono (fun z => ?_)
    ((tendsto_norm_cobounded_atTop (E := ℂ)).atTop_div_const hpi)
  rw [div_le_iff₀ hpi, mul_comm]
  exact norm_le_two_pi_mul_norm_freqFunctional z

theorem fourierChar_neg_freqFunctional (z : ℂ) (p : ℂ × ℂ) :
    ((Real.fourierChar (-freqFunctional z p) : Circle) : ℂ) = planeWave (p.1 - p.2) z := by
  rw [Real.fourierChar_apply, freqFunctional_apply, planeWave, real_inner_comm]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Riemann–Lebesgue for the block:** `g_R(z) → 0` as `|z| → ∞`. -/
theorem tendsto_blockSymbol_cocompact (R : ℝ) :
    Tendsto (blockSymbol R) (cocompact ℂ) (𝓝 0) := by
  set s := Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R
  have hs : MeasurableSet s := measurableSet_ball.prod measurableSet_ball
  have hF : Integrable (s.indicator blockAmp) := by
    rw [integrable_indicator_iff hs]
    exact integrable_blockAmp R
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
  have h := (tendsto_integral_exp_smul_cocompact (s.indicator blockAmp)
    (volume : Measure (ℂ × ℂ))).comp tendsto_freqFunctional
  have heq : (fun z => ∫ v, Real.fourierChar (-(freqFunctional z) v) • s.indicator blockAmp v) =
      fun z => ∫ p, blockAmp p * planeWave (p.1 - p.2) z ∂blockMeasure R := by
    funext z
    have : (fun v => Real.fourierChar (-(freqFunctional z) v) • s.indicator blockAmp v) =
        s.indicator fun p => blockAmp p * planeWave (p.1 - p.2) z := by
      funext v
      by_cases hv : v ∈ s
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Circle.smul_def, smul_eq_mul,
          fourierChar_neg_freqFunctional, mul_comm]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
    rw [this, integral_indicator hs]
    rfl
  rw [Function.comp_def, heq] at h
  have h2 := h.const_mul (((blockArea R ^ 2)⁻¹ : ℝ) : ℂ)
  rw [mul_zero] at h2
  exact h2

/-! ### The summation step -/

section Sum

variable {h : ℕ → ℂ → ℂ} {M : ℕ → ℝ}

/-- The weights `c_k = k + 1`. -/
noncomputable def weight (k : ℕ) : ℝ := k + 1

/-- The truncation error allowed for block `k`: `ε_k = 2^{-k} / (k + 1)`. -/
noncomputable def errTol (k : ℕ) : ℝ := (1 / 2) ^ k / (k + 1)

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

theorem errTol_pos (k : ℕ) : 0 < errTol k := by unfold errTol; positivity

theorem weight_mul_errTol (k : ℕ) : weight k * errTol k = (1 / 2) ^ k := by
  unfold weight errTol; field_simp

/-- If `f` tends to `0` along `cocompact ℂ` and `0 < ε`, there exists `0 < r` such that
`‖f v‖ ≤ ε` whenever `r ≤ ‖v‖`. -/
theorem exists_decayRadius {f : ℂ → ℂ} (hf : Tendsto f (cocompact ℂ) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ v, r ≤ ‖v‖ → ‖f v‖ ≤ ε := by
  rw [← Metric.cobounded_eq_cocompact] at hf
  have hev := hf.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hε)
  obtain ⟨r, -, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 hev
  refine ⟨|r| + 1, by positivity, fun v hv => ?_⟩
  have := hr (show r ≤ ‖v‖ by linarith [le_abs_self r])
  simpa [Metric.mem_closedBall, dist_zero_right] using this

/-- The chosen decay radius. -/
noncomputable def radius (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) : ℝ :=
  (exists_decayRadius (hdec k) (errTol_pos k)).choose

theorem radius_pos (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) :
    0 < radius hdec k :=
  (exists_decayRadius (hdec k) (errTol_pos k)).choose_spec.1

theorem norm_le_errTol (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) {v : ℂ}
    (hv : radius hdec k ≤ ‖v‖) : ‖h k v‖ ≤ errTol k :=
  (exists_decayRadius (hdec k) (errTol_pos k)).choose_spec.2 v hv

variable (M) in
/-- The clearance `D_k = 4 √(c_k M_k)` between the origin and the disk `A_k`. -/
noncomputable def clearance (k : ℕ) : ℝ := 4 * Real.sqrt (weight k * M k)

theorem clearance_nonneg (k : ℕ) : 0 ≤ clearance M k := by unfold clearance; positivity

variable (M) in
/-- The left end `P_k = ∑_{j<k} (D_j + 2 r_j)` of the slot of block `k`. -/
noncomputable def slotStart (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (clearance M j + 2 * radius hdec j)

variable (M) in
/-- The centre `x_k = P_k + D_k + r_k` of the disk `A_k`. -/
noncomputable def center (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) : ℝ :=
  slotStart M hdec k + clearance M k + radius hdec k

variable (M) in
/-- The disk `A_k = B(x_k, r_k)`. -/
noncomputable def slot (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (k : ℕ) : Set ℂ :=
  Metric.ball ((center M hdec k : ℝ) : ℂ) (radius hdec k)

variable (M) in
/-- The summed symbol `g = ∑_k 1_{A_k} c_k h_k(· - x_k)`. -/
noncomputable def sumSymbol (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0)) (w : ℂ) : ℂ :=
  ∑' k, (slot M hdec k).indicator (fun w => (weight k : ℂ) * h k (w - center M hdec k)) w

variable (hdec : ∀ k, Tendsto (h k) (cocompact ℂ) (𝓝 0))

theorem slotStart_nonneg (k : ℕ) : 0 ≤ slotStart M hdec k :=
  Finset.sum_nonneg fun j _ => add_nonneg (clearance_nonneg j) (by
    have := radius_pos hdec j; positivity)

theorem slotStart_mono {j k : ℕ} (hjk : j < k) :
    slotStart M hdec j + clearance M j + 2 * radius hdec j ≤ slotStart M hdec k := by
  unfold slotStart
  rw [add_assoc, ← Finset.sum_range_succ (fun j => clearance M j + 2 * radius hdec j) j]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hjk)
    fun i _ _ => add_nonneg (clearance_nonneg i) (by have := radius_pos hdec i; positivity)

theorem measurableSet_slot (k : ℕ) : MeasurableSet (slot M hdec k) := measurableSet_ball

theorem slot_disjoint : Pairwise (Function.onFun Disjoint (slot M hdec)) := by
  have key : ∀ j k, j < k → Disjoint (slot M hdec j) (slot M hdec k) := by
    intro j k hjk
    refine Metric.ball_disjoint_ball ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := slotStart_mono (M := M) hdec hjk
    have h2 := clearance_nonneg (M := M) k
    have h3 : center M hdec j ≤ center M hdec k := by
      unfold center; have := radius_pos hdec k; have := radius_pos hdec j; linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    unfold center; linarith
  intro j k hne
  rcases lt_or_gt_of_ne hne with hjk | hjk
  · exact key j k hjk
  · exact (key k j hjk).symm

theorem clearance_le_norm_of_mem {k : ℕ} {w : ℂ} (hw : w ∈ slot M hdec k) :
    clearance M k ≤ ‖w‖ := by
  rw [slot, Metric.mem_ball, Complex.dist_eq] at hw
  have hc : ‖((center M hdec k : ℝ) : ℂ)‖ = center M hdec k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    unfold center; have := slotStart_nonneg (M := M) hdec k; have := clearance_nonneg (M := M) k
    have := radius_pos hdec k; linarith
  have htri : ‖((center M hdec k : ℝ) : ℂ)‖ ≤ ‖w - (center M hdec k : ℂ)‖ + ‖w‖ := by
    have := norm_sub_le w (w - (center M hdec k : ℂ))
    simp only [sub_sub_cancel] at this; linarith
  have := slotStart_nonneg (M := M) hdec k
  have hcen : center M hdec k = slotStart M hdec k + clearance M k + radius hdec k := rfl
  linarith

theorem le_norm_sub_center_of_notMem {k : ℕ} {w : ℂ} (hw : w ∉ slot M hdec k) :
    radius hdec k ≤ ‖w - (center M hdec k : ℂ)‖ := by
  rw [slot, Metric.mem_ball, Complex.dist_eq, not_lt] at hw
  exact hw

theorem term_eq_zero {j k : ℕ} {w : ℂ} (hw : w ∈ slot M hdec k) (hjk : j ≠ k) :
    (slot M hdec j).indicator (fun w => (weight j : ℂ) * h j (w - center M hdec j)) w = 0 :=
  Set.indicator_of_notMem (fun hj => Set.disjoint_left.1 (slot_disjoint hdec hjk) hj hw) _

theorem sumSymbol_of_mem {k : ℕ} {w : ℂ} (hw : w ∈ slot M hdec k) :
    sumSymbol M hdec w = (weight k : ℂ) * h k (w - center M hdec k) := by
  unfold sumSymbol
  rw [tsum_eq_single k fun j hjk => term_eq_zero hdec hw hjk, Set.indicator_of_mem hw]

theorem sumSymbol_of_forall_notMem {w : ℂ} (hw : ∀ k, w ∉ slot M hdec k) :
    sumSymbol M hdec w = 0 := by
  unfold sumSymbol
  simp [Set.indicator_of_notMem (hw _)]

theorem sumSymbol_eq_zero_of_notMem_iUnion {w : ℂ} (hw : w ∉ ⋃ k, slot M hdec k) :
    sumSymbol M hdec w = 0 :=
  sumSymbol_of_forall_notMem hdec fun k hk => hw (Set.mem_iUnion.2 ⟨k, hk⟩)

theorem hasSum_sumSymbol (w : ℂ) :
    HasSum (fun k => (slot M hdec k).indicator
      (fun w => (weight k : ℂ) * h k (w - center M hdec k)) w) (sumSymbol M hdec w) := by
  by_cases hw : ∃ k, w ∈ slot M hdec k
  · obtain ⟨k, hk⟩ := hw
    rw [sumSymbol_of_mem hdec hk]
    have := hasSum_single (f := fun j => (slot M hdec j).indicator
      (fun w => (weight j : ℂ) * h j (w - center M hdec j)) w) k
      fun j hjk => term_eq_zero hdec hk hjk
    rwa [Set.indicator_of_mem hk] at this
  · push Not at hw
    rw [sumSymbol_of_forall_notMem hdec hw]
    convert hasSum_zero with k
    exact Set.indicator_of_notMem (hw k) _

theorem measurable_sumSymbol (hmeas : ∀ k, Measurable (h k)) : Measurable (sumSymbol M hdec) := by
  refine measurable_of_tendsto_metrizable (f := fun n w => ∑ k ∈ Finset.range n,
    (slot M hdec k).indicator (fun w => (weight k : ℂ) * h k (w - center M hdec k)) w)
    (fun n => ?_) (tendsto_pi_nhds.2 fun w => (hasSum_sumSymbol hdec w).tendsto_sum_nat)
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_const.mul ((hmeas k).comp (measurable_id.sub_const _))).indicator
    (measurableSet_slot hdec k)

/-- **Growth bound:** for blocks `h` decaying at infinity (`hdec`) with `∀ k z, ‖h k z‖ ≤ M k`,
`‖sumSymbol M hdec w‖ ≤ Real.exp (‖w‖ ^ 2 / 16)` for every `w : ℂ`. -/
theorem norm_sumSymbol_le (hbdd : ∀ k z, ‖h k z‖ ≤ M k) (w : ℂ) :
    ‖sumSymbol M hdec w‖ ≤ Real.exp (‖w‖ ^ 2 / 16) := by
  by_cases hw : ∃ k, w ∈ slot M hdec k
  · obtain ⟨k, hk⟩ := hw
    rw [sumSymbol_of_mem hdec hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_pos k).le]
    have hM0 : 0 ≤ M k := (norm_nonneg _).trans (hbdd k 0)
    have hcM : 0 ≤ weight k * M k := mul_nonneg (weight_pos k).le hM0
    have hD := clearance_le_norm_of_mem hdec hk
    have hDsq : clearance M k ^ 2 / 16 = weight k * M k := by
      unfold clearance; rw [mul_pow, Real.sq_sqrt hcM]; ring
    calc weight k * ‖h k (w - center M hdec k)‖ ≤ weight k * M k :=
          mul_le_mul_of_nonneg_left (hbdd k _) (weight_pos k).le
      _ ≤ Real.exp (weight k * M k) := by linarith [Real.add_one_le_exp (weight k * M k)]
      _ = Real.exp (clearance M k ^ 2 / 16) := by rw [hDsq]
      _ ≤ Real.exp (‖w‖ ^ 2 / 16) := by
          gcongr
          exact clearance_nonneg k
  · push Not at hw
    rw [sumSymbol_of_forall_notMem hdec hw, norm_zero]
    positivity

theorem sq_norm_le_two_mul (w a : ℂ) : ‖w‖ ^ 2 ≤ 2 * ‖w - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
  have h1 : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by
    have := norm_add_le (w - a) a; simpa using this
  nlinarith [norm_nonneg w, norm_nonneg (w - a), norm_nonneg a, sq_nonneg (‖w - a‖ - ‖a‖)]

/-- **Admissibility:** for measurable blocks `h` decaying at infinity (`hdec`) with
`∀ k z, ‖h k z‖ ≤ M k`, the function `fun z => ‖sumSymbol M hdec z * coherent a z‖ ^ 2` is
`fockMeasure`-integrable for every `a : ℂ`. -/
theorem integrable_sumSymbol_mul_coherent_sq (hmeas : ∀ k, Measurable (h k))
    (hbdd : ∀ k z, ‖h k z‖ ≤ M k) (a : ℂ) :
    Integrable (fun z => ‖sumSymbol M hdec z * coherent a z‖ ^ 2) fockMeasure := by
  rw [integrable_fockMeasure_iff]
  have hg := measurable_sumSymbol (M := M) hdec hmeas
  have hc : Continuous (coherent a) := by unfold coherent; fun_prop
  refine Integrable.mono' (((integrable_exp_neg_mul_sq_norm_sub (c := 1 / 4) (by norm_num) a)
    ).const_mul ((2 * Real.pi)⁻¹ * Real.exp (‖a‖ ^ 2 / 4))) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact (measurable_fockDensity.smul ((hg.mul hc.measurable).norm.pow_const 2)
      ).aestronglyMeasurable
  · simp only [smul_eq_mul, norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg
      (fockDensity_nonneg z)]
    rw [mul_pow, mul_left_comm, fockDensity_mul_norm_coherent_sq]
    have hb := norm_sumSymbol_le hdec hbdd z
    have hb2 : ‖sumSymbol M hdec z‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2 / 8) := by
      calc ‖sumSymbol M hdec z‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2 / 16) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = Real.exp (‖z‖ ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hd0 := fockDensity_nonneg (z - a)
    calc ‖sumSymbol M hdec z‖ ^ 2 * fockDensity (z - a)
        ≤ Real.exp (‖z‖ ^ 2 / 8) * fockDensity (z - a) :=
          mul_le_mul_of_nonneg_right hb2 hd0
      _ ≤ (2 * Real.pi)⁻¹ * Real.exp (‖a‖ ^ 2 / 4) * Real.exp (-(1 / 4) * ‖z - a‖ ^ 2) := by
          unfold fockDensity
          rw [mul_left_comm, ← Real.exp_add, mul_assoc ((2 * Real.pi)⁻¹), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [sq_norm_le_two_mul z a]

/-- For measurable blocks `h` decaying at infinity (`hdec`) with `∀ k z, ‖h k z‖ ≤ M k`,
`sumSymbol M hdec * combo a c` lies in `L²(fockMeasure)`. -/
theorem memLp_sumSymbol_mul_combo (hmeas : ∀ k, Measurable (h k)) (hbdd : ∀ k z, ‖h k z‖ ≤ M k)
    {m : ℕ} (a c : Fin m → ℂ) :
    MemLp (fun z => sumSymbol M hdec z * combo a c z) 2 fockMeasure := by
  have hg := measurable_sumSymbol (M := M) hdec hmeas
  have hk : ∀ b, MemLp (fun z => sumSymbol M hdec z * coherent b z) 2 fockMeasure := fun b => by
    have hc : Continuous (coherent b) := by unfold coherent; fun_prop
    exact (memLp_two_iff_integrable_sq_norm (hg.mul hc.measurable).aestronglyMeasurable).2
      (integrable_sumSymbol_mul_coherent_sq hdec hmeas hbdd b)
  have : (fun z => sumSymbol M hdec z * combo a c z) =
      ∑ i, fun z => c i * (sumSymbol M hdec z * coherent (a i) z) := by
    funext z; simp [combo, Finset.mul_sum]; ring_nf
  rw [this]
  exact memLp_finsetSum' _ fun i _ => (hk (a i)).const_mul (c i)

theorem integrable_sumSymbol_form (hmeas : ∀ k, Measurable (h k)) (hbdd : ∀ k z, ‖h k z‖ ≤ M k)
    {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable (fun z => sumSymbol M hdec z * combo a c z * (starRingEnd ℂ) (combo b d z))
      fockMeasure := by
  have h1 := memLp_sumSymbol_mul_combo hdec hmeas hbdd a c
  have h2 := memLp_combo b d
  have hint := h1.norm.integrable_mul h2.norm
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact h1.aestronglyMeasurable.mul (continuous_conj.comp (continuous_combo b d)
      ).aestronglyMeasurable
  · simp [mul_assoc]

theorem integrable_sumSymbol_heat (hmeas : ∀ k, Measurable (h k)) (hbdd : ∀ k z, ‖h k z‖ ≤ M k)
    (z : ℂ) : Integrable fun w => sumSymbol M hdec w * (Real.exp (-‖z - w‖ ^ 2) : ℂ) := by
  have hg := measurable_sumSymbol (M := M) hdec hmeas
  refine Integrable.mono' (((integrable_exp_neg_mul_sq_norm_sub (c := 7 / 8) (by norm_num) z)
    ).const_mul (Real.exp (‖z‖ ^ 2 / 8))) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (hg.mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (norm_sumSymbol_le hdec hbdd w)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [norm_sub_rev z w]
    nlinarith [sq_norm_le_two_mul w z]

/-- The splitting on one slot: when `w ↦ h k (w - center M hdec k) * Φ w` is `μ`-integrable,
`∫_{A_k} g Φ = c_k (∫ h_k(· - x_k) Φ - ∫_{A_kᶜ} h_k(· - x_k) Φ)`. -/
theorem setIntegral_slot {μ : Measure ℂ} (Φ : ℂ → ℂ) (k : ℕ)
    (hΨ : Integrable (fun w => h k (w - center M hdec k) * Φ w) μ) :
    ∫ w in slot M hdec k, sumSymbol M hdec w * Φ w ∂μ =
      (weight k : ℂ) * ((∫ w, h k (w - center M hdec k) * Φ w ∂μ) -
        ∫ w in (slot M hdec k)ᶜ, h k (w - center M hdec k) * Φ w ∂μ) := by
  have hs := measurableSet_slot (M := M) hdec k
  rw [setIntegral_congr_fun hs (g := fun w => (weight k : ℂ) * (h k (w - center M hdec k) * Φ w))
    fun w hw => by simp only; rw [sumSymbol_of_mem hdec hw, mul_assoc]]
  rw [integral_const_mul, ← integral_add_compl hs hΨ, add_sub_cancel_right]

theorem hasSum_setIntegral_slot {μ : Measure ℂ} (Φ : ℂ → ℂ)
    (hint : Integrable (fun w => sumSymbol M hdec w * Φ w) μ) :
    HasSum (fun k => ∫ w in slot M hdec k, sumSymbol M hdec w * Φ w ∂μ)
      (∫ w, sumSymbol M hdec w * Φ w ∂μ) := by
  have h := hasSum_integral_iUnion (measurableSet_slot (M := M) hdec)
    (slot_disjoint (M := M) hdec) hint.integrableOn
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
    rw [sumSymbol_eq_zero_of_notMem_iUnion hdec hw, zero_mul]] at h

/-- **Toeplitz bound for the summed symbol:** if `h` is a sequence of measurable blocks decaying
at infinity (`hdec`) with `∀ k z, ‖h k z‖ ≤ M k` and Toeplitz constants `T k` satisfying
`∀ k, weight k * T k ≤ (1 / 2) ^ k`, then for all finite combinations `combo a c`, `combo b d` of
coherent states, `‖∫ z, sumSymbol M hdec z * combo a c z * conj (combo b d z) ∂fockMeasure‖ ≤`
`4 * l2Norm (combo a c) * l2Norm (combo b d)`. -/
theorem norm_integral_sumSymbol_combo_le (hmeas : ∀ k, Measurable (h k))
    (hbdd : ∀ k z, ‖h k z‖ ≤ M k) (T : ℕ → ℝ)
    (htoep : ∀ k (m m' : ℕ) (a c : Fin m → ℂ) (b d : Fin m' → ℂ),
      ‖∫ z, h k z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
        T k * l2Norm (combo a c) * l2Norm (combo b d))
    (hT : ∀ k, weight k * T k ≤ (1 / 2) ^ k)
    {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ‖∫ z, sumSymbol M hdec z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      4 * l2Norm (combo a c) * l2Norm (combo b d) := by
  set f := combo a c
  set φ := combo b d
  set L := l2Norm f * l2Norm φ
  have hfφ : Integrable (fun z => ‖f z‖ * ‖φ z‖) fockMeasure := by
    have := (memLp_combo a c).norm.integrable_mul (memLp_combo b d).norm
    simpa [Pi.mul_def] using this
  have hCS : ∫ z, ‖f z‖ * ‖φ z‖ ∂fockMeasure ≤ L :=
    integral_norm_mul_norm_le (memLp_combo a c) (memLp_combo b d)
  set Φ : ℂ → ℂ := fun z => f z * (starRingEnd ℂ) (φ z)
  have hint : Integrable (fun w => sumSymbol M hdec w * Φ w) fockMeasure := by
    simpa only [Φ, mul_assoc] using integrable_sumSymbol_form hdec hmeas hbdd a c b d
  have hsum := hasSum_setIntegral_slot hdec Φ hint
  have hgeo : HasSum (fun k : ℕ => 2 * L * (1 / 2) ^ k) (4 * L) := by
    have := hasSum_geometric_two.mul_left (2 * L)
    convert this using 1; ring
  have hL : 0 ≤ L := by
    unfold L l2Norm; positivity
  have hbound : ∀ k, ‖∫ w in slot M hdec k, sumSymbol M hdec w * Φ w ∂fockMeasure‖ ≤
      2 * L * (1 / 2) ^ k := by
    intro k
    have hM0 : 0 ≤ M k := (norm_nonneg _).trans (hbdd k 0)
    have hΨ : Integrable (fun w => h k (w - center M hdec k) * Φ w) fockMeasure := by
      refine (hfφ.const_mul (M k)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
      · exact (((hmeas k).comp (measurable_id.sub_const _)).aestronglyMeasurable).mul
          ((continuous_combo a c).mul (continuous_conj.comp (continuous_combo b d))
            ).aestronglyMeasurable
      · simp only [Φ, norm_mul, Complex.norm_conj, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbdd k _)
          (norm_nonneg _)) (norm_nonneg _)
    rw [setIntegral_slot hdec Φ k hΨ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_pos k).le]
    have h1 : ‖∫ w, h k (w - center M hdec k) * Φ w ∂fockMeasure‖ ≤ T k * L := by
      have := htoep k m m' (fun i => a i - (center M hdec k : ℂ))
        (fun i => c i * weylPhase (center M hdec k : ℂ) (a i))
        (fun i => b i - (center M hdec k : ℂ))
        (fun i => d i * weylPhase (center M hdec k : ℂ) (b i))
      rw [← weyl_combo, ← weyl_combo, l2Norm_weyl, l2Norm_weyl,
        ← integral_comp_sub_eq_weyl] at this
      simpa only [Φ, mul_assoc, L] using this
    have h2 : ‖∫ w in (slot M hdec k)ᶜ, h k (w - center M hdec k) * Φ w ∂fockMeasure‖ ≤
        errTol k * L := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ w in (slot M hdec k)ᶜ, ‖h k (w - center M hdec k) * Φ w‖ ∂fockMeasure
          ≤ ∫ w in (slot M hdec k)ᶜ, errTol k * (‖f w‖ * ‖φ w‖) ∂fockMeasure := by
            refine setIntegral_mono_on hΨ.norm.integrableOn (hfφ.const_mul _).integrableOn
              (measurableSet_slot hdec k).compl fun w hw => ?_
            simp only [Φ, norm_mul, Complex.norm_conj, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (norm_le_errTol hdec k (le_norm_sub_center_of_notMem hdec hw)) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ ∫ w, errTol k * (‖f w‖ * ‖φ w‖) ∂fockMeasure :=
            setIntegral_le_integral (hfφ.const_mul _)
              (Filter.Eventually.of_forall fun w => by
                have := errTol_pos k; positivity)
        _ = errTol k * ∫ w, ‖f w‖ * ‖φ w‖ ∂fockMeasure := integral_const_mul _ _
        _ ≤ errTol k * L := mul_le_mul_of_nonneg_left hCS (errTol_pos k).le
    calc weight k * ‖(∫ w, h k (w - center M hdec k) * Φ w ∂fockMeasure) -
          ∫ w in (slot M hdec k)ᶜ, h k (w - center M hdec k) * Φ w ∂fockMeasure‖
        ≤ weight k * (T k * L + errTol k * L) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
            (weight_pos k).le
      _ = weight k * T k * L + weight k * errTol k * L := by ring
      _ ≤ (1 / 2) ^ k * L + (1 / 2) ^ k * L := by
          rw [weight_mul_errTol]; gcongr; exact hT k
      _ = 2 * L * (1 / 2) ^ k := by ring
  have := hsum.norm_le_of_bounded hgeo hbound
  simpa only [Φ, mul_assoc, L] using this.trans_eq (by ring)

/-- **Lower bound on the real part of the summed heat transform:** if `h` is a sequence of
measurable blocks decaying at infinity (`hdec`) with `∀ k z, ‖h k z‖ ≤ M k`,
`∀ k z, 0 ≤ (heatTransform (h k) z).re`, and `∀ k, heatTransform (h k) 0 = 1`, then for every `k`,
`weight k - 2 ≤ (heatTransform (sumSymbol M hdec) (center M hdec k)).re`. -/
theorem re_heatTransform_sumSymbol_ge (hmeas : ∀ k, Measurable (h k))
    (hbdd : ∀ k z, ‖h k z‖ ≤ M k) (hpos : ∀ k z, 0 ≤ (heatTransform (h k) z).re)
    (hone : ∀ k, heatTransform (h k) 0 = 1) (k : ℕ) :
    weight k - 2 ≤ (heatTransform (sumSymbol M hdec) (center M hdec k)).re := by
  set z : ℂ := ((center M hdec k : ℝ) : ℂ)
  set Φ : ℂ → ℂ := fun w => (Real.exp (-‖z - w‖ ^ 2) : ℂ)
  have hint : Integrable (fun w => sumSymbol M hdec w * Φ w) :=
    integrable_sumSymbol_heat hdec hmeas hbdd z
  have hsum := (hasSum_setIntegral_slot hdec Φ hint).mul_left (Real.pi⁻¹ : ℂ)
  -- the terms
  set t : ℕ → ℂ := fun j => (Real.pi⁻¹ : ℂ) * ∫ w in slot M hdec j, sumSymbol M hdec w * Φ w
  have hΦint : Integrable Φ := by
    have := (integrable_exp_neg_mul_sq_norm_sub (c := 1) one_pos z)
    refine this.ofReal.congr (Filter.Eventually.of_forall fun w => ?_)
    simp [Φ, norm_sub_rev]
  have hterm : ∀ j, ∃ e : ℂ, ‖e‖ ≤ errTol j ∧
      t j = (weight j : ℂ) * (heatTransform (h j) (z - center M hdec j) - e) := by
    intro j
    have hM0 : 0 ≤ M j := (norm_nonneg _).trans (hbdd j 0)
    have hΨ : Integrable (fun w => h j (w - center M hdec j) * Φ w) := by
      refine (hΦint.norm.const_mul (M j)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
      · exact (((hmeas j).comp (measurable_id.sub_const _)).aestronglyMeasurable).mul
          hΦint.aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbdd j _) (norm_nonneg _)
    refine ⟨(Real.pi⁻¹ : ℂ) * ∫ w in (slot M hdec j)ᶜ, h j (w - center M hdec j) * Φ w,
      ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hb : ‖∫ w in (slot M hdec j)ᶜ, h j (w - center M hdec j) * Φ w‖ ≤
          errTol j * Real.pi := by
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ w in (slot M hdec j)ᶜ, ‖h j (w - center M hdec j) * Φ w‖
            ≤ ∫ w in (slot M hdec j)ᶜ, errTol j * Real.exp (-1 * ‖w - z‖ ^ 2) := by
              refine setIntegral_mono_on hΨ.norm.integrableOn
                ((integrable_exp_neg_mul_sq_norm_sub one_pos z).const_mul _).integrableOn
                (measurableSet_slot hdec j).compl fun w hw => ?_
              rw [norm_mul]
              simp only [Φ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              rw [norm_sub_rev z w, neg_one_mul]
              exact mul_le_mul_of_nonneg_right
                (norm_le_errTol hdec j (le_norm_sub_center_of_notMem hdec hw))
                (Real.exp_pos _).le
          _ ≤ ∫ w, errTol j * Real.exp (-1 * ‖w - z‖ ^ 2) :=
              setIntegral_le_integral
                ((integrable_exp_neg_mul_sq_norm_sub one_pos z).const_mul _)
                (Filter.Eventually.of_forall fun w => by have := errTol_pos j; positivity)
          _ = errTol j * Real.pi := by
              rw [integral_const_mul, integral_exp_neg_mul_sq_norm_sub one_pos, div_one]
      calc Real.pi⁻¹ * ‖∫ w in (slot M hdec j)ᶜ, h j (w - center M hdec j) * Φ w‖
          ≤ Real.pi⁻¹ * (errTol j * Real.pi) := by gcongr
        _ = errTol j := by field_simp
    · simp only [t]
      rw [setIntegral_slot hdec Φ j hΨ, ← heatTransform_comp_sub]
      unfold heatTransform
      ring
  -- real parts
  have hre := Complex.hasSum_re hsum
  have hlow : ∀ j, -(1 / 2) ^ j ≤ (t j).re := by
    intro j
    obtain ⟨e, he, hte⟩ := hterm j
    rw [hte, Complex.re_ofReal_mul, Complex.sub_re]
    have h1 := hpos j (z - center M hdec j)
    have h2 : e.re ≤ errTol j := (Complex.re_le_norm e).trans he
    have := weight_mul_errTol j
    nlinarith [weight_pos j]
  have hk : weight k - (1 / 2) ^ k ≤ (t k).re := by
    obtain ⟨e, he, hte⟩ := hterm k
    rw [hte, sub_self, hone, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    have h2 : e.re ≤ errTol k := (Complex.re_le_norm e).trans he
    have := weight_mul_errTol k
    nlinarith [weight_pos k]
  have hu := hre.add hasSum_geometric_two
  have hle := sum_le_hasSum {k} (fun j _ => by linarith [hlow j]) hu
  rw [Finset.sum_singleton] at hle
  have hH : heatTransform (sumSymbol M hdec) z =
      (Real.pi⁻¹ : ℂ) * ∫ w, sumSymbol M hdec w * Φ w := rfl
  rw [hH]
  linarith

include hdec in
/-- **The summation step.** Given measurable blocks `h k : ℂ → ℂ` decaying to `0` along
`cocompact ℂ` (`hdec`) with `∀ k z, ‖h k z‖ ≤ M k`, Toeplitz constants `T k` satisfying
`∀ k, ((k : ℝ) + 1) * T k ≤ (1 / 2) ^ k`, `∀ k z, 0 ≤ (heatTransform (h k) z).re`, and
`∀ k, heatTransform (h k) 0 = 1`, there exists a measurable `g : ℂ → ℂ` with
`∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure`, `ToeplitzBounded g`, and
`¬ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M`. -/
theorem exists_counterexample_of_blocks (hmeas : ∀ k, Measurable (h k))
    (hbdd : ∀ k z, ‖h k z‖ ≤ M k) (T : ℕ → ℝ)
    (htoep : ∀ k (m m' : ℕ) (a c : Fin m → ℂ) (b d : Fin m' → ℂ),
      ‖∫ z, h k z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
        T k * l2Norm (combo a c) * l2Norm (combo b d))
    (hT : ∀ k : ℕ, ((k : ℝ) + 1) * T k ≤ (1 / 2) ^ k)
    (hpos : ∀ k z, 0 ≤ (heatTransform (h k) z).re) (hone : ∀ k, heatTransform (h k) 0 = 1) :
    ∃ g : ℂ → ℂ, Measurable g ∧
      (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded g ∧ ¬ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M := by
  refine ⟨sumSymbol M hdec, measurable_sumSymbol (M := M) hdec hmeas,
    integrable_sumSymbol_mul_coherent_sq hdec hmeas hbdd,
    ⟨4, fun m m' a c b d => norm_integral_sumSymbol_combo_le hdec hmeas hbdd T htoep hT a c b d⟩,
    ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (B + 1)
  have h1 := re_heatTransform_sumSymbol_ge hdec hmeas hbdd hpos hone k
  have h2 := (Complex.re_le_norm _).trans (hB (center M hdec k))
  unfold weight at h1
  linarith

end Sum

/-! ### The counterexample -/

/-- The block radii `R_k = √2 (k + 1) 2^k`, so that `(k + 1) · √2 / R_k = 2^{-k}`. -/
noncomputable def blockRadius (k : ℕ) : ℝ := Real.sqrt 2 * (k + 1) * 2 ^ k

theorem blockRadius_pos (k : ℕ) : 0 < blockRadius k := by unfold blockRadius; positivity

theorem weight_mul_toeplitzConst (k : ℕ) :
    ((k : ℝ) + 1) * (Real.sqrt 2 / blockRadius k) = (1 / 2) ^ k := by
  unfold blockRadius
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  rw [← mul_pow]; norm_num

/-- **A counterexample to the forward Berger–Coburn implication** (cf. Looi, arXiv:2601.20859v1,
Theorem 1.2): there exists a measurable symbol `g : ℂ → ℂ` with
`Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure` for every `a : ℂ` such that
`ToeplitzBounded g` holds while `¬ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M`. -/
theorem exists_counterexample :
    ∃ g : ℂ → ℂ, Measurable g ∧
      (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded g ∧ ¬ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M :=
  exists_counterexample_of_blocks (h := fun k => blockSymbol (blockRadius k))
    (M := fun k => Real.exp (blockRadius k ^ 2))
    (fun k => tendsto_blockSymbol_cocompact (blockRadius k))
    (fun k => measurable_blockSymbol _) (fun k => norm_blockSymbol_le (blockRadius_pos k))
    (fun k => Real.sqrt 2 / blockRadius k)
    (fun k _ _ a c b d => norm_integral_blockSymbol_combo_le (blockRadius_pos k) a c b d)
    (fun k => (weight_mul_toeplitzConst k).le)
    (fun k z => by
      have := heatTransform_blockSymbol_nonneg (blockRadius k) z
      exact (Complex.le_def.1 this).1)
    (fun k => heatTransform_blockSymbol_zero (blockRadius_pos k))

end MathlibExt.Analysis.InnerProductSpace.BergerCoburnSum

namespace MathlibExt.Analysis.BergerCoburnHeatFlowWanted

/-- **The Berger–Coburn conjecture is false** (cf. Looi, arXiv:2601.20859v1, Theorem 1.2): the
equivalence between `ToeplitzBounded g` and uniform boundedness of `heatTransform g` fails for
some measurable `g : ℂ → ℂ` with `Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure` for
every `a : ℂ`. -/
theorem conjecture_refuted : ¬ conjecture := by
  intro hc
  obtain ⟨g, hm, hadm, htoep, hheat⟩ :=
    MathlibExt.Analysis.InnerProductSpace.BergerCoburnSum.exists_counterexample
  exact hheat ((hc g hm hadm).1 htoep)

end MathlibExt.Analysis.BergerCoburnHeatFlowWanted
