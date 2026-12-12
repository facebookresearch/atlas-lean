/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Limits of prefix-restricted Irwin sums

For base $b > 1$, digit $d < b$, and a positive prefix $n$, the reciprocal terms with exactly
$k$ occurrences of $d$ are summable for each $k$, and their sums tend to
$b \log(1 + 1/n)$. We first obtain the corresponding limit for the Irwin measure integrals with
any positive real offset. The layer-cake formula reduces it to convergence of interval masses.

## References

* Jean-François Burnol, *Measures for the Summation of Irwin Series*, INTEGERS 26 (2026),
  Article A11, Proposition 4 (p. 8), Proposition 9 (p. 16), and Theorem 3 (pp. 16–17).
  https://math.colgate.edu/~integers/aa11/aa11.pdf
-/

namespace MetaMathlibExt

open Filter MeasureTheory Set

private def reciprocalTail (a t : ℝ) : Set ℝ :=
  Ico 0 1 ∩ {x | t < (a + x)⁻¹}

private theorem reciprocalTail_eq_Ico {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    reciprocalTail a t = Ico 0 (min 1 (t⁻¹ - a)) := by
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    have hax : 0 < a + x := lt_of_lt_of_le ha (le_add_of_nonneg_right hx.1)
    have hlt : a + x < t⁻¹ := (lt_inv_comm₀ ht hax).mp hxt
    exact ⟨hx.1, lt_min hx.2 (by linarith)⟩
  · intro hx
    have hax : 0 < a + x := lt_of_lt_of_le ha (le_add_of_nonneg_right hx.1)
    obtain ⟨hx1, hxt⟩ := lt_min_iff.mp hx.2
    exact ⟨⟨hx.1, hx1⟩, (lt_inv_comm₀ ht hax).mpr (by linarith)⟩

private theorem integral_inv_add_eq_tail (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Ico (0 : ℝ) 1))] {a : ℝ} (ha : 0 < a) :
    (∫ x in Ico (0 : ℝ) 1, (a + x)⁻¹ ∂μ) =
      ∫ t in Ioo 0 a⁻¹, μ.real (reciprocalTail a t) := by
  have hmem : ∀ᵐ x ∂μ.restrict (Ico (0 : ℝ) 1), x ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  have hnneg : 0 ≤ᵐ[μ.restrict (Ico (0 : ℝ) 1)] fun x => (a + x)⁻¹ := by
    filter_upwards [hmem] with x hx
    exact inv_nonneg.mpr (add_nonneg ha.le hx.1)
  have hInt : Integrable (fun x => (a + x)⁻¹) (μ.restrict (Ico (0 : ℝ) 1)) := by
    refine (integrable_const a⁻¹).mono' (by fun_prop) ?_
    filter_upwards [hmem, hnneg] with x hx hnn
    rw [Real.norm_of_nonneg hnn]
    exact inv_anti₀ ha (le_add_of_nonneg_right hx.1)
  rw [hInt.integral_eq_integral_meas_lt hnneg]
  calc
    _ = ∫ t in Ioi 0, μ.real (reciprocalTail a t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change (μ.restrict (Ico (0 : ℝ) 1)).real {x | t < (a + x)⁻¹} =
        μ.real (reciprocalTail a t)
      rw [measureReal_restrict_apply' measurableSet_Ico, reciprocalTail, inter_comm]
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      intro t ht
      have hta : a⁻¹ ≤ t := le_of_not_gt (fun h => ht.2 ⟨ht.1, h⟩)
      rw [reciprocalTail_eq_Ico ha ht.1, Ico_eq_empty_of_le, measureReal_empty]
      exact (min_le_right _ _).trans (sub_nonpos.mpr ((inv_le_comm₀ ha ht.1).mp hta))

/-- **Reciprocal integrals against the Irwin measures.** For base $b > 1$, digit $d < b$, and a
real offset $a > 0$, the integral of $1/(a+x)$ over $[0,1)$ against the $k$-th Irwin measure
converges to $b \log(1+1/a)$ as $k$ tends to infinity. -/
public theorem tendsto_integral_inv_add_irwinMeasure
    (b d : ℕ) (hb : 1 < b) (hd : d < b) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => ∫ x in Ico (0 : ℝ) 1, (a + x)⁻¹ ∂irwinMeasure b d k hd)
      atTop (nhds ((b : ℝ) * Real.log (1 + 1 / a))) := by
  let μ (k : ℕ) := irwinMeasure b d k hd
  let (k : ℕ) : IsFiniteMeasure (μ k) :=
    isFiniteMeasure_irwinMeasure_of_summable b d k hd (summable_stringWeight b d k hb hd)
  have hlim : Tendsto (fun k : ℕ => ∫ t in Ioo 0 a⁻¹, (μ k).real (reciprocalTail a t))
      atTop (nhds (∫ t in Ioo 0 a⁻¹, (b : ℝ) * volume.real (reciprocalTail a t))) := by
    apply tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro k
      have hanti : Antitone (fun t : ℝ => (μ k).real (reciprocalTail a t)) := by
        intro s t hst
        exact measureReal_mono (fun x hx => ⟨hx.1, hst.trans_lt hx.2⟩)
      exact hanti.measurable.aestronglyMeasurable
    · refine ⟨b, Eventually.of_forall fun k => Eventually.of_forall fun t => ?_⟩
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono inter_subset_left).trans_eq (irwinMeasure_Ico_zero_one b d hb hd k)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := a⁻¹))]
        with t ht
      rw [reciprocalTail_eq_Ico ha ht.1]
      let u := min 1 (t⁻¹ - a)
      have hu : 0 < u := lt_min zero_lt_one (sub_pos.mpr ((lt_inv_comm₀ ht.1 ha).mp ht.2))
      have hsub : Ico 0 u ⊆ Ico 0 (1 : ℝ) :=
        fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
      have hs := (irwinMeasure_interval_convergence b d hb hd).2 (Ico 0 u)
        ⟨0, le_rfl, hu⟩ ordConnected_Ico hsub
      change Tendsto (fun k : ℕ => (μ k).real (Ico 0 u)) atTop
        (nhds ((b : ℝ) * volume.real (Ico 0 u)))
      simpa only [μ, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hu.le,
        csSup_Ico hu, csInf_Ico hu] using hs
  have hvol : (∫ x in Ico (0 : ℝ) 1, (a + x)⁻¹) = Real.log (1 + 1 / a) := by
    rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) a, add_zero,
      integral_inv_of_pos ha (by positivity), add_div, div_self ha.ne']
  have htarget : (∫ t in Ioo 0 a⁻¹, (b : ℝ) * volume.real (reciprocalTail a t)) =
      (b : ℝ) * Real.log (1 + 1 / a) := by
    rw [integral_const_mul, ← integral_inv_add_eq_tail volume ha, hvol]
  change Tendsto (fun k : ℕ => ∫ x in Ico (0 : ℝ) 1, (a + x)⁻¹ ∂μ k) _ _
  have htail (k : ℕ) := integral_inv_add_eq_tail (μ k) ha
  simpa only [htail, htarget] using hlim

/-- **Limit of the prefix-restricted Irwin sums.** Let $b > 1$, let $d < b$ be a digit and let $n$
be a positive integer. For every $k \ge 0$, the family of reciprocals $1/m$ of the positive
integers $m$ whose base-$b$ expansion begins with the base-$b$ expansion of $n$ and contains
exactly $k$ occurrences of $d$ is summable, and its sum tends to $b \log(1 + 1/n)$ as
$k \to \infty$.

Source: Jean-François Burnol, *Measures for the Summation of Irwin
Series*, INTEGERS 26 (2026), Article A11, Theorem 3. -/
public theorem leadingIrwinSum_tendsto
    (b d : ℕ) (hb : 1 < b) (hd : d < b) (n : ℕ) (hn : 0 < n) :
    (∀ k : ℕ, Summable (leadingReciprocalTerm b d k n)) ∧
    Tendsto (fun k : ℕ => leadingIrwinSum b d k n) atTop
      (nhds ((b : ℝ) * Real.log (1 + 1 / (n : ℝ)))) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k < digitCount b d n
    · exact (hasSum_zero (L := .unconditional ℕ)).congr_fun
        (fun m => leadingReciprocalTerm_eq_zero_of_lt_digitCount hb hn hk (m := m))
        |>.summable
    · have heq : digitCount b d n + (k - digitCount b d n) = k := by omega
      simpa only [heq] using
        (integral_eq_leadingReciprocal_hasSum b d hb hd n (k - digitCount b d n) hn).summable
  · apply (tendsto_add_atTop_iff_nat (digitCount b d n)).mp
    have hsum (k : ℕ) : leadingIrwinSum b d (k + digitCount b d n) n =
        ∫ x in Ico (0 : ℝ) 1, ((n : ℝ) + x)⁻¹ ∂irwinMeasure b d k hd := by
      rw [Nat.add_comm k, leadingIrwinSum_eq_tsum_support]
      have h := hasSum_subtype_support.mpr (integral_eq_leadingReciprocal_hasSum b d hb hd n k hn)
      refine (h.congr_fun fun m => ?_).tsum_eq
      exact (leadingReciprocalTerm_eq_one_div_of_ne_zero (Function.mem_support.mp m.property)).symm
    simpa only [hsum] using
      tendsto_integral_inv_add_irwinMeasure b d hb hd (by exact_mod_cast hn : (0 : ℝ) < n)

end MetaMathlibExt
