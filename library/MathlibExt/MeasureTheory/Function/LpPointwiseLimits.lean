/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Pointwise limits and convergence in $L^p$

The subsequence principle identifies a pointwise limit when it exists almost everywhere.
For $p=\infty$ the entire sequence converges uniformly away from a single null set. The
corresponding assertion for $L^1$ fails even for a sequence of nonnegative interval spikes.

## Further reading

See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282 (not read; unverified).
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal Topology

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-- **Identification of a pointwise limit from convergence in $L^p$.** Let $0<p\le\infty$ and
let $f_n,f$ be $L^p$ functions from a measure space into a normed abelian group. Let $g$ be
any function from that space into the same group.
If $\|f_n-f\|_p\to0$ and $f_n(x)\to g(x)$ almost everywhere, then $g=f$ almost everywhere.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 7B, Exercise 13 (not
read; unverified), stated there for $1\le p\le\infty$ and scalar-valued functions; the cases $0<p<1$
and values in a normed abelian group are derived here. See also Axler, Section 7B, Exercise 10
(result 7.23 on almost everywhere convergent subsequences, for $0<p<1$) (not read; unverified), and
R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Propositions 10.2(2) and 10.5, pp. 84–85
(not read; unverified). -/
theorem ae_eq_of_tendsto_lpNorm_sub_of_tendsto_ae {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : ℕ → X → E} {f g : X → E} (hF : ∀ n, MemLp (F n) p μ) (hf : MemLp f p μ)
    (h : Tendsto (fun n ↦ lpNorm (F n - f) p μ) atTop (𝓝 0))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x))) : g =ᵐ[μ] f := by
  have he : Tendsto (fun n ↦ eLpNorm (F n - f) p μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ofReal_lpNorm ((hF _).sub hf)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  obtain ⟨k, hmono, hk⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp he).exists_seq_tendsto_ae
  filter_upwards [hg, hk] with x hx hx'
  exact tendsto_nhds_unique (hx.comp hmono.tendsto_atTop) hx'

/-- **Uniform convergence off one null set at the infinite exponent.**
Let $(f_n)_{n\in\mathbb N}$ be a
sequence of functions and $f$ a function on the same measure space, all with values in a normed
abelian group. Suppose each $f_n-f$ is essentially
bounded and almost everywhere strongly measurable. If $\|f_n-f\|_\infty\to0$, there is
a measurable null set outside which $f_n$ tends uniformly to $f$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282 (not
read; unverified). -/
theorem exists_null_tendstoUniformlyOn_of_tendsto_lpNorm_top {F : ℕ → X → E} {f : X → E}
    (hF : ∀ n, MemLp (F n - f) ∞ μ)
    (h : Tendsto (fun n ↦ lpNorm (F n - f) ∞ μ) atTop (𝓝 0)) :
    ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ TendstoUniformlyOn F f atTop Nᶜ := by
  have hall : ∀ᵐ x ∂μ, ∀ n, ‖F n x - f x‖ ≤ lpNorm (F n - f) ∞ μ :=
    ae_all_iff.mpr fun n ↦ ae_le_lpNorm_exponent_top (hF n)
  obtain ⟨N, hN, hm, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨N, hm, hzero, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [h.eventually_lt_const hε] with n hn
  intro x hx
  have hgood : ∀ k, ‖F k x - f x‖ ≤ lpNorm (F k - f) ∞ μ := by
    by_contra hbad; exact hx (hN hbad)
  simpa only [dist_comm (f x), dist_eq_norm] using (hgood n).trans_lt hn

private noncomputable def cell (n j : ℕ) : Set ℝ :=
  Icc (j / ((n : ℝ) + 1) ^ 2) ((j + 1 : ℝ) / ((n : ℝ) + 1) ^ 2)

private noncomputable def spike (n j : ℕ) : ℝ → ℝ :=
  if j ≤ (n + 1) ^ 2 then (cell n j).indicator (fun _ ↦ (n : ℝ) + 1) else 0

private theorem spike_bound (n j : ℕ) :
    lpNorm (spike n j) 1 (volume.restrict (Icc (0 : ℝ) 1)) ≤ 1 / (n + 1 : ℝ) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  by_cases hj : j ≤ (n + 1) ^ 2
  · have hm : MeasurableSet (cell n j) := measurableSet_Icc
    rw [spike, ite_eq_left hj, lpNorm, eLpNorm_indicator_const (μ := volume.restrict _)
      hm.nullMeasurableSet one_ne_zero (by simp)]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ENNReal.toReal_mul,
      toReal_eNorm, Real.norm_eq_abs, abs_of_pos hn]
    have hv : volume (cell n j) ≠ ∞ := by rw [cell, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hb := ENNReal.toReal_mono hv (Measure.restrict_le_self (μ := volume) (s := Icc (0 : ℝ) 1)
      (cell n j))
    change _ ≤ volume.real (cell n j) at hb
    rw [cell, Real.volume_real_Icc_of_le (by gcongr; linarith)] at hb
    calc
      _ ≤ ((n : ℝ) + 1) * (((j : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 - j / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hb hn.le
      _ = _ := by field_simp; ring
  · simp [spike, hj, hn.le]

/-- **An $L^1$-null sequence unbounded above at every point of the closed unit interval.**
For Lebesgue measure restricted to $[0,1]$ there is a sequence of integrable real functions whose
$L^1$ norms converge to zero although at every $x\in[0,1]$ their values are unbounded above. The
functions are represented on the real line with the restricted measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 7B, Exercise 12 (not
read; unverified). -/
theorem exists_integrable_tendsto_lpNorm_zero_unbounded_everywhere :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, Integrable (F n) (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Tendsto (fun n ↦ lpNorm (F n) 1 (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ¬ BddAbove (range fun n ↦ F n x) := by
  let F (k : ℕ) := spike k.unpair.1 k.unpair.2
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    dsimp only [F, spike]; split
    · apply memLp_one_iff_integrable.mp
      apply memLp_indicator_const 1 (show MeasurableSet (cell k.unpair.1 k.unpair.2) from
        measurableSet_Icc).nullMeasurableSet
      right; finiteness
    · exact integrable_zero _ _ _
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨(max N ((N + 1) ^ 2) + 1) ^ 2, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
    by_cases hactive : k.unpair.2 ≤ (k.unpair.1 + 1) ^ 2
    · have hrow : N < k.unpair.1 := by
        by_contra! hrow
        have hcol : k.unpair.2 ≤ (N + 1) ^ 2 := hactive.trans (by gcongr)
        have hs := Nat.pair_lt_max_add_one_sq k.unpair.1 k.unpair.2
        rw [Nat.pair_unpair] at hs
        exact (not_lt_of_ge hk) (hs.trans_le (by gcongr))
      exact (spike_bound _ _).trans_lt ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hrow.le)).trans_lt hN)
    · simpa [F, spike, hactive] using hε
  · intro x hx ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    let M := (n + 1) ^ 2
    let j := ⌊x * M⌋₊
    have hM : (0 : ℝ) < M := by dsimp [M]; positivity
    have hlo : (j : ℝ) ≤ x * M := Nat.floor_le (mul_nonneg hx.1 hM.le)
    have hhi : x * M < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj : j ≤ M := by exact_mod_cast hlo.trans (mul_le_of_le_one_left hM.le hx.2)
    have hxcell : x ∈ cell n j := by
      change _ ≤ x ∧ x ≤ _
      exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa [M] using hlo),
        (le_div_iff₀ (by positivity)).mpr (by simpa [M] using hhi.le)⟩
    have hb' := hb (mem_range_self (Nat.pair n j))
    change F (Nat.pair n j) x ≤ b at hb'
    change j ≤ (n + 1) ^ 2 at hj
    simp only [F, Nat.unpair_pair, spike, ite_eq_left hj, indicator_of_mem hxcell] at hb'
    linarith

end MeasureTheory
