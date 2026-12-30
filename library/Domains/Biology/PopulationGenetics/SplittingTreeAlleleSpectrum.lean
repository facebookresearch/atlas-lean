/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Expected allelic frequency spectrum of a splitting tree at a fixed time

This module proves the exact finite-time formulas of Champagnat and Lambert (2012) for the
allelic partition of a splitting tree with lifetime law `PV` on `(0, ∞]`, birth rate `b > 0` and
neutral mutations at rate `ν > 0`
(`Domains.Biology.PopulationGenetics.SplittingTree`): the expected number of derived alleles
carried by exactly `k` individuals and the law of the number of carriers of the ancestral allele,
both given survival up to time `t`, the mean of the latter given the population size, and the
growth of the expected spectrum in the supercritical case.

## Main results

* `WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted.expected_alleleSpectrum`:
  the four statements above, in terms of the scale function `W` and the clonal scale function
  `clonalScale W ν`.

## Proof

The proof does not use the contour process. The tree is decomposed at the ancestor into its own
data and the independent subtrees of its children. The generating function of the number of living
individuals, and that of the number of living carriers of the ancestral allele, then solve an
integral equation whose solution is unique by a Gronwall argument and is explicit in terms of
`w = exp (∫ b p)`, with `p` the probability that the number is not zero. Both numbers therefore
have geometric laws given that they are positive; the number of living carriers of a labeled
mutation satisfies the unconditional identity `clone_gen` with a weight depending on its mutation
age `t - τ`, proved by induction on the label of the individual in which it occurs.
For fixed lifetimes and
births, the age of the allele of a living individual is an exponential variable of rate `ν` cut at
time `t`, which gives the mean of the number of ancestral carriers given the population size and
the expected spectrum. Uniqueness of Laplace transforms identifies `w` with the scale function
`W`, and the clonal version with `clonalScale W ν`. In the supercritical case `e^{-α t} W(t)` is
eventually monotone, since `p` is antitone, and its limit is read off the Laplace transform near
`α`.

Source: N. Champagnat and A. Lambert, *Splitting trees with neutral Poissonian mutations I: Small
families*, Stochastic Process. Appl. 122 (2012), 1003–1033; numbering of arXiv:1009.0680,
Section 2, Theorem 3.1, Theorem 3.4, Proposition 4.1, Corollaries 4.3 and 4.4, Proposition 5.1
and Remark 5.3 (not read; unverified).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted

open Domains.Biology.PopulationGenetics.SplittingTree

/-! ### Real-variable preliminaries -/

private theorem chain_integral {g φ φ' : ℝ → ℝ} (hg : ∀ a c, IntervalIntegrable g volume a c)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') (a c : ℝ) :
    ∫ s in a..c, φ' (∫ u in (0 : ℝ)..s, g u) * g s =
      φ (∫ u in (0 : ℝ)..c, g u) - φ (∫ u in (0 : ℝ)..a, g u) := by
  have hsplit : ∀ s, ∫ u in (0 : ℝ)..s, g u =
      (∫ u in (0 : ℝ)..a, g u) + ∫ u in a..s, g u := fun s =>
    (intervalIntegral.integral_add_adjacent_intervals (hg 0 a) (hg a s)).symm
  set A : ℝ := ∫ u in (0 : ℝ)..a, g u with hA
  set Q : ℝ → ℝ := fun s => ∫ u in a..s, g u with hQ
  have hQac : AbsolutelyContinuousOnInterval Q a c :=
    (hg a c).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨R, hR⟩ := hQac.exists_bound
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := A - R) (b := A + R)).exists_bound_of_continuousOn
    hφ'.continuousOn
  have hd : ∀ x, HasDerivAt (fun x => φ (A + x)) (φ' (A + x)) x := fun x => by
    simpa using (hφ (A + x)).comp_const_add A x
  have hlip : LipschitzOnWith K.toNNReal (fun x => φ (A + x)) (Icc (-R) R) := by
    refine (convex_Icc (-R) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
    have := hK (A + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact this.trans (Real.le_coe_toNNReal K)
  have hac : AbsolutelyContinuousOnInterval ((fun x => φ (A + x)) ∘ Q) a c :=
    hlip.comp_absolutelyContinuousOnInterval
      (fun x hx => abs_le.1 (by simpa using hR x hx)) hQac
  have hI := hac.integral_deriv_eq_sub
  have hQa : Q a = 0 := intervalIntegral.integral_same
  simp only [Function.comp_apply, hQa, add_zero] at hI
  rw [hsplit c, ← hI]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hg a c).ae_hasDerivAt_integral] with x hx hxm
  have h1 : HasDerivAt Q (g x) x := hx (uIoc_subset_uIcc hxm) a left_mem_uIcc
  rw [hsplit x]
  exact ((hd (Q x)).comp x h1).deriv.symm

private theorem gronwall_zero {δ : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hm : Measurable δ)
    (h0 : ∀ t, 0 ≤ δ t) (h1 : ∀ t, δ t ≤ 1)
    (h : ∀ t, 0 ≤ t → δ t ≤ b * ∫ s in (0 : ℝ)..t, δ s) (t : ℝ) (ht : 0 ≤ t) : δ t = 0 := by
  have hi : ∀ a c, IntervalIntegrable δ volume a c := fun a c =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [abs_of_nonneg (h0 t)] using h1 t)
  have hind : ∀ n : ℕ, ∀ t, 0 ≤ t → δ t ≤ (b * t) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro t _; simpa using h1 t
    | succ n ih =>
      intro t ht
      refine (h t ht).trans ?_
      have h3 : ∫ s in (0 : ℝ)..t, δ s ≤ ∫ s in (0 : ℝ)..t, b ^ n / n.factorial * s ^ n := by
        refine intervalIntegral.integral_mono_on ht (hi _ _)
          ((by fun_prop : Continuous fun s : ℝ => b ^ n / n.factorial * s ^ n).intervalIntegrable
            _ _) fun s hs => (ih s hs.1).trans_eq ?_
        rw [mul_pow]; ring
      rw [intervalIntegral.integral_const_mul, integral_pow] at h3
      refine (mul_le_mul_of_nonneg_left h3 hb).trans_eq ?_
      rw [Nat.factorial_succ]
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  refine le_antisymm ?_ (h0 t)
  exact ge_of_tendsto' (FloorSemiring.tendsto_pow_div_factorial_atTop (b * t))
    fun n => hind n t ht

/-- `z ^ x` for an extended count `x`, with the value `0` at `x = ∞`. -/
private noncomputable def pw (z : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then 0 else ENNReal.ofReal (z ^ x.toReal)

private theorem measurable_pw (z : ℝ) : Measurable (pw z) := by
  unfold pw
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (ENNReal.measurable_ofReal.comp ((measurable_const.pow ENNReal.measurable_toReal)))

private theorem pw_zero (z : ℝ) : pw z 0 = 1 := by simp [pw]

private theorem pw_add {z : ℝ} (hz : 0 ≤ z) (x y : ℝ≥0∞) : pw z (x + y) = pw z x * pw z y := by
  unfold pw
  by_cases hx : x = ∞
  · simp [hx]
  by_cases hy : y = ∞
  · simp [hy]
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (ENNReal.add_ne_top.2 ⟨hx, hy⟩),
    ENNReal.toReal_add hx hy, Real.rpow_add_of_nonneg hz ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg, ENNReal.ofReal_mul (Real.rpow_nonneg hz _)]

private theorem pw_natCast (z : ℝ) (n : ℕ) : pw z n = ENNReal.ofReal (z ^ n) := by
  simp [pw]

private theorem pw_le_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (x : ℝ≥0∞) : pw z x ≤ 1 := by
  unfold pw
  split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one hz hz1 ENNReal.toReal_nonneg)

private theorem coeff_unique {d : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |d n| ≤ C)
    (h : ∀ z, 0 ≤ z → z < 1 → HasSum (fun n => d n * z ^ n) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have key : ∀ z, 0 < z → z < 1 → |d n| ≤ C * z * (1 - z)⁻¹ := by
      intro z hz0 hz1
      have h1 : HasSum (fun i => d (i + n) * z ^ (i + n)) 0 := by
        have := (hasSum_nat_add_iff' (f := fun i => d i * z ^ i) n).2 (h z hz0.le hz1)
        rwa [Finset.sum_eq_zero, sub_zero] at this
        intro i hi
        rw [ih i (Finset.mem_range.1 hi), zero_mul]
      have h2 : HasSum (fun i => d (i + n) * z ^ i) 0 := by
        have := h1.mul_right ((z ^ n)⁻¹)
        rw [zero_mul] at this
        refine this.congr_fun ?_ |> fun h => h
        intro i
        have : z ^ n ≠ 0 := pow_ne_zero _ hz0.ne'
        rw [pow_add]
        field_simp
      have h3 : HasSum (fun i => d (i + 1 + n) * z ^ (i + 1)) (-d n) := by
        have := (hasSum_nat_add_iff' (f := fun i => d (i + n) * z ^ i) 1).2 h2
        simpa using this
      have h4 : HasSum (fun i => C * z * z ^ i) (C * z * (1 - z)⁻¹) :=
        (hasSum_geometric_of_lt_one hz0.le hz1).mul_left _
      rw [← abs_neg, ← h3.tsum_eq, ← h4.tsum_eq, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · refine h4.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz0, pow_succ']
        calc _ ≤ C * (z * z ^ i) := by gcongr; exact hC _
          _ = _ := by ring
      · refine (h4.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_).tsum_le_tsum
          (fun i => ?_) h4.summable <;>
        · rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz0, pow_succ']
          calc _ ≤ C * (z * z ^ i) := by gcongr; exact hC _
            _ = _ := by ring
    have ht : Tendsto (fun z : ℝ => C * z * (1 - z)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Tendsto (fun z : ℝ => C * z * (1 - z)⁻¹) (𝓝 0) (𝓝 (C * 0 * (1 - 0)⁻¹)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mul
          (((continuous_const.sub continuous_id).tendsto 0).inv₀ (by simp : (1 : ℝ) - 0 ≠ 0))
      rw [mul_zero, zero_mul] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine abs_eq_zero.1 (le_antisymm (ge_of_tendsto ht ?_) (abs_nonneg _))
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with z hz
    exact key z hz.1 hz.2

private theorem law_of_pgf {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hint : ∀ ω, X ω = ∞ ∨ ∃ n : ℕ, X ω = n) {w u : ℝ} (hw : 1 ≤ w) (hu : 0 ≤ u) (huw : u ≤ w)
    (h : ∀ z, 0 ≤ z → z < 1 → ∫⁻ ω, pw z (X ω) ∂μ =
      ENNReal.ofReal ((z + (1 - z) * u) / (z + (1 - z) * w))) :
    (∀ n : ℕ, μ {ω | X ω = (n + 1 : ℕ)} =
      ENNReal.ofReal ((1 - 1 / w) ^ n / w ^ 2 * (w - u))) ∧
    μ {ω | X ω = ∞} = 0 ∧ ∫⁻ ω, X ω ∂μ = ENNReal.ofReal (w - u) := by
  have hw0 : 0 < w := by linarith
  set r : ℝ := 1 - 1 / w with hr
  have hr0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hw0]; exact hw
  have hr1 : r < 1 := by rw [hr]; have : 0 < 1 / w := by positivity
                         linarith
  have hm : ∀ n : ℕ, MeasurableSet {ω | X ω = n} := fun n => hX (measurableSet_singleton _)
  have hexp : ∀ g : ℝ≥0∞ → ℝ≥0∞, g ∞ = 0 → ∫⁻ ω, g (X ω) ∂μ = ∑' n : ℕ, g n * μ {ω | X ω = n} := by
    intro g hg
    have : ∀ ω, g (X ω) = ∑' n : ℕ, {ω | X ω = n}.indicator (fun _ => g n) ω := by
      intro ω
      rcases hint ω with h' | ⟨m, h'⟩
      · rw [h', hg, eq_comm, tsum_eq_zero_iff]
        intro n
        exact indicator_of_notMem (by change ¬ X ω = n; simp [h']) _
      · rw [tsum_eq_single m]
        · rw [indicator_of_mem (by exact h'), h']
        · intro n hn
          refine indicator_of_notMem ?_ _
          change ¬ X ω = n
          rw [h']
          exact fun h'' => hn (by exact_mod_cast h''.symm)
    simp_rw [this]
    rw [lintegral_tsum fun n => (measurable_const.indicator (hm n)).aemeasurable]
    exact tsum_congr fun n => by rw [lintegral_indicator_const (hm n)]
  set c : ℕ → ℝ := fun n => match n with
    | 0 => u / w
    | n + 1 => r ^ n / w ^ 2 * (w - u) with hcdef
  have hc0 : ∀ n, 0 ≤ c n := by
    intro n
    cases n with
    | zero => exact div_nonneg hu hw0.le
    | succ n => exact mul_nonneg (by positivity) (sub_nonneg.2 huw)
  have hcsum : ∀ z, 0 ≤ z → z ≤ 1 →
      HasSum (fun n => c n * z ^ n) ((z + (1 - z) * u) / (z + (1 - z) * w)) := by
    intro z hz0 hz1
    have hG : 0 < z + (1 - z) * w := by nlinarith
    have hrz : r * z < 1 := by nlinarith
    have h1 : HasSum (fun n => c (n + 1) * z ^ (n + 1)) ((w - u) * z / w ^ 2 * (1 - r * z)⁻¹) := by
      refine ((hasSum_geometric_of_lt_one (by positivity) hrz).mul_left
        ((w - u) * z / w ^ 2)).congr_fun ?_ |> fun h => h
      intro n
      simp only [hcdef]
      rw [mul_pow]
      ring
    have h2 := (hasSum_nat_add_iff (f := fun n => c n * z ^ n) 1).1 h1
    convert h2 using 1
    have h3 : 1 - r * z = (z + (1 - z) * w) / w := by rw [hr]; field_simp; ring
    rw [h3]
    simp only [Finset.range_one, Finset.sum_singleton, hcdef, pow_zero, mul_one]
    field_simp
    ring
  have hle : ∀ n : ℕ, μ {ω | X ω = n} ≠ ∞ := fun n => measure_ne_top _ _
  have hlaw : ∀ n : ℕ, μ {ω | X ω = n} = ENNReal.ofReal (c n) := by
    intro n
    have hd : ∀ z, 0 ≤ z → z < 1 →
        HasSum (fun n : ℕ => ((μ {ω | X ω = n}).toReal - c n) * z ^ n) 0 := by
      intro z hz0 hz1
      have h1 := h z hz0 hz1
      rw [hexp (pw z) (by simp [pw])] at h1
      have h2 : ∀ n : ℕ, pw z n * μ {ω | X ω = n} =
          ENNReal.ofReal (z ^ n * (μ {ω | X ω = n}).toReal) := fun n => by
        rw [pw_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hle n)]
      have h3 : HasSum (fun n : ℕ => z ^ n * (μ {ω | X ω = n}).toReal)
          ((z + (1 - z) * u) / (z + (1 - z) * w)) := by
        have hG : 0 ≤ (z + (1 - z) * u) / (z + (1 - z) * w) :=
          div_nonneg (by nlinarith) (by nlinarith)
        have h4 : ∑' n : ℕ, ENNReal.ofReal (z ^ n * (μ {ω | X ω = n}).toReal) ≠ ∞ := by
          simp_rw [← h2]; rw [h1]; exact ENNReal.ofReal_ne_top
        have h5 : Summable fun n : ℕ => z ^ n * (μ {ω | X ω = n}).toReal := by
          have := ENNReal.summable_toReal h4
          refine this.congr fun n => ENNReal.toReal_ofReal (by positivity)
        have h6 : ENNReal.ofReal (∑' n : ℕ, z ^ n * (μ {ω | X ω = n}).toReal) =
            ENNReal.ofReal ((z + (1 - z) * u) / (z + (1 - z) * w)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h5, ← h1]
          exact tsum_congr fun n => (h2 n).symm
        rw [ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => by positivity) hG] at h6
        rw [← h6]
        exact h5.hasSum
      have h7 := h3.sub (hcsum z hz0 hz1.le)
      rw [sub_self] at h7
      refine h7.congr_fun ?_ |> fun h => h
      intro n
      ring
    have hbd : ∀ n : ℕ, |(μ {ω | X ω = n}).toReal - c n| ≤ 1 + (1 + w) := by
      intro n
      have h1 : (μ {ω | X ω = n}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {ω | X ω = n}))
        simpa using this
      have h2 : c n ≤ 1 + w := by
        cases n with
        | zero => exact ((div_le_one hw0).2 huw).trans (by linarith)
        | succ n =>
          have h3 : r ^ n / w ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact (pow_le_one₀ hr0 hr1.le).trans (one_le_pow₀ hw)
          calc c (n + 1) = r ^ n / w ^ 2 * (w - u) := rfl
            _ ≤ 1 * (w - u) := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 huw)
            _ ≤ 1 + w := by linarith
      rw [abs_le]
      constructor <;> linarith [hc0 n, ENNReal.toReal_nonneg (a := μ {ω | X ω = n})]
    have := coeff_unique hbd hd n
    rw [← ENNReal.ofReal_toReal (hle n), sub_eq_zero.1 this]
  have htot : ∑' n : ℕ, ENNReal.ofReal (c n) = 1 := by
    have h1 := hcsum 1 zero_le_one le_rfl
    simp only [one_pow, mul_one, sub_self, zero_mul, add_zero, div_one] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
  have htop : μ {ω | X ω = ∞} = 0 := by
    have hmt : MeasurableSet {ω | X ω = ∞} := hX (measurableSet_singleton _)
    have h1 := hexp (fun x => if x = ∞ then 0 else 1) (by simp)
    simp only [ENNReal.natCast_ne_top, ↓reduceIte, one_mul, hlaw, htot] at h1
    have h2 : ∀ ω, (if X ω = ∞ then (0 : ℝ≥0∞) else 1) = {ω | X ω = ∞}ᶜ.indicator 1 ω := by
      intro ω
      by_cases h' : X ω = ∞
      · rw [ite_eq_left h', indicator_of_notMem (by simpa using h')]
      · rw [ite_eq_right h', indicator_of_mem (by simpa using h')]; rfl
    simp_rw [h2] at h1
    rw [lintegral_indicator_one hmt.compl] at h1
    exact (prob_compl_eq_one_iff hmt).1 h1
  refine ⟨fun n => hlaw (n + 1), htop, ?_⟩
  have hae : ∀ᵐ ω ∂μ, X ω = (if X ω = ∞ then 0 else X ω) := by
    have : ∀ᵐ ω ∂μ, X ω ≠ ∞ := by rw [ae_iff]; simpa using htop
    filter_upwards [this] with ω hω
    rw [ite_eq_right hω]
  rw [lintegral_congr_ae hae, hexp (fun x => if x = ∞ then 0 else x) (by simp)]
  simp only [ENNReal.natCast_ne_top, ↓reduceIte, hlaw]
  have h1 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) ((1 - r)⁻¹ ^ 2) := by
    have ha := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_of_nonneg hr0])
    have hb := hasSum_geometric_of_lt_one hr0 hr1
    convert ha.add hb using 1
    · funext n; ring
    · have : 1 - r ≠ 0 := by linarith
      field_simp
      ring
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * c n) (w - u) := by
    rw [← hasSum_nat_add_iff' 1]
    convert h1.mul_left ((w - u) / w ^ 2) using 1
    · funext n
      simp only [hcdef]
      push_cast
      ring
    · have : 1 - r = 1 / w := by rw [hr]; ring
      rw [this]
      simp
      field_simp
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg n.cast_nonneg (hc0 n))
    h2.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]

private theorem laplace_cont_zero {D : ℝ → ℝ}
    (hi : IntegrableOn D (Ioi 0)) (h : ∀ n : ℕ, ∫ r in Ioi 0, Real.exp (-r) ^ n * D r = 0)
    (f : C(Icc (0 : ℝ) 1, ℝ)) (F : ℝ → ℝ) (hF : Continuous F)
    (hfF : ∀ y : Icc (0 : ℝ) 1, f y = F y) :
    ∫ r in Ioi 0, F (Real.exp (-r)) * D r = 0 := by
  have hmem : ∀ r ∈ Ioi (0 : ℝ), Real.exp (-r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hr))⟩
  have hint : ∀ H : ℝ → ℝ, Continuous H →
      IntegrableOn (fun r => H (Real.exp (-r)) * D r) (Ioi 0) := by
    intro H hH
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hH.continuousOn
    refine Integrable.bdd_mul (c := C) hi
      (by fun_prop : Continuous fun r => H (Real.exp (-r))).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => hC _ (hmem r hr))
  have hpoly : ∀ p : Polynomial ℝ, ∫ r in Ioi 0, p.eval (Real.exp (-r)) * D r = 0 := by
    intro p
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun n _ => ?_
      simp_rw [mul_assoc]
      rw [integral_const_mul, h n, mul_zero]
    · intro n _
      exact hint (fun y => p.coeff n * y ^ n) (by fun_prop)
  have hbound : ∀ ε > 0, |∫ r in Ioi 0, F (Real.exp (-r)) * D r| ≤ ε * ∫ r in Ioi 0, |D r| := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
    have h1 : ∫ r in Ioi 0, F (Real.exp (-r)) * D r =
        ∫ r in Ioi 0, (F (Real.exp (-r)) - p.eval (Real.exp (-r))) * D r := by
      simp_rw [sub_mul]
      rw [integral_sub (hint F hF) (hint _ p.continuous), hpoly p, sub_zero]
    rw [h1, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.abs.const_mul ε) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 := (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn _ - f)
      ⟨_, hmem r hr⟩).trans hp.le
    rw [ContinuousMap.sub_apply, hfF, norm_sub_rev] at h2
    exact h2
  have h0 : 0 ≤ ∫ r in Ioi 0, |D r| := integral_nonneg fun _ => abs_nonneg _
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
  have h3 := hbound (η / ((∫ r in Ioi 0, |D r|) + 1)) (by positivity)
  refine h3.trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

private theorem laplace_unique {D : ℝ → ℝ} (hc : ContinuousOn D (Ici 0)) {X : ℝ}
    (h : ∀ x, X ≤ x → IntegrableOn (fun r => Real.exp (-(x * r)) * D r) (Ioi 0) ∧
      ∫ r in Ioi 0, Real.exp (-(x * r)) * D r = 0) (r : ℝ) (hr : 0 ≤ r) : D r = 0 := by
  set E : ℝ → ℝ := fun r => Real.exp (-(X * r)) * D r with hE
  have hEi : IntegrableOn E (Ioi 0) := (h X le_rfl).1
  have hE0 : ∀ n : ℕ, ∫ r in Ioi 0, Real.exp (-r) ^ n * E r = 0 := by
    intro n
    refine Eq.trans ?_ (h (X + n) (by simp)).2
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [hE]
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have hae : ∀ᵐ r, r ∈ Ioi (0 : ℝ) → E r = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hEi.locallyIntegrableOn fun g hg hgc hgs => ?_
    set F : ℝ → ℝ := fun y => if y ≤ 0 then 0 else g (-Real.log y) with hF
    have hFc : Continuous F := by
      obtain ⟨M, hM⟩ := hgc.isCompact.bddAbove
      have hzero : ∀ s, M < s → g s = 0 := fun s hs =>
        image_eq_zero_of_notMem_tsupport fun hs' => absurd (hM hs') (not_le.2 hs)
      rw [continuous_iff_continuousAt]
      intro y
      rcases lt_or_ge 0 y with hy | hy
      · have h1 : ContinuousAt (fun y => g (-Real.log y)) y :=
          hg.continuous.continuousAt.comp (Real.continuousAt_log hy.ne').neg
        refine h1.congr ?_
        filter_upwards [lt_mem_nhds hy] with x hx
        simp [hF, not_le.2 hx]
      · have h1 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y := continuousAt_const
        refine h1.congr ?_
        filter_upwards [gt_mem_nhds (lt_of_le_of_lt hy (Real.exp_pos (-(M + 1))))] with x hx
        by_cases hx0 : x ≤ 0
        · simp [hF, hx0]
        · have hx1 : Real.log x < -(M + 1) := (Real.log_lt_iff_lt_exp (not_le.1 hx0)).2 hx
          simp only [hF, hx0, ↓reduceIte]
          exact (hzero _ (by linarith)).symm
    have h2 := laplace_cont_zero hEi hE0 ⟨fun y => F y, hFc.comp continuous_subtype_val⟩ F hFc
      fun _ => rfl
    have h3 : ∀ r, F (Real.exp (-r)) = g r := fun r => by
      simp [hF, not_le.2 (Real.exp_pos (-r))]
    simp_rw [h3] at h2
    rw [← h2]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h' => hr (hgs h'), zero_smul]
  have h4 : D =ᵐ[volume.restrict (Ici 0)] fun _ => 0 := by
    rw [Filter.EventuallyEq, restrict_Ioi_eq_restrict_Ici.symm, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with r hr hr0
    exact (mul_eq_zero.1 (hr hr0)).resolve_left (Real.exp_pos _).ne'
  exact Measure.eqOn_of_ae_eq h4 hc continuousOn_const (by simp) hr

/-! ### The integral equation for generating functions -/

/-- The time left up to `t` after a life of length `r`, and `0` if that life reaches `t`. -/
private noncomputable def bk (t : ℝ) (r : ℝ≥0∞) : ℝ :=
  if ENNReal.ofReal t ≤ r then 0 else t - r.toReal

private theorem bk_mem {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0∞) : 0 ≤ bk t r ∧ bk t r ≤ t := by
  unfold bk
  split_ifs with h
  · exact ⟨le_rfl, ht⟩
  · have h1 : r.toReal < t := by
      have := (ENNReal.toReal_lt_toReal (ne_top_of_lt (not_le.1 h)) ENNReal.ofReal_ne_top).2
        (not_le.1 h)
      rwa [ENNReal.toReal_ofReal ht] at this
    exact ⟨by linarith, by linarith [ENNReal.toReal_nonneg (a := r)]⟩

private theorem measurable_bk (t : ℝ) : Measurable (bk t) :=
  Measurable.ite measurableSet_Ici measurable_const
    (measurable_const.sub ENNReal.measurable_toReal)

/-- The candidate scale function `exp (∫_0^t b p)` built from a survival probability `p`. -/
private noncomputable def wf (b : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, b * p s)

/-- The denominator `z + (1 - z) w` of the geometric generating function. -/
private noncomputable def Gz (z w : ℝ) : ℝ := z + (1 - z) * w

private theorem Gz_pos {z w : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (hw : 0 < w) : 0 < Gz z w := by
  unfold Gz; nlinarith [mul_pos (sub_pos.2 hz1) hw]

section core

variable {b : ℝ} {p : ℝ → ℝ}

private theorem ii_of_bdd {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (h : ∀ s, |f s| ≤ C)
    (a c : ℝ) : IntervalIntegrable f volume a c :=
  (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun t => by
      change ‖f t‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (h t).trans (le_abs_self C))

private theorem continuous_wf (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) :
    Continuous (wf b p) :=
  Real.continuous_exp.comp (intervalIntegral.continuous_primitive
    (fun a c => (ii_of_bdd hm (C := 1) (fun s => by rw [abs_of_nonneg (h0 s)]; exact h1 s)
      a c).const_mul b) 0)

private theorem wf_pos (b : ℝ) (p : ℝ → ℝ) (t : ℝ) : 0 < wf b p t := Real.exp_pos _

private theorem wf_zero (b : ℝ) (p : ℝ → ℝ) : wf b p 0 = 1 := by simp [wf]

private theorem one_le_wf (hb : 0 < b) (h0 : ∀ s, 0 ≤ p s) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ wf b p t :=
  Real.one_le_exp (intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg hb.le (h0 s))

private theorem wf_mono (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s)
    (h1 : ∀ s, p s ≤ 1) {s t : ℝ} (hst : s ≤ t) : wf b p s ≤ wf b p t := by
  have hi := fun a c => (ii_of_bdd hm (C := 1) (fun s => by rw [abs_of_nonneg (h0 s)]; exact h1 s)
      a c).const_mul b
  refine Real.exp_le_exp.2 ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hst fun u _ => mul_nonneg hb.le (h0 u)]

private theorem wf_ftc (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) (a c : ℝ) :
    ∫ s in a..c, b * (wf b p s * p s) = wf b p c - wf b p a := by
  have hi := fun a c => (ii_of_bdd hm (C := 1) (fun s => by rw [abs_of_nonneg (h0 s)]; exact h1 s)
      a c).const_mul b
  have := chain_integral hi (fun x => Real.hasDerivAt_exp x) Real.continuous_exp a c
  rw [← show _ = wf b p c - wf b p a from this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [wf]
  ring

/-- The explicit solution of the integral equation for one minus the generating function. -/
private noncomputable def fz (b : ℝ) (p : ℝ → ℝ) (z t : ℝ) : ℝ :=
  (1 - z) * (p t * wf b p t) / Gz z (wf b p t)

private theorem fz_mem (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z < 1) (t : ℝ) : 0 ≤ fz b p z t ∧ fz b p z t ≤ 1 := by
  have hw := wf_pos b p t
  have hG := Gz_pos hz hz1 hw
  have h2 : 0 ≤ 1 - z := by linarith
  refine ⟨div_nonneg (mul_nonneg h2 (mul_nonneg (h0 t) hw.le)) hG.le, ?_⟩
  unfold fz
  rw [div_le_one hG, Gz]
  have : (1 - z) * (p t * wf b p t) ≤ (1 - z) * (1 * wf b p t) := by gcongr; exact h1 t
  linarith

private theorem measurable_fz (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (z : ℝ) : Measurable (fz b p z) := by
  have hw := (continuous_wf (b := b) hm h0 h1).measurable
  unfold fz Gz
  exact (measurable_const.mul (hm.mul hw)).div (measurable_const.add (measurable_const.mul hw))

private theorem exp_fz (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (a c : ℝ) :
    Real.exp (-(b * ∫ s in a..c, fz b p z s)) = Gz z (wf b p a) / Gz z (wf b p c) := by
  have hi := fun a c => (ii_of_bdd hm (C := 1) (fun s => by rw [abs_of_nonneg (h0 s)]; exact h1 s)
      a c).const_mul b
  have hpos : ∀ x, 0 < Gz z (Real.exp x) := fun x => Gz_pos hz hz1 (Real.exp_pos x)
  have hd : ∀ x, HasDerivAt (fun x => Real.log (Gz z (Real.exp x)))
      ((1 - z) * Real.exp x / Gz z (Real.exp x)) x := fun x => by
    have h2 : HasDerivAt (fun x => Gz z (Real.exp x)) ((1 - z) * Real.exp x) x := by
      unfold Gz
      simpa using ((Real.hasDerivAt_exp x).const_mul (1 - z)).const_add z
    exact h2.log (hpos x).ne'
  have hc : Continuous fun x => (1 - z) * Real.exp x / Gz z (Real.exp x) := by
    have h5 : Continuous fun x => Gz z (Real.exp x) :=
      continuous_const.add (continuous_const.mul Real.continuous_exp)
    exact (continuous_const.mul Real.continuous_exp).div h5 fun x => (hpos x).ne'
  have h3 := chain_integral hi hd hc a c
  have h4 : b * ∫ s in a..c, fz b p z s =
      Real.log (Gz z (wf b p c)) - Real.log (Gz z (wf b p a)) := by
    rw [← show _ = Real.log (Gz z (wf b p c)) - Real.log (Gz z (wf b p a)) from h3,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [fz, wf]
    ring
  rw [h4, neg_sub, Real.exp_sub, Real.exp_log (Gz_pos hz hz1 (wf_pos _ _ _)),
    Real.exp_log (Gz_pos hz hz1 (wf_pos _ _ _))]

private theorem abs_exp_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), abs_sub_comm,
    abs_of_nonneg (by linarith)]
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(y - x))
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h1]
  nlinarith [Real.exp_pos (-x)]

private theorem measurable_kernel (z t : ℝ) {f : ℝ → ℝ}
    (hfi : ∀ a c, IntervalIntegrable f volume a c) :
    Measurable fun r => (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, f u)) := by
  refine (Measurable.ite measurableSet_Ici measurable_const measurable_const).mul ?_
  have h5 : ∀ r, ∫ u in bk t r..t, f u = -∫ u in t..bk t r, f u := fun r =>
    intervalIntegral.integral_symm _ _
  simp_rw [h5]
  exact Real.measurable_exp.comp ((((intervalIntegral.continuous_primitive hfi t).measurable.comp
    (measurable_bk t)).neg.const_mul b).neg)

private theorem core_unique (hb : 0 < b) (L : Measure ℝ≥0∞) [IsProbabilityMeasure L]
    {F : ℝ → ℝ → ℝ} (hFm : ∀ z, Measurable (F z))
    (hF0 : ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ F z t) (hF1 : ∀ z, 0 ≤ z → z < 1 → ∀ t, F z t ≤ 1)
    (hE : ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ t → F z t = ∫ r, (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, (1 - F z u))) ∂L) :
    (∀ t, 0 ≤ t → wf b (fun s => 1 - F 0 s) t * F 0 t =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b (fun s => 1 - F 0 s) (bk t r)) ∂L) ∧
    ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ t → 1 - F z t = fz b (fun s => 1 - F 0 s) z t := by
  set p : ℝ → ℝ := fun s => 1 - F 0 s with hp
  have hpm : Measurable p := measurable_const.sub (hFm 0)
  have hp0 : ∀ s, 0 ≤ p s := fun s => sub_nonneg.2 (hF1 0 le_rfl one_pos s)
  have hp1 : ∀ s, p s ≤ 1 := fun s => by simp only [hp]; linarith [hF0 0 le_rfl one_pos s]
  have hwc := continuous_wf (b := b) hpm hp0 hp1
  have hset : ∀ t, MeasurableSet {r : ℝ≥0∞ | ENNReal.ofReal t ≤ r} := fun t => measurableSet_Ici
  have hA : ∀ t, 0 ≤ t → wf b p t * F 0 t =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ∂L := by
    intro t ht
    rw [hE 0 le_rfl one_pos t ht, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    have h2 := exp_fz (b := b) hpm hp0 hp1 le_rfl one_pos (bk t r) t
    have h3 : ∀ s, fz b p 0 s = 1 - F 0 s := fun s => by
      have := (wf_pos b p s).ne'
      simp only [fz, Gz, sub_zero, one_mul, zero_add]
      rw [mul_div_assoc, div_self this, mul_one]
    simp_rw [h3] at h2
    simp only []
    rw [h2]
    have := (wf_pos b p t).ne'
    simp only [Gz, sub_zero, one_mul, zero_add]
    split_ifs
    · simp
    · field_simp
  refine ⟨hA, fun z hz hz1 t ht => ?_⟩
  have hfE : ∀ t, 0 ≤ t → 1 - fz b p z t = ∫ r, (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, fz b p z u)) ∂L := by
    intro t ht
    have hG := Gz_pos hz hz1 (wf_pos b p t)
    have h2 : ∀ r, (if ENNReal.ofReal t ≤ r then z else 1) *
        Real.exp (-(b * ∫ u in bk t r..t, fz b p z u)) = (Gz z (wf b p t))⁻¹ *
          (z + (1 - z) * (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r))) := by
      intro r
      rw [exp_fz hpm hp0 hp1 hz hz1]
      split_ifs with h
      · have : bk t r = 0 := by simp [bk, h]
        rw [this, wf_zero]
        simp only [Gz]
        ring
      · simp only [Gz]
        ring
    simp_rw [h2]
    have hint : Integrable (fun r => if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) L := by
      refine Integrable.of_bound (C := wf b p t)
        (Measurable.ite (hset t) measurable_const
          (hwc.measurable.comp (measurable_bk t))).aestronglyMeasurable
        (ae_of_all _ fun r => ?_)
      split_ifs
      · simpa using (wf_pos b p t).le
      · rw [Real.norm_of_nonneg (wf_pos _ _ _).le]
        exact wf_mono hb hpm hp0 hp1 (bk_mem ht r).2
    rw [integral_const_mul, integral_add (integrable_const _) (hint.const_mul _), integral_const,
      integral_const_mul, ← hA t ht]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have h4 : F 0 t = 1 - p t := by simp [hp]
    rw [h4]
    unfold fz
    rw [eq_inv_mul_iff_mul_eq₀ hG.ne']
    field_simp
    simp only [Gz]
    ring
  have hfm := measurable_fz (b := b) hpm hp0 hp1 z
  have hf01 := fz_mem (b := b) hp0 hp1 hz hz1
  have hδ := gronwall_zero (δ := fun t => |(1 - F z t) - fz b p z t|) hb.le
    (continuous_abs.measurable.comp ((measurable_const.sub (hFm z)).sub hfm))
    (fun _ => abs_nonneg _) (fun t => by
      rw [abs_le]
      constructor <;> linarith [hF0 z hz hz1 t, hF1 z hz hz1 t, (hf01 t).1, (hf01 t).2]) ?_ t ht
  · exact sub_eq_zero.1 (abs_eq_zero.1 hδ)
  intro t ht
  have hi1 : ∀ a c, IntervalIntegrable (fun u => 1 - F z u) volume a c :=
    ii_of_bdd (measurable_const.sub (hFm z)) (C := 1) fun s => by
      rw [abs_of_nonneg (by linarith [hF1 z hz hz1 s])]; linarith [hF0 z hz hz1 s]
  have hi2 : ∀ a c, IntervalIntegrable (fz b p z) volume a c :=
    ii_of_bdd hfm (C := 1) fun s => by rw [abs_of_nonneg (hf01 s).1]; exact (hf01 s).2
  have hi3 : ∀ a c, IntervalIntegrable (fun t => |(1 - F z t) - fz b p z t|) volume a c :=
    fun a c => ((hi1 a c).sub (hi2 a c)).abs
  have hmeas := fun (f : ℝ → ℝ) (_ : Measurable f) hfi =>
    measurable_kernel (b := b) z t (f := f) hfi
  have hbd : ∀ f : ℝ → ℝ, (∀ s, 0 ≤ f s) → ∀ r, ‖(if ENNReal.ofReal t ≤ r then z else 1) *
        Real.exp (-(b * ∫ u in bk t r..t, f u))‖ ≤ 1 := by
    intro f hf r
    have h6 : 0 ≤ b * ∫ u in bk t r..t, f u :=
      mul_nonneg hb.le (intervalIntegral.integral_nonneg (bk_mem ht r).2 fun u _ => hf u)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans
      (Real.exp_le_one_iff.2 (by linarith))
    split_ifs
    · rw [Real.norm_of_nonneg hz]; exact hz1.le
    · simp
  have hI1 := Integrable.of_bound (μ := L) (hmeas (fun u => 1 - F z u)
    (measurable_const.sub (hFm z)) hi1).aestronglyMeasurable (C := 1)
    (ae_of_all _ (hbd (fun u => 1 - F z u) fun s => sub_nonneg.2 (hF1 z hz hz1 s)))
  have hI2 := Integrable.of_bound (μ := L) (hmeas _ hfm hi2).aestronglyMeasurable (C := 1)
    (ae_of_all _ (hbd _ fun s => (hf01 s).1))
  have h7 : (1 - F z t) - fz b p z t = -(∫ r, ((if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, (1 - F z u))) - (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, fz b p z u))) ∂L) := by
    rw [integral_sub hI1 hI2, ← hE z hz hz1 t ht, ← hfE t ht]
    ring
  rw [h7, abs_neg]
  have h8 : ∀ᵐ r ∂L, ‖(if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, (1 - F z u))) - (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, fz b p z u))‖ ≤
      b * ∫ s in (0 : ℝ)..t, |(1 - F z s) - fz b p z s| := by
    refine ae_of_all _ fun r => ?_
    have hbk := bk_mem ht r
    rw [← mul_sub, norm_mul]
    have h9 : ‖(if ENNReal.ofReal t ≤ r then z else 1 : ℝ)‖ ≤ 1 := by
      split_ifs
      · rw [Real.norm_of_nonneg hz]; exact hz1.le
      · simp
    refine (mul_le_of_le_one_left (norm_nonneg _) h9).trans ?_
    refine (abs_exp_sub_le
      (mul_nonneg hb.le (intervalIntegral.integral_nonneg hbk.2 fun u _ =>
        sub_nonneg.2 (hF1 z hz hz1 u)))
      (mul_nonneg hb.le (intervalIntegral.integral_nonneg hbk.2 fun u _ => (hf01 u).1))).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hb, ← intervalIntegral.integral_sub (hi1 _ _) (hi2 _ _)]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    refine (intervalIntegral.abs_integral_le_integral_abs hbk.2).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi3 0 (bk t r)) (hi3 (bk t r) t)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hbk.1
      fun u _ => abs_nonneg ((1 - F z u) - fz b p z u)]
  have h10 := norm_integral_le_of_norm_le_const h8
  simpa using h10

end core

/-! ### Laplace transforms and growth -/

section analysis

variable {b ν : ℝ} {p : ℝ → ℝ}

private theorem ii_p (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) (a c : ℝ) :
    IntervalIntegrable p volume a c :=
  ii_of_bdd hm (C := 1) (fun s => by rw [abs_of_nonneg (h0 s)]; exact h1 s) a c

private theorem exp_mul_wf (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (x t : ℝ) : Real.exp (-(x * t)) * wf b p t = Real.exp (∫ s in (0 : ℝ)..t, (b * p s - x)) := by
  rw [intervalIntegral.integral_sub ((ii_p hm h0 h1 _ _).const_mul b) intervalIntegrable_const,
    intervalIntegral.integral_const, wf, ← Real.exp_add]
  congr 1
  simp only [sub_zero, smul_eq_mul]
  ring

private theorem exp_wf_ftc (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (x t : ℝ) : ∫ s in (0 : ℝ)..t, Real.exp (-(x * s)) * wf b p s * (b * p s - x) =
      Real.exp (-(x * t)) * wf b p t - 1 := by
  have hi : ∀ a c, IntervalIntegrable (fun s => b * p s - x) volume a c := fun a c =>
    ((ii_p hm h0 h1 a c).const_mul b).sub intervalIntegrable_const
  have := chain_integral hi (fun x => Real.hasDerivAt_exp x) Real.continuous_exp 0 t
  rw [intervalIntegral.integral_same, Real.exp_zero] at this
  rw [exp_mul_wf hm h0 h1, ← this]
  exact intervalIntegral.integral_congr fun s _ => by rw [exp_mul_wf hm h0 h1]

/-- The clonal scale function, from the relation between the two mean population sizes. -/
private theorem wf_clonal {p' : ℝ → ℝ} (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s)
    (h1 : ∀ s, p s ≤ 1) (hm' : Measurable p') (h0' : ∀ s, 0 ≤ p' s) (h1' : ∀ s, p' s ≤ 1)
    (h : ∀ t, 0 ≤ t → wf b p' t * p' t = Real.exp (-(ν * t)) * (wf b p t * p t)) {t : ℝ}
    (ht : 0 ≤ t) : wf b p' t = clonalScale (wf b p) ν t := by
  have h2 := wf_ftc (b := b) hm' h0' h1' 0 t
  have h3 := exp_wf_ftc (b := b) hm h0 h1 ν t
  have hc := continuous_wf (b := b) hm h0 h1
  have h4 : ∫ s in (0 : ℝ)..t, Real.exp (-(ν * s)) * wf b p s * (b * p s - ν) =
      (∫ s in (0 : ℝ)..t, b * (wf b p' s * p' s)) -
        ν * ∫ s in (0 : ℝ)..t, wf b p s * Real.exp (-(ν * s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      rw [h s hs.1]
      ring
    · exact ((ii_p hm' h0' h1' 0 t).continuousOn_mul
        (continuous_wf (b := b) hm' h0' h1').continuousOn).const_mul b
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h2, wf_zero] at h4
  rw [h4] at h3
  rw [clonalScale]
  linarith

private theorem wf_le (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : wf b p t ≤ Real.exp (b * t) := by
  refine Real.exp_le_exp.2 ?_
  have h2 : ∫ s in (0 : ℝ)..t, b * p s ≤ ∫ s in (0 : ℝ)..t, b := by
    refine intervalIntegral.integral_mono_on ht ((ii_p hm h0 h1 _ _).const_mul b)
      intervalIntegrable_const fun s _ => ?_
    nlinarith [h1 s]
  refine h2.trans_eq ?_
  simp [mul_comm]

private theorem integrable_exp_wf (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s)
    (h1 : ∀ s, p s ≤ 1) {x : ℝ} (hx : b < x) :
    IntegrableOn (fun t => Real.exp (-(x * t)) * wf b p t) (Ioi 0) := by
  have hc := continuous_wf (b := b) hm h0 h1
  have h2 : IntegrableOn (fun t => Real.exp (-(x - b) * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by linarith)
  refine Integrable.mono' h2 (by fun_prop : Continuous fun t =>
    Real.exp (-(x * t)) * wf b p t).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le)]
  refine (mul_le_mul_of_nonneg_left (wf_le hb hm h0 h1 (le_of_lt ht)) (Real.exp_pos _).le).trans_eq
    ?_
  rw [← Real.exp_add]
  ring_nf

private theorem lexp_eq (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {x : ℝ}
    (hx : 0 ≤ x) : laplaceExponent (ENNReal.ofReal b • PV) x =
      x - b + b * ∫ r, (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) ∂PV := by
  have hm : Measurable fun r : ℝ≥0∞ => (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul x).neg)
  have hi : Integrable (fun r : ℝ≥0∞ => (if r = ∞ then 0 else Real.exp (-(x * r.toReal)))) PV := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg hx (ENNReal.toReal_nonneg (a := r))
      linarith
  have h1 : ∀ r : ℝ≥0∞, (if r = ∞ then 1 else 1 - Real.exp (-(x * r.toReal))) =
      1 - (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) := fun r => by split_ifs <;> simp
  rw [laplaceExponent, integral_smul_measure, ENNReal.toReal_ofReal hb.le]
  simp_rw [h1]
  rw [integral_sub (integrable_const _) hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The Laplace transform of the scale function `exp (b ∫ p)`. -/
private theorem laplace_wf (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hE : ∀ t, 0 ≤ t → wf b p t * (1 - p t) =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ∂PV) {x : ℝ} (hx : b < x) :
    (∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t) *
      laplaceExponent (ENNReal.ofReal b • PV) x = 1 := by
  have hx0 : 0 < x := hb.trans hx
  have hc := continuous_wf (b := b) hm h0 h1
  have hI := integrable_exp_wf hb hm h0 h1 hx
  set L : ℝ := ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t with hL
  have hIp : IntegrableOn (fun t => Real.exp (-(x * t)) * wf b p t * p t) (Ioi 0) :=
    hI.mul_bdd (c := 1) hm.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (h0 t)]; exact h1 t)
  -- integrate the differential equation
  have hA : b * (∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t * p t) - x * L = -1 := by
    have h2 : IntegrableOn (fun t => Real.exp (-(x * t)) * wf b p t * (b * p t - x)) (Ioi 0) := by
      refine ((hIp.const_mul b).sub (hI.const_mul x)).congr (ae_of_all _ fun t => ?_)
      simp only [Pi.sub_apply]
      ring
    have h3 := intervalIntegral_tendsto_integral_Ioi 0 h2 tendsto_id
    simp only [id] at h3
    simp_rw [exp_wf_ftc hm h0 h1] at h3
    have h4 : Tendsto (fun t => Real.exp (-(x * t)) * wf b p t - 1) atTop (𝓝 (0 - 1)) := by
      refine Tendsto.sub_const ?_ 1
      refine squeeze_zero' (Eventually.of_forall fun t =>
        mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le) (g := fun t => Real.exp (-((x - b) * t)))
        ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with t ht
        refine (mul_le_mul_of_nonneg_left (wf_le hb hm h0 h1 ht) (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]
        ring_nf
      · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by linarith : 0 < x - b))
    have h5 := tendsto_nhds_unique h3 h4
    rw [← integral_const_mul, hL, ← integral_const_mul, ← integral_sub (hIp.const_mul b)
      (hI.const_mul x)]
    rw [zero_sub] at h5
    rw [← h5]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    ring
  -- Tonelli for the convolution
  have hB : ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t * (1 - p t) =
      L * ∫ r, (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) ∂PV := by
    set K : ℝ → ℝ≥0∞ → ℝ≥0∞ := fun t r => if ENNReal.ofReal t ≤ r then 0 else
      ENNReal.ofReal (Real.exp (-(x * t)) * wf b p (bk t r)) with hK
    have hKm : Measurable (Function.uncurry K) := by
      have hs : MeasurableSet {q : ℝ × ℝ≥0∞ | ENNReal.ofReal q.1 ≤ q.2} :=
        measurableSet_le measurable_fst.ennreal_ofReal measurable_snd
      have hbm : Measurable fun q : ℝ × ℝ≥0∞ => bk q.1 q.2 :=
        Measurable.ite hs measurable_const (measurable_fst.sub measurable_snd.ennreal_toReal)
      exact Measurable.ite hs measurable_const (((Real.measurable_exp.comp
        (measurable_fst.const_mul x).neg).mul (hc.measurable.comp hbm)).ennreal_ofReal)
    have hLL : ENNReal.ofReal L = ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(x * t)) * wf b p t) :=
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun t =>
        mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le)
    have h6 : ∀ r, ∫⁻ t in Ioi 0, K t r =
        ENNReal.ofReal L * ENNReal.ofReal (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) := by
      intro r
      by_cases hr : r = ∞
      · simp [hK, hr]
      · rw [ite_eq_right hr, hLL, ← lintegral_mul_const _ (by fun_prop)]
        have h7 : ∀ t, (Ioi (0 : ℝ)).indicator (fun t => K t r) (t + r.toReal) =
            (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-(x * t)) * wf b p t) *
              ENNReal.ofReal (Real.exp (-(x * r.toReal)))) t := by
          intro t
          have hr0 := ENNReal.toReal_nonneg (a := r)
          have h8 : ENNReal.ofReal (t + r.toReal) ≤ r ↔ t ≤ 0 := by
            rw [ENNReal.ofReal_le_iff_le_toReal hr]
            constructor <;> intro h <;> linarith
          by_cases ht : 0 < t
          · rw [indicator_of_mem (show t + r.toReal ∈ Ioi 0 from add_pos_of_pos_of_nonneg ht hr0),
              indicator_of_mem (show t ∈ Ioi 0 from ht)]
            simp only [hK]
            have h9 : ¬ ENNReal.ofReal (t + r.toReal) ≤ r := fun h => absurd (h8.1 h) (not_le.2 ht)
            rw [ite_eq_right h9, bk, ite_eq_right h9, ← ENNReal.ofReal_mul
              (mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le), add_sub_cancel_right]
            congr 1
            rw [mul_add, neg_add, Real.exp_add]
            ring
          · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht)]
            by_cases h9 : t + r.toReal ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem h9]
              simp only [hK]
              rw [ite_eq_left (h8.2 (not_lt.1 ht))]
            · exact indicator_of_notMem h9 _
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_add_right_eq_self _ r.toReal]
        exact lintegral_congr h7
    have h10 : ∫⁻ t in Ioi 0, ∫⁻ r, K t r ∂PV = ENNReal.ofReal L *
        ∫⁻ r, ENNReal.ofReal (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) ∂PV := by
      rw [lintegral_lintegral_swap hKm.aemeasurable]
      simp_rw [h6]
      refine lintegral_const_mul _ (Measurable.ennreal_ofReal ?_)
      exact Measurable.ite (measurableSet_singleton _) measurable_const
        (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul x).neg)
    have h11 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ r, K t r ∂PV =
        ENNReal.ofReal (Real.exp (-(x * t)) * wf b p t * (1 - p t)) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [mul_assoc, hE t ht0, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun r => ?_
        simp only [hK]
        split_ifs <;> simp
      · refine Integrable.const_mul ?_ _
        refine Integrable.of_bound (C := wf b p t) (Measurable.ite measurableSet_Ici
          measurable_const (hc.measurable.comp (measurable_bk t))).aestronglyMeasurable
          (ae_of_all _ fun r => ?_)
        split_ifs
        · simpa using (wf_pos b p t).le
        · rw [Real.norm_of_nonneg (wf_pos _ _ _).le]
          exact wf_mono hb hm h0 h1 (bk_mem ht0 r).2
      · refine ae_of_all _ fun r => mul_nonneg (Real.exp_pos _).le ?_
        split_ifs
        · exact le_rfl
        · exact (wf_pos _ _ _).le
    have hL0 : 0 ≤ L := setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le
    rw [setLIntegral_congr_fun measurableSet_Ioi h11] at h10
    have hn1 : ∀ r : ℝ≥0∞, 0 ≤ (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) := fun r => by
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le) (sub_nonneg.2 (h1 t)))
        ((by fun_prop : Measurable fun t => Real.exp (-(x * t)) * wf b p t * (1 - p t))
          |>.aestronglyMeasurable), h10, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL0,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn1) (Measurable.ite
        (measurableSet_singleton _) measurable_const (Real.measurable_exp.comp
          (ENNReal.measurable_toReal.const_mul x).neg)).aestronglyMeasurable]
  have hC : ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t * (1 - p t) =
      L - ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t * p t := by
    rw [hL, ← integral_sub hI hIp]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    ring
  rw [lexp_eq hb PV hx0.le]
  rw [hC] at hB
  linear_combination -b * hB - hA

end analysis

section growth

variable {b : ℝ} {p : ℝ → ℝ}

private theorem lexp_hasDerivAt (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {x : ℝ}
    (hx : 0 < x) : HasDerivAt (laplaceExponent (ENNReal.ofReal b • PV))
      (1 + b * ∫ r, (if r = ∞ then 0 else -r.toReal * Real.exp (-(x * r.toReal))) ∂PV) x := by
  have hm : ∀ x : ℝ, Measurable fun r : ℝ≥0∞ =>
      (if r = ∞ then 0 else Real.exp (-(x * r.toReal))) := fun x =>
    Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul x).neg)
  have hm' : Measurable fun r : ℝ≥0∞ =>
      (if r = ∞ then 0 else -r.toReal * Real.exp (-(x * r.toReal))) :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (ENNReal.measurable_toReal.neg.mul
        (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul x).neg))
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := PV)
    (F := fun x (r : ℝ≥0∞) => if r = ∞ then 0 else Real.exp (-(x * r.toReal)))
    (F' := fun x (r : ℝ≥0∞) => if r = ∞ then 0 else -r.toReal * Real.exp (-(x * r.toReal)))
    (x₀ := x) (s := Ioi (x / 2)) (bound := fun _ => 2 / x) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) ?_ hm'.aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · have h2 := ((hasDerivAt_id x).sub_const b).add (h1.const_mul b)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [lexp_eq hb PV hy.le]
    rfl
  · refine Integrable.of_bound (C := 1) (hm x).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg hx.le (ENNReal.toReal_nonneg (a := r))
      linarith
  · refine ae_of_all _ fun r y hy => ?_
    have hy' : x / 2 < y := hy
    split_ifs
    · simp only [norm_zero]; positivity
    · have hr := ENNReal.toReal_nonneg (a := r)
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hr, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx]
      have h3 := Real.add_one_le_exp (y * r.toReal)
      nlinarith
  · refine ae_of_all _ fun r y _ => ?_
    split_ifs
    · exact hasDerivAt_const _ _
    · have h3 : HasDerivAt (fun x => Real.exp (-(x * r.toReal)))
          (Real.exp (-(y * r.toReal)) * -r.toReal) y := ((hasDerivAt_mul_const r.toReal).neg).exp
      convert h3 using 1
      ring

private theorem lexp_deriv_pos (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) {α : ℝ} (hα : 0 < α)
    (h0 : laplaceExponent (ENNReal.ofReal b • PV) α = 0) :
    0 < 1 + b * ∫ r, (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal))) ∂PV := by
  rw [lexp_eq hb PV hα.le] at h0
  have hm : Measurable fun r : ℝ≥0∞ => (if r = ∞ then 0 else Real.exp (-(α * r.toReal))) :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul α).neg)
  have hm' : Measurable fun r : ℝ≥0∞ =>
      (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal))) :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (ENNReal.measurable_toReal.neg.mul
        (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul α).neg))
  have hi : Integrable (fun r : ℝ≥0∞ => (if r = ∞ then 0 else Real.exp (-(α * r.toReal)))) PV := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg hα.le (ENNReal.toReal_nonneg (a := r))
      linarith
  have hi' : Integrable (fun r : ℝ≥0∞ =>
      (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal)))) PV := by
    refine Integrable.of_bound (C := 1 / α) hm'.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    split_ifs
    · simp only [norm_zero]; positivity
    · have hr := ENNReal.toReal_nonneg (a := r)
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hr, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hα]
      have h3 := Real.add_one_le_exp (α * r.toReal)
      nlinarith
  have hpos : 0 < ∫ r, ((1 - (if r = ∞ then 0 else Real.exp (-(α * r.toReal)))) +
      α * (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal)))) ∂PV := by
    have hkey : ∀ r : ℝ≥0∞, r ≠ 0 → 0 < (1 - (if r = ∞ then 0 else Real.exp (-(α * r.toReal)))) +
      α * (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal))) := by
      intro r hr
      split_ifs with h
      · simp
      · have hr' : 0 < α * r.toReal := mul_pos hα (ENNReal.toReal_pos hr h)
        have h3 := Real.add_one_lt_exp hr'.ne'
        have h4 : Real.exp (α * r.toReal) * Real.exp (-(α * r.toReal)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (-(α * r.toReal))]
    have hae : ∀ᵐ r ∂PV, r ≠ 0 := by rw [ae_iff]; simpa using hPV
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun r hr => (hkey r hr).le)
      (((integrable_const _).sub hi).add (hi'.const_mul α))]
    have h5 : PV {(0 : ℝ≥0∞)}ᶜ = 1 := (prob_compl_eq_one_iff (measurableSet_singleton _)).2 hPV
    refine lt_of_lt_of_le (by rw [h5]; exact one_pos) (measure_mono (s := {(0 : ℝ≥0∞)}ᶜ) ?_)
    intro r hr
    exact (hkey r hr).ne'
  have hi1 : Integrable (fun r : ℝ≥0∞ =>
      1 - (if r = ∞ then 0 else Real.exp (-(α * r.toReal)))) PV := (integrable_const _).sub hi
  rw [integral_add hi1 (hi'.const_mul α),
    integral_sub (integrable_const _) hi, integral_const_mul] at hpos
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hpos
  set A := ∫ r, (if r = ∞ then 0 else Real.exp (-(α * r.toReal))) ∂PV
  set B := ∫ r, (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal))) ∂PV
  have h6 : 0 < α * (1 + b * B) := by nlinarith [mul_pos hb hpos]
  exact (mul_pos_iff_of_pos_left hα).1 h6

private theorem lexp_pos (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {α : ℝ}
    (hα : 0 ≤ α)
    (h : ∀ x, 0 ≤ x → laplaceExponent (ENNReal.ofReal b • PV) x = 0 → x ≤ α) {x : ℝ}
    (hx : α < x) : 0 < laplaceExponent (ENNReal.ofReal b • PV) x := by
  by_contra hneg
  have hx0 : 0 < x := lt_of_le_of_lt hα hx
  set X := max x (b + 1) with hX
  have h1 : 0 < laplaceExponent (ENNReal.ofReal b • PV) X := by
    rw [lexp_eq hb PV (hx0.le.trans (le_max_left _ _))]
    have h2 : 0 ≤ ∫ r, (if r = ∞ then 0 else Real.exp (-(X * r.toReal))) ∂PV :=
      integral_nonneg fun r => by
        simp only [Pi.zero_apply]
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le
    have := le_max_right x (b + 1)
    nlinarith [mul_nonneg hb.le h2]
  have hc : ContinuousOn (laplaceExponent (ENNReal.ofReal b • PV)) (Icc x X) := fun y hy =>
    (lexp_hasDerivAt hb PV (hx0.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (le_max_left x (b + 1)) hc
    (show (0 : ℝ) ∈ _ from ⟨not_lt.1 hneg, h1.le⟩)
  linarith [h y (hx0.le.trans hy.1) hy0, hy.1]

private theorem growth (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → p t ≤ p s) {α d : ℝ} {ψ : ℝ → ℝ}
    (hψα : ψ α = 0) (hψ : HasDerivAt ψ d α) (hd : 0 < d)
    (hL : ∀ x, α < x → 0 < ψ x ∧
      IntegrableOn (fun t => Real.exp (-(x * t)) * wf b p t) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t = 1 / ψ x) :
    Tendsto (fun t => Real.exp (-(α * t)) * (wf b p t * p t)) atTop (𝓝 (α / (b * d))) := by
  have hc := continuous_wf (b := b) hm h0 h1
  set y : ℝ → ℝ := fun t => Real.exp (-(α * t)) * wf b p t with hy
  have hyc : Continuous y := by fun_prop
  have hyp : ∀ t, 0 < y t := fun t => mul_pos (Real.exp_pos _) (wf_pos _ _ _)
  have hyE : ∀ t, y t = Real.exp (∫ s in (0 : ℝ)..t, (b * p s - α)) := fun t =>
    exp_mul_wf hm h0 h1 α t
  have hi : ∀ a c, IntervalIntegrable (fun s => b * p s - α) volume a c := fun a c =>
    ((ii_p hm h0 h1 a c).const_mul b).sub intervalIntegrable_const
  have hey : ∀ x t, Real.exp (-(x * t)) * wf b p t = Real.exp (-((x - α) * t)) * y t :=
    fun x t => by
      simp only [hy]
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
  -- the ratio `ε / ψ (α + ε)`
  have hlim : Tendsto (fun x => (x - α) * (1 / ψ x)) (𝓝[>] α) (𝓝 (1 / d)) := by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hψ).mono_left
      (nhdsWithin_mono α (show Ioi α ⊆ {α}ᶜ from fun x hx => ne_of_gt hx))
    refine ((h2.inv₀ hd.ne').congr' ?_).trans (by rw [one_div])
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, hψα, sub_zero, inv_div, div_eq_mul_one_div]
  have hψ0 : Tendsto ψ (𝓝[>] α) (𝓝 0) := by
    have := hψ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi α))
    rwa [hψα] at this
  -- first, `α ≤ b p`
  have hge : ∀ t, 0 ≤ t → α ≤ b * p t := by
    intro t0 ht0
    by_contra hlt
    push Not at hlt
    set c := b * p t0 with hc'
    have hc0 : 0 ≤ c := mul_nonneg hb.le (h0 t0)
    have hb1 : ∀ s, b * p s ≤ b := fun s => by nlinarith [h1 s]
    have hbd : ∀ t, 0 ≤ t → y t ≤ Real.exp (b * t0) * Real.exp (-(α - c) * t) := by
      intro t ht
      rw [hyE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : ∀ s, 0 ≤ s → ∫ u in (0 : ℝ)..s, (b * p u - α) ≤ (b + c - α) * s := by
        intro s hs
        have := intervalIntegral.integral_mono_on hs (hi 0 s)
          (intervalIntegrable_const (c := b + c - α)) fun u _ => by linarith [hb1 u]
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at this
      rcases le_total t t0 with h4 | h4
      · nlinarith [h3 t ht]
      · have h5 := intervalIntegral.integral_mono_on h4 (hi t0 t)
          (intervalIntegrable_const (c := c - α)) fun u hu => by
            have := mul_le_mul_of_nonneg_left (hanti t0 u ht0 hu.1) hb.le
            linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at h5
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t0) (hi t0 t)]
        nlinarith [h3 t0 ht0]
    have hyi : IntegrableOn y (Ioi 0) := by
      refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < α - c)).const_mul
        (Real.exp (b * t0))) hyc.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      rw [Real.norm_of_nonneg (hyp t).le]
      exact hbd t (le_of_lt ht)
    have h6 : ∀ᶠ x in 𝓝[>] α, 1 ≤ (∫ t in Ioi 0, y t) * ψ x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨h7, h8, h9⟩ := hL x hx
      rw [← div_le_iff₀ h7, ← h9]
      refine setIntegral_mono_on h8 hyi measurableSet_Ioi fun t ht => ?_
      rw [hey]
      refine mul_le_of_le_one_left (hyp t).le (Real.exp_le_one_iff.2 ?_)
      have := mul_pos (sub_pos.2 hx) (show (0 : ℝ) < t from ht)
      linarith
    have h10 := ge_of_tendsto (hψ0.const_mul (∫ t in Ioi 0, y t)) h6
    rw [mul_zero] at h10
    linarith
  -- second, `b p` comes below every level above `α`
  have hle : ∀ c, α < c → ∃ t, 0 ≤ t ∧ b * p t < c := by
    intro c hcα
    by_contra hno
    push Not at hno
    obtain ⟨_, h3, _⟩ := hL ((α + c) / 2) (by linarith)
    have h4 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
      refine Integrable.mono' h3 aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      rw [exp_mul_wf hm h0 h1, norm_one]
      refine Real.one_le_exp (intervalIntegral.integral_nonneg ht'.le fun u hu => ?_)
      linarith [hno u hu.1]
    rw [integrableOn_const_iff] at h4
    simp at h4
  have hbp : Tendsto (fun t => b * p t) atTop (𝓝 α) := by
    refine tendsto_order.2 ⟨fun c hcα => ?_, fun c hcα => ?_⟩
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hcα.trans_le (hge t ht)
    · obtain ⟨t0, ht0, h3⟩ := hle c hcα
      filter_upwards [eventually_ge_atTop t0] with t ht
      exact (mul_le_mul_of_nonneg_left (hanti t0 t ht0 ht) hb.le).trans_lt h3
  have hymono : ∀ s t, 0 ≤ s → s ≤ t → y s ≤ y t := by
    intro s t hs hst
    rw [hyE, hyE]
    refine Real.exp_le_exp.2 ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)]
    have := intervalIntegral.integral_nonneg (μ := volume) hst fun u hu =>
      sub_nonneg.2 (hge u (hs.trans hu.1))
    linarith
  have hexp : ∀ ε, 0 < ε → ∀ T, ∫ t in Ioi T, Real.exp (-(ε * t)) = Real.exp (-(ε * T)) / ε := by
    intro ε hε T
    have := integral_exp_mul_Ioi (a := -ε) (by linarith) T
    simp only [neg_mul] at this
    rw [this, neg_div_neg_eq]
  have hexpi : ∀ ε, 0 < ε → ∀ T, IntegrableOn (fun t => Real.exp (-(ε * t))) (Ioi T) := by
    intro ε hε T
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi T hε
  -- Abelian bounds
  have hup : ∀ T, 0 ≤ T → y T ≤ 1 / d := by
    intro T hT
    have h3 : Tendsto (fun x => Real.exp (-((x - α) * T)) * y T) (𝓝[>] α) (𝓝 (y T)) := by
      have : Continuous fun x => Real.exp (-((x - α) * T)) * y T := by fun_prop
      have h4 := (this.tendsto α).mono_left (nhdsWithin_le_nhds (s := Ioi α))
      simpa using h4
    refine le_of_tendsto_of_tendsto h3 hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hε : 0 < x - α := sub_pos.2 hx
    obtain ⟨_, h8, h9⟩ := hL x hx
    rw [← h9]
    have h5 : ∫ t in Ioi T, Real.exp (-((x - α) * t)) * y T ≤
        ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t := by
      refine (setIntegral_mono_on ((hexpi _ hε T).mul_const _) (h8.mono_set (Ioi_subset_Ioi hT))
        measurableSet_Ioi fun t ht => ?_).trans (setIntegral_mono_set h8 (ae_of_all _ fun t =>
          (mul_pos (Real.exp_pos _) (wf_pos _ _ _)).le) (ae_of_all _ (Ioi_subset_Ioi hT)))
      rw [hey]
      exact mul_le_mul_of_nonneg_left (hymono T t hT (le_of_lt ht)) (Real.exp_pos _).le
    rw [integral_mul_const, hexp _ hε] at h5
    calc _ = (x - α) * (Real.exp (-((x - α) * T)) / (x - α) * y T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hε.le
  have hdown : ∀ K, (∀ t, 0 ≤ t → y t ≤ K) → 1 / d ≤ K := by
    intro K hK
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hε : 0 < x - α := sub_pos.2 hx
    obtain ⟨_, h8, h9⟩ := hL x hx
    rw [← h9]
    have h5 : ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t ≤
        ∫ t in Ioi 0, Real.exp (-((x - α) * t)) * K := by
      refine setIntegral_mono_on h8 ((hexpi _ hε 0).mul_const _) measurableSet_Ioi fun t ht => ?_
      rw [hey]
      exact mul_le_mul_of_nonneg_left (hK t (le_of_lt ht)) (Real.exp_pos _).le
    rw [integral_mul_const, hexp _ hε, mul_zero, neg_zero, Real.exp_zero] at h5
    calc _ ≤ (x - α) * (1 / (x - α) * K) := mul_le_mul_of_nonneg_left h5 hε.le
      _ = K := by field_simp
  have hyl : Tendsto y atTop (𝓝 (1 / d)) := by
    refine tendsto_order.2 ⟨fun K hK => ?_, fun K hK => ?_⟩
    · have : ∃ t, 0 ≤ t ∧ K < y t := by
        by_contra hno
        push Not at hno
        exact absurd (hdown K hno) (not_le.2 hK)
      obtain ⟨t0, ht0, h3⟩ := this
      filter_upwards [eventually_ge_atTop t0] with t ht
      exact h3.trans_le (hymono t0 t ht0 ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hup t ht).trans_lt hK
  have h5 := (hyl.mul hbp).div_const b
  refine (h5.congr fun t => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · simp only [hy]
    field_simp
  · field_simp

end growth

section positivity

variable {b : ℝ} {p : ℝ → ℝ}

private theorem le_int_p (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → p t ≤ p s) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (t - s) * (b * p t) ≤ ∫ u in s..t, b * p u := by
  have h := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := b * p t))
    ((ii_p hm h0 h1 s t).const_mul b) fun u hu =>
      mul_le_mul_of_nonneg_left (hanti u t (hs.trans hu.1) hu.2) hb.le
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

private theorem wf_lt (hb : 0 < b) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → p t ≤ p s) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hrt : r ≤ t) (hr : 0 < p r) : wf b p s < wf b p t := by
  refine lt_of_lt_of_le ?_ (wf_mono hb hm h0 h1 hrt)
  refine Real.exp_lt_exp.2 ?_
  have hi := fun a c => (ii_p hm h0 h1 a c).const_mul b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s r)]
  have := le_int_p hb hm h0 h1 hanti hs hsr.le
  have := mul_pos (sub_pos.2 hsr) (mul_pos hb hr)
  linarith

private theorem p_pos (hb : 0 < b) (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → p t ≤ p s)
    (hE : ∀ t, 0 ≤ t → wf b p t * (1 - p t) =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ∂PV) {t : ℝ} (ht : 0 ≤ t) :
    0 < p t := by
  have hc := continuous_wf (b := b) hm h0 h1
  -- lifetimes exceed some `δ > 0` with positive probability
  obtain ⟨δ, hδ, hA⟩ : ∃ δ : ℝ, 0 < δ ∧ PV {r | ENNReal.ofReal δ < r} ≠ 0 := by
    by_contra hno
    push Not at hno
    have h2 : PV (⋃ n : ℕ, {r | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < r}) = 0 :=
      measure_iUnion_null fun n => hno _ (by positivity)
    have h3 : ({(0 : ℝ≥0∞)}ᶜ : Set ℝ≥0∞) ⊆
        ⋃ n : ℕ, {r | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < r} := by
      intro r hr
      have h4 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [ENNReal.ofReal_zero] at this
      obtain ⟨n, hn⟩ := (h4.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hr))).exists
      exact mem_iUnion.2 ⟨n, hn⟩
    have h5 : PV {(0 : ℝ≥0∞)}ᶜ = 1 := (prob_compl_eq_one_iff (measurableSet_singleton _)).2 hPV
    have h6 := measure_mono_null h3 h2
    rw [h5] at h6
    exact one_ne_zero h6
  set A : Set ℝ≥0∞ := {r | ENNReal.ofReal δ < r} with hAdef
  have hAm : MeasurableSet A := measurableSet_Ioi
  have hstep : ∀ t, 0 ≤ t → ∀ θ, θ < wf b p t →
      (∀ r ∈ A, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ≤ θ) → 0 < p t := by
    intro t ht θ hθ hr
    have h2 : ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ∂PV ≤
        ∫ r, (A.indicator (fun _ => θ - wf b p t) r + wf b p t) ∂PV := by
      refine integral_mono_of_nonneg (ae_of_all _ fun r => ?_)
        (((integrable_const _).indicator hAm).add (integrable_const _)) (ae_of_all _ fun r => ?_)
      · simp only [Pi.zero_apply]
        split_ifs
        · exact le_rfl
        · exact (wf_pos _ _ _).le
      · by_cases h3 : r ∈ A
        · simp only [indicator_of_mem h3]
          linarith [hr r h3]
        · simp only [indicator_of_notMem h3, zero_add]
          split_ifs
          · exact (wf_pos _ _ _).le
          · exact wf_mono hb hm h0 h1 (bk_mem ht r).2
    have h4 : Integrable (A.indicator fun _ => θ - wf b p t) PV :=
      (integrable_const _).indicator hAm
    rw [← hE t ht, integral_add h4 (integrable_const _), integral_indicator_const _ hAm,
      integral_const, probReal_univ, one_smul, smul_eq_mul] at h2
    have h5 : 0 < PV.real A := ENNReal.toReal_pos hA (measure_ne_top _ _)
    have h6 := mul_pos h5 (sub_pos.2 hθ)
    have h7 : 0 < wf b p t * p t := by nlinarith
    exact (mul_pos_iff_of_pos_left (wf_pos b p t)).1 h7
  have hind : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ n * (δ / 2) → 0 < p t := by
    intro n
    induction n with
    | zero =>
      intro t ht h2
      have h3 : t = 0 := le_antisymm (by simpa using h2) ht
      refine hstep t ht 0 (wf_pos _ _ _) fun r _ => ?_
      rw [h3, ENNReal.ofReal_zero, ite_eq_left (zero_le (a := r))]
    | succ n ih =>
      intro t ht h2
      by_cases h3 : t ≤ δ
      · refine hstep t ht 0 (wf_pos _ _ _) fun r hr => ?_
        rw [ite_eq_left ((ENNReal.ofReal_le_ofReal h3).trans (le_of_lt hr))]
      · push Not at h3
        have h4 : 0 < p (t - δ / 2) := ih _ (by linarith) (by push_cast at h2; linarith)
        refine hstep t ht (wf b p (t - δ)) (wf_lt hb hm h0 h1 hanti (r := t - δ / 2) (by linarith)
          (by linarith) (by linarith) h4) fun r hr => ?_
        split_ifs with h5
        · exact (wf_pos _ _ _).le
        · refine wf_mono hb hm h0 h1 ?_
          rw [bk, ite_eq_right h5]
          have h6 := (ENNReal.ofReal_lt_iff_lt_toReal hδ.le (ne_top_of_lt (not_le.1 h5))).1 hr
          linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t / (δ / 2))
  exact hind n t ht ((div_le_iff₀ (by positivity)).1 hn)

end positivity

/-! ### Product measures and Poisson arrivals -/

private theorem comap_coords_le {ι A E : Type*} [MeasurableSpace E] (f : A → ι) :
    MeasurableSpace.comap (fun (ω : ι → E) a => ω (f a)) MeasurableSpace.pi ≤
      ⨆ i ∈ range f, MeasurableSpace.comap (fun ω : ι → E => ω i) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun a => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ range f) =>
    MeasurableSpace.comap (fun ω : ι → E => ω i) inferInstance) (f a) (mem_range_self a) le_rfl

private theorem indep_coords {ι A B E : Type*} [MeasurableSpace E] (ρ : ι → Measure E)
    [∀ i, IsProbabilityMeasure (ρ i)] (f : A → ι) (g : B → ι) (h : ∀ a b, f a ≠ g b) :
    IndepFun (fun (ω : ι → E) a => ω (f a)) (fun (ω : ι → E) b => ω (g b))
      (Measure.infinitePi ρ) := by
  have h1 : iIndepFun (fun (i : ι) (ω : ι → E) => ω i) (Measure.infinitePi ρ) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h2 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h1
    (S := range f) (T := range g) (by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact h a b hb.symm)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 (comap_coords_le g))
    (comap_coords_le f)

private theorem root_split {E : Type*} [MeasurableSpace E] (ρ : Measure E)
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun ω : List ℕ → E => (ω [], fun (j : ℕ) (u : List ℕ) => ω (u ++ [j])))
      (Measure.infinitePi fun _ : List ℕ => ρ)
      (ρ.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => ρ)) := by
  have hm1 : Measurable fun ω : List ℕ → E => ω [] := measurable_pi_apply _
  have hm2 : Measurable fun (ω : List ℕ → E) (j : ℕ) (u : List ℕ) => ω (u ++ [j]) :=
    Measurable.of_eval fun j => Measurable.of_eval fun u => measurable_pi_apply _
  have hm4 : Measurable fun (ω : List ℕ → E) (p : ℕ × List ℕ) => ω (p.2 ++ [p.1]) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨hm1.prodMk hm2, ?_⟩
  have h1 := indep_coords (fun _ : List ℕ => ρ) (fun _ : Unit => [])
    (fun p : ℕ × List ℕ => p.2 ++ [p.1]) (by simp)
  have hm3 : Measurable fun (y : ℕ × List ℕ → E) (j : ℕ) (u : List ℕ) => y (j, u) :=
    Measurable.of_eval fun j => Measurable.of_eval fun u => measurable_pi_apply _
  have h2 : IndepFun (fun ω : List ℕ → E => ω []) (fun ω (j : ℕ) (u : List ℕ) => ω (u ++ [j]))
      (Measure.infinitePi fun _ : List ℕ => ρ) :=
    h1.comp (φ := fun x : Unit → E => x ()) (measurable_pi_apply _) hm3
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1 h2]
  congr 1
  · exact Measure.infinitePi_map_eval (fun _ : List ℕ => ρ) []
  · have h3 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ => ρ)
      (f := fun p : ℕ × List ℕ => p.2 ++ [p.1]) (by
        rintro ⟨j, u⟩ ⟨j', u'⟩ h
        obtain ⟨h4, h5⟩ := List.append_inj' h rfl
        simp only [List.cons.injEq, and_true] at h5
        exact Prod.ext h5 h4)
    rw [← Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => ρ), ← h3,
      Measure.map_map (MeasurableEquiv.measurable _) hm4]
    rfl

private theorem zip_split {ι α β : Type*} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (p : (ι → α) × (ι → β)) i => (p.1 i, p.2 i))
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : ι => ν))
      (Measure.infinitePi fun _ : ι => μ.prod ν) := by
  refine ⟨by fun_prop, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun _ _ => ht _)]
  have h1 := measurePreserving_arrowProdEquivProdArrow α β s (fun _ => μ) (fun _ => ν)
  have h2 : MeasurePreserving
      (Prod.map (s.restrict (π := fun _ => α)) (s.restrict (π := fun _ => β)))
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : ι => ν))
      ((Measure.pi fun _ : s => μ).prod (Measure.pi fun _ : s => ν)) :=
    MeasurePreserving.prod ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
      ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have h3 := (h1.symm _).comp h2
  have h4 : (fun (p : (ι → α) × (ι → β)) i => (p.1 i, p.2 i)) ⁻¹' (s : Set ι).pi t =
      ((MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map (s.restrict (π := fun _ => α)) (s.restrict (π := fun _ => β))) ⁻¹'
        univ.pi fun i : s => t i := by
    ext p
    constructor
    · intro h i _
      exact h i i.2
    · intro h i hi
      exact h ⟨i, hi⟩ (mem_univ _)
  rw [h4, h3.measure_preimage
      (MeasurableSet.univ_pi (t := fun i : s => t i) fun i => ht i).nullMeasurableSet,
    Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i => (μ.prod ν) (t i)

/-- Assembles a sample from the lifetimes and births on one side and the mutations on the other. -/
private def mk (p : (List ℕ → ℝ≥0∞ × (ℕ → ℝ)) × (List ℕ → ℕ → ℝ)) : Sample :=
  fun u => ((p.1 u).1, (p.1 u).2, p.2 u)

private theorem mk_split (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {β μ : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure β] [IsProbabilityMeasure μ] :
    MeasurePreserving mk
      ((Measure.infinitePi fun _ : List ℕ => PV.prod β).prod
        (Measure.infinitePi fun _ : List ℕ => μ))
      (Measure.infinitePi fun _ : List ℕ => PV.prod (β.prod μ)) := by
  have h1 := zip_split (ι := List ℕ) (PV.prod β) μ
  have h2 : MeasurePreserving (fun (x : List ℕ → (ℝ≥0∞ × (ℕ → ℝ)) × (ℕ → ℝ)) u =>
      MeasurableEquiv.prodAssoc (x u)) (Measure.infinitePi fun _ : List ℕ => (PV.prod β).prod μ)
      (Measure.infinitePi fun _ : List ℕ => PV.prod (β.prod μ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (f := fun _ => MeasurableEquiv.prodAssoc) _ fun _ =>
      MeasurableEquiv.measurable _]
    congr 1
    funext _
    exact (measurePreserving_prodAssoc PV β μ).map_eq
  exact h2.comp h1

/-- The `n`-th partial sum of a sequence of interarrival times. -/
private def S (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x i

private theorem S_succ (x : ℕ → ℝ) (n : ℕ) : S x (n + 1) = S x n + x n :=
  Finset.sum_range_succ _ _

private theorem measurable_S (n : ℕ) : Measurable fun x => S x n := by unfold S; fun_prop

/-- Positive interarrival times whose partial sums are unbounded. -/
private def Good (x : ℕ → ℝ) : Prop := (∀ i, 0 < x i) ∧ ∀ t : ℝ, ∃ n, t < S x n

private theorem Good.strictMono {x : ℕ → ℝ} (h : Good x) : StrictMono (S x) :=
  strictMono_nat_of_lt_succ fun n => by rw [S_succ]; linarith [h.1 n]

/-- The law of a sequence of i.i.d. exponential interarrival times of rate `r`. -/
private noncomputable abbrev expSeq (r : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure r

private theorem expMeasure_Ioi {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    expMeasure r (Ioi a) = ENNReal.ofReal (Real.exp (-(r * a))) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq hr,
    ite_eq_left ha, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1; ring
  · rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith

private theorem ae_good {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂expSeq r, Good x := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 : ∀ᵐ x ∂expSeq r, ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) i)
    refine h.quasiMeasurePreserving.ae (p := fun y => 0 < y) ?_
    have h2 : expMeasure r (Ioi 0) = 1 := by rw [expMeasure_Ioi hr le_rfl]; simp
    have h3 := (prob_compl_eq_zero_iff (μ := expMeasure r) measurableSet_Ioi).2 h2
    rw [ae_iff]
    exact h3
  have h2 : ∀ᵐ x ∂expSeq r, ∀ N : ℕ, ∃ i, (N : ℝ) < x i := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff]
    have h3 : ∀ n : ℕ, expSeq r {x | ¬∃ i, (N : ℝ) < x i} ≤ (expMeasure r (Iic (N : ℝ))) ^ n := by
      intro n
      calc _ ≤ expSeq r ((Finset.range n : Set ℕ).pi fun _ => Iic (N : ℝ)) := by
            refine measure_mono fun x hx i _ => ?_
            exact not_lt.1 fun h => hx ⟨i, h⟩
        _ = _ := by rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic]; simp
    have h4 : expMeasure r (Iic (N : ℝ)) < 1 := by
      rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_Ioi hr N.cast_nonneg]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h4) h3)
      bot_le
  filter_upwards [h1, h2] with x hx hx2
  refine ⟨hx, fun t => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨i, hi⟩ := hx2 N
  refine ⟨i + 1, ?_⟩
  have : 0 ≤ S x i := Finset.sum_nonneg fun j _ => (hx j).le
  rw [S_succ]
  linarith

/-- The number of arrivals up to age `a`. -/
private noncomputable def cnt (x : ℕ → ℝ) (a : ℝ) : ℕ := {n : ℕ | S x (n + 1) ≤ a}.ncard

private theorem cnt_eq_iff {x : ℕ → ℝ} (h : Good x) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    cnt x a = n ↔ S x n ≤ a ∧ a < S x (n + 1) := by
  have key : ∀ n, S x n ≤ a ∧ a < S x (n + 1) → cnt x a = n := by
    rintro n ⟨h1, h2⟩
    have : {k : ℕ | S x (k + 1) ≤ a} = Iio n := by
      ext k
      change S x (k + 1) ≤ a ↔ k < n
      constructor
      · intro hk
        by_contra hkn
        have := h.strictMono.monotone (show n + 1 ≤ k + 1 by omega)
        linarith
      · intro hk
        exact (h.strictMono.monotone (show k + 1 ≤ n by omega)).trans h1
    rw [cnt, this, Set.ncard_Iio_nat]
  refine ⟨fun hn => ?_, key n⟩
  classical
  have h3 := h.2 a
  have h4 : Nat.find h3 ≠ 0 := by
    intro h0
    have := Nat.find_spec h3
    rw [h0] at this
    simp only [S, Finset.range_zero, Finset.sum_empty] at this
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4
  have h5 : S x m ≤ a ∧ a < S x (m + 1) := by
    refine ⟨not_lt.1 (Nat.find_min h3 (by omega)), ?_⟩
    have := Nat.find_spec h3
    rwa [hm] at this
  rw [← hn, key m h5]
  exact h5

private theorem law_S {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (expSeq r).map (fun x => S x (n + 1)) = gammaMeasure (n + 1) r := by
  have := isProbabilityMeasure_expMeasure hr
  have h := PoissonProcess.hasLaw_arrivalTime (P := expSeq r) (T := fun i x => x i)
    (r := ⟨r, hr.le⟩) (by exact hr)
    (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) i).hasLaw)
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) n
  exact h.map_eq

private theorem measurable_gpdf (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem campbell {r : ℝ} (hr : 0 < r) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∑' n : ℕ, ∫⁻ x, h (S x (n + 1)) ∂expSeq r =
      ENNReal.ofReal r * ∫⁻ s in Ioi 0, h s := by
  have h1 : ∀ n : ℕ, ∫⁻ x, h (S x (n + 1)) ∂expSeq r =
      ∫⁻ s in Ioi 0, gammaPDF (n + 1) r s * h s := by
    intro n
    rw [← lintegral_map hh (measurable_S _), law_S hr, gammaMeasure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gpdf _ _) hh,
      ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
    rw [show ∫⁻ a in (Ioi (0 : ℝ))ᶜ, (gammaPDF (n + 1) r * h) a = 0 from ?_, add_zero]
    · rfl
    · rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
      refine (setLIntegral_congr_fun measurableSet_Iio fun s hs => ?_).trans lintegral_zero
      simp only [Pi.mul_apply]
      rw [gammaPDF_of_neg hs, zero_mul]
  simp_rw [h1]
  have h4 : ∀ n : ℕ, Measurable fun s => gammaPDF (n + 1) r s * h s := fun n =>
    (measurable_gpdf _ _).mul hh
  rw [← lintegral_tsum fun n => (h4 n).aemeasurable, ← lintegral_const_mul _ hh]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 ≤ s := le_of_lt hs
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h2 : ∀ n : ℕ, gammaPDF (n + 1) r s =
      ENNReal.ofReal (r * Real.exp (-(r * s)) * ((r * s) ^ n / n.factorial)) := by
    intro n
    rw [gammaPDF_of_nonneg hs', Real.Gamma_nat_eq_factorial]
    congr 1
    rw [add_sub_cancel_right, Real.rpow_natCast]
    have : r ^ ((n : ℝ) + 1) = r ^ n * r := by
      rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one]
    rw [this, mul_pow]
    ring
  simp_rw [h2]
  have h3 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r * s)).mul_left
    (r * Real.exp (-(r * s)))
  rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h3.summable, h3.tsum_eq]

private theorem approx {g : ℝ → ℝ} (hm : Measurable g) (h0 : ∀ s, 0 ≤ g s) (h1 : ∀ s, g s ≤ 1) :
    ∃ G : ℕ → ℝ → ℝ, (∀ m, Continuous (G m)) ∧ (∀ m s, 0 ≤ G m s) ∧ (∀ m s, G m s ≤ 1) ∧
      ∀ᵐ s, Tendsto (fun m => G m s) atTop (𝓝 (g s)) := by
  have hi : ∀ a c, IntervalIntegrable g volume a c := fun a c =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [abs_of_nonneg (h0 t)] using h1 t)
  have hloc : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [abs_of_nonneg (h0 t)] using h1 t)
  have hP := intervalIntegral.continuous_primitive hi 0
  have hdiff : ∀ (m : ℕ) (s : ℝ), (∫ u in (0 : ℝ)..s + 1 / ((m : ℝ) + 1), g u) -
      (∫ u in (0 : ℝ)..s, g u) = ∫ u in s..s + 1 / ((m : ℝ) + 1), g u := fun m s =>
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have hpos : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  refine ⟨fun m s => ((m : ℝ) + 1) * ((∫ u in (0 : ℝ)..s + 1 / ((m : ℝ) + 1), g u) -
      ∫ u in (0 : ℝ)..s, g u), fun m => ?_, fun m s => ?_, fun m s => ?_, ?_⟩
  · exact continuous_const.mul ((hP.comp (continuous_id.add continuous_const)).sub hP)
  · change 0 ≤ ((m : ℝ) + 1) * (_ - _)
    rw [hdiff]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [hpos m]) fun u _ => h0 u)
  · change ((m : ℝ) + 1) * (_ - _) ≤ 1
    rw [hdiff]
    have h2 : ∫ u in s..s + 1 / ((m : ℝ) + 1), g u ≤ ∫ u in s..s + 1 / ((m : ℝ) + 1), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith [hpos m]) (hi _ _)
        intervalIntegrable_const fun u _ => h1 u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at h2
    calc _ ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by gcongr
      _ = 1 := by field_simp
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with s hs
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hs 0)
    have h3 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun m => (hpos m).ne'⟩
    refine (h2.comp h3).congr fun m => ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv]

private theorem pgfl_n {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hm : Measurable g) (h0 : ∀ s, 0 ≤ g s)
    (h1 : ∀ s, g s ≤ 1) (t : ℝ≥0) (n : ℕ) :
    ∫⁻ x in {x | cnt x t = n}, ∏ j : Fin n, ENNReal.ofReal (g (S x (j + 1))) ∂expSeq r =
      ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n * (∫ s in (0 : ℝ)..t, g s) ^ n /
        (n.factorial : ℝ)) := by
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨G, hGc, hG0, hG1, hGt⟩ := approx hm h0 h1
  have hG : ∀ m, ∫⁻ x in {x | cnt x t = n}, ∏ j : Fin n, ENNReal.ofReal (G m (S x (j + 1)))
      ∂expSeq r = ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n * (∫ s in (0 : ℝ)..t, G m s) ^ n /
        (n.factorial : ℝ)) := fun m =>
    PoissonProcess.setLIntegral_prod_arrivalTime (P := expSeq r) (T := fun i x => x i)
      (r := ⟨r, hr.le⟩) (by exact hr)
      (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) i).hasLaw)
      (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) (hGc m) (hG0 m) t n
  have hae : ∀ᵐ x ∂expSeq r, ∀ j : ℕ, Tendsto (fun m => G m (S x (j + 1))) atTop
      (𝓝 (g (S x (j + 1)))) := by
    rw [ae_all_iff]
    intro j
    refine ae_of_ae_map (measurable_S (j + 1)).aemeasurable (p := fun s =>
      Tendsto (fun m => G m s) atTop (𝓝 (g s))) ?_
    rw [law_S hr j]
    exact withDensity_absolutelyContinuous _ _ hGt
  have hL : Tendsto (fun m => ∫⁻ x in {x | cnt x t = n},
      ∏ j : Fin n, ENNReal.ofReal (G m (S x (j + 1))) ∂expSeq r) atTop
      (𝓝 (∫⁻ x in {x | cnt x t = n}, ∏ j : Fin n, ENNReal.ofReal (g (S x (j + 1)))
        ∂expSeq r)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun m => ?_) (fun m => ?_)
      ?_ ?_
    · exact Finset.measurable_fun_prod _ fun j _ =>
        ((hGc m).measurable.comp (measurable_S _)).ennreal_ofReal
    · exact ae_of_all _ fun x => Finset.prod_le_one fun j _ => ENNReal.ofReal_le_one.2 (hG1 m _)
    · rw [lintegral_one]; exact measure_ne_top _ _
    · filter_upwards [ae_restrict_of_ae hae] with x hx
      simp_rw [← ENNReal.ofReal_prod_of_nonneg fun (j : Fin n) _ => hG0 _ (S x (j + 1)),
        ← ENNReal.ofReal_prod_of_nonneg fun (j : Fin n) _ => h0 (S x (j + 1))]
      exact ENNReal.tendsto_ofReal (tendsto_finsetProd _ fun j _ => hx j)
  have hR : Tendsto (fun m => ∫ s in (0 : ℝ)..t, G m s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun m => (hGc m).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun s _ => ?_) intervalIntegrable_const ?_
    · rw [Real.norm_of_nonneg (hG0 m s)]; exact hG1 m s
    · filter_upwards [hGt] with s hs _ using hs
  simp_rw [hG] at hL
  refine tendsto_nhds_unique hL (ENNReal.tendsto_ofReal ?_)
  exact ((hR.pow n).const_mul _).div_const _

private theorem nullMeasurableSet_cnt {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    NullMeasurableSet {x | cnt x t = n} (expSeq r) := by
  have h1 : MeasurableSet {x | S x n ≤ t ∧ t < S x (n + 1)} :=
    (measurableSet_le (measurable_S n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_S (n + 1)))
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [ae_good hr] with x hx
  exact (cnt_eq_iff hx ht n).symm

private theorem pgfl {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hm : Measurable g) (h0 : ∀ s, 0 ≤ g s)
    (h1 : ∀ s, g s ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ∏ j ∈ Finset.range (cnt x t), ENNReal.ofReal (g (S x (j + 1))) ∂expSeq r =
      ENNReal.ofReal (Real.exp (-(r * ∫ s in (0 : ℝ)..t, (1 - g s)))) := by
  have hi : ∀ a c, IntervalIntegrable g volume a c := fun a c =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [abs_of_nonneg (h0 t)] using h1 t)
  have hU : (⋃ n : ℕ, {x | cnt x t = n}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨cnt x t, rfl⟩
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion₀ (nullMeasurableSet_cnt hr ht)
    fun m n hmn => Disjoint.aedisjoint (Set.disjoint_left.2 fun x h2 h3 =>
      hmn (Eq.trans (Eq.symm h2) h3))]
  have h2 : ∀ n : ℕ, ∫⁻ x in {x | cnt x t = n}, ∏ j ∈ Finset.range (cnt x t),
      ENNReal.ofReal (g (S x (j + 1))) ∂expSeq r = ENNReal.ofReal (Real.exp (-(r * t)) *
        ((r * ∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ))) := by
    intro n
    have h3 : ∫⁻ x in {x | cnt x t = n}, ∏ j : Fin n, ENNReal.ofReal (g (S x (j + 1)))
        ∂expSeq r = ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n * (∫ s in (0 : ℝ)..t, g s) ^ n /
        (n.factorial : ℝ)) := pgfl_n hr hm h0 h1 ⟨t, ht⟩ n
    rw [show Real.exp (-(r * t)) * ((r * ∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(r * t)) * r ^ n * (∫ s in (0 : ℝ)..t, g s) ^ n / (n.factorial : ℝ) by
        rw [mul_pow]; ring, ← h3]
    refine lintegral_congr_ae ((ae_restrict_iff'₀ (nullMeasurableSet_cnt hr ht n)).2
      (ae_of_all _ fun x hx => ?_))
    have hx' : cnt x t = n := hx
    simp only [hx']
    exact Finset.prod_range fun j => ENNReal.ofReal (g (S x (j + 1)))
  simp_rw [h2]
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, g s := intervalIntegral.integral_nonneg ht fun s _ => h0 s
  have h3 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r * ∫ s in (0 : ℝ)..t, g s)).mul_left
    (Real.exp (-(r * t)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h3
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h3.summable, h3.tsum_eq,
    intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_const]
  congr 2
  simp
  ring

private theorem S_nonneg {x : ℕ → ℝ} (h : Good x) (n : ℕ) : 0 ≤ S x n :=
  Finset.sum_nonneg fun i _ => (h.1 i).le

private theorem lintegral_reflect (F : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ s in Ioi 0, (Iic a).indicator (fun s => F (a - s)) s = ∫⁻ y in Ioc 0 a, F y := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_sub_left_eq_self _ a]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have h2 : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, h2] with s hs0 hsa
  by_cases h : 0 < s ∧ s < a
  · rw [indicator_of_mem (show a - s ∈ Ioi 0 from sub_pos.2 h.2),
      indicator_of_mem (show a - s ∈ Iic a from by simp [h.1.le]),
      indicator_of_mem (show s ∈ Ioc 0 a from ⟨h.1, h.2.le⟩), sub_sub_cancel]
  · rw [indicator_of_notMem (show s ∉ Ioc 0 a from fun h' => h ⟨h'.1, lt_of_le_of_ne h'.2 hsa⟩)]
    by_cases h3 : s < a
    · have h4 : ¬ 0 < s := fun h' => h ⟨h', h3⟩
      rw [indicator_apply, ite_eq_left (show a - s ∈ Ioi 0 from sub_pos.2 h3)]
      refine indicator_of_notMem (fun h' => ?_) _
      have h5 : a - s ≤ a := h'
      exact hs0 (le_antisymm (not_lt.1 h4) (by linarith))
    · exact indicator_of_notMem (fun h' => h3 (sub_pos.1 h')) _

/-- The law of the age of the latest arrival. -/
private theorem last_law {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (g0 : ℝ≥0∞) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, (if cnt x a = 0 then g0 else g (a - S x (cnt x a))) ∂expSeq r =
      ENNReal.ofReal (Real.exp (-(r * a))) * g0 +
        ∫⁻ y in Ioc 0 a, ENNReal.ofReal (r * Real.exp (-(r * y))) * g y := by
  have := isProbabilityMeasure_expMeasure hr
  have hT : MeasurableSet {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  set H : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2}.indicator fun q => g (a - q.1)
    with hH
  have hHm : Measurable H := (hg.comp (measurable_const.sub measurable_fst)).indicator hT
  have hae : ∀ᵐ x ∂expSeq r, (if cnt x a = 0 then g0 else g (a - S x (cnt x a))) =
      (Ioi a).indicator (fun _ => g0) (x 0) + ∑' n : ℕ, H (S x (n + 1), x (n + 1)) := by
    filter_upwards [ae_good hr] with x hx
    have hmem : ∀ n, (S x (n + 1), x (n + 1)) ∈ {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2} ↔
        cnt x a = n + 1 := by
      intro n
      rw [cnt_eq_iff hx ha, S_succ x (n + 1)]
      change S x (n + 1) ≤ a ∧ a - S x (n + 1) < x (n + 1) ↔ _
      rw [sub_lt_iff_lt_add']
    have h0 : cnt x a = 0 ↔ x 0 ∈ Ioi a := by
      rw [cnt_eq_iff hx ha]
      simp [S, ha]
    by_cases h : cnt x a = 0
    · rw [ite_eq_left h, indicator_of_mem (h0.1 h), tsum_eq_zero_iff.2, add_zero]
      intro n
      exact indicator_of_notMem (fun h' => by have := (hmem n).1 h'; omega) _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [ite_eq_right h, indicator_of_notMem (fun h' => h (h0.2 h')), zero_add,
        tsum_eq_single m]
      · rw [hH, indicator_of_mem ((hmem m).2 hm), hm]
      · intro n hn
        exact indicator_of_notMem (fun h' => by have := (hmem n).1 h'; omega) _
  have hx0 : ∀ i, Measurable fun x : ℕ → ℝ => x i := fun i => measurable_pi_apply i
  have hx1 : Measurable fun x : ℕ → ℝ => (Ioi a).indicator (fun _ => g0) (x 0) :=
    (measurable_const.indicator measurableSet_Ioi).comp (hx0 0)
  have hx2 : ∀ n : ℕ, Measurable fun x : ℕ → ℝ => H (S x (n + 1), x (n + 1)) := fun n =>
    hHm.comp ((measurable_S _).prodMk (hx0 _))
  rw [lintegral_congr_ae hae, lintegral_add_left hx1,
    lintegral_tsum fun n => (hx2 n).aemeasurable]
  congr 1
  · have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) 0).lintegral_comp
      (f := (Ioi a).indicator fun _ => g0) (measurable_const.indicator measurableSet_Ioi)
    refine h1.trans ?_
    rw [lintegral_indicator_const measurableSet_Ioi, expMeasure_Ioi hr ha, mul_comm]
  · set K : ℝ → ℝ≥0∞ := (Iic a).indicator fun s =>
      ENNReal.ofReal (Real.exp (-(r * (a - s)))) * g (a - s) with hK
    have hKm : Measurable K := by
      refine Measurable.indicator ?_ measurableSet_Iic
      exact (by fun_prop : Measurable fun s => ENNReal.ofReal (Real.exp (-(r * (a - s))))).mul
        (hg.comp (measurable_const.sub measurable_id))
    have h2 : ∀ n : ℕ, ∫⁻ x, H (S x (n + 1), x (n + 1)) ∂expSeq r =
        ∫⁻ x, K (S x (n + 1)) ∂expSeq r := by
      intro n
      have hind : IndepFun (fun x : ℕ → ℝ => S x (n + 1)) (fun x => x (n + 1)) (expSeq r) := by
        have h3 := (iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure r)
          (X := fun _ x => x) fun _ => measurable_id).indepFun_finsetSum_of_notMem
          (fun i => hx0 i) (s := Finset.range (n + 1)) (i := n + 1) (by simp)
        refine h3.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => rfl)
        simp [S, Finset.sum_apply]
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_S _).aemeasurable
        (hx0 _).aemeasurable).1 hind
      rw [← lintegral_map (g := fun x : ℕ → ℝ => (S x (n + 1), x (n + 1))) hHm
        ((measurable_S _).prodMk (hx0 _)), hmap,
        (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) (n + 1)).map_eq,
        lintegral_prod _ hHm.aemeasurable, lintegral_map hHm.lintegral_prod_right'
        (measurable_S _)]
      refine lintegral_congr fun x => ?_
      by_cases hs : S x (n + 1) ≤ a
      · have h4 : ∀ y, H (S x (n + 1), y) =
            (Ioi (a - S x (n + 1))).indicator (fun _ => g (a - S x (n + 1))) y := by
          intro y
          by_cases hy : a - S x (n + 1) < y
          · have hy' : y ∈ Ioi (a - S x (n + 1)) := hy
            rw [indicator_of_mem hy']
            exact indicator_of_mem (show (S x (n + 1), y) ∈ {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2}
              from ⟨hs, hy⟩) _
          · have hy' : y ∉ Ioi (a - S x (n + 1)) := hy
            rw [indicator_of_notMem hy']
            exact indicator_of_notMem (fun h' : (S x (n + 1), y) ∈
              {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2} => hy h'.2) _
        simp_rw [h4]
        rw [lintegral_indicator_const measurableSet_Ioi, expMeasure_Ioi hr (by linarith),
          hK, indicator_of_mem (show S x (n + 1) ∈ Iic a from hs), mul_comm]
      · rw [hK, indicator_of_notMem (show S x (n + 1) ∉ Iic a from hs)]
        refine (lintegral_congr fun y => ?_).trans lintegral_zero
        exact indicator_of_notMem (fun h' : (S x (n + 1), y) ∈
          {q : ℝ × ℝ | q.1 ≤ a ∧ a - q.1 < q.2} => hs h'.1) _
    simp_rw [h2]
    rw [campbell hr hKm, hK, lintegral_reflect
      (fun y => ENNReal.ofReal (Real.exp (-(r * y))) * g y) a,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul hr.le, mul_assoc]

/-! ### Decomposition of the tree at the ancestor -/

/-- The subtree founded by the child of rank `j` of the ancestor. -/
private def sub (ω : Sample) (j : ℕ) : Sample := fun u => ω (u ++ [j])

private theorem birthAge_append (ω : Sample) (u : List ℕ) (j i : ℕ) :
    birthAge ω (u ++ [j]) i = birthAge (sub ω j) u i := rfl

private theorem mutCount_append (ω : Sample) (u : List ℕ) (j : ℕ) (a : ℝ) :
    mutCount ω (u ++ [j]) a = mutCount (sub ω j) u a := rfl

private theorem birthTime_append (ω : Sample) (u : List ℕ) (j : ℕ) :
    birthTime ω (u ++ [j]) = birthAge ω [] j + birthTime (sub ω j) u := by
  induction u with
  | nil => simp [birthTime]
  | cons i u ih =>
    rw [List.cons_append, birthTime, birthTime, ih, birthAge_append]
    ring

private theorem isBorn_append (ω : Sample) (u : List ℕ) (j : ℕ) :
    IsBorn ω (u ++ [j]) ↔ ENNReal.ofReal (birthAge ω [] j) < life ω [] ∧ IsBorn (sub ω j) u := by
  induction u with
  | nil => simp [IsBorn]
  | cons i u ih =>
    rw [List.cons_append, IsBorn, IsBorn, ih, birthAge_append, and_assoc]
    rfl

private theorem isAlive_append (ω : Sample) (t : ℝ) (u : List ℕ) (j : ℕ) :
    IsAlive ω t (u ++ [j]) ↔ ENNReal.ofReal (birthAge ω [] j) < life ω [] ∧
      IsAlive (sub ω j) (t - birthAge ω [] j) u := by
  unfold IsAlive
  rw [isBorn_append, birthTime_append, sub_sub, le_sub_iff_add_le', and_assoc]
  rfl

private theorem allele_nil (ω : Sample) (a : ℝ) :
    allele ω [] a = if mutCount ω [] a = 0 then none else some ([], mutCount ω [] a - 1) := by
  rw [allele]

private theorem allele_cons (ω : Sample) (j : ℕ) (u : List ℕ) (a : ℝ) :
    allele ω (j :: u) a = if mutCount ω (j :: u) a = 0 then allele ω u (birthAge ω u j)
      else some (j :: u, mutCount ω (j :: u) a - 1) := by
  rw [allele]

private theorem allele_append (ω : Sample) (u : List ℕ) (j : ℕ) (a : ℝ) :
    allele ω (u ++ [j]) a = match allele (sub ω j) u a with
      | none => allele ω [] (birthAge ω [] j)
      | some x => some (x.1 ++ [j], x.2) := by
  induction u generalizing a with
  | nil =>
    have h : mutCount ω [j] a = mutCount (sub ω j) [] a := rfl
    rw [List.nil_append, allele_cons, allele_nil (sub ω j), h]
    by_cases h0 : mutCount (sub ω j) [] a = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]; rfl
  | cons i u ih =>
    have h : mutCount ω (i :: (u ++ [j])) a = mutCount (sub ω j) (i :: u) a := rfl
    rw [List.cons_append, allele_cons, allele_cons (sub ω j), h, birthAge_append, ih]
    by_cases h0 : mutCount (sub ω j) (i :: u) a = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]; rfl

private theorem carriedAllele_append (ω : Sample) (t : ℝ) (u : List ℕ) (j : ℕ) :
    carriedAllele ω t (u ++ [j]) = match carriedAllele (sub ω j) (t - birthAge ω [] j) u with
      | none => allele ω [] (birthAge ω [] j)
      | some x => some (x.1 ++ [j], x.2) := by
  unfold carriedAllele
  rw [birthTime_append, allele_append, sub_sub]

/-- Number of individuals alive at time `t` whose allele lies in `s`. -/
private noncomputable def cts (ω : Sample) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) : ℝ≥0∞ :=
  ∑' u : List ℕ, {u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}.indicator 1 u

private theorem cts_eq_encard (ω : Sample) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) :
    cts ω t s = ({u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}.encard : ℝ≥0∞) := by
  rw [cts, ← ENNReal.tsum_set_one, tsum_subtype (f := fun _ => (1 : ℝ≥0∞))]
  rfl

private theorem cts_int (ω : Sample) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) :
    cts ω t s = ∞ ∨ ∃ n : ℕ, cts ω t s = n := by
  rw [cts_eq_encard]
  rcases eq_or_ne ({u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}.encard) ⊤ with h | h
  · left; rw [h]; rfl
  · right
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    exact ⟨n, by rw [← hn]; rfl⟩

private theorem tsum_list (f : List ℕ → ℝ≥0∞) :
    ∑' u, f u = f [] + ∑' j : ℕ, ∑' u, f (u ++ [j]) := by
  have hinj : Function.Injective fun p : ℕ × List ℕ => p.2 ++ [p.1] := by
    rintro ⟨j, u⟩ ⟨j', u'⟩ h
    obtain ⟨h4, h5⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h5
    exact Prod.ext h5 h4
  rw [tsum_eq_add_tsum_ite ([] : List ℕ), ← hinj.tsum_eq]
  · rw [_root_.tsum_prod']
    simp
  · intro l hl
    have h : l ≠ [] := fun h => hl (by simp [h])
    exact ⟨(l.getLast h, l.dropLast), List.dropLast_append_getLast h⟩

/-- The root decomposition of the counts, for a set `s` of alleles, in terms of the set of
alleles that each child subtree must carry. -/
private theorem cts_root (ω : Sample) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) :
    cts ω t s = {u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}.indicator 1 ([] : List ℕ) +
      ∑' j : ℕ, {j | ENNReal.ofReal (birthAge ω [] j) < life ω []}.indicator
        (fun j => cts (sub ω j) (t - birthAge ω [] j)
          {o | (match o with
            | none => allele ω [] (birthAge ω [] j)
            | some x => some (x.1 ++ [j], x.2)) ∈ s}) j := by
  rw [cts, tsum_list]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : ENNReal.ofReal (birthAge ω [] j) < life ω []
  · rw [indicator_of_mem (show j ∈ {j | ENNReal.ofReal (birthAge ω [] j) < life ω []} from hj),
      cts]
    refine tsum_congr fun u => ?_
    have : (u ++ [j] ∈ {u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}) ↔
        u ∈ {u | IsAlive (sub ω j) (t - birthAge ω [] j) u ∧
          carriedAllele (sub ω j) (t - birthAge ω [] j) u ∈
          {o | (match o with
            | none => allele ω [] (birthAge ω [] j)
            | some x => some (x.1 ++ [j], x.2)) ∈ s}} := by
      change IsAlive ω t (u ++ [j]) ∧ carriedAllele ω t (u ++ [j]) ∈ s ↔ _
      rw [isAlive_append, carriedAllele_append]
      simp only [hj, true_and]
      rfl
    by_cases h : u ++ [j] ∈ {u | IsAlive ω t u ∧ carriedAllele ω t u ∈ s}
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  · rw [indicator_of_notMem (show j ∉ {j | ENNReal.ofReal (birthAge ω [] j) < life ω []} from hj),
      tsum_eq_zero_iff]
    intro u
    refine indicator_of_notMem (fun h => hj ?_) _
    exact ((isAlive_append ω t u j).1 h.1).1

private theorem measurable_cnt : Measurable fun p : (ℕ → ℝ) × ℝ => cnt p.1 p.2 := by
  refine measurable_ncard.comp (measurable_set_iff.2 fun n => ?_)
  exact measurableSet_setOfPred.1
    (measurableSet_le ((measurable_S (n + 1)).comp measurable_fst) measurable_snd)

private theorem birthAge_eq (ω : Sample) (u : List ℕ) (j : ℕ) :
    birthAge ω u j = S (ω u).2.1 (j + 1) := rfl

private theorem mutCount_eq (ω : Sample) (u : List ℕ) (a : ℝ) :
    mutCount ω u a = cnt (ω u).2.2 (max a 0) := by
  rw [← Real.coe_toNNReal']; rfl

private theorem measurable_birthAge (u : List ℕ) (j : ℕ) :
    Measurable fun ω : Sample => birthAge ω u j :=
  (measurable_S (j + 1)).comp ((measurable_pi_apply u).snd.fst)

private theorem measurable_birthTime (u : List ℕ) : Measurable fun ω : Sample => birthTime ω u := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih => exact ih.add (measurable_birthAge u j)

private theorem measurableSet_isBorn (u : List ℕ) : MeasurableSet {ω : Sample | IsBorn ω u} := by
  induction u with
  | nil => exact MeasurableSet.univ
  | cons j u ih =>
    exact ih.inter (measurableSet_lt (measurable_birthAge u j).ennreal_ofReal
      (measurable_pi_apply u).fst)

private theorem measurableSet_isAlive (u : List ℕ) :
    MeasurableSet {p : ℝ × Sample | IsAlive p.2 p.1 u} := by
  have h1 : Measurable fun p : ℝ × Sample => birthTime p.2 u :=
    (measurable_birthTime u).comp measurable_snd
  have h2 : Measurable fun p : ℝ × Sample => life p.2 u :=
    ((measurable_pi_apply u).comp measurable_snd).fst
  have h3 : MeasurableSet {p : ℝ × Sample | IsBorn p.2 u} := measurable_snd (measurableSet_isBorn u)
  exact h3.inter ((measurableSet_le h1 measurable_fst).inter
    (measurableSet_le (measurable_fst.sub h1).ennreal_ofReal h2))

private theorem measurable_mutCount (u : List ℕ) :
    Measurable fun p : ℝ × Sample => mutCount p.2 u p.1 := by
  have h1 : Measurable fun p : ℝ × Sample => (p.2 u).2.2 :=
    ((measurable_pi_apply u).comp measurable_snd).snd.snd
  have h2 : Measurable fun p : ℝ × Sample => max p.1 0 := measurable_fst.max measurable_const
  have h3 : (fun p : ℝ × Sample => mutCount p.2 u p.1) =
      (fun q : (ℕ → ℝ) × ℝ => cnt q.1 q.2) ∘ fun p : ℝ × Sample => ((p.2 u).2.2, max p.1 0) :=
    funext fun p => mutCount_eq p.2 u p.1
  rw [h3]
  exact measurable_cnt.comp (h1.prodMk h2)

private theorem measurable_allele (u : List ℕ) :
    @Measurable _ _ _ ⊤ fun p : ℝ × Sample => allele p.2 u p.1 := by
  let instLocalAuto1 : MeasurableSpace (Option (List ℕ × ℕ)) := ⊤
  have h0 : ∀ v : List ℕ, MeasurableSet {p : ℝ × Sample | mutCount p.2 v p.1 = 0} := fun v =>
    measurable_mutCount v (measurableSet_singleton 0)
  have h1 : ∀ v : List ℕ, Measurable fun p : ℝ × Sample =>
      (some (v, mutCount p.2 v p.1 - 1) : Option (List ℕ × ℕ)) := fun v =>
    (measurable_of_countable fun n : ℕ => (some (v, n - 1) : Option (List ℕ × ℕ))).comp
      (measurable_mutCount v)
  induction u with
  | nil =>
    simp_rw [allele_nil]
    exact Measurable.ite (h0 []) measurable_const (h1 [])
  | cons j u ih =>
    simp_rw [allele_cons]
    exact Measurable.ite (h0 (j :: u))
      (ih.comp (((measurable_birthAge u j).comp measurable_snd).prodMk measurable_snd)) (h1 _)

private theorem measurableSet_carried (u : List ℕ) (s : Set (Option (List ℕ × ℕ))) :
    MeasurableSet {p : ℝ × Sample | carriedAllele p.2 p.1 u ∈ s} := by
  let instLocalAuto2 : MeasurableSpace (Option (List ℕ × ℕ)) := ⊤
  exact ((measurable_allele u).comp ((measurable_fst.sub ((measurable_birthTime u).comp
    measurable_snd)).prodMk measurable_snd)) (show MeasurableSet s from trivial)

private theorem measurable_cts (s : Set (Option (List ℕ × ℕ))) :
    Measurable fun p : ℝ × Sample => cts p.2 p.1 s := by
  refine Measurable.tsum fun u => ?_
  have h : Measurable ({p : ℝ × Sample | IsAlive p.2 p.1 u ∧ carriedAllele p.2 p.1 u ∈ s}.indicator
      fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator ((measurableSet_isAlive u).inter (measurableSet_carried u s))
  exact h

/-- Glues the data of the ancestor and the subtrees of its children into one sample. -/
private noncomputable def gl {E : Type*} (q : E × (ℕ → List ℕ → E)) : List ℕ → E := fun l =>
  if h : l = [] then q.1 else q.2 (l.getLast h) l.dropLast

private theorem gl_nil {E : Type*} (q : E × (ℕ → List ℕ → E)) : gl q [] = q.1 := rfl

private theorem gl_append {E : Type*} (q : E × (ℕ → List ℕ → E)) (u : List ℕ) (j : ℕ) :
    gl q (u ++ [j]) = q.2 j u := by
  simp [gl]

private theorem sub_gl (q : Data × (ℕ → Sample)) (j : ℕ) : sub (gl q) j = q.2 j :=
  funext fun u => gl_append q u j

private theorem measurable_gl {E : Type*} [MeasurableSpace E] :
    Measurable (gl : E × (ℕ → List ℕ → E) → List ℕ → E) := by
  refine Measurable.of_eval fun l => ?_
  by_cases h : l = []
  · subst h; exact measurable_fst
  · have : (fun q : E × (ℕ → List ℕ → E) => gl q l) =
        fun q => q.2 (l.getLast h) l.dropLast := by
      funext q; simp [gl, h]
    rw [this]
    exact (measurable_pi_apply l.dropLast).comp ((measurable_pi_apply (l.getLast h)).comp
      measurable_snd)

private theorem mp_gl {E : Type*} [MeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ] :
    MeasurePreserving gl
      (ρ.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => ρ))
      (Measure.infinitePi fun _ : List ℕ => ρ) := by
  refine ⟨measurable_gl, ?_⟩
  have h := root_split ρ
  rw [← h.map_eq, Measure.map_map measurable_gl h.measurable]
  have : gl ∘ (fun ω : List ℕ → E => (ω [], fun (j : ℕ) (u : List ℕ) => ω (u ++ [j]))) = id := by
    funext ω l
    by_cases hl : l = []
    · subst hl; rfl
    · simp [gl, hl, List.dropLast_append_getLast]
  rw [this, Measure.map_id]

section tree

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)

/-- The law of an i.i.d. sequence of splitting trees. -/
private noncomputable abbrev fam : Measure (ℕ → Sample) :=
  Measure.infinitePi fun _ : ℕ => measure PV hb hν

private theorem root_lintegral {H : Sample → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ω ∂measure PV hb hν = ∫⁻ v, ∫⁻ y, ∫⁻ q : (ℕ → ℝ) × (ℕ → Sample),
      H (gl ((v, q.1, y), q.2)) ∂(expSeq b).prod (fam PV hb hν) ∂expSeq ν ∂PV := by
  have := isProbabilityMeasure_expMeasure hb
  have := isProbabilityMeasure_expMeasure hν
  have h1 : ∫⁻ ω, H ω ∂measure PV hb hν =
      ∫⁻ q, H (gl q) ∂(individualLaw PV hb hν).prod (fam PV hb hν) :=
    ((mp_gl (individualLaw PV hb hν)).lintegral_comp hH).symm
  have hHg : Measurable fun q => H (gl q) := hH.comp measurable_gl
  have h2 : Measurable fun d : Data => ∫⁻ Y, H (gl (d, Y)) ∂fam PV hb hν :=
    hHg.lintegral_prod_right'
  rw [h1, lintegral_prod _ hHg.aemeasurable]
  change ∫⁻ d, _ ∂PV.prod ((expSeq b).prod (expSeq ν)) = _
  rw [lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun v => ?_
  have h3 : Measurable fun e : (ℕ → ℝ) × (ℕ → ℝ) => ∫⁻ Y, H (gl ((v, e), Y)) ∂fam PV hb hν :=
    h2.comp measurable_prodMk_left
  rw [lintegral_prod_symm' _ h3]
  refine lintegral_congr fun y => ?_
  have h4 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => H (gl ((v, q.1, y), q.2)) :=
    hHg.comp ((measurable_const.prodMk
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  rw [lintegral_prod _ h4.aemeasurable]

private theorem S_zero (x : ℕ → ℝ) : S x 0 = 0 := by simp [S]

seal S cnt cts

private theorem bk_le {m t : ℝ} (hmt : m ≤ t) {e : ℝ≥0∞}
    (hme : ENNReal.ofReal m ≤ e) : m ≤ t - bk t e := by
  unfold bk
  split_ifs with h
  · simpa using hmt
  · rw [sub_sub_cancel]
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt (not_le.1 h))).1 hme

/-- The generating function at `z` of the number of living carriers of an allele in `s`. -/
private noncomputable def Fz (s : Set (Option (List ℕ × ℕ))) (z t : ℝ) : ℝ :=
  (∫⁻ ω, pw z (cts ω t s) ∂measure PV hb hν).toReal

private theorem lint_pw_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (f : Ω → ℝ≥0∞) : ∫⁻ ω, pw z (f ω) ∂μ ≤ 1 :=
  (lintegral_mono fun _ => pw_le_one hz hz1 _).trans (by simp)

private theorem ofReal_Fz (s : Set (Option (List ℕ × ℕ))) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (t : ℝ) : ENNReal.ofReal (Fz PV hb hν s z t) = ∫⁻ ω, pw z (cts ω t s) ∂measure PV hb hν :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (lint_pw_le _ hz hz1 _))

private theorem Fz_nonneg (s : Set (Option (List ℕ × ℕ))) (z t : ℝ) : 0 ≤ Fz PV hb hν s z t :=
  ENNReal.toReal_nonneg

private theorem Fz_le_one (s : Set (Option (List ℕ × ℕ))) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (t : ℝ) : Fz PV hb hν s z t ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    (lint_pw_le (measure PV hb hν) hz hz1 fun ω => cts ω t s)
  simpa [Fz] using this

private theorem measurable_Fz (s : Set (Option (List ℕ × ℕ))) (z : ℝ) :
    Measurable (Fz PV hb hν s z) := by
  have h : Measurable fun p : ℝ × Sample => pw z (cts p.2 p.1 s) :=
    (measurable_pw z).comp (measurable_cts s)
  exact h.lintegral_prod_right'.ennreal_toReal

/-- All birth ages are positive. -/
private def Pos (ω : Sample) : Prop := ∀ u j, 0 < birthAge ω u j

private theorem Good.pos {x : ℕ → ℝ} (h : Good x) (n : ℕ) : 0 < S x (n + 1) := by
  have h1 := h.strictMono (Nat.succ_pos n)
  simpa [S] using h1

private theorem ae_pos : ∀ᵐ ω ∂measure PV hb hν, Pos ω := by
  have := isProbabilityMeasure_expMeasure hb
  have := isProbabilityMeasure_expMeasure hν
  have h2 : ∀ᵐ d ∂individualLaw PV hb hν, Good d.2.1 := by
    have h3 : MeasurePreserving (fun d : Data => d.2.1) (individualLaw PV hb hν) (expSeq b) :=
      measurePreserving_fst.comp measurePreserving_snd
    exact h3.quasiMeasurePreserving.ae (ae_good hb)
  refine ae_all_iff.2 fun u => ?_
  have h1 := measurePreserving_eval_infinitePi (fun _ : List ℕ => individualLaw PV hb hν) u
  filter_upwards [h1.quasiMeasurePreserving.ae h2] with ω h j
  rw [birthAge_eq]
  exact Good.pos h j

private theorem birthTime_nonneg {ω : Sample} (h : Pos ω) (u : List ℕ) : 0 ≤ birthTime ω u := by
  induction u with
  | nil => exact le_rfl
  | cons j u ih => exact add_nonneg ih (h u j).le

private theorem cts_neg {ω : Sample} (h : Pos ω) {t : ℝ} (ht : t < 0)
    (s : Set (Option (List ℕ × ℕ))) : cts ω t s = 0 := by
  rw [cts, tsum_eq_zero_iff]
  intro u
  refine indicator_of_notMem (fun h' => ?_) _
  have h1 : birthTime ω u ≤ t := h'.1.2.1
  linarith [birthTime_nonneg h u]

private theorem cts_empty (ω : Sample) (t : ℝ) : cts ω t ∅ = 0 := by
  rw [cts, tsum_eq_zero_iff]
  intro u
  refine indicator_of_notMem (fun h' => ?_) _
  exact h'.2

private theorem ae_pos_fam : ∀ᵐ Y ∂fam PV hb hν, ∀ j, Pos (Y j) :=
  ae_all_iff.2 fun j => (measurePreserving_eval_infinitePi
    (fun _ : ℕ => measure PV hb hν) j).quasiMeasurePreserving.ae (ae_pos PV hb hν)

private theorem pw_sum {z : ℝ} (hz : 0 ≤ z) (f : ℕ → ℝ≥0∞) (s : Finset ℕ) :
    pw z (∑ j ∈ s, f j) = ∏ j ∈ s, pw z (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pw_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pw_add hz, ih]

/-- The number of living carriers, over the subtrees of the children born at an age in `I`. -/
private noncomputable def wsum (I : Set ℝ) (s : Set (Option (List ℕ × ℕ))) (t : ℝ)
    (q : (ℕ → ℝ) × (ℕ → Sample)) : ℝ≥0∞ :=
  ∑' j : ℕ, I.indicator (fun a => cts (q.2 j) (t - a) s) (S q.1 (j + 1))

private theorem measurable_indicator_comp {α : Type*} [MeasurableSpace α] {I : Set ℝ}
    (hI : MeasurableSet I) {f : α → ℝ} (hf : Measurable f) (G : ℝ → α → ℝ≥0∞)
    (hG : Measurable fun q => G (f q) q) :
    Measurable fun q => I.indicator (fun a => G a q) (f q) := by
  have h : (fun q => I.indicator (fun a => G a q) (f q)) =
      (f ⁻¹' I).indicator fun q => G (f q) q := by
    funext q
    by_cases h : f q ∈ I
    · rw [indicator_of_mem h, indicator_of_mem (mem_preimage.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (mem_preimage.1 h'))]
  rw [h]
  exact hG.indicator (hf hI)

private theorem measurable_wsum {I : Set ℝ} (hI : MeasurableSet I)
    (s : Set (Option (List ℕ × ℕ))) (t : ℝ) : Measurable (wsum I s t) := by
  refine Measurable.tsum fun j => ?_
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => S q.1 (j + 1) :=
    (measurable_S _).comp measurable_fst
  have h4 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  have h5 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => (t - S q.1 (j + 1), q.2 j) :=
    (measurable_const.sub h1).prodMk h4
  have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => cts (q.2 j) (t - S q.1 (j + 1)) s :=
    (measurable_cts s).comp h5
  exact measurable_indicator_comp hI h1 (fun a q => cts (q.2 j) (t - a) s) h2

private theorem wsum_eq_sum {I : Set ℝ} (s : Set (Option (List ℕ × ℕ))) {t : ℝ} (ht : 0 ≤ t)
    {x : ℕ → ℝ} (hx : Good x) {Y : ℕ → Sample} (hY : ∀ j, Pos (Y j)) :
    wsum I s t (x, Y) = ∑ j ∈ Finset.range (cnt x t),
      I.indicator (fun a => cts (Y j) (t - a) s) (S x (j + 1)) := by
  refine tsum_eq_sum fun j hj => ?_
  have h1 := ((cnt_eq_iff hx ht _).1 rfl).2
  have h2 : S x (cnt x t + 1) ≤ S x (j + 1) :=
    hx.strictMono.monotone (by simpa using hj)
  by_cases h : S x (j + 1) ∈ I
  · rw [indicator_of_mem h]
    exact cts_neg (hY j) (by linarith) s
  · exact indicator_of_notMem h _

private theorem window_pgf {I : Set ℝ} (hI : MeasurableSet I) (s : Set (Option (List ℕ × ℕ)))
    {z t : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (ht : 0 ≤ t) :
    ∫⁻ q, pw z (wsum I s t q) ∂(expSeq b).prod (fam PV hb hν) =
      ENNReal.ofReal (Real.exp (-(b * ∫ a in (0 : ℝ)..t,
        I.indicator (fun a => 1 - Fz PV hb hν s z (t - a)) a))) := by
  classical
  have := isProbabilityMeasure_expMeasure hb
  set g : ℝ → ℝ := fun a => if a ∈ I then Fz PV hb hν s z (t - a) else 1 with hg
  have hgm : Measurable g := Measurable.ite hI
    ((measurable_Fz PV hb hν s z).comp (measurable_const.sub measurable_id)) measurable_const
  have hg0 : ∀ a, 0 ≤ g a := fun a => by
    simp only [hg]; split_ifs
    · exact Fz_nonneg PV hb hν s z _
    · exact zero_le_one
  have hg1 : ∀ a, g a ≤ 1 := fun a => by
    simp only [hg]; split_ifs
    · exact Fz_le_one PV hb hν s hz hz1 _
    · exact le_rfl
  have h1 : ∀ a, I.indicator (fun a => 1 - Fz PV hb hν s z (t - a)) a = 1 - g a := fun a => by
    by_cases h : a ∈ I
    · rw [indicator_of_mem h]; simp only [hg, h, ↓reduceIte]
    · rw [indicator_of_notMem h]; simp only [hg, h, ↓reduceIte, sub_self]
  simp_rw [h1]
  have hWm : Measurable fun q => pw z (wsum I s t q) :=
    (measurable_pw z).comp (measurable_wsum hI s t)
  rw [← pgfl hb hgm hg0 hg1 ht, lintegral_prod _ hWm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_good hb] with x hx
  have h2 : ∀ᵐ Y ∂fam PV hb hν, pw z (wsum I s t (x, Y)) = ∏ j ∈ Finset.range (cnt x t),
      pw z (I.indicator (fun a => cts (Y j) (t - a) s) (S x (j + 1))) := by
    filter_upwards [ae_pos_fam PV hb hν] with Y hY
    rw [wsum_eq_sum s ht hx hY, pw_sum hz]
  rw [lintegral_congr_ae h2]
  have h3 : ∀ j, Measurable fun ω : Sample =>
      pw z (I.indicator (fun a => cts ω (t - a) s) (S x (j + 1))) := fun j => by
    refine (measurable_pw z).comp ?_
    by_cases h : S x (j + 1) ∈ I
    · simp_rw [indicator_of_mem h]
      exact (measurable_cts s).comp measurable_prodMk_left
    · simp_rw [indicator_of_notMem h]
      exact measurable_const
  have h4 : ∀ j, Measurable fun Y : ℕ → Sample =>
      pw z (I.indicator (fun a => cts (Y j) (t - a) s) (S x (j + 1))) := fun j =>
    (h3 j).comp (measurable_pi_apply j)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _
    (fun (j : ℕ) (Y : ℕ → Sample) =>
      pw z (I.indicator (fun a => cts (Y j) (t - a) s) (S x (j + 1))))
    (iIndepFun_infinitePi (P := fun _ : ℕ => measure PV hb hν)
      (X := fun j ω => pw z (I.indicator (fun a => cts ω (t - a) s) (S x (j + 1)))) h3) h4]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => measure PV hb hν) j).lintegral_comp (h3 j)]
  by_cases h : S x (j + 1) ∈ I
  · simp_rw [indicator_of_mem h]
    simp only [hg, h, ↓reduceIte]
    exact (ofReal_Fz PV hb hν s hz hz1 _).symm
  · simp_rw [indicator_of_notMem h]
    simp [hg, h, pw_zero]

/-- The ages from `m` up to the end `e` of a life. -/
private def win (m : ℝ) (e : ℝ≥0∞) : Set ℝ := {a : ℝ | m ≤ a ∧ ENNReal.ofReal a < e}

private theorem measurableSet_win (m : ℝ) (e : ℝ≥0∞) : MeasurableSet (win m e) :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private theorem win_integral (f : ℝ → ℝ) {m t : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t) {e : ℝ≥0∞}
    (hme : ENNReal.ofReal m ≤ e) :
    ∫ a in (0 : ℝ)..t, (win m e).indicator (fun a => f (t - a)) a =
      ∫ u in bk t e..t - m, f u := by
  have ht : 0 ≤ t := hm.trans hmt
  have hbk := bk_mem ht e
  have hkey : ∀ a, 0 ≤ a → a < t → (ENNReal.ofReal a < e ↔ a < t - bk t e) := by
    intro a ha hat
    unfold bk
    split_ifs with h
    · simp only [sub_zero, hat, iff_true]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hat).trans_le h
    · rw [ENNReal.ofReal_lt_iff_lt_toReal ha (ne_top_of_lt (not_le.1 h)), sub_sub_cancel]
  have hmc := bk_le hmt hme
  have h1 := intervalIntegral.integral_comp_sub_left (a := m) (b := t - bk t e) f t
  rw [sub_sub_cancel] at h1
  rw [← h1, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hmc,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ c : ℝ, ∀ᵐ a : ℝ, a ≠ c := fun c => by simp [ae_iff, measure_singleton]
  filter_upwards [hne m, hne (t - bk t e), hne t] with a h2 h3 h4
  by_cases h : a ∈ Ioc m (t - bk t e)
  · have h5 : a < t := lt_of_le_of_ne (h.2.trans (by linarith)) h4
    have h6 : 0 < a := lt_of_le_of_lt hm h.1
    rw [indicator_of_mem h, indicator_of_mem (show a ∈ Ioc 0 t from ⟨h6, h5.le⟩),
      indicator_of_mem (show a ∈ win m e from
        ⟨h.1.le, (hkey a h6.le h5).2 (lt_of_le_of_ne h.2 h3)⟩)]
  · rw [indicator_of_notMem h]
    by_cases h5 : a ∈ Ioc 0 t
    · rw [indicator_of_mem h5]
      refine indicator_of_notMem (fun h6 => ?_) _
      refine h ⟨lt_of_le_of_ne h6.1 (Ne.symm h2), ?_⟩
      exact ((hkey a h5.1.le (lt_of_le_of_ne h5.2 h4)).1 h6.2).le
    · exact indicator_of_notMem h5 _

private theorem win_pgf (s : Set (Option (List ℕ × ℕ))) {z m t : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hm : 0 ≤ m) (hmt : m ≤ t) {e : ℝ≥0∞} (hme : ENNReal.ofReal m ≤ e) :
    ∫⁻ q, pw z ((if ENNReal.ofReal t ≤ e then 1 else 0) + wsum (win m e) s t q)
        ∂(expSeq b).prod (fam PV hb hν) =
      ENNReal.ofReal ((if ENNReal.ofReal t ≤ e then z else 1) *
        Real.exp (-(b * ∫ u in bk t e..t - m, (1 - Fz PV hb hν s z u)))) := by
  simp_rw [pw_add hz]
  have hWm : Measurable fun q => pw z (wsum (win m e) s t q) :=
    (measurable_pw z).comp (measurable_wsum (measurableSet_win m e) s t)
  rw [lintegral_const_mul _ hWm,
    window_pgf PV hb hν (measurableSet_win m e) s hz hz1 (hm.trans hmt),
    win_integral (fun u => 1 - Fz PV hb hν s z u) hm hmt hme]
  split_ifs
  · rw [ENNReal.ofReal_mul hz]
    congr 1
    simpa using pw_natCast z 1
  · rw [pw_zero, ENNReal.ofReal_mul zero_le_one, ENNReal.ofReal_one]

/-- The allele of the ancestor after `n` mutations. -/
private noncomputable def sn (n : ℕ) : Option (List ℕ × ℕ) :=
  if n = 0 then none else some ([], n - 1)

private theorem sn_inj {m n : ℕ} : sn m = sn n ↔ m = n := by
  unfold sn
  split_ifs with h1 h2 h2
  · simp [h1, h2]
  · simp only [false_iff]; omega
  · simp only [false_iff]; omega
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem allele_root (ω : Sample) {a : ℝ} (ha : 0 ≤ a) :
    allele ω [] a = sn (cnt (ω []).2.2 a) := by
  rw [allele_nil, mutCount_eq, max_eq_left ha, sn]

private theorem child_set (j n k : ℕ) :
    {o : Option (List ℕ × ℕ) | (match o with
      | none => sn n
      | some x => some (x.1 ++ [j], x.2)) ∈ ({sn k} : Set (Option (List ℕ × ℕ)))} =
      if n = k then {none} else ∅ := by
  ext o
  cases o with
  | none =>
    simp only [mem_ofPred_eq, mem_singleton_iff, sn_inj]
    split_ifs with h <;> simp [h]
  | some x =>
    simp only [mem_ofPred_eq, mem_singleton_iff]
    have h : ¬ some (x.1 ++ [j], x.2) = sn k := by unfold sn; split_ifs <;> simp
    split_ifs <;> simp [h]

/-- The root decomposition for the alleles born on the ancestor's own lineage. -/
private theorem cts_lin {v : ℝ≥0∞} {x y : ℕ → ℝ} (hx : Good x) (hy : Good y) (Y : ℕ → Sample)
    (n : ℕ) {t : ℝ} (ht : S y (n + 1) ≠ t) :
    cts (gl ((v, x, y), Y)) t {sn n} =
      (if S y n ≤ t ∧ ENNReal.ofReal t ≤ min v (ENNReal.ofReal (S y (n + 1))) then 1 else 0) +
        wsum (win (S y n) (min v (ENNReal.ofReal (S y (n + 1))))) {none} t (x, Y) := by
  have hroot : gl ((v, x, y), Y) [] = (v, x, y) := rfl
  have hyn := S_nonneg hy n
  rw [cts_root]
  congr 1
  · have h1 : ([] : List ℕ) ∈ {u | IsAlive (gl ((v, x, y), Y)) t u ∧
        carriedAllele (gl ((v, x, y), Y)) t u ∈ ({sn n} : Set (Option (List ℕ × ℕ)))} ↔
        S y n ≤ t ∧ ENNReal.ofReal t ≤ min v (ENNReal.ofReal (S y (n + 1))) := by
      change (True ∧ 0 ≤ t ∧ ENNReal.ofReal (t - 0) ≤ v) ∧
        allele (gl ((v, x, y), Y)) [] (t - 0) = sn n ↔ _
      rw [sub_zero, le_min_iff]
      constructor
      · rintro ⟨⟨_, h2, h3⟩, h4⟩
        rw [allele_root _ h2, sn_inj, hroot, cnt_eq_iff hy h2] at h4
        exact ⟨h4.1, h3, ENNReal.ofReal_le_ofReal h4.2.le⟩
      · rintro ⟨h2, h3, h4⟩
        have h5 : 0 ≤ t := hyn.trans h2
        refine ⟨⟨trivial, h5, h3⟩, ?_⟩
        rw [allele_root _ h5, sn_inj, hroot, cnt_eq_iff hy h5]
        exact ⟨h2, lt_of_le_of_ne
          ((ENNReal.ofReal_le_ofReal_iff (Good.pos hy n).le).1 h4) (Ne.symm ht)⟩
    by_cases h : S y n ≤ t ∧ ENNReal.ofReal t ≤ min v (ENNReal.ofReal (S y (n + 1)))
    · rw [indicator_of_mem (h1.2 h), ite_eq_left h]; rfl
    · rw [indicator_of_notMem (fun h' => h (h1.1 h')), ite_eq_right h]
  · refine tsum_congr fun j => ?_
    have hB : 0 < S x (j + 1) := Good.pos hx j
    have hbirth : birthAge (gl ((v, x, y), Y)) [] j = S x (j + 1) := birthAge_eq _ _ _
    have h2 : S x (j + 1) ∈ win (S y n) (min v (ENNReal.ofReal (S y (n + 1)))) ↔
        ENNReal.ofReal (S x (j + 1)) < v ∧ cnt y (S x (j + 1)) = n := by
      rw [cnt_eq_iff hy hB.le]
      change S y n ≤ _ ∧ _ < min _ _ ↔ _
      rw [lt_min_iff, ENNReal.ofReal_lt_ofReal_iff (Good.pos hy n)]
      tauto
    have hlife : life (gl ((v, x, y), Y)) [] = v := rfl
    have h3 : j ∈ {j | ENNReal.ofReal (birthAge (gl ((v, x, y), Y)) [] j) <
        life (gl ((v, x, y), Y)) []} ↔ ENNReal.ofReal (S x (j + 1)) < v := by
      rw [mem_ofPred_eq, hbirth, hlife]
    by_cases h4 : ENNReal.ofReal (S x (j + 1)) < v
    · rw [indicator_of_mem (h3.2 h4), hbirth,
        allele_root _ hB.le, hroot, child_set, sub_gl]
      by_cases h : cnt y (S x (j + 1)) = n
      · rw [ite_eq_left h, indicator_of_mem (h2.2 ⟨h4, h⟩)]
      · rw [ite_eq_right h, indicator_of_notMem (fun h' => h (h2.1 h').2), cts_empty]
    · rw [indicator_of_notMem (fun h' => h4 (h2.1 h').1)]
      exact indicator_of_notMem (fun h' => h4 (h3.1 h')) _

private theorem cts_univ {v : ℝ≥0∞} {x y : ℕ → ℝ} (hx : Good x) (Y : ℕ → Sample)
    {t : ℝ} (ht : 0 ≤ t) :
    cts (gl ((v, x, y), Y)) t univ =
      (if ENNReal.ofReal t ≤ v then 1 else 0) + wsum (win 0 v) univ t (x, Y) := by
  rw [cts_root]
  congr 1
  · have h1 : ([] : List ℕ) ∈ {u | IsAlive (gl ((v, x, y), Y)) t u ∧
        carriedAllele (gl ((v, x, y), Y)) t u ∈ (univ : Set (Option (List ℕ × ℕ)))} ↔
        ENNReal.ofReal t ≤ v := by
      change (True ∧ 0 ≤ t ∧ ENNReal.ofReal (t - 0) ≤ v) ∧ True ↔ _
      rw [sub_zero]
      tauto
    by_cases h : ENNReal.ofReal t ≤ v
    · rw [indicator_of_mem (h1.2 h), ite_eq_left h]; rfl
    · rw [indicator_of_notMem (fun h' => h (h1.1 h')), ite_eq_right h]
  · refine tsum_congr fun j => ?_
    have hB : 0 < S x (j + 1) := Good.pos hx j
    have hbirth : birthAge (gl ((v, x, y), Y)) [] j = S x (j + 1) := birthAge_eq _ _ _
    have hlife : life (gl ((v, x, y), Y)) [] = v := rfl
    have h2 : j ∈ {j | ENNReal.ofReal (birthAge (gl ((v, x, y), Y)) [] j) <
        life (gl ((v, x, y), Y)) []} ↔ ENNReal.ofReal (S x (j + 1)) < v := by
      rw [mem_ofPred_eq, hbirth, hlife]
    by_cases h : ENNReal.ofReal (S x (j + 1)) < v
    · rw [indicator_of_mem (show S x (j + 1) ∈ win 0 v from ⟨hB.le, h⟩),
        indicator_of_mem (h2.2 h), sub_gl, hbirth]
      congr 1
    · rw [indicator_of_notMem (show S x (j + 1) ∉ win 0 v from fun h' => h h'.2)]
      exact indicator_of_notMem (fun h' => h (h2.1 h')) _

/-! ### Laws of the numbers of carriers -/

private theorem ae_good_fst {b : ℝ} (hb : 0 < b) {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] : ∀ᵐ q ∂(expSeq b).prod μ, Good q.1 := by
  have := isProbabilityMeasure_expMeasure hb
  exact (measurePreserving_fst (μ := expSeq b) (ν := μ)).quasiMeasurePreserving.ae (ae_good hb)

private theorem ii_Fz (s : Set (Option (List ℕ × ℕ))) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (a c : ℝ) : IntervalIntegrable (fun u => 1 - Fz PV hb hν s z u) volume a c :=
  ii_of_bdd (measurable_const.sub (measurable_Fz PV hb hν s z)) (C := 1) (fun u => by
    have h0 := Fz_nonneg PV hb hν s z u
    have h1 := Fz_le_one PV hb hν s hz hz1 u
    change |1 - Fz PV hb hν s z u| ≤ 1
    rw [abs_of_nonneg (by linarith)]; linarith) a c

private theorem main_eq (s : Set (Option (List ℕ × ℕ))) {κ : ℝ≥0∞ × (ℕ → ℝ) → ℝ≥0∞}
    (hκ : Measurable κ) {z t : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (ht : 0 ≤ t)
    (h : ∀ v, ∀ᵐ y ∂expSeq ν, ∀ x Y, Good x → cts (gl ((v, x, y), Y)) t s =
      (if ENNReal.ofReal t ≤ κ (v, y) then 1 else 0) + wsum (win 0 (κ (v, y))) s t (x, Y)) :
    Fz PV hb hν s z t = ∫ r, (if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, (1 - Fz PV hb hν s z u))) ∂(PV.prod (expSeq ν)).map κ := by
  have := isProbabilityMeasure_expMeasure hν
  have := isProbabilityMeasure_expMeasure hb
  have hΦm := measurable_kernel (b := b) z t (ii_Fz PV hb hν s hz hz1)
  have h1 : ∫⁻ ω, pw z (cts ω t s) ∂measure PV hb hν =
      ∫⁻ r, ENNReal.ofReal ((if ENNReal.ofReal t ≤ r then z else 1) *
      Real.exp (-(b * ∫ u in bk t r..t, (1 - Fz PV hb hν s z u))))
        ∂(PV.prod (expSeq ν)).map κ := by
    have hm1 : Measurable fun ω : Sample => pw z (cts ω t s) :=
      (measurable_pw z).comp ((measurable_cts s).comp measurable_prodMk_left)
    have hm2 : Measurable fun d => ENNReal.ofReal ((if ENNReal.ofReal t ≤ κ d then z else 1) *
        Real.exp (-(b * ∫ u in bk t (κ d)..t, (1 - Fz PV hb hν s z u)))) :=
      hΦm.ennreal_ofReal.comp hκ
    rw [root_lintegral PV hb hν hm1, lintegral_map hΦm.ennreal_ofReal hκ,
      lintegral_prod _ hm2.aemeasurable]
    refine lintegral_congr fun v => lintegral_congr_ae ?_
    filter_upwards [h v] with y hy
    have h2 : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν), pw z (cts (gl ((v, q.1, y), q.2)) t s) =
        pw z ((if ENNReal.ofReal t ≤ κ (v, y) then 1 else 0) +
          wsum (win 0 (κ (v, y))) s t q) := by
      filter_upwards [ae_good_fst hb (fam PV hb hν)] with q hq
      rw [hy q.1 q.2 hq]
    rw [lintegral_congr_ae h2, win_pgf PV hb hν s hz hz1 le_rfl ht (by simp), sub_zero]
  rw [Fz, h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => ?_)
    hΦm.aestronglyMeasurable]
  refine mul_nonneg ?_ (Real.exp_pos _).le
  split_ifs
  · exact hz
  · exact zero_le_one

private theorem ae_S_ne {ν : ℝ} (hν : 0 < ν) (n : ℕ) (t : ℝ) : ∀ᵐ y ∂expSeq ν, S y (n + 1) ≠ t := by
  have h : ∀ᵐ a ∂(expSeq ν).map fun x => S x (n + 1), a ≠ t := by
    rw [law_S hν n]
    exact withDensity_absolutelyContinuous _ _ (by simp [measure_singleton])
  exact ae_of_ae_map (measurable_S (n + 1)).aemeasurable h

/-- The probability that some living individual carries an allele in `s`. -/
private noncomputable def pp (s : Set (Option (List ℕ × ℕ))) (t : ℝ) : ℝ :=
  1 - Fz PV hb hν s 0 t

private theorem measurable_pp (s : Set (Option (List ℕ × ℕ))) : Measurable (pp PV hb hν s) :=
  measurable_const.sub (measurable_Fz PV hb hν s 0)

private theorem pp_nonneg (s : Set (Option (List ℕ × ℕ))) (t : ℝ) : 0 ≤ pp PV hb hν s t :=
  sub_nonneg.2 (Fz_le_one PV hb hν s le_rfl zero_le_one t)

private theorem pp_le_one (s : Set (Option (List ℕ × ℕ))) (t : ℝ) : pp PV hb hν s t ≤ 1 := by
  have := Fz_nonneg PV hb hν s 0 t
  unfold pp; linarith

private theorem eq_univ :
    (∀ t, 0 ≤ t → wf b (pp PV hb hν univ) t * (1 - pp PV hb hν univ t) =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b (pp PV hb hν univ) (bk t r)) ∂PV) ∧
    ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ t →
      1 - Fz PV hb hν univ z t = fz b (pp PV hb hν univ) z t := by
  have := isProbabilityMeasure_expMeasure hν
  have h := core_unique hb PV (F := Fz PV hb hν univ) (measurable_Fz PV hb hν univ)
    (fun z _ _ t => Fz_nonneg PV hb hν univ z t)
    (fun z hz hz1 t => Fz_le_one PV hb hν univ hz hz1.le t) (fun z hz hz1 t ht => by
      rw [main_eq PV hb hν univ measurable_fst hz hz1.le ht fun v => ae_of_all _
        fun y x Y hx => cts_univ hx Y ht, Measure.map_fst_prod, measure_univ, one_smul])
  refine ⟨fun t ht => ?_, h.2⟩
  have h1 := h.1 t ht
  rw [show Fz PV hb hν univ 0 t = 1 - pp PV hb hν univ t by simp [pp]] at h1
  exact h1

private theorem eq_none : ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ t →
    1 - Fz PV hb hν {none} z t = fz b (pp PV hb hν {none}) z t := by
  have := isProbabilityMeasure_expMeasure hν
  have hκ : Measurable fun d : ℝ≥0∞ × (ℕ → ℝ) => min d.1 (ENNReal.ofReal (S d.2 (0 + 1))) :=
    measurable_fst.min ((measurable_S _).comp measurable_snd).ennreal_ofReal
  refine (core_unique hb ((PV.prod (expSeq ν)).map
    fun d : ℝ≥0∞ × (ℕ → ℝ) => min d.1 (ENNReal.ofReal (S d.2 (0 + 1))))
    (F := Fz PV hb hν {none}) (measurable_Fz PV hb hν {none})
    (fun z _ _ t => Fz_nonneg PV hb hν {none} z t)
    (fun z hz hz1 t => Fz_le_one PV hb hν {none} hz hz1.le t) fun z hz hz1 t ht => ?_).2
  refine main_eq PV hb hν {none} hκ hz hz1.le ht fun v => ?_
  filter_upwards [ae_good hν, ae_S_ne hν 0 t] with y hy hyt x Y hx
  have h1 := cts_lin (v := v) hx hy Y 0 hyt
  rw [S_zero, show sn 0 = none by simp [sn]] at h1
  simpa only [ht, true_and] using h1

/-- The law of a population count whose generating function is known. -/
private theorem count_law (s : Set (Option (List ℕ × ℕ)))
    (h : ∀ z, 0 ≤ z → z < 1 → ∀ t, 0 ≤ t →
      1 - Fz PV hb hν s z t = fz b (pp PV hb hν s) z t) {t : ℝ} (ht : 0 ≤ t) :
    (∀ n : ℕ, measure PV hb hν {ω | cts ω t s = (n + 1 : ℕ)} =
      ENNReal.ofReal ((1 - 1 / wf b (pp PV hb hν s) t) ^ n / wf b (pp PV hb hν s) t ^ 2 *
        (wf b (pp PV hb hν s) t * pp PV hb hν s t))) ∧
    measure PV hb hν {ω | cts ω t s = ∞} = 0 ∧
    ∫⁻ ω, cts ω t s ∂measure PV hb hν =
      ENNReal.ofReal (wf b (pp PV hb hν s) t * pp PV hb hν s t) := by
  have hp0 := pp_nonneg PV hb hν s
  have hp1 := pp_le_one PV hb hν s
  have hw := one_le_wf hb hp0 ht
  have hw0 := wf_pos b (pp PV hb hν s) t
  have h1 := law_of_pgf (μ := measure PV hb hν) (X := fun ω => cts ω t s)
    ((measurable_cts s).comp measurable_prodMk_left) (fun ω => cts_int ω t s)
    (w := wf b (pp PV hb hν s) t) (u := wf b (pp PV hb hν s) t * (1 - pp PV hb hν s t)) hw
    (mul_nonneg hw0.le (sub_nonneg.2 (hp1 t)))
    (mul_le_of_le_one_right hw0.le (by linarith [hp0 t])) fun z hz hz1 => by
      rw [← ofReal_Fz PV hb hν s hz hz1.le]
      congr 1
      have h2 := h z hz hz1 t ht
      have hG := Gz_pos hz hz1 hw0
      rw [show Fz PV hb hν s z t = 1 - fz b (pp PV hb hν s) z t by linarith, fz,
        eq_div_iff (show z + (1 - z) * wf b (pp PV hb hν s) t ≠ 0 from hG.ne'), sub_mul,
        show z + (1 - z) * wf b (pp PV hb hν s) t = Gz z (wf b (pp PV hb hν s) t) from rfl,
        div_mul_cancel₀ _ hG.ne', Gz]
      ring
  have h3 : wf b (pp PV hb hν s) t - wf b (pp PV hb hν s) t * (1 - pp PV hb hν s t) =
    wf b (pp PV hb hν s) t * pp PV hb hν s t := by ring
  rw [h3] at h1
  exact h1

private theorem pw_zero_left (x : ℝ≥0∞) : pw 0 x = if x = 0 then 1 else 0 := by
  unfold pw
  by_cases h : x = ∞
  · simp [h]
  · by_cases h0 : x = 0
    · simp [h0]
    · simp [h, h0, Real.zero_rpow (ENNReal.toReal_ne_zero.2 ⟨h0, h⟩)]

private theorem count_zero (s : Set (Option (List ℕ × ℕ))) (t : ℝ) :
    measure PV hb hν {ω | cts ω t s ≠ 0} = ENNReal.ofReal (pp PV hb hν s t) := by
  have hm : MeasurableSet {ω : Sample | cts ω t s = 0} :=
    ((measurable_cts s).comp measurable_prodMk_left) (measurableSet_singleton 0)
  have h1 : measure PV hb hν {ω | cts ω t s = 0} = ENNReal.ofReal (Fz PV hb hν s 0 t) := by
    rw [ofReal_Fz PV hb hν s le_rfl zero_le_one, ← lintegral_indicator_one hm]
    refine lintegral_congr fun ω => ?_
    rw [pw_zero_left, indicator_apply]
    rfl
  have h2 : {ω : Sample | cts ω t s ≠ 0} = {ω | cts ω t s = 0}ᶜ := rfl
  rw [h2, prob_compl_eq_one_sub hm, h1, pp, ENNReal.ofReal_sub _ (Fz_nonneg PV hb hν s 0 t),
    ENNReal.ofReal_one]

/-- The geometric weight `(1 - 1 / w a) ^ k / w a ^ 2`. -/
private noncomputable def qk (w : ℝ → ℝ) (k : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - 1 / w a) ^ k / w a ^ 2)

private theorem lint_ite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (c : ℝ≥0∞) :
    ∫⁻ ω, (if X ω = c then 1 else 0) ∂μ = μ {ω | X ω = c} := by
  have h : MeasurableSet {ω | X ω = c} := hX (measurableSet_singleton c)
  rw [← lintegral_indicator_one h]
  exact lintegral_congr fun ω => by rw [indicator_apply]; rfl

private theorem measurable_cts_gl (v : ℝ≥0∞) (y : ℕ → ℝ) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => cts (gl ((v, q.1, y), q.2)) t s := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => (((v, q.1, y), q.2) : Data × _) :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  exact (measurable_cts s).comp (measurable_const.prodMk (measurable_gl.comp h1))

/-- The size of a clone founded by a mutation (or by the birth) of the ancestor. -/
private theorem clone_root (k n : ℕ) (t : ℝ) (v : ℝ≥0∞) : ∀ᵐ y ∂expSeq ν,
    ∫⁻ q, (if cts (gl ((v, q.1, y), q.2)) t {sn n} = (k + 1 : ℕ) then 1 else 0)
      ∂(expSeq b).prod (fam PV hb hν) =
    qk (wf b (pp PV hb hν {none})) k (t - S y n) *
      ∫⁻ q, cts (gl ((v, q.1, y), q.2)) t {sn n} ∂(expSeq b).prod (fam PV hb hν) := by
  have := isProbabilityMeasure_expMeasure hb
  have hp0 := pp_nonneg PV hb hν {none}
  have hp1 := pp_le_one PV hb hν {none}
  have hpm := measurable_pp PV hb hν {none}
  filter_upwards [ae_good hν, ae_S_ne hν n t] with y hy hyt
  have hXm := measurable_cts_gl v y t {sn n}
  have hSn := S_nonneg hy n
  have hSS : S y n < S y (n + 1) := hy.strictMono (Nat.lt_succ_self n)
  set e : ℝ≥0∞ := min v (ENNReal.ofReal (S y (n + 1))) with he
  have hX : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν), cts (gl ((v, q.1, y), q.2)) t {sn n} =
      (if S y n ≤ t ∧ ENNReal.ofReal t ≤ e then 1 else 0) +
        wsum (win (S y n) e) {none} t q := by
    filter_upwards [ae_good_fst hb (fam PV hb hν)] with q hq
    exact cts_lin hq hy q.2 n hyt
  by_cases hA : S y n ≤ t ∧ ENNReal.ofReal (S y n) ≤ v
  · have hme : ENNReal.ofReal (S y n) ≤ e := le_min hA.2 (ENNReal.ofReal_le_ofReal hSS.le)
    have hbk := bk_le hA.1 hme
    have hbk0 := (bk_mem (hSn.trans hA.1) e).1
    have h1 := law_of_pgf (μ := (expSeq b).prod (fam PV hb hν)) hXm (fun q => cts_int _ _ _)
      (w := wf b (pp PV hb hν {none}) (t - S y n))
      (u := if ENNReal.ofReal t ≤ e then 0 else wf b (pp PV hb hν {none}) (bk t e))
      (one_le_wf hb hp0 (sub_nonneg.2 hA.1)) (by
        split_ifs
        · exact le_rfl
        · exact (wf_pos _ _ _).le) (by
        split_ifs
        · exact (wf_pos _ _ _).le
        · exact wf_mono hb hpm hp0 hp1 (by linarith)) fun z hz hz1 => by
        have h2 : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν),
            pw z (cts (gl ((v, q.1, y), q.2)) t {sn n}) =
            pw z ((if ENNReal.ofReal t ≤ e then 1 else 0) + wsum (win (S y n) e) {none} t q) := by
          filter_upwards [hX] with q hq
          rw [hq]
          simp only [hA.1, true_and]
        rw [lintegral_congr_ae h2, win_pgf PV hb hν {none} hz hz1.le hSn hA.1 hme]
        have h3 : ∫ u in bk t e..t - S y n, (1 - Fz PV hb hν {none} z u) =
            ∫ u in bk t e..t - S y n, fz b (pp PV hb hν {none}) z u := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le (by linarith)] at hu
          exact eq_none PV hb hν z hz hz1 u (hbk0.trans hu.1)
        rw [h3, exp_fz hpm hp0 hp1 hz hz1]
        congr 1
        split_ifs with h4
        · rw [show bk t e = 0 by simp [bk, h4], wf_zero]
          simp only [Gz]
          ring
        · simp only [Gz]
          ring
    rw [lint_ite _ hXm, h1.1 k, h1.2.2, qk, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg ?_ _)
      (sq_nonneg _))]
    have h5 := one_le_wf hb hp0 (sub_nonneg.2 hA.1)
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h5
  · have h0 : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν), cts (gl ((v, q.1, y), q.2)) t {sn n} = 0 := by
      have h1 : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν), ∀ j, Pos (q.2 j) :=
        (measurePreserving_snd (μ := expSeq b)
          (ν := fam PV hb hν)).quasiMeasurePreserving.ae (ae_pos_fam PV hb hν)
      filter_upwards [hX, h1] with q hq hY
      rw [hq, ite_eq_right, zero_add, wsum, tsum_eq_zero_iff]
      · intro j
        by_cases h2 : S q.1 (j + 1) ∈ win (S y n) e
        · rw [indicator_of_mem h2]
          refine cts_neg (hY j) ?_ _
          have h3 : ENNReal.ofReal (S y n) ≤ v :=
            ((ENNReal.ofReal_le_ofReal h2.1).trans h2.2.le).trans (min_le_left _ _)
          have h4 : ¬ S y n ≤ t := fun h => hA ⟨h, h3⟩
          linarith [h2.1]
        · exact indicator_of_notMem h2 _
      · rintro ⟨h2, h3⟩
        exact hA ⟨h2, ((ENNReal.ofReal_le_ofReal h2).trans h3).trans (min_le_left _ _)⟩
    have h1 : ∀ᵐ q ∂(expSeq b).prod (fam PV hb hν),
        (if cts (gl ((v, q.1, y), q.2)) t {sn n} = (k + 1 : ℕ) then (1 : ℝ≥0∞) else 0) = 0 := by
      filter_upwards [h0] with q hq
      rw [hq, ite_eq_right]
      exact_mod_cast (Nat.succ_ne_zero k).symm
    rw [lintegral_congr_ae h0, lintegral_congr_ae h1]
    simp

private theorem cts_child (ω : Sample) (t : ℝ) (u : List ℕ) (j i : ℕ) :
    cts ω t {some (u ++ [j], i)} = if ENNReal.ofReal (birthAge ω [] j) < life ω [] then
      cts (sub ω j) (t - birthAge ω [] j) {some (u, i)} else 0 := by
  have hal : ∀ a, allele ω [] a ≠ some (u ++ [j], i) := fun a => by
    rw [allele_nil]
    split_ifs <;> simp
  rw [cts_root, indicator_of_notMem, zero_add, tsum_eq_single j]
  · have hset : {o : Option (List ℕ × ℕ) | (match o with
        | none => allele ω [] (birthAge ω [] j)
        | some x => some (x.1 ++ [j], x.2)) ∈ ({some (u ++ [j], i)} : Set _)} = {some (u, i)} := by
      ext o
      cases o with
      | none => simpa using hal _
      | some x => simp [Prod.ext_iff]
    rw [indicator_apply, hset]
    rfl
  · intro j' hj'
    have hset : {o : Option (List ℕ × ℕ) | (match o with
        | none => allele ω [] (birthAge ω [] j')
        | some x => some (x.1 ++ [j'], x.2)) ∈ ({some (u ++ [j], i)} : Set _)} = ∅ := by
      ext o
      cases o with
      | none => simpa using hal _
      | some x =>
        simp only [mem_ofPred_eq, mem_singleton_iff, Option.some.injEq, Prod.mk.injEq,
          mem_empty_iff_false, iff_false, not_and]
        intro h
        have h1 := (List.append_inj' h rfl).2
        exact absurd (by simpa using h1) hj'
    rw [indicator_apply, hset, cts_empty, ite_self]
  · rintro ⟨_, h⟩
    exact hal _ h

/-- The scheduled time for mutation label `x` (even if individual `x.1` dies earlier). -/
private noncomputable def tau (ω : Sample) (x : List ℕ × ℕ) : ℝ :=
  birthTime ω x.1 + S (ω x.1).2.2 (x.2 + 1)

private theorem measurable_tau (x : List ℕ × ℕ) : Measurable fun ω : Sample => tau ω x :=
  (measurable_birthTime x.1).add ((measurable_S _).comp (measurable_pi_apply x.1).snd.snd)

private theorem tau_append (ω : Sample) (u : List ℕ) (j i : ℕ) :
    tau ω (u ++ [j], i) = birthAge ω [] j + tau (sub ω j) (u, i) := by
  unfold tau
  rw [birthTime_append, add_assoc]
  rfl

private theorem measurable_qk {w : ℝ → ℝ} (hw : Measurable w) (k : ℕ) : Measurable (qk w k) := by
  unfold qk; fun_prop

/-- Weighted carrier identity for label `(u, i)`: `P(C = k + 1) = E[qk k (t - τ) * C]`. -/
private theorem clone_gen (k : ℕ) (u : List ℕ) (i : ℕ) : ∀ t : ℝ,
    ∫⁻ ω, (if cts ω t {some (u, i)} = (k + 1 : ℕ) then 1 else 0) ∂measure PV hb hν =
      ∫⁻ ω, qk (wf b (pp PV hb hν {none})) k (t - tau ω (u, i)) * cts ω t {some (u, i)}
        ∂measure PV hb hν := by
  have := isProbabilityMeasure_expMeasure hb
  have hqm := measurable_qk (continuous_wf (b := b) (measurable_pp PV hb hν {none})
    (pp_nonneg PV hb hν {none}) (pp_le_one PV hb hν {none})).measurable k
  have hcm : ∀ (x : List ℕ × ℕ) (t : ℝ), Measurable fun ω : Sample => cts ω t {some x} :=
    fun x t => (measurable_cts _).comp measurable_prodMk_left
  have hL : ∀ (x : List ℕ × ℕ) (t : ℝ), Measurable fun ω : Sample =>
      (if cts ω t {some x} = (k + 1 : ℕ) then (1 : ℝ≥0∞) else 0) := fun x t =>
    Measurable.ite (hcm x t (measurableSet_singleton _)) measurable_const measurable_const
  have hR : ∀ (x : List ℕ × ℕ) (t : ℝ), Measurable fun ω : Sample =>
      qk (wf b (pp PV hb hν {none})) k (t - tau ω x) * cts ω t {some x} := fun x t =>
    (hqm.comp (measurable_const.sub (measurable_tau x))).mul (hcm x t)
  induction u using List.reverseRecOn with
  | nil =>
    intro t
    rw [root_lintegral PV hb hν (hL _ t), root_lintegral PV hb hν (hR _ t)]
    refine lintegral_congr fun v => lintegral_congr_ae ?_
    filter_upwards [clone_root PV hb hν k (i + 1) t v] with y hy
    have h1 : sn (i + 1) = some ([], i) := by simp [sn]
    rw [h1] at hy
    rw [hy, ← lintegral_const_mul _ (measurable_cts_gl v y t _)]
    refine lintegral_congr fun q => ?_
    have h2 : tau (gl ((v, q.1, y), q.2)) ([], i) = S y (i + 1) := by
      change 0 + S y (i + 1) = _
      rw [zero_add]
    rw [h2]
  | append_singleton u j ih =>
    intro t
    rw [root_lintegral PV hb hν (hL _ t), root_lintegral PV hb hν (hR _ t)]
    refine lintegral_congr fun v => lintegral_congr fun y => ?_
    have h1 : ∀ (x : ℕ → ℝ) (Y : ℕ → Sample),
        cts (gl ((v, x, y), Y)) t {some (u ++ [j], i)} =
        if ENNReal.ofReal (S x (j + 1)) < v then
          cts (Y j) (t - S x (j + 1)) {some (u, i)} else 0 := fun x Y => by
      have h2 : birthAge (gl ((v, x, y), Y)) [] j = S x (j + 1) := birthAge_eq _ _ _
      rw [cts_child, sub_gl, h2]
      rfl
    have h3 : ∀ (x : ℕ → ℝ) (Y : ℕ → Sample), tau (gl ((v, x, y), Y)) (u ++ [j], i) =
        S x (j + 1) + tau (Y j) (u, i) := fun x Y => by
      have h2 : birthAge (gl ((v, x, y), Y)) [] j = S x (j + 1) := birthAge_eq _ _ _
      rw [tau_append, sub_gl, h2]
    have h1m := measurable_cts_gl v y t {some (u ++ [j], i)}
    have hLm : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) =>
        (if cts (gl ((v, q.1, y), q.2)) t {some (u ++ [j], i)} = (k + 1 : ℕ)
          then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (h1m (measurableSet_singleton _)) measurable_const measurable_const
    have hSm : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => S q.1 (j + 1) :=
      (measurable_S _).comp measurable_fst
    have hτm : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) => tau (q.2 j) (u, i) :=
      (measurable_tau _).comp ((measurable_pi_apply j).comp measurable_snd)
    have hRm : Measurable fun q : (ℕ → ℝ) × (ℕ → Sample) =>
        qk (wf b (pp PV hb hν {none})) k (t - tau (gl ((v, q.1, y), q.2)) (u ++ [j], i)) *
          cts (gl ((v, q.1, y), q.2)) t {some (u ++ [j], i)} := by
      simp_rw [h3]
      exact (hqm.comp (measurable_const.sub (hSm.add hτm))).mul h1m
    rw [lintegral_prod _ hLm.aemeasurable, lintegral_prod _ hRm.aemeasurable]
    refine lintegral_congr fun x => ?_
    simp_rw [h1, h3]
    by_cases hv : ENNReal.ofReal (S x (j + 1)) < v
    · simp only [hv, ↓reduceIte]
      have h4 := measurePreserving_eval_infinitePi (fun _ : ℕ => measure PV hb hν) j
      have h5 := h4.lintegral_comp (hL (u, i) (t - S x (j + 1)))
      have h6 := h4.lintegral_comp (hR (u, i) (t - S x (j + 1)))
      refine h5.trans ((ih _).trans ?_)
      refine h6.symm.trans (lintegral_congr fun Y => ?_)
      rw [sub_sub]
    · have h7 : ¬ (0 : ℝ≥0∞) = (k + 1 : ℕ) := by exact_mod_cast (Nat.succ_ne_zero k).symm
      simp only [hv, ↓reduceIte, h7, mul_zero]

/-! ### The age of the allele along a lineage -/

/-- The value of `g` at the age of the allele of `u`, and `g0` when that allele is ancestral. -/
private noncomputable def Phi (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (ω : Sample) (t : ℝ) (u : List ℕ) :
    ℝ≥0∞ :=
  match carriedAllele ω t u with
  | none => g0
  | some x => g (t - tau ω x)

private theorem Phi_eq (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (ω : Sample) (t : ℝ) (u : List ℕ) :
    Phi g0 g ω t u =
      (if carriedAllele ω t u ∈ ({none} : Set (Option (List ℕ × ℕ))) then g0 else 0) +
      ∑' x : List ℕ × ℕ, if carriedAllele ω t u ∈ ({some x} : Set (Option (List ℕ × ℕ)))
        then g (t - tau ω x) else 0 := by
  unfold Phi
  cases h : carriedAllele ω t u with
  | none => simp
  | some x =>
    rw [ite_eq_right (by simp), zero_add, tsum_eq_single x]
    · simp
    · intro x' hx'
      rw [ite_eq_right]
      simpa using hx'.symm

private theorem measurable_Phi (g0 : ℝ≥0∞) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ)
    (u : List ℕ) : Measurable fun ω : Sample => Phi g0 g ω t u := by
  simp_rw [Phi_eq]
  have h : ∀ s : Set (Option (List ℕ × ℕ)), MeasurableSet {ω : Sample | carriedAllele ω t u ∈ s} :=
    fun s => measurable_prodMk_left (measurableSet_carried u s)
  refine (Measurable.ite (h _) measurable_const measurable_const).add (Measurable.tsum fun x => ?_)
  exact Measurable.ite (h _) (hg.comp (measurable_const.sub (measurable_tau x))) measurable_const

/-- The mean of `g` at an exponential time of rate `ν`, with the value `g0` beyond `t`. -/
private noncomputable def RR (ν : ℝ) (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ν * t))) * g0 +
    ∫⁻ y in Ioc 0 t, ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y

private theorem RR_comp {ν : ℝ} (g0 : ℝ≥0∞) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    RR ν (RR ν g0 (fun s => g (s + c)) a) g c = RR ν g0 g (a + c) := by
  have hgm : Measurable fun y => ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y := by fun_prop
  have h1 : ∫⁻ y in Ioc 0 (a + c), ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y =
      (∫⁻ y in Ioc 0 c, ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y) +
      ∫⁻ y in Ioc c (a + c), ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hc (by linarith)]
  have h2 : ∫⁻ y in Ioc c (a + c), ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g y =
      ENNReal.ofReal (Real.exp (-(ν * c))) *
        ∫⁻ y in Ioc 0 a, ENNReal.ofReal (ν * Real.exp (-(ν * y))) * g (y + c) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_add_right_eq_self _ c]
    refine lintegral_congr fun y => ?_
    by_cases h : y ∈ Ioc 0 a
    · rw [indicator_of_mem h, indicator_of_mem (show y + c ∈ Ioc c (a + c) from
        ⟨by linarith [h.1], by linarith [h.2]⟩), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      rw [mul_add, neg_add, Real.exp_add]
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem]
      exact fun h' : y + c ∈ Ioc c (a + c) => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  unfold RR
  rw [h1, h2, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -(ν * c) + -(ν * a) = -(ν * (a + c)) by ring]
  ring

private theorem Phi_nil (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (ω : Sample) {t : ℝ} (ht : 0 ≤ t) :
    Phi g0 g ω t [] =
      if cnt (ω []).2.2 t = 0 then g0 else g (t - S (ω []).2.2 (cnt (ω []).2.2 t)) := by
  have h1 : carriedAllele ω t [] = sn (cnt (ω []).2.2 t) := by
    change allele ω [] (t - 0) = _
    rw [sub_zero, allele_root _ ht]
  unfold Phi
  rw [h1, sn]
  split_ifs with h
  · rfl
  · change g (t - (0 + S (ω []).2.2 (cnt (ω []).2.2 t - 1 + 1))) = _
    rw [zero_add, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)]

private theorem Phi_append (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (ω : Sample) (t : ℝ) (u : List ℕ) (j : ℕ)
    (hB : 0 ≤ birthAge ω [] j) :
    Phi g0 g ω t (u ++ [j]) = Phi (if cnt (ω []).2.2 (birthAge ω [] j) = 0 then g0 else
      g (birthAge ω [] j - S (ω []).2.2 (cnt (ω []).2.2 (birthAge ω [] j)) +
        (t - birthAge ω [] j))) g (sub ω j) (t - birthAge ω [] j) u := by
  unfold Phi
  rw [carriedAllele_append]
  cases carriedAllele (sub ω j) (t - birthAge ω [] j) u with
  | none =>
    simp only
    rw [allele_root _ hB, sn]
    split_ifs with h
    · rfl
    · change g (t - (0 + S (ω []).2.2 (cnt (ω []).2.2 (birthAge ω [] j) - 1 + 1))) = _
      rw [zero_add, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)]
      congr 1
      ring
  | some x =>
    simp only
    rw [show tau ω (x.1 ++ [j], x.2) = _ from tau_append ω x.1 j x.2]
    congr 1
    ring

private theorem birthTime_mk (T : List ℕ → ℝ≥0∞ × (ℕ → ℝ)) (y y' : List ℕ → ℕ → ℝ)
    (u : List ℕ) : birthTime (mk (T, y)) u = birthTime (mk (T, y')) u := by
  induction u with
  | nil => rfl
  | cons j u ih => rw [birthTime, birthTime, ih]; rfl

private theorem isBorn_mk (T : List ℕ → ℝ≥0∞ × (ℕ → ℝ)) (y y' : List ℕ → ℕ → ℝ)
    (u : List ℕ) : IsBorn (mk (T, y)) u ↔ IsBorn (mk (T, y')) u := by
  induction u with
  | nil => exact Iff.rfl
  | cons j u ih => rw [IsBorn, IsBorn, ih]; exact Iff.rfl

private theorem isAlive_mk (T : List ℕ → ℝ≥0∞ × (ℕ → ℝ)) (y y' : List ℕ → ℕ → ℝ) (t : ℝ)
    (u : List ℕ) : IsAlive (mk (T, y)) t u ↔ IsAlive (mk (T, y')) t u := by
  unfold IsAlive
  rw [isBorn_mk T y y', birthTime_mk T y y']
  exact Iff.rfl

private theorem measurable_mk : Measurable mk := by
  refine Measurable.of_eval fun u => ?_
  have h1 : Measurable fun p : (List ℕ → ℝ≥0∞ × (ℕ → ℝ)) × (List ℕ → ℕ → ℝ) => p.1 u :=
    (measurable_pi_apply u).comp measurable_fst
  have h2 : Measurable fun p : (List ℕ → ℝ≥0∞ × (ℕ → ℝ)) × (List ℕ → ℕ → ℝ) => p.2 u :=
    (measurable_pi_apply u).comp measurable_snd
  exact h1.fst.prodMk (h1.snd.prodMk h2)

/-- The law of the age of the latest mutation on a lineage, for fixed births and lifetimes. -/
private theorem lineage {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (u : List ℕ) :
    ∀ (T : List ℕ → ℝ≥0∞ × (ℕ → ℝ)) (y0 : List ℕ → ℕ → ℝ) (t : ℝ) (g0 : ℝ≥0∞),
      Pos (mk (T, y0)) → birthTime (mk (T, y0)) u ≤ t →
      ∫⁻ y, Phi g0 g (mk (T, y)) t u ∂(Measure.infinitePi fun _ : List ℕ => expSeq ν) =
        RR ν g0 g t := by
  have := isProbabilityMeasure_expMeasure hν
  induction u using List.reverseRecOn with
  | nil =>
    intro T y0 t g0 _ ht
    have ht' : 0 ≤ t := ht
    simp_rw [Phi_nil g0 g _ ht']
    have h1 := last_law hν ht' g0 hg
    have hm : Measurable fun x : ℕ → ℝ => if cnt x t = 0 then g0 else g (t - S x (cnt x t)) := by
      have hc : Measurable fun x : ℕ → ℝ => cnt x t :=
        measurable_cnt.comp (measurable_id.prodMk measurable_const)
      refine Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
        (hg.comp (measurable_const.sub ?_))
      exact measurable_from_prod_countable_left (f := fun p : (ℕ → ℝ) × ℕ => S p.1 p.2)
        (fun n => measurable_S n) |>.comp (measurable_id.prodMk hc)
    exact ((measurePreserving_eval_infinitePi (fun _ : List ℕ => expSeq ν) []).lintegral_comp
      hm).trans h1
  | append_singleton u j ih =>
    intro T y0 t g0 hpos ht
    set B : ℝ := S (T []).2 (j + 1) with hB
    have hBω : ∀ y, birthAge (mk (T, y)) [] j = B := fun y => birthAge_eq _ _ _
    have hB0 : 0 < B := by rw [← hBω y0]; exact hpos [] j
    set T' : List ℕ → ℝ≥0∞ × (ℕ → ℝ) := fun u => T (u ++ [j]) with hT'
    have hsub : ∀ y, sub (mk (T, y)) j = mk (T', fun u => y (u ++ [j])) := fun y => rfl
    have hpos' : Pos (mk (T', fun u => y0 (u ++ [j]))) := fun u i => hpos (u ++ [j]) i
    have ht' : birthTime (mk (T', fun u => y0 (u ++ [j]))) u ≤ t - B := by
      rw [birthTime_append, hBω, hsub] at ht
      linarith
    have ht0 : 0 ≤ t - B := (birthTime_nonneg hpos' u).trans ht'
    have hm : Measurable fun y : List ℕ → ℕ → ℝ => Phi g0 g (mk (T, y)) t (u ++ [j]) :=
      (measurable_Phi g0 hg t _).comp (measurable_mk.comp measurable_prodMk_left)
    have hmg : Measurable fun q : (ℕ → ℝ) × (ℕ → List ℕ → ℕ → ℝ) =>
        Phi g0 g (mk (T, gl q)) t (u ++ [j]) := hm.comp measurable_gl
    rw [← (mp_gl (expSeq ν)).lintegral_comp hm, lintegral_prod _ hmg.aemeasurable]
    have h1 : ∀ x : ℕ → ℝ, ∫⁻ Y : ℕ → List ℕ → ℕ → ℝ, Phi g0 g (mk (T, gl (x, Y))) t (u ++ [j])
        ∂(Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => expSeq ν) =
        RR ν (if cnt x B = 0 then g0 else g (B - S x (cnt x B) + (t - B))) g (t - B) := by
      intro x
      have h2 : ∀ Y : ℕ → List ℕ → ℕ → ℝ, Phi g0 g (mk (T, gl (x, Y))) t (u ++ [j]) =
          Phi (if cnt x B = 0 then g0 else g (B - S x (cnt x B) + (t - B))) g (mk (T', Y j))
            (t - B) u := by
        intro Y
        have h3 : (mk (T, gl (x, Y)) []).2.2 = x := rfl
        rw [Phi_append _ _ _ _ _ _ (by rw [hBω]; exact hB0.le), hBω, hsub, h3]
        congr 2
        exact congrArg (Prod.mk T') (funext fun u => gl_append (x, Y) u j)
      simp_rw [h2]
      have hm2 : ∀ c, Measurable fun y : List ℕ → ℕ → ℝ => Phi c g (mk (T', y)) (t - B) u :=
        fun c => (measurable_Phi c hg _ _).comp (measurable_mk.comp measurable_prodMk_left)
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi
        fun _ : List ℕ => expSeq ν) j).lintegral_comp (hm2 _)).trans (ih T' _ (t - B) _ hpos' ht')
    have hg' : Measurable fun s => g (s + (t - B)) := hg.comp (measurable_id.add_const _)
    have h4 := last_law hν hB0.le g0 hg'
    have hcm : Measurable fun x : ℕ → ℝ =>
        if cnt x B = 0 then g0 else g (B - S x (cnt x B) + (t - B)) := by
      have hc : Measurable fun x : ℕ → ℝ => cnt x B :=
        measurable_cnt.comp (measurable_id.prodMk measurable_const)
      refine Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
        (hg'.comp (measurable_const.sub ?_))
      exact measurable_from_prod_countable_left (f := fun p : (ℕ → ℝ) × ℕ => S p.1 p.2)
        (fun n => measurable_S n) |>.comp (measurable_id.prodMk hc)
    simp_rw [h1]
    unfold RR
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hcm, h4]
    simp only [lintegral_const, measure_univ, mul_one]
    have h5 := RR_comp (ν := ν) g0 hg hB0.le ht0
    rw [show B + (t - B) = t by ring] at h5
    exact h5

private theorem cts_univ_mk (T : List ℕ → ℝ≥0∞ × (ℕ → ℝ)) (y y' : List ℕ → ℕ → ℝ) (t : ℝ) :
    cts (mk (T, y)) t univ = cts (mk (T, y')) t univ := by
  unfold cts
  refine tsum_congr fun u => ?_
  have h : u ∈ {u | IsAlive (mk (T, y)) t u ∧ carriedAllele (mk (T, y)) t u ∈
      (univ : Set (Option (List ℕ × ℕ)))} ↔ u ∈ {u | IsAlive (mk (T, y')) t u ∧
      carriedAllele (mk (T, y')) t u ∈ (univ : Set (Option (List ℕ × ℕ)))} := by
    change IsAlive _ t u ∧ True ↔ IsAlive _ t u ∧ True
    rw [isAlive_mk T y y']
  by_cases h1 : u ∈ {u | IsAlive (mk (T, y')) t u ∧
      carriedAllele (mk (T, y')) t u ∈ (univ : Set (Option (List ℕ × ℕ)))}
  · rw [indicator_of_mem h1, indicator_of_mem (h.2 h1)]
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h' => h1 (h.1 h'))]

open scoped Classical in
/-- The sum over the living individuals of a function of the age of their allele. -/
private noncomputable def AS (g0 : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (ω : Sample) (t : ℝ) : ℝ≥0∞ :=
  ∑' u : List ℕ, if IsAlive ω t u then Phi g0 g ω t u else 0

private theorem measurable_AS (g0 : ℝ≥0∞) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ) :
    Measurable fun ω : Sample => AS g0 g ω t := by
  refine Measurable.tsum fun u => ?_
  exact Measurable.ite (measurable_prodMk_left (measurableSet_isAlive u))
    (measurable_Phi g0 hg t u) measurable_const

private theorem cts_eq_tsum (ω : Sample) (t : ℝ) : cts ω t univ = AS 1 (fun _ => 1) ω t := by
  classical
  unfold cts AS
  refine tsum_congr fun u => ?_
  rw [indicator_apply]
  have h : Phi 1 (fun _ => 1) ω t u = 1 := by unfold Phi; split <;> rfl
  rw [h]
  simp only [mem_ofPred_eq, mem_univ, and_true, Pi.one_apply]

private theorem cts_none_eq (ω : Sample) (t : ℝ) : cts ω t {none} = AS 1 (fun _ => 0) ω t := by
  classical
  unfold cts AS
  refine tsum_congr fun u => ?_
  rw [indicator_apply]
  by_cases h1 : IsAlive ω t u
  · rw [ite_eq_left h1]
    unfold Phi
    simp only [mem_ofPred_eq, mem_singleton_iff, h1, true_and, Pi.one_apply]
    cases carriedAllele ω t u <;> simp
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]

private theorem AS_zero_eq (g : ℝ → ℝ≥0∞) (ω : Sample) (t : ℝ) :
    AS 0 g ω t = ∑' x : List ℕ × ℕ, g (t - tau ω x) * cts ω t {some x} := by
  classical
  unfold cts AS
  simp_rw [← ENNReal.tsum_mul_left]
  rw [_root_.tsum_comm]
  refine tsum_congr fun u => ?_
  by_cases h1 : IsAlive ω t u
  · rw [ite_eq_left h1, Phi_eq, ite_self, zero_add]
    refine tsum_congr fun x => ?_
    rw [indicator_apply]
    by_cases h2 : carriedAllele ω t u ∈ ({some x} : Set (Option (List ℕ × ℕ)))
    · simp only [mem_ofPred_eq, h1, h2, and_self, ↓reduceIte, Pi.one_apply, mul_one]
    · simp only [mem_ofPred_eq, h2, and_false, ↓reduceIte, mul_zero]
  · rw [ite_eq_right h1, eq_comm, tsum_eq_zero_iff]
    intro x
    rw [indicator_apply]
    simp only [mem_ofPred_eq, h1, false_and, ↓reduceIte, mul_zero]

/-- Many-to-one weighted identity: `E[h(N) * AS g0 g t] = E[h(N) * N] * RR ν g0 g t`. -/
private theorem alive_sum {h : ℝ≥0∞ → ℝ≥0∞} (hh : Measurable h) (g0 : ℝ≥0∞) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ) :
    ∫⁻ ω, h (cts ω t univ) * AS g0 g ω t ∂measure PV hb hν =
      (∫⁻ ω, h (cts ω t univ) * cts ω t univ ∂measure PV hb hν) * RR ν g0 g t := by
  classical
  have := isProbabilityMeasure_expMeasure hν
  have := isProbabilityMeasure_expMeasure hb
  have hN : Measurable fun ω : Sample => cts ω t univ :=
    (measurable_cts _).comp measurable_prodMk_left
  have hF : Measurable fun ω : Sample => h (cts ω t univ) * AS g0 g ω t :=
    (hh.comp hN).mul (measurable_AS g0 hg t)
  have hG : Measurable fun ω : Sample => h (cts ω t univ) * cts ω t univ * RR ν g0 g t :=
    ((hh.comp hN).mul hN).mul_const _
  have hP : MeasurePreserving mk ((Measure.infinitePi fun _ : List ℕ => PV.prod (expSeq b)).prod
      (Measure.infinitePi fun _ : List ℕ => expSeq ν)) (measure PV hb hν) := mk_split PV
  have hHN : Measurable fun ω : Sample => h (cts ω t univ) * cts ω t univ := (hh.comp hN).mul hN
  rw [← lintegral_mul_const _ hHN]
  have hFm : Measurable fun q : (List ℕ → ℝ≥0∞ × (ℕ → ℝ)) × (List ℕ → ℕ → ℝ) =>
      h (cts (mk q) t univ) * AS g0 g (mk q) t := hF.comp hP.measurable
  have hGm : Measurable fun q : (List ℕ → ℝ≥0∞ × (ℕ → ℝ)) × (List ℕ → ℕ → ℝ) =>
      h (cts (mk q) t univ) * cts (mk q) t univ * RR ν g0 g t := hG.comp hP.measurable
  rw [← hP.lintegral_comp hF, ← hP.lintegral_comp hG, lintegral_prod _ hFm.aemeasurable,
    lintegral_prod _ hGm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (hP.quasiMeasurePreserving.ae (ae_pos PV hb hν))]
    with T hT
  obtain ⟨y0, hy0⟩ := hT.exists
  simp_rw [cts_univ_mk T _ y0]
  rw [lintegral_const, measure_univ, mul_one]
  have hASm : Measurable fun y : List ℕ → ℕ → ℝ => AS g0 g (mk (T, y)) t :=
    (measurable_AS g0 hg t).comp (measurable_mk.comp measurable_prodMk_left)
  rw [lintegral_const_mul _ hASm, mul_assoc]
  congr 1
  have h1 : ∀ y, AS g0 g (mk (T, y)) t =
      ∑' u : List ℕ, if IsAlive (mk (T, y0)) t u then Phi g0 g (mk (T, y)) t u else 0 := by
    intro y
    unfold AS
    refine tsum_congr fun u => ?_
    by_cases h2 : IsAlive (mk (T, y0)) t u
    · rw [ite_eq_left h2, ite_eq_left ((isAlive_mk T y y0 t u).2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h3 => h2 ((isAlive_mk T y y0 t u).1 h3))]
  have h2 : ∀ u, Measurable fun y : List ℕ → ℕ → ℝ =>
      if IsAlive (mk (T, y0)) t u then Phi g0 g (mk (T, y)) t u else 0 := by
    intro u
    split_ifs
    · exact (measurable_Phi g0 hg t u).comp (measurable_mk.comp measurable_prodMk_left)
    · exact measurable_const
  simp_rw [h1]
  rw [lintegral_tsum fun u => (h2 u).aemeasurable, cts_eq_tsum, AS, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  by_cases h3 : IsAlive (mk (T, y0)) t u
  · simp only [h3, ↓reduceIte]
    rw [lineage hν hg u T y0 t g0 hy0 h3.2.1]
    have h4 : Phi 1 (fun _ => 1) (mk (T, y0)) t u = 1 := by unfold Phi; split <;> rfl
    rw [h4, one_mul]
  · simp [h3]

/-- The number of derived alleles with exactly `k + 1` living carriers. -/
private noncomputable def Dk (k : ℕ) (ω : Sample) (t : ℝ) : ℝ≥0∞ :=
  ∑' x : List ℕ × ℕ, if cts ω t {some x} = (k + 1 : ℕ) then 1 else 0

private theorem measurable_Dk (k : ℕ) (t : ℝ) : Measurable fun ω : Sample => Dk k ω t := by
  refine Measurable.tsum fun x => Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_cts _).comp measurable_prodMk_left) (measurableSet_singleton _)

private theorem mean_derived (k : ℕ) (t : ℝ) : ∫⁻ ω, Dk k ω t ∂measure PV hb hν =
    (∫⁻ ω, cts ω t univ ∂measure PV hb hν) *
      ∫⁻ y in Ioc 0 t, ENNReal.ofReal (ν * Real.exp (-(ν * y))) *
        qk (wf b (pp PV hb hν {none})) k y := by
  have hqm := measurable_qk (continuous_wf (b := b) (measurable_pp PV hb hν {none})
    (pp_nonneg PV hb hν {none}) (pp_le_one PV hb hν {none})).measurable k
  have hcm : ∀ x : List ℕ × ℕ, Measurable fun ω : Sample => cts ω t {some x} :=
    fun x => (measurable_cts _).comp measurable_prodMk_left
  have h1 := alive_sum PV hb hν (h := fun _ => 1) measurable_const 0 hqm t
  simp only [one_mul] at h1
  rw [RR, mul_zero, zero_add] at h1
  rw [← h1]
  simp_rw [AS_zero_eq]
  unfold Dk
  have h2 : ∀ x : List ℕ × ℕ, Measurable fun ω : Sample =>
      if cts ω t {some x} = (k + 1 : ℕ) then (1 : ℝ≥0∞) else 0 := fun x =>
    Measurable.ite (hcm x (measurableSet_singleton _)) measurable_const measurable_const
  have h3 : ∀ x : List ℕ × ℕ, Measurable fun ω : Sample =>
      qk (wf b (pp PV hb hν {none})) k (t - tau ω x) * cts ω t {some x} := fun x =>
    (hqm.comp (measurable_const.sub (measurable_tau x))).mul (hcm x)
  rw [lintegral_tsum fun x => (h2 x).aemeasurable, lintegral_tsum fun x => (h3 x).aemeasurable]
  exact tsum_congr fun x => clone_gen PV hb hν k x.1 x.2 t

private theorem alive_back {ω : Sample} (hω : Pos ω) {t : ℝ} (ht : 0 ≤ t) (u : List ℕ) :
    ∀ s, t ≤ s → IsAlive ω s u → ∃ u', IsAlive ω t u' := by
  induction u with
  | nil =>
    rintro s hs ⟨h1, _, h3⟩
    exact ⟨[], h1, ht, (ENNReal.ofReal_le_ofReal (by linarith)).trans h3⟩
  | cons j u ih =>
    rintro s hs ⟨h1, _, h3⟩
    by_cases h : birthTime ω (j :: u) ≤ t
    · exact ⟨j :: u, h1, h, (ENNReal.ofReal_le_ofReal (by linarith)).trans h3⟩
    · have hb : birthTime ω (j :: u) = birthTime ω u + birthAge ω u j := rfl
      refine ih (birthTime ω (j :: u)) (not_le.1 h).le ⟨h1.1, by linarith [hω u j], ?_⟩
      rw [hb, add_sub_cancel_left]
      exact h1.2.le

private theorem cts_univ_ne_zero (ω : Sample) (t : ℝ) :
    cts ω t univ ≠ 0 ↔ ∃ u, IsAlive ω t u := by
  rw [cts_eq_encard, ne_eq, ENat.toENNReal_eq_zero, encard_eq_zero, ← ne_eq,
    ← nonempty_iff_ne_empty]
  simp only [mem_univ, and_true]
  exact Iff.rfl

private theorem pp_anti (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    pp PV hb hν univ t ≤ pp PV hb hν univ s := by
  rw [← ENNReal.ofReal_le_ofReal_iff (pp_nonneg PV hb hν univ s), ← count_zero, ← count_zero]
  refine measure_mono_ae ?_
  filter_upwards [ae_pos PV hb hν] with ω hω h
  have h1 : cts ω t univ ≠ 0 := h
  obtain ⟨u, hu⟩ := (cts_univ_ne_zero ω t).1 h1
  exact (cts_univ_ne_zero ω s).2 (alive_back hω hs u t hst hu)

/-! ### The four parts of the theorem -/

private theorem ncard_toReal {α : Type*} (s : Set α) :
    (s.ncard : ℝ) = ((s.encard : ℝ≥0∞)).toReal := by
  rcases s.finite_or_infinite with h | h
  · rw [← h.cast_ncard_eq]; simp
  · rw [h.ncard, h.encard_eq]; simp

private theorem ncard_eq_iff {α : Type*} (s : Set α) (k : ℕ) :
    s.ncard = k + 1 ↔ (s.encard : ℝ≥0∞) = (k + 1 : ℕ) := by
  rcases s.finite_or_infinite with h | h
  · rw [← h.cast_ncard_eq]; simp only [ENat.toENNReal_coe, Nat.cast_inj]
  · rw [h.ncard, h.encard_eq, ENat.toENNReal_top]
    exact ⟨fun h' => absurd h' (Nat.succ_ne_zero k).symm,
      fun h' => absurd h'.symm (ENNReal.natCast_ne_top _)⟩

private theorem popSize_eq (ω : Sample) (t : ℝ) :
    ({u | IsAlive ω t u}.encard : ℝ≥0∞) = cts ω t univ := by
  rw [cts_eq_encard]; simp

private theorem cts_le_univ (ω : Sample) (t : ℝ) (s : Set (Option (List ℕ × ℕ))) :
    cts ω t s ≤ cts ω t univ := by
  unfold cts
  refine _root_.tsum_le_tsum fun u => ?_
  refine indicator_le_indicator_of_subset (fun u hu => ?_) (fun _ => zero_le) u
  exact ⟨hu.1, mem_univ _⟩

private theorem ancestral_eq (ω : Sample) (t : ℝ) :
    ({u | IsAlive ω t u ∧ carriedAllele ω t u = none}.encard : ℝ≥0∞) = cts ω t {none} := by
  rw [cts_eq_encard]; rfl

private theorem derived_eq (ω : Sample) (t : ℝ) (k : ℕ) :
    ({x | carrierCount ω t x = k + 1}.encard : ℝ≥0∞) = Dk k ω t := by
  classical
  rw [Dk, ← ENNReal.tsum_set_one, tsum_subtype (f := fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun x => ?_
  rw [indicator_apply]
  have h : x ∈ {x | carrierCount ω t x = k + 1} ↔ cts ω t {some x} = (k + 1 : ℕ) := by
    rw [cts_eq_encard, ← ncard_eq_iff]; rfl
  simp only [h]

private theorem hasLaplace_real {W : ℝ → ℝ} {x v : ℝ}
    (h : HasLaplace (fun r => (W r : ℂ)) x (v : ℂ)) :
    IntegrableOn (fun t => Real.exp (-(x * t)) * W t) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-(x * t)) * W t = v := by
  have h1 : (fun t : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ)) • (W t : ℂ)) =
      fun t => ((Real.exp (-(x * t)) * W t : ℝ) : ℂ) := by
    funext t
    push_cast
    rw [smul_eq_mul, neg_mul]
  obtain ⟨h2, h3⟩ := h
  unfold LaplaceConvergent at h2
  unfold laplace at h3
  rw [h1] at h2 h3
  refine ⟨?_, ?_⟩
  · exact h2.re
  · rw [integral_complex_ofReal] at h3
    exact_mod_cast h3

private theorem scale_eq (hb : 0 < b) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {p : ℝ → ℝ}
    (hm : Measurable p) (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1)
    (hE : ∀ t, 0 ≤ t → wf b p t * (1 - p t) =
      ∫ r, (if ENNReal.ofReal t ≤ r then 0 else wf b p (bk t r)) ∂PV) {t : ℝ} (ht : 0 ≤ t) :
    W t = wf b p t := by
  have hc := continuous_wf (b := b) hm h0 h1
  have hψ : ∀ x, b < x → 0 < laplaceExponent (ENNReal.ofReal b • PV) x := fun x hx => by
    have h2 := laplace_wf hb PV hm h0 h1 hE hx
    have h3 : 0 ≤ ∫ t in Ioi 0, Real.exp (-(x * t)) * wf b p t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (Real.exp_pos _).le (wf_pos _ _ _).le
    by_contra hneg
    nlinarith [mul_nonneg h3 (neg_nonneg.2 (not_lt.1 hneg))]
  refine sub_eq_zero.1 (laplace_unique (D := fun t => W t - wf b p t) (X := b + 1)
    (hW.1.sub hc.continuousOn) (fun x hx => ?_) t ht)
  have hbx : b < x := by linarith
  obtain ⟨h4, h5⟩ := hasLaplace_real (hW.2 x (hb.trans hbx) fun y hy => hψ y (hbx.trans_le hy))
  have h6 := integrable_exp_wf hb hm h0 h1 hbx
  simp_rw [mul_sub]
  refine ⟨h4.sub h6, ?_⟩
  rw [integral_sub h4 h6, h5, sub_eq_zero, div_eq_iff (hψ x hbx).ne']
  exact (laplace_wf hb PV hm h0 h1 hE hbx).symm

private theorem clonalScale_congr {W w : ℝ → ℝ} (h : ∀ t, 0 ≤ t → W t = w t) {t : ℝ}
    (ht : 0 ≤ t) : clonalScale W ν t = clonalScale w ν t := by
  unfold clonalScale
  rw [h t ht]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [h s hs.1]

private theorem mean_none {t : ℝ} (ht : 0 ≤ t) :
    wf b (pp PV hb hν {none}) t * pp PV hb hν {none} t =
      Real.exp (-(ν * t)) * (wf b (pp PV hb hν univ) t * pp PV hb hν univ t) := by
  have h1 := alive_sum PV hb hν (h := fun _ => 1) measurable_const 1
    (g := fun _ => 0) measurable_const t
  simp only [one_mul, RR, mul_zero, lintegral_zero, add_zero, mul_one] at h1
  simp_rw [← cts_none_eq] at h1
  have hpn := mul_nonneg (wf_pos b (pp PV hb hν {none}) t).le (pp_nonneg PV hb hν {none} t)
  have hpu := mul_nonneg (wf_pos b (pp PV hb hν univ) t).le (pp_nonneg PV hb hν univ t)
  rw [(count_law PV hb hν {none} (eq_none PV hb hν) ht).2.2,
    (count_law PV hb hν univ (eq_univ PV hb hν).2 ht).2.2, ← ENNReal.ofReal_mul hpu,
    ENNReal.ofReal_eq_ofReal_iff hpn (mul_nonneg hpu (Real.exp_pos _).le)] at h1
  rw [h1, mul_comm]

/-- The integrand of the expected spectrum. -/
private noncomputable def den (ν : ℝ) (w : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ν * Real.exp (-(ν * x)) / w x ^ 2 * (1 - 1 / w x) ^ k

private theorem den_mem (hν : 0 < ν) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ x → 1 ≤ w x) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ den ν w k x ∧ den ν w k x ≤ ν * Real.exp (-(ν * x)) := by
  have h1 := hw x hx
  have h2 : 0 ≤ 1 - 1 / w x := by rw [sub_nonneg, div_le_one (by linarith)]; exact h1
  have h3 : 1 - 1 / w x ≤ 1 := by
    have : 0 ≤ 1 / w x := by positivity
    linarith
  have h4 : 0 ≤ ν * Real.exp (-(ν * x)) := by positivity
  refine ⟨mul_nonneg (by positivity) (pow_nonneg h2 _), ?_⟩
  calc _ ≤ ν * Real.exp (-(ν * x)) / w x ^ 2 * 1 := by
        unfold den; gcongr; exact pow_le_one₀ h2 h3
    _ ≤ ν * Real.exp (-(ν * x)) := by
        rw [mul_one]; exact div_le_self h4 (one_le_pow₀ h1)

private theorem den_integrable (hν : 0 < ν) {w : ℝ → ℝ} (hc : Continuous w)
    (hw : ∀ x, 0 ≤ x → 1 ≤ w x) (k : ℕ) : IntegrableOn (den ν w k) (Ioi 0) := by
  have h1 : IntegrableOn (fun x => ν * Real.exp (-ν * x)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hν).const_mul ν
  have hcm := hc.measurable
  refine Integrable.mono' h1 (by unfold den; fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
  have h2 := den_mem hν hw k (le_of_lt (show (0 : ℝ) < x from hx))
  rw [Real.norm_of_nonneg h2.1, neg_mul]
  exact h2.2

private theorem lint_den (hν : 0 < ν) {w : ℝ → ℝ} (hc : Continuous w)
    (hw : ∀ x, 0 ≤ x → 1 ≤ w x) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y in Ioc 0 t, ENNReal.ofReal (ν * Real.exp (-(ν * y))) * qk w k y =
      ENNReal.ofReal (∫ x in (0 : ℝ)..t, den ν w k x) := by
  rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
    ((den_integrable hν hc hw k).mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx =>
      (den_mem hν hw k hx.1.le).1))]
  refine lintegral_congr fun x => ?_
  rw [qk, ← ENNReal.ofReal_mul (by positivity), den]
  congr 1
  ring

private theorem cond_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (f : Ω → ℝ) : ∫ ω, f ω ∂μ[|A] = (μ A).toReal⁻¹ * ∫ ω in A, f ω ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

private theorem mean_Dk {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, ((derivedAlleleCount ω t (k + 1) : ℕ) : ℝ) ∂measure PV hb hν =
      wf b (pp PV hb hν univ) t * pp PV hb hν univ t *
        ∫ x in (0 : ℝ)..t, den ν (wf b (pp PV hb hν {none})) k x := by
  have hc := continuous_wf (b := b) (measurable_pp PV hb hν {none}) (pp_nonneg PV hb hν {none})
    (pp_le_one PV hb hν {none})
  have hw : ∀ x, 0 ≤ x → 1 ≤ wf b (pp PV hb hν {none}) x := fun x hx =>
    one_le_wf hb (pp_nonneg PV hb hν {none}) hx
  have h1 : ∀ ω, ((derivedAlleleCount ω t (k + 1) : ℕ) : ℝ) = (Dk k ω t).toReal := fun ω => by
    rw [← derived_eq]; exact ncard_toReal _
  have h2 := mean_derived PV hb hν k t
  rw [(count_law PV hb hν univ (eq_univ PV hb hν).2 ht).2.2, lint_den hν hc hw k ht] at h2
  simp_rw [h1]
  have hpu := mul_nonneg (wf_pos b (pp PV hb hν univ) t).le (pp_nonneg PV hb hν univ t)
  rw [integral_toReal (measurable_Dk k t).aemeasurable (ae_lt_top (measurable_Dk k t)
    (by rw [h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)), h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpu, ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg ht fun x hx => (den_mem hν hw k hx.1).1)]

private theorem popSize_ne_zero_iff (ω : Sample) (t : ℝ) :
    popSize ω t ≠ 0 ↔ cts ω t univ ≠ 0 ∧ cts ω t univ ≠ ∞ := by
  have h := ncard_toReal {u | IsAlive ω t u}
  rw [popSize_eq] at h
  have h1 : popSize ω t = 0 ↔ (cts ω t univ).toReal = 0 := by
    rw [← h]; exact Nat.cast_eq_zero.symm
  rw [ne_eq, h1, ENNReal.toReal_eq_zero_iff, not_or]

private theorem ae_finite {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ ω ∂measure PV hb hν, cts ω t univ ≠ ∞ := by
  rw [ae_iff]
  simpa using (count_law PV hb hν univ (eq_univ PV hb hν).2 ht).2.1

private theorem measure_alive {t : ℝ} (ht : 0 ≤ t) :
    measure PV hb hν {ω | popSize ω t ≠ 0} = ENNReal.ofReal (pp PV hb hν univ t) := by
  rw [← count_zero]
  refine measure_congr ?_
  filter_upwards [ae_finite PV hb hν ht] with ω hω
  exact (popSize_ne_zero_iff ω t).trans (and_iff_left hω)

private theorem measurableSet_alive (t : ℝ) : MeasurableSet {ω : Sample | popSize ω t ≠ 0} := by
  have hN : Measurable fun ω : Sample => cts ω t univ :=
    (measurable_cts _).comp measurable_prodMk_left
  have h : {ω : Sample | popSize ω t ≠ 0} = {ω | cts ω t univ ≠ 0} ∩ {ω | cts ω t univ ≠ ∞} :=
    Set.ext fun ω => popSize_ne_zero_iff ω t
  rw [h]
  exact (hN (measurableSet_singleton 0)).compl.inter (hN (measurableSet_singleton ∞)).compl

private theorem p_anti_pos (hPV : PV {0} = 0) {t : ℝ} (ht : 0 ≤ t) : 0 < pp PV hb hν univ t :=
  p_pos hb PV hPV (measurable_pp PV hb hν univ) (pp_nonneg PV hb hν univ)
    (pp_le_one PV hb hν univ) (pp_anti PV hb hν) (eq_univ PV hb hν).1 ht

private theorem W_eq {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ}
    (ht : 0 ≤ t) : W t = wf b (pp PV hb hν univ) t :=
  scale_eq PV hb hW (measurable_pp PV hb hν univ) (pp_nonneg PV hb hν univ)
    (pp_le_one PV hb hν univ) (eq_univ PV hb hν).1 ht

private theorem clonal_eq {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ}
    (ht : 0 ≤ t) : clonalScale W ν t = wf b (pp PV hb hν {none}) t := by
  rw [clonalScale_congr (fun t ht => W_eq PV hb hν hW ht) ht]
  exact (wf_clonal (measurable_pp PV hb hν univ) (pp_nonneg PV hb hν univ)
    (pp_le_one PV hb hν univ) (measurable_pp PV hb hν {none}) (pp_nonneg PV hb hν {none})
    (pp_le_one PV hb hν {none}) (fun t ht => mean_none PV hb hν ht) ht).symm

private theorem den_eq {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
      (1 - 1 / clonalScale W ν x) ^ k = den ν (wf b (pp PV hb hν {none})) k x := by
  rw [clonal_eq PV hb hν hW hx, den]

private theorem one_le_wf_none (x : ℝ) (hx : 0 ≤ x) : 1 ≤ wf b (pp PV hb hν {none}) x :=
  one_le_wf hb (pp_nonneg PV hb hν {none}) hx

private theorem part1 (hPV : PV {0} = 0) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, (derivedAlleleCount ω t (k + 1) : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t ≠ 0}] =
      W t * ∫ x in 0..t, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
        (1 - 1 / clonalScale W ν x) ^ k := by
  have h2 : ∫ x in 0..t, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
      (1 - 1 / clonalScale W ν x) ^ k = ∫ x in 0..t, den ν (wf b (pp PV hb hν {none})) k x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht] at hx
    exact den_eq PV hb hν hW k hx.1
  have h3 : ∫ ω in {ω | popSize ω t ≠ 0}, (derivedAlleleCount ω t (k + 1) : ℝ)
      ∂measure PV hb hν = ∫ ω, (derivedAlleleCount ω t (k + 1) : ℝ) ∂measure PV hb hν := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_finite PV hb hν ht] with ω hω h4
    have h5 : cts ω t univ = 0 := by
      by_contra h6
      exact h4 ((popSize_ne_zero_iff ω t).2 ⟨h6, hω⟩)
    have h7 : (derivedAlleleCount ω t (k + 1) : ℝ) = (Dk k ω t).toReal := by
      rw [← derived_eq]; exact ncard_toReal _
    rw [h7, Dk, tsum_eq_zero_iff.2, ENNReal.toReal_zero]
    intro x
    have h8 : cts ω t {some x} = 0 := le_antisymm ((cts_le_univ ω t _).trans h5.le) zero_le
    rw [h8, ite_eq_right]
    exact_mod_cast (Nat.succ_ne_zero k).symm
  rw [cond_integral, h3, mean_Dk PV hb hν ht, h2, measure_alive PV hb hν ht,
    ENNReal.toReal_ofReal (pp_nonneg PV hb hν univ t), W_eq PV hb hν hW ht]
  have := (p_anti_pos PV hb hν hPV ht).ne'
  field_simp

private theorem part2 (hPV : PV {0} = 0) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((measure PV hb hν)[|{ω | popSize ω t ≠ 0}]).real {ω | ancestralCount ω t = k + 1} =
      W t * Real.exp (-(ν * t)) / clonalScale W ν t ^ 2 *
        (1 - 1 / clonalScale W ν t) ^ k := by
  have h2 : measure PV hb hν ({ω | popSize ω t ≠ 0} ∩ {ω | ancestralCount ω t = k + 1}) =
      measure PV hb hν {ω | cts ω t {none} = (k + 1 : ℕ)} := by
    refine measure_congr ?_
    filter_upwards [ae_finite PV hb hν ht] with ω hω
    have h3 : ancestralCount ω t = k + 1 ↔ cts ω t {none} = (k + 1 : ℕ) := by
      rw [← ancestral_eq, ← ncard_eq_iff]; rfl
    change popSize ω t ≠ 0 ∧ ancestralCount ω t = k + 1 ↔ cts ω t {none} = (k + 1 : ℕ)
    rw [h3]
    refine ⟨fun h => h.2, fun h => ⟨(popSize_ne_zero_iff ω t).2 ⟨fun h4 => ?_, hω⟩, h⟩⟩
    have h8 : cts ω t {none} = 0 := le_antisymm ((cts_le_univ ω t _).trans h4.le) zero_le
    rw [h8] at h
    exact absurd h (by exact_mod_cast (Nat.succ_ne_zero k).symm)
  have h5 : 0 ≤ (1 - 1 / wf b (pp PV hb hν {none}) t) ^ k / wf b (pp PV hb hν {none}) t ^ 2 *
      (wf b (pp PV hb hν {none}) t * pp PV hb hν {none} t) := by
    have h6 := one_le_wf_none PV hb hν t ht
    have h7 : 0 ≤ 1 - 1 / wf b (pp PV hb hν {none}) t := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact h6
    have := pp_nonneg PV hb hν {none} t
    positivity
  rw [measureReal_def, cond_apply (measurableSet_alive t), h2,
    (count_law PV hb hν {none} (eq_none PV hb hν) ht).1 k, measure_alive PV hb hν ht,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pp_nonneg PV hb hν univ t),
    ENNReal.toReal_ofReal h5, mean_none PV hb hν ht, W_eq PV hb hν hW ht,
    clonal_eq PV hb hν hW ht]
  have := (p_anti_pos PV hb hν hPV ht).ne'
  field_simp

private theorem part3 (hPV : PV {0} = 0) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ ω, (ancestralCount ω t : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t = n + 1}] =
      (n + 1 : ℕ) * Real.exp (-(ν * t)) := by
  have h2 : {ω : Sample | popSize ω t = n + 1} = {ω | cts ω t univ = (n + 1 : ℕ)} := by
    ext ω
    change popSize ω t = n + 1 ↔ cts ω t univ = (n + 1 : ℕ)
    rw [← popSize_eq, ← ncard_eq_iff]; rfl
  have hms : MeasurableSet {ω : Sample | cts ω t univ = (n + 1 : ℕ)} :=
    ((measurable_cts _).comp measurable_prodMk_left) (measurableSet_singleton _)
  have h3 : ∀ ω, (ancestralCount ω t : ℝ) = (cts ω t {none}).toReal := fun ω => by
    rw [← ancestral_eq]; exact ncard_toReal _
  have hhm : Measurable fun x : ℝ≥0∞ => if x = (n + 1 : ℕ) then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have h4 := alive_sum PV hb hν hhm 1 (g := fun _ => 0) measurable_const t
  simp only [RR, mul_zero, lintegral_zero, add_zero, mul_one] at h4
  simp_rw [← cts_none_eq] at h4
  have h5 : ∫⁻ ω in {ω | cts ω t univ = (n + 1 : ℕ)}, cts ω t {none} ∂measure PV hb hν =
      (n + 1 : ℕ) * measure PV hb hν {ω | cts ω t univ = (n + 1 : ℕ)} *
        ENNReal.ofReal (Real.exp (-(ν * t))) := by
    rw [← lintegral_indicator hms, ← lintegral_indicator_const hms]
    refine Eq.trans (lintegral_congr fun ω => ?_) (h4.trans (congrArg (· * _)
      (lintegral_congr fun ω => ?_)))
    · rw [indicator_apply]
      by_cases h : cts ω t univ = (n + 1 : ℕ)
      · simp only [mem_ofPred_eq, h, ↓reduceIte, one_mul]
      · simp only [mem_ofPred_eq, h, ↓reduceIte, zero_mul]
    · rw [indicator_apply]
      by_cases h : cts ω t univ = (n + 1 : ℕ)
      · simp only [mem_ofPred_eq, h, ↓reduceIte, one_mul]
      · simp only [mem_ofPred_eq, h, ↓reduceIte, zero_mul]
  have hw1 : 1 < wf b (pp PV hb hν univ) t := by
    have := wf_lt hb (measurable_pp PV hb hν univ) (pp_nonneg PV hb hν univ)
      (pp_le_one PV hb hν univ) (pp_anti PV hb hν) le_rfl ht le_rfl (p_anti_pos PV hb hν hPV ht.le)
    rwa [wf_zero] at this
  have hq : 0 < (1 - 1 / wf b (pp PV hb hν univ) t) ^ n / wf b (pp PV hb hν univ) t ^ 2 *
      (wf b (pp PV hb hν univ) t * pp PV hb hν univ t) := by
    have h6 : 0 < 1 - 1 / wf b (pp PV hb hν univ) t := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hw1
    have := p_anti_pos PV hb hν hPV ht.le
    have := wf_pos b (pp PV hb hν univ) t
    positivity
  have hZ : Measurable fun ω : Sample => cts ω t {none} :=
    (measurable_cts _).comp measurable_prodMk_left
  have h7 := (count_law PV hb hν univ (eq_univ PV hb hν).2 ht.le).1 n
  rw [cond_integral, h2]
  simp_rw [h3]
  rw [integral_toReal hZ.aemeasurable (ae_restrict_of_ae ?_), h5, h7, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_natCast]
  · have := hq.ne'
    generalize (1 - 1 / wf b (pp PV hb hν univ) t) ^ n / wf b (pp PV hb hν univ) t ^ 2 *
      (wf b (pp PV hb hν univ) t * pp PV hb hν univ t) = c at this
    field_simp
  · filter_upwards [ae_finite PV hb hν ht.le] with ω hω
    exact lt_of_le_of_lt (cts_le_univ ω t _) (lt_top_iff_ne_top.2 hω)

private theorem part4 (hPV : PV {0} = 0) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {α : ℝ} (hα : 0 < α)
    (hgr : IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α) (k : ℕ) :
    Tendsto (fun t => Real.exp (-(α * t)) *
        ∫ ω, (derivedAlleleCount ω t (k + 1) : ℝ) ∂(measure PV hb hν)) atTop
      (𝓝 (α * (∫ x in Ioi 0, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
          (1 - 1 / clonalScale W ν x) ^ k) /
        (b * deriv (laplaceExponent (ENNReal.ofReal b • PV)) α))) := by
  set d := 1 + b * ∫ r, (if r = ∞ then 0 else -r.toReal * Real.exp (-(α * r.toReal))) ∂PV
  have hψ : HasDerivAt (laplaceExponent (ENNReal.ofReal b • PV)) d α := lexp_hasDerivAt hb PV hα
  have hd : 0 < d := lexp_deriv_pos hb PV hPV hα hgr.1.2
  have hψpos : ∀ x, α < x → 0 < laplaceExponent (ENNReal.ofReal b • PV) x := fun x hx =>
    lexp_pos hb PV hα.le (fun x hx hx0 => hgr.2 ⟨hx, hx0⟩) hx
  have h2 := growth hb (measurable_pp PV hb hν univ) (pp_nonneg PV hb hν univ)
    (pp_le_one PV hb hν univ) (pp_anti PV hb hν) hgr.1.2 hψ hd fun x hx => by
    refine ⟨hψpos x hx, ?_⟩
    obtain ⟨h3, h4⟩ := hasLaplace_real (hW.2 x (hα.trans hx) fun y hy =>
      hψpos y (hx.trans_le hy))
    have h5 : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(x * t)) * W t =
        Real.exp (-(x * t)) * wf b (pp PV hb hν univ) t :=
      fun t ht => by rw [W_eq PV hb hν hW (le_of_lt ht)]
    exact ⟨h3.congr_fun h5 measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi h5).symm.trans h4⟩
  have h3 := intervalIntegral_tendsto_integral_Ioi 0 (den_integrable hν
    (continuous_wf (b := b) (measurable_pp PV hb hν {none}) (pp_nonneg PV hb hν {none})
      (pp_le_one PV hb hν {none})) (one_le_wf_none PV hb hν) k) tendsto_id
  have h4 : ∫ x in Ioi 0, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
      (1 - 1 / clonalScale W ν x) ^ k = ∫ x in Ioi 0, den ν (wf b (pp PV hb hν {none})) k x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => den_eq PV hb hν hW k (le_of_lt hx)
  rw [h4, hψ.deriv, mul_div_right_comm]
  refine (h2.mul h3).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [mean_Dk PV hb hν ht k]
  simp only [id]
  ring

end tree

/-! ### Main result -/

/-- **Expected allelic frequency spectrum of a splitting tree at a fixed time** (Champagnat and
Lambert 2012, Corollaries 4.3 and 4.4 and Proposition 5.1). Consider the splitting tree with
neutral Poissonian mutations `measure PV hb hν`: one ancestor born at time `0`, i.i.d. lifetimes
with law `PV` on `(0, ∞]` (`PV {0} = 0`), births of single children at rate `b > 0` during each
life, and mutations at rate `ν > 0` along each life, each creating a new allele (the source writes
`θ` for `ν`); individuals are haploid: each carries one allele and passes it on to each child it
bears. Let `Λ = b PV`, let `ψ` be its Laplace exponent (`laplaceExponent`), let `W` be the
scale function of `Λ` (`IsScaleFunction`: continuous on `[0, ∞)`, with Laplace transform `1 / ψ`
beyond the largest root of `ψ`, `HasLaplace`), and let `W_ν = clonalScale W ν`,
`W_ν(x) = e^{-ν x} W(x) + ν ∫_0^x W(y) e^{-ν y} dy`. At time `t`, let `N_t = popSize ω t` be the
number of individuals alive, `Z_0(t) = ancestralCount ω t` the number of them that carry the
ancestral allele, and `A_θ(k, t) = derivedAlleleCount ω t k` the number of derived alleles carried
by exactly `k` of them; `P⋆` and `E⋆` are the law conditioned on survival up to time `t`, the
event `N_t ≠ 0` (`ProbabilityTheory.cond`). Then:

1. for every `t ≥ 0` and `k ≥ 1`,
   `E⋆ A_θ(k, t) = W(t) ∫_0^t ν e^{-ν x} W_ν(x)⁻² (1 - 1 / W_ν(x)) ^ (k - 1) dx`;
2. for every `t ≥ 0` and `k ≥ 1`,
   `P⋆(Z_0(t) = k) = W(t) e^{-ν t} W_ν(t)⁻² (1 - 1 / W_ν(t)) ^ (k - 1)`;
3. for every `t > 0` and every integer `n ≥ 1`, `E(Z_0(t) | N_t = n) = n e^{-ν t}`;
4. in the supercritical case, when the largest nonnegative root `α` of `ψ` is positive (it is the
   Malthusian parameter), for every `k ≥ 1`,
   `e^{-α t} E A_θ(k, t) → α U_k / (b ψ'(α))` as `t → ∞`, where
   `U_k = ∫_0^∞ ν e^{-ν x} W_ν(x)⁻² (1 - 1 / W_ν(x)) ^ (k - 1) dx` and the expectation is under
   the law of the tree, not conditioned on survival.

The source states part 3 for positive times and positive integers, where the event `N_t = n` has
positive probability; at `t = 0` only the ancestor is alive. An individual that dies exactly at
time `t` counts as alive at `t` (`IsAlive`), which matters only when the ancestor's lifetime
equals `t`, an event of positive probability only when `PV` has an atom at `t`. -/
public theorem expected_alleleSpectrum (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) :
    (∀ t, 0 ≤ t → ∀ k, 1 ≤ k →
      ∫ ω, (derivedAlleleCount ω t k : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t ≠ 0}] =
        W t * ∫ x in 0..t, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
          (1 - 1 / clonalScale W ν x) ^ (k - 1)) ∧
    (∀ t, 0 ≤ t → ∀ k, 1 ≤ k →
      ((measure PV hb hν)[|{ω | popSize ω t ≠ 0}]).real {ω | ancestralCount ω t = k} =
        W t * Real.exp (-(ν * t)) / clonalScale W ν t ^ 2 *
          (1 - 1 / clonalScale W ν t) ^ (k - 1)) ∧
    (∀ t, 0 < t → ∀ n, 1 ≤ n →
      ∫ ω, (ancestralCount ω t : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t = n}] =
        n * Real.exp (-(ν * t))) ∧
    (∀ α, 0 < α → IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α →
      ∀ k, 1 ≤ k →
        Tendsto (fun t => Real.exp (-(α * t)) *
            ∫ ω, (derivedAlleleCount ω t k : ℝ) ∂(measure PV hb hν)) atTop
          (𝓝 (α * (∫ x in Ioi 0, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
              (1 - 1 / clonalScale W ν x) ^ (k - 1)) /
            (b * deriv (laplaceExponent (ENNReal.ofReal b • PV)) α)))) := by
  refine ⟨fun t ht k hk => ?_, fun t ht k hk => ?_, fun t ht n hn => ?_, fun α hα hgr k hk => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact part1 PV hb hν hPV hW ht k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact part2 PV hb hν hPV hW ht k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact part3 PV hb hν hPV ht n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact part4 PV hb hν hPV hW hα hgr k

end WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted
