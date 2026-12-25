/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.TsodyksMarkram
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Periodic steady state of the Tsodyks–Markram synapse -/

@[expose] public section

namespace WantedExt.Biology.TsodyksMarkramPeriodicWanted

open Filter
open scoped Topology
open WantedExt.Biology.TsodyksMarkramWanted

-- The integrating factor is normalized at the right endpoint. The value there need
-- not equal the left limit, so use constancy only on the open interval.
private theorem relaxation_left_limit {y : ℝ → ℝ} {a b z : ℝ} (r τ : ℝ) (hab : a < b)
    (ha : ContinuousWithinAt y (Set.Ici a) a) (hb : Tendsto y (𝓝[<] b) (𝓝 z))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt y ((r - y t) / τ) t) :
    z = r + (y a - r) * Real.exp ((a - b) / τ) := by
  let g := fun t => (y t - r) * Real.exp ((t - b) / τ)
  have hg (t : ℝ) (ht : t ∈ Set.Ioo a b) : HasDerivAt g 0 t := by
    convert ((hd t ht).sub_const r).fun_mul
      ((((hasDerivAt_id' t).sub_const b).div_const τ).exp) using 1
    ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := g) (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hg _ ht).deriv)
  have hga : Tendsto g (𝓝[>] a) (𝓝 (g a)) := by
    have ht : Tendsto (fun t => t) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((ha.mono Set.Ioi_subset_Ici_self).tendsto.sub_const r).mul
      ((ht.sub_const b).div_const τ).rexp
  have hgb : Tendsto g (𝓝[<] b) (𝓝 (z - r)) := by
    have ht : Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_div, Real.exp_zero, mul_one] using
      (hb.sub_const r).mul ((ht.sub_const b).div_const τ).rexp
  have hleft : g a = c := tendsto_nhds_unique_of_eventuallyEq hga tendsto_const_nhds
    (mem_of_superset (Ioo_mem_nhdsGT hab) fun t ht => hc t ht)
  have hright : z - r = c := tendsto_nhds_unique_of_eventuallyEq hgb tendsto_const_nhds
    (mem_of_superset (Ioo_mem_nhdsLT hab) fun t ht => hc t ht)
  exact sub_eq_iff_eq_add'.mp (hright.trans hleft.symm)

private theorem sampled_recurrence {U τD τF f : ℝ} {spike : ℕ → ℝ} {x u : ℝ → ℝ}
    {xMinus uMinus : ℕ → ℝ} (hf : 0 < f) (h0 : 0 < spike 0)
    (hgap : ∀ k, spike (k + 1) = spike k + 1 / f)
    (h : IsRestingSynapticState U τD τF spike x u xMinus uMinus) :
    let eF := Real.exp (-1 / (f * τF))
    let eD := Real.exp (-1 / (f * τD))
    (xMinus 0, u (spike 0)) = (1, U) ∧
      ∀ k : ℕ, (xMinus (k + 1), u (spike (k + 1))) =
        ((1 - eD) + (1 - u (spike k)) * eD * xMinus k, U + (1 - U) * eF * u (spike k)) := by
  intro eF eD
  obtain ⟨hx0, hu0, hcont, hderiv, hjump⟩ := h
  have hmono : StrictMono spike := strictMono_nat_of_lt_succ fun k => by
    rw [hgap]
    exact lt_add_of_pos_right _ (one_div_pos.mpr hf)
  have flow (a : ℝ) (k : ℕ) (ha : 0 ≤ a) (hak : a < spike k)
      (hfree : ∀ t ∈ Set.Ioo a (spike k), t ∉ Set.range spike) :
      xMinus k = 1 + (x a - 1) * Real.exp ((a - spike k) / τD) ∧
      uMinus k = u a * Real.exp ((a - spike k) / τF) := by
    have hd (t : ℝ) (ht : t ∈ Set.Ioo a (spike k)) :=
      hderiv t (ha.trans_lt ht.1) (hfree t ht)
    refine ⟨relaxation_left_limit 1 τD hak (hcont a ha).1 (hjump k).1 (fun t ht => (hd t ht).1), ?_⟩
    simpa only [zero_add, sub_zero] using
      relaxation_left_limit 0 τF hak (hcont a ha).2 (hjump k).2.1
        (fun t ht => by simpa only [zero_sub] using (hd t ht).2)
  constructor
  · obtain ⟨hx, hu⟩ := flow 0 0 le_rfl h0 (by
      rintro _ ht ⟨j, rfl⟩
      exact ht.2.not_ge (hmono.monotone (Nat.zero_le j)))
    rw [(hjump 0).2.2.1, hx, hu, hx0, hu0]
    simp
  · intro k
    obtain ⟨hx, hu⟩ := flow (spike k) (k + 1) (h0.le.trans (hmono.monotone (Nat.zero_le k)))
      (hmono (Nat.lt_succ_self k)) (by
        rintro _ ht ⟨j, rfl⟩
        exact (hmono.lt_iff_lt.mp ht.1).not_ge (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp ht.2)))
    have htime (τ : ℝ) : (spike k - spike (k + 1)) / τ = -1 / (f * τ) := by
      rw [hgap, ← div_div]
      ring
    rw [htime] at hx hu
    rw [hx, (hjump k).2.2.2.2, (hjump (k + 1)).2.2.1, hu]
    dsimp only [eF, eD]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private theorem affine_fixed_iff {a : ℝ} (ha : a < 1) (b y : ℝ) :
    b + a * y = y ↔ y = b / (1 - a) := by
  rw [eq_div_iff (sub_pos.mpr ha).ne']
  constructor <;> intro h <;> linarith only [h]

-- Use different weights for the two coordinates: the second error is at most q^k,
-- while the first may use a factor C large enough to absorb the second.
private theorem periodic_error_bound {U a d X V : ℝ} (hU : 0 ≤ U) (ha : a ∈ Set.Ico 0 1)
    (haU : U + a ≤ 1) (hd : d ∈ Set.Ioo 0 1) (hX : X ∈ Set.Ioo 0 1) (hV : V ∈ Set.Icc 0 1)
    (hfixX : (1 - d) + (1 - V) * d * X = X) (hfixV : U + a * V = V)
    (s : ℕ → ℝ × ℝ) (hx : (s 0).1 ∈ Set.Icc 0 1) (hu : (s 0).2 ∈ Set.Icc 0 1)
    (hs : ∀ k, s (k + 1) = ((1 - d) + (1 - (s k).2) * d * (s k).1, U + a * (s k).2)) :
    ∃ C q : ℝ, 0 < C ∧ q ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ,
      max |(s k).1 - X| |(s k).2 - V| ≤ C * q ^ k := by
  obtain ⟨q, hmax, hq⟩ := exists_between (max_lt hd.2 ha.2)
  obtain ⟨hdq, haq⟩ := max_lt_iff.mp hmax
  have hq0 := hd.1.trans hdq
  let C := 1 / (q - d)
  have hC : 1 ≤ C := (le_div_iff₀ (sub_pos.mpr hdq)).mpr (by linarith only [hq, hd.1])
  have hCq : d * C + 1 = C * q := by
    have he : C * (q - d) = 1 := (eq_div_iff (sub_pos.mpr hdq).ne').mp rfl
    linarith only [he]
  have hbound (k : ℕ) : (s k).2 ∈ Set.Icc 0 1 ∧
      |(s k).1 - X| ≤ C * q ^ k ∧ |(s k).2 - V| ≤ q ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, mul_one]
      refine ⟨hu, le_trans ?_ hC, ?_⟩
      · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hX.1.le).trans hx.2,
          (sub_le_self _ hx.1).trans hX.2.le⟩
      · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hV.1).trans hu.2,
          (sub_le_self _ hu.1).trans hV.2⟩
    | succ k ih =>
      obtain ⟨hv, ihx, ihu⟩ := ih
      rw [hs]
      dsimp only
      refine ⟨⟨add_nonneg hU (mul_nonneg ha.1 hv.1),
        (add_le_add_right (mul_le_of_le_one_right ha.1 hv.2) U).trans haU⟩, ?_, ?_⟩
      · have hcoeff : (1 - (s k).2) * d ∈ Set.Icc 0 d :=
          ⟨mul_nonneg (sub_nonneg.mpr hv.2) hd.1.le,
            mul_le_of_le_one_left hd.1.le (sub_le_self _ hv.1)⟩
        have hprod : d * X ≤ 1 := (mul_le_of_le_one_right hd.1.le hX.2.le).trans hd.2.le
        calc
          _ = |(1 - (s k).2) * d * ((s k).1 - X) - d * X * ((s k).2 - V)| := by
            congr 1
            linarith only [hfixX]
          _ ≤ |(1 - (s k).2) * d * ((s k).1 - X)| + |d * X * ((s k).2 - V)| :=
            abs_sub _ _
          _ ≤ d * (C * q ^ k) + 1 * q ^ k := by
            rw [abs_mul, abs_of_nonneg hcoeff.1, abs_mul,
              abs_of_nonneg (mul_nonneg hd.1.le hX.1.le)]
            exact add_le_add (mul_le_mul hcoeff.2 ihx (abs_nonneg _) hd.1.le)
              (mul_le_mul hprod ihu (abs_nonneg _) zero_le_one)
          _ = (d * C + 1) * q ^ k := by ring
          _ = C * q ^ (k + 1) := by rw [hCq, pow_succ]; ring
      · calc
          _ = |a * ((s k).2 - V)| := by congr 1; linarith only [hfixV]
          _ ≤ q * q ^ k := by
            rw [abs_mul, abs_of_nonneg ha.1]
            exact mul_le_mul haq.le ihu (abs_nonneg _) hq0.le
          _ = q ^ (k + 1) := (pow_succ' q k).symm
  refine ⟨C, q, zero_lt_one.trans_le hC, ⟨hq0, hq⟩, fun k => ?_⟩
  obtain ⟨_, hxk, huk⟩ := hbound k
  exact max_le hxk (huk.trans (le_mul_of_one_le_left (pow_nonneg hq0.le k) hC))

/-- **Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking.** Let baseline
utilization `U` satisfy `0 < U ≤ 1`, let the depression recovery and facilitation decay times
`τD` and `τF` be positive, let absolute efficacy `A > 0`, and let firing frequency `f > 0`.
Put `eF = exp(-1/(f τF))` and `eD = exp(-1/(f τD))`, both strictly between zero and one.

The state at a spike is the pair `(x⁻, u⁺)` of pre-spike resources and post-spike utilization.
For any first spike time `t₀ > 0`, sample an `IsRestingSynapticState` trajectory at
spikes `t₀ + k/f` (`k = 0` is the first spike). The next pair is given by
`x_next = (1 - eD) + (1 - u⁺) eD x⁻` and `u_next = U + (1 - U) eF u⁺`. The utilization slope
`(1 - U) eF` lies in `[0, 1)`. The state map has exactly one fixed point `(x∞, u∞)`, where
`u∞ = U / (1 - (1 - U) eF) ∈ [U, 1]` and `x∞ = (1 - eD) / (1 - (1 - u∞) eD) ∈ (0, 1)`.
Here `IsRestingSynapticState` uses `x(0) = 1`, `u(0) = 0`, the between-spike derivative rules
`x' = (1 - x) / τD`, `u' = -u / τF`, and updates utilization before depleting resources.

For every initial pair in `[0, 1]²`, not just the resting trajectory's first-spike pair, the
iterated state's maximum coordinate error is bounded by `C q^k` for some `C > 0` and
`0 < q < 1`. Its efficacy tends to `A u∞ x∞`, as does `responseAmplitude` along
a periodic resting trajectory. The positivity assumption `_hA` is retained from the model;
the algebra and convergence also hold without it.

Source: M. Tsodyks, K. Pawelzik and H. Markram, “Neural Networks with Dynamic Synapses”,
*Neural Computation* 10(4) (1998), 821–835, https://doi.org/10.1162/089976698300017502,
§2.1, p. 823, Eqs. (2.2)–(2.3) and the steady utilization below Eq. (2.3). The source does not
prove the resource recurrence, the bounds on `u∞` and `x∞`, uniqueness of the joint fixed point,
the exponential bound or the efficacy limits. These concern the two-variable model with
recovery toward `1`, not the active/inactive resource kinetics of Eq. (2.1). -/
public theorem tsodyks_markram_periodic_steady_state
    (U τD τF A f : ℝ) (hU_pos : 0 < U) (hU_le : U ≤ 1)
    (hτD : 0 < τD) (hτF : 0 < τF) (_hA : 0 < A) (hf : 0 < f) :
    let eF := Real.exp (-1 / (f * τF))
    let eD := Real.exp (-1 / (f * τD))
    let step : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((1 - eD) + (1 - p.2) * eD * p.1, U + (1 - U) * eF * p.2)
    let uSteady := U / (1 - (1 - U) * eF)
    let xSteady := (1 - eD) / (1 - (1 - uSteady) * eD)
    let efficacy := A * uSteady * xSteady
    eF ∈ Set.Ioo 0 1 ∧ eD ∈ Set.Ioo 0 1 ∧ (1 - U) * eF ∈ Set.Ico 0 1 ∧
    uSteady ∈ Set.Icc U 1 ∧ xSteady ∈ Set.Ioo 0 1 ∧
    Function.IsFixedPt step (xSteady, uSteady) ∧
    (∀ p, Function.IsFixedPt step p → p = (xSteady, uSteady)) ∧
    (∀ p : ℝ × ℝ, p.1 ∈ Set.Icc 0 1 → p.2 ∈ Set.Icc 0 1 →
      (∃ C q : ℝ, 0 < C ∧ q ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ,
        let s := step^[k] p
        max |s.1 - xSteady| |s.2 - uSteady| ≤ C * q ^ k) ∧
      Tendsto (fun k : ℕ =>
        let s := step^[k] p
        A * s.2 * s.1) atTop (𝓝 efficacy)) ∧
    ∀ (t₀ : ℝ) (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ), 0 < t₀ →
      let spike : ℕ → ℝ := fun k => t₀ + (k : ℝ) / f
      IsRestingSynapticState U τD τF spike x u xMinus uMinus →
      (∀ k : ℕ, (xMinus (k + 1), u (spike (k + 1))) = step (xMinus k, u (spike k))) ∧
      Tendsto (responseAmplitude A spike u xMinus) atTop (𝓝 efficacy) := by
  intro eF eD step uSteady xSteady efficacy
  have factor (τ : ℝ) (hτ : 0 < τ) : Real.exp (-1 / (f * τ)) ∈ Set.Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) (mul_pos hf hτ))⟩
  have hF : eF ∈ Set.Ioo 0 1 := factor τF hτF
  have hD : eD ∈ Set.Ioo 0 1 := factor τD hτD
  have haU : (1 - U) * eF ≤ 1 - U := mul_le_of_le_one_right (sub_nonneg.mpr hU_le) hF.2.le
  have ha : (1 - U) * eF ∈ Set.Ico 0 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hU_le) hF.1.le, haU.trans_lt (sub_lt_self _ hU_pos)⟩
  have hu : uSteady ∈ Set.Icc U 1 := by
    have hden := sub_pos.mpr ha.2
    exact ⟨(le_div_iff₀ hden).mpr (mul_le_of_le_one_right hU_pos.le (sub_le_self _ ha.1)),
      (div_le_iff₀ hden).mpr (by linarith only [haU])⟩
  have hu0 := hU_pos.trans_le hu.1
  have hxD : (1 - uSteady) * eD < eD := mul_lt_of_lt_one_left hD.1 (sub_lt_self _ hu0)
  have hx : xSteady ∈ Set.Ioo 0 1 := by
    have hden := sub_pos.mpr (hxD.trans hD.2)
    exact ⟨div_pos (sub_pos.mpr hD.2) hden, (div_lt_iff₀ hden).mpr (by linarith only [hxD])⟩
  have hfixU : U + (1 - U) * eF * uSteady = uSteady :=
    (affine_fixed_iff ha.2 U _).mpr rfl
  have hfixX : (1 - eD) + (1 - uSteady) * eD * xSteady = xSteady :=
    (affine_fixed_iff (hxD.trans hD.2) (1 - eD) _).mpr rfl
  have bound (p : ℝ × ℝ) (hp : p.1 ∈ Set.Icc 0 1) (hp' : p.2 ∈ Set.Icc 0 1) :=
    periodic_error_bound hU_pos.le ha (by linarith only [haU]) hD hx ⟨hu0.le, hu.2⟩ hfixX hfixU
      (fun k => step^[k] p) hp hp' (fun k => Function.iterate_succ_apply' step k p)
  have limit (p : ℝ × ℝ) (hp : p.1 ∈ Set.Icc 0 1) (hp' : p.2 ∈ Set.Icc 0 1) :
      Tendsto (fun k : ℕ => A * (step^[k] p).2 * (step^[k] p).1) atTop (𝓝 efficacy) := by
    obtain ⟨C, q, _, hq, hb⟩ := bound p hp hp'
    have hs : Tendsto (fun k : ℕ => step^[k] p) atTop (𝓝 (xSteady, uSteady)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (g := fun k => C * q ^ k) ?_ ?_
      · simpa only [Prod.dist_eq, Real.dist_eq] using hb
      · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C
    exact (hs.snd_nhds.const_mul A).mul hs.fst_nhds
  refine ⟨hF, hD, ha, hu, hx, Prod.ext hfixX hfixU, ?_,
    fun p hp hp' => ⟨bound p hp hp', limit p hp hp'⟩, ?_⟩
  · intro p hp
    have hpu : p.2 = uSteady := (affine_fixed_iff ha.2 U _).mp (congrArg Prod.snd hp)
    refine Prod.ext ((affine_fixed_iff (hxD.trans hD.2) (1 - eD) _).mp ?_) hpu
    rw [← hpu]
    exact congrArg Prod.fst hp
  · intro t₀ x u xMinus uMinus ht₀ spike h
    have h0 : 0 < spike 0 := by simpa [spike] using ht₀
    have hgap (k : ℕ) : spike (k + 1) = spike k + 1 / f := by
      simp only [spike, Nat.cast_add, Nat.cast_one, add_div, add_assoc]
    obtain ⟨hfirst, hrec⟩ := sampled_recurrence hf h0 hgap h
    refine ⟨hrec, ?_⟩
    have hs (k : ℕ) : step^[k] (1, U) = (xMinus k, u (spike k)) := by
      induction k with
      | zero => exact hfirst.symm
      | succ k ih => rw [Function.iterate_succ_apply', ih]; exact (hrec k).symm
    apply (limit (1, U) ⟨zero_le_one, le_rfl⟩ ⟨hU_pos.le, hU_le⟩).congr
    intro k
    rw [hs]
    rfl

end WantedExt.Biology.TsodyksMarkramPeriodicWanted
