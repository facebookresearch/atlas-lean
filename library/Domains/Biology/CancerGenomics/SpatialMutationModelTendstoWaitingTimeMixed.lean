/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Waiting time for `k` mutations in the mixed regime

This module proves Theorem 4 of Chao and Schweinsberg (`tendsto_waitingTime_mixed`): in the
mixed regime, if `l` is the largest nucleation index and `l < k`, then `P(σ_k > β_l t)` tends to
`nucleationLimit d l t` as `N → ∞`.

The proof first finds the limit law of `σ_l` on the time scale `β_l`. Conditionally on the
mutation processes of the types below `l`, the probability that no site of type `l` exists by
time `T` is `E exp(-μ_l ∫_0^T |ψ_{l-1}(s)| ds)`. This expectation is evaluated one type at a time
with the Laplace functional of the Poisson point process: the union bound for the occupied
regions gives the lower bound, and the Bonferroni inequality, with the Mecke equation bounding the
overlaps of the growing balls, gives the matching upper bound. The fast later mutations then carry
the limit from `σ_l` to `σ_k`.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180, <https://doi.org/10.1017/jpr.2022.120>; numbering as
  in arXiv:2108.09590v1, Theorem 4.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Set MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal
open Domains.Biology.CancerGenomics.SpatialMutationModel

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

section Helpers

variable {d : ℕ} {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}

private theorem beta_pos_at {j N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) : 0 < beta d α μ j N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod := Finset.prod_pos (s := Finset.Icc 1 j)
    (fun i hi => hμ i (Finset.mem_Icc.mp hi).1)
  unfold beta
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem beta_nat_pow {j N : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) :
    beta d α μ j N ^ ((j - 1) * d + j) =
      ((N : ℝ) * α N ^ ((j - 1) * d) * ∏ i ∈ Finset.Icc 1 j, μ N i)⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod := Finset.prod_pos (s := Finset.Icc 1 j)
    (fun i hi => hμ i (Finset.mem_Icc.mp hi).1)
  have he : (0 : ℝ) < (((j - 1) * d + j : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (j - 1) * d + j by omega)
  rw [beta, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ he.ne', Real.rpow_neg_one]

private theorem torusSide_pos_at {N : ℕ} (hN : 1 ≤ N) : 0 < torusSide d N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

private theorem torusSide_nat_pow (hd : 1 ≤ d) (N : ℕ) :
    torusSide d N ^ d = (N : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [torusSide, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    inv_mul_cancel₀ hd'.ne', Real.rpow_one]

private noncomputable def torusRate (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ)
    (i N : ℕ) : ℝ :=
  μ N i * torusSide d N ^ (d + 1) / α N

private theorem torusRate_one {N : ℕ} (hN : 1 ≤ N) :
    torusRate d α μ 1 N = μ N 1 / fillingThreshold d α N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [torusRate, fillingThreshold, div_div_eq_mul_div, torusSide, ← Real.rpow_natCast,
    ← Real.rpow_mul hN'.le]
  push_cast
  simp only [div_eq_mul_inv, mul_comm ((d : ℝ)⁻¹)]

private theorem tendsto_atTop_of_eventually_le_mul {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {C : ℝ} (hC : 0 < C) (hfg : ∀ᶠ N in atTop, f N ≤ C * g N) :
    Tendsto g atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 hf) (C * b), hfg] with N hN hle
  exact le_of_mul_le_mul_left (hN.trans hle) hC

private theorem rate_ratio_eventually_le_mul (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, μ N i ≤ C * μ N j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨1, one_pos, Eventually.of_forall fun N => by rw [one_mul]⟩
  | succ j hij ih =>
    obtain ⟨C, hC, hle⟩ := ih
    obtain ⟨D, hD⟩ := hinc j (hi.trans hij)
    refine ⟨C * max D 1, mul_pos hC (lt_of_lt_of_le one_pos (le_max_right _ _)), ?_⟩
    filter_upwards [hle, hD] with N hCN hDN
    have hj := hμ N (j + 1) (by omega)
    calc
      μ N i ≤ C * μ N j := hCN
      _ ≤ C * (max D 1 * μ N (j + 1)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hj).mp (hDN.trans (le_max_left _ _))) hC.le
      _ = (C * max D 1) * μ N (j + 1) := (mul_assoc ..).symm

private theorem tendsto_torusRate (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (torusRate d α μ i) atTop atTop := by
  have hfirst : Tendsto (torusRate d α μ 1) atTop atTop :=
    hfill.congr' (eventually_ge_atTop 1 |>.mono fun _ hN => (torusRate_one hN).symm)
  obtain ⟨C, hC, hle⟩ := rate_ratio_eventually_le_mul hμ hinc (le_refl 1) hi
  apply tendsto_atTop_of_eventually_le_mul hfirst hC
  filter_upwards [hle] with N hN
  unfold torusRate
  have hL : 0 ≤ torusSide d N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [mul_assoc, mul_div_assoc] using
    (mul_le_mul_of_nonneg_right hN (div_nonneg (pow_nonneg hL _) (hα N).le))

private theorem tendsto_prod_atTop_of_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop atTop) :
    Tendsto (fun N => ∏ i ∈ s, f i N) atTop atTop := by
  classical
  obtain ⟨i, hi⟩ := hs
  refine tendsto_atTop.2 fun b => ?_
  have hall : ∀ᶠ N in atTop, ∀ j ∈ s, 1 ≤ f j N := by
    rw [Filter.eventually_all_finset]
    exact fun j hj => (tendsto_atTop.mp (hf j hj)) 1
  filter_upwards [hall, (tendsto_atTop.mp (hf i hi)) b] with N hN hb
  refine hb.trans ?_
  rw [← Finset.prod_erase_mul s (fun j => f j N) hi]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right
      (Finset.one_le_prod₀ fun j hj => hN j (Finset.mem_of_mem_erase hj))
      (zero_le_one.trans (hN i hi))

private theorem pow_normalized_radius (hd : 1 ≤ d) {j N : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N)
    (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) :
    (α N * beta d α μ j N / torusSide d N) ^ ((j - 1) * d + j) =
      (∏ i ∈ Finset.Icc 1 j, torusRate d α μ i N)⁻¹ := by
  have hL : 0 < torusSide d N := torusSide_pos_at hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod := Finset.prod_pos (s := Finset.Icc 1 j)
    (fun i hi => hμ i (Finset.mem_Icc.mp hi).1)
  have hexp : (d + 1) * j = ((j - 1) * d + j) + d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  simp only [torusRate, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, div_pow, mul_pow, beta_nat_pow hj hN hα hμ]
  rw [hexp, pow_add (torusSide d N) ((j - 1) * d + j) d, torusSide_nat_pow hd,
    pow_add (α N) ((j - 1) * d) j]
  field_simp

private theorem tendsto_normalized_radius (hd : 1 ≤ d) (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun N => α N * beta d α μ j N / torusSide d N) atTop (𝓝 0) := by
  let m := (j - 1) * d + j
  have hm : (0 : ℝ) < m := by
    exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hprod : Tendsto (fun N => ∏ i ∈ Finset.Icc 1 j, torusRate d α μ i N) atTop atTop :=
    tendsto_prod_atTop_of_nonempty _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩⟩
      (fun _ hi => tendsto_torusRate hα hμ hinc hfill (Finset.mem_Icc.mp hi).1)
  have hpow : Tendsto (fun N => (α N * beta d α μ j N / torusSide d N) ^ m) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hprod).congr'
      ((eventually_ge_atTop 1).mono fun N hN => (pow_normalized_radius hd hj hN (hα N) (hμ N)).symm)
  have hroot := hpow.rpow_const (p := (m : ℝ)⁻¹) (Or.inr (inv_nonneg.mpr hm.le))
  rw [Real.zero_rpow (inv_ne_zero hm.ne')] at hroot
  refine hroot.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  have hb : 0 < beta d α μ j N := beta_pos_at hN (hα N) (hμ N)
  have hL : 0 < torusSide d N := torusSide_pos_at hN
  have hpos := div_nonneg (mul_nonneg (hα N).le hb.le) hL.le
  change ((α N * beta d α μ j N / torusSide d N) ^ m) ^ (m : ℝ)⁻¹ = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, mul_inv_cancel₀ hm.ne', Real.rpow_one]

private theorem tendsto_later_intensity {l : ℕ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l))
    {i : ℕ} (hi : l + 1 ≤ i) :
    Tendsto (fun N => μ N i * (α N ^ d * beta d α μ l N ^ (d + 1))) atTop atTop := by
  have hfirst : Tendsto (fun N => μ N (l + 1) * (α N ^ d * beta d α μ l N ^ (d + 1)))
      atTop atTop := by
    simpa only [MuchGreater, nucleationThreshold, div_div_eq_mul_div, div_one] using hnext
  obtain ⟨C, hC, hle⟩ := rate_ratio_eventually_le_mul hμ hinc (by omega : 1 ≤ l + 1) hi
  apply tendsto_atTop_of_eventually_le_mul hfirst hC
  filter_upwards [hle, eventually_ge_atTop 1] with N hN hN'
  have hb : 0 < beta d α μ l N := beta_pos_at hN' (hα N) (hμ N)
  have ha := hα N
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_right hN
      (show 0 ≤ α N ^ d * beta d α μ l N ^ (d + 1) by positivity))

private theorem tendsto_early_intensity {l : ℕ} (hl : l ∈ nucleationSet d α μ)
    (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ)
    {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ l) :
    Tendsto (fun N => μ N i * (α N ^ d * beta d α μ l N ^ (d + 1))) atTop (𝓝 0) := by
  have hl' : MuchLess (fun N => μ N l) (nucleationThreshold d α μ l) :=
    (muchLess_nucleationThreshold_iff hα hμ hl.1).2 hl.2
  have hlast : Tendsto (fun N => μ N l * (α N ^ d * beta d α μ l N ^ (d + 1)))
      atTop (𝓝 0) := by
    simpa only [MuchLess, nucleationThreshold, div_div_eq_mul_div, div_one] using hl'
  obtain ⟨C, hC, hle⟩ := rate_ratio_eventually_le_mul hμ hinc hi hil
  refine squeeze_zero' ?_ ?_ (by simpa using hlast.const_mul C)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hb : 0 < beta d α μ l N := beta_pos_at hN (hα N) (hμ N)
    have ha := hα N
    have hm := hμ N i hi
    positivity
  · filter_upwards [hle, eventually_ge_atTop 1] with N hN hN'
    have hb : 0 < beta d α μ l N := beta_pos_at hN' (hα N) (hμ N)
    have ha := hα N
    rw [← mul_assoc C]
    gcongr

private theorem poisson_void {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    poissonPointProcess ν {m | m B = 0} = ENNReal.ofReal (Real.exp (-ν.real B)) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := .of_discrete
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = ({0} : Set ℕ) := by
    ext n
    simp
  change poissonPointProcess ν ((fun m : Measure E => m B) ⁻¹' {0}) = _
  rw [← Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton (0 : ℝ≥0∞)),
    map_apply_eq_poissonMeasure _ hB, Measure.map_apply hcast
      (measurableSet_singleton _), hpre, poissonMeasure_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  rfl

private theorem aemeasurable_mutation_restrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {L c H : ℝ}
    {η : Ω → Measure (SpaceTime d)} (hη : IsMutationProcess P L c η)
    (hν : 0 < (horizonIntensity d L c H).real univ) :
    AEMeasurable (fun ω => (η ω).restrict {p | p.2 ≤ H}) P := by
  by_contra h
  have heq := hη H
  rw [Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero P)] at heq
  let Z : Set (Measure (SpaceTime d)) := {m | m univ = 0}
  have hZ : MeasurableSet Z :=
    (measurableSet_singleton _).preimage (Measure.measurable_coe MeasurableSet.univ)
  have hv := poisson_void (horizonIntensity d L c H) MeasurableSet.univ
  rw [← heq] at hv
  change Measure.dirac _ Z = _ at hv
  rw [Measure.dirac_apply' _ hZ] at hv
  have hlt : ENNReal.ofReal (Real.exp (-(horizonIntensity d L c H).real univ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hν))
  have hp : 0 < ENNReal.ofReal (Real.exp (-(horizonIntensity d L c H).real univ)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  by_cases hz : (Classical.ofNonempty : Measure (SpaceTime d)) ∈ Z
  · rw [indicator_of_mem hz] at hv
    exact (ne_of_gt hlt) hv
  · rw [indicator_of_notMem hz] at hv
    exact (ne_of_gt hp) hv.symm

private theorem horizonIntensity_rect {d : ℕ} {L c H a b : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : b ≤ H) :
    horizonIntensity d L c H (cube d L ×ˢ Ioc a b) =
      ENNReal.ofReal (c * L ^ d * (b - a)) := by
  have htime : Ioc a b ∩ Icc 0 H = Ioc a b :=
    inter_eq_left.mpr fun t ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  rw [horizonIntensity, smul_apply, Measure.prod_prod, cube, Measure.pi_pi,
    Measure.restrict_apply measurableSet_Ioc, htime, Real.volume_Ioc]
  simp only [Measure.restrict_apply_self, Real.volume_Ico, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hL]
  change ENNReal.ofReal c * (ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b - a)) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (pow_nonneg hL _))]

private theorem horizonIntensity_pos {d : ℕ} {L c H : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hH : 0 < H) :
    0 < (horizonIntensity d L c H).real univ := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  calc
    0 < horizonIntensity d L c H (cube d L ×ˢ Ioc 0 H) := by
      rw [horizonIntensity_rect hL.le hc.le le_rfl le_rfl]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    _ ≤ horizonIntensity d L c H univ := measure_mono (subset_univ _)

private theorem mutation_void {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {L c H : ℝ}
    {η : Ω → Measure (SpaceTime d)} (hη : IsMutationProcess P L c η)
    (hν : 0 < (horizonIntensity d L c H).real univ)
    {B : Set (SpaceTime d)} (hB : MeasurableSet B) (hBH : B ⊆ {p | p.2 ≤ H}) :
    P {ω | η ω B = 0} =
      ENNReal.ofReal (Real.exp (-(horizonIntensity d L c H).real B)) := by
  let Z : Set (Measure (SpaceTime d)) := {m | m B = 0}
  have hZ : MeasurableSet Z :=
    (measurableSet_singleton _).preimage (Measure.measurable_coe hB)
  rw [← poisson_void _ hB]
  change _ = poissonPointProcess _ Z
  rw [← hη H, Measure.map_apply_of_aemeasurable (aemeasurable_mutation_restrict hη hν) hZ]
  congr 1
  ext ω
  change η ω B = 0 ↔ (η ω).restrict {p | p.2 ≤ H} B = 0
  rw [Measure.restrict_apply hB, inter_eq_left.mpr hBH]

-- Normalization makes the kernel finite on all inputs and preserves the atoms of finite measures.
private noncomputable def normalizedKernel (E : Type*) [MeasurableSpace E] :
    Kernel (Measure E) E where
  toFun m := (m univ)⁻¹ • m
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hB =>
    (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hB)

private instance normalizedKernel_finite (E : Type*) [MeasurableSpace E] :
    IsFiniteKernel (normalizedKernel E) := by
  refine ⟨1, ENNReal.one_lt_top, fun m => ?_⟩
  change (m univ)⁻¹ * m univ ≤ 1
  exact ENNReal.inv_mul_le_one _

private theorem measurableSet_normalizedAtom {E : Type*} [MeasurableSpace E] [MeasurableEq E] :
    MeasurableSet {p : Measure E × E | 0 < normalizedKernel E p.1 {p.2}} := by
  let κ : Kernel (Measure E × E) E := (normalizedKernel E).comap Prod.fst measurable_fst
  have h : MeasurableSet {p : (Measure E × E) × E | p.1.2 = p.2} :=
    measurableSet_diagonal.preimage (measurable_fst.snd.prodMk measurable_snd)
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) h
  have he (p : Measure E × E) :
      Prod.mk p ⁻¹' {p : (Measure E × E) × E | p.1.2 = p.2} = {p.2} := by
    ext x
    exact eq_comm
  simpa only [he, κ, Kernel.comap_apply] using measurableSet_lt measurable_const hm

private def IsAtomicConfiguration {E : Type*} [MeasurableSpace E] (m : Measure E) : Prop :=
  m univ ≠ ∞ ∧ normalizedKernel E m {p | ¬ 0 < normalizedKernel E m {p}} = 0

private theorem measurableSet_atomicConfiguration {E : Type*} [MeasurableSpace E]
    [MeasurableEq E] : MeasurableSet {m : Measure E | IsAtomicConfiguration m} := by
  have h₁ : MeasurableSet {m : Measure E | m univ ≠ ∞} :=
    ((measurableSet_singleton _).preimage (Measure.measurable_coe MeasurableSet.univ)).compl
  let S : Set (Measure E × E) := {p | ¬ 0 < normalizedKernel E p.1 {p.2}}
  have hS : MeasurableSet S := measurableSet_normalizedAtom.compl
  have h₂ := (measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (Kernel.measurable_kernel_prodMk_left (κ := normalizedKernel E) hS)
  exact h₁.inter h₂

private theorem atomicConfiguration_countingMeasure {E : Type*} [MeasurableSpace E]
    [MeasurableEq E] {n : ℕ} (x : Fin n → E) : IsAtomicConfiguration (countingMeasure x) := by
  have hfin : countingMeasure x univ ≠ ∞ := by
    simp [countingMeasure_apply _ MeasurableSet.univ]
  refine ⟨hfin, ?_⟩
  have hp (i : Fin n) : 0 < normalizedKernel E (countingMeasure x) {x i} := by
    have hs : countingMeasure x {x i} ≠ 0 := by
      rw [countingMeasure_apply _ (measurableSet_singleton _)]
      classical
      have hle := Finset.single_le_sum
        (f := fun j => ({x i} : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (x j))
        (fun _ _ => zero_le) (Finset.mem_univ i)
      exact (zero_lt_one.trans_le (by simpa using hle)).ne'
    change 0 < (countingMeasure x univ)⁻¹ * countingMeasure x {x i}
    exact pos_iff_ne_zero.mpr (mul_ne_zero (by simpa using hfin) hs)
  let S : Set E := {p | ¬ 0 < normalizedKernel E (countingMeasure x) {p}}
  have hS : MeasurableSet S :=
    measurable_prodMk_left (measurableSet_normalizedAtom (E := E)).compl
  change (countingMeasure x univ)⁻¹ * countingMeasure x S = 0
  rw [countingMeasure_apply _ hS]
  simp [S, fun i => (hp i).ne']

private theorem ae_poisson_atomicConfiguration {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (ν : Measure E) [IsFiniteMeasure ν] :
    ∀ᵐ m ∂poissonPointProcess ν, IsAtomicConfiguration m := by
  rw [poissonPointProcess, Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  exact (ae_map_iff (measurable_countingMeasure n).aemeasurable measurableSet_atomicConfiguration).2
    (Eventually.of_forall atomicConfiguration_countingMeasure)

private theorem atomicConfiguration_nonzero {d : ℕ} {m : Measure (SpaceTime d)}
    (hm : IsAtomicConfiguration m) {B : Set (SpaceTime d)} :
    normalizedKernel (SpaceTime d) m B ≠ 0 ↔ (B ∩ atoms m).Nonempty := by
  constructor
  · intro hB
    by_contra h
    apply hB
    refine nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq hm.2)
    intro p hp hmass
    exact h ⟨p, hp, fun he => by simp [normalizedKernel, Kernel.coe_mk, he] at hmass⟩
  · rintro ⟨p, hp, hpatom⟩
    have h : 0 < normalizedKernel (SpaceTime d) m {p} := by
      change 0 < (m univ)⁻¹ * m {p}
      exact pos_iff_ne_zero.mpr (mul_ne_zero (by simpa using hm.1) hpatom)
    exact (h.trans_le (measure_mono (singleton_subset_iff.mpr hp))).ne'

private theorem ae_poisson_has_atom {d : ℕ} (ν : Measure (SpaceTime d)) [IsFiniteMeasure ν]
    (B : Set (SpaceTime d)) :
    ∀ᵐ m ∂poissonPointProcess ν, m B ≠ 0 → (B ∩ atoms m).Nonempty := by
  filter_upwards [ae_poisson_atomicConfiguration ν] with m hm hB
  apply (atomicConfiguration_nonzero hm).mp
  change (m univ)⁻¹ * m B ≠ 0
  exact mul_ne_zero (by simpa using hm.1) hB

private theorem ae_mutation_atoms_unbounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {L c : ℝ}
    {η : Ω → Measure (SpaceTime d)} (hη : IsMutationProcess P L c η)
    (hL : 0 < L) (hc : 0 < c) (a : ℕ) :
    ∀ᵐ ω ∂P, ((cube d L ×ˢ Ioi (a : ℝ)) ∩ atoms (η ω)).Nonempty := by
  let A : Set (SpaceTime d) := cube d L ×ˢ Ioi (a : ℝ)
  let F : Set Ω := {ω | ¬(A ∩ atoms (η ω)).Nonempty}
  have hbound (n : ℕ) :
      P F ≤ ENNReal.ofReal (Real.exp (-(c * L ^ d * ((n : ℝ) + 1)))) := by
    let H := (a : ℝ) + n + 1
    let B := cube d L ×ˢ Ioc (a : ℝ) H
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hH : 0 < H := by dsimp [H]; positivity
    have hab : (a : ℝ) ≤ H := by
      dsimp [H]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcub : MeasurableSet (cube d L) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hB : MeasurableSet B := hcub.prod measurableSet_Ioc
    have hBH : B ⊆ {p | p.2 ≤ H} := fun _ hp => hp.2.2
    have hν := horizonIntensity_pos (d := d) hL hc hH
    have hae := ae_poisson_has_atom (horizonIntensity d L c H) B
    rw [← hη H] at hae
    have hsupport := mem_ae_of_mem_ae_map (aemeasurable_mutation_restrict hη hν) hae
    calc
      P F ≤ P {ω | η ω B = 0} := by
        apply measure_mono_ae
        filter_upwards [hsupport] with ω hω hF
        by_contra hb
        have hmB : (η ω).restrict {p | p.2 ≤ H} B ≠ 0 := by
          rwa [Measure.restrict_apply hB, inter_eq_left.mpr hBH]
        obtain ⟨p, hpB, hp⟩ := hω hmB
        have hp' : p ∈ atoms (η ω) := by
          intro hz
          have hle := (Measure.restrict_le_self (μ := η ω) (s := {q | q.2 ≤ H})) {p}
          exact hp (nonpos_iff_eq_zero.mp (hle.trans_eq hz))
        exact hF ⟨p, ⟨hpB.1, hpB.2.1⟩, hp'⟩
      _ = _ := by
        rw [mutation_void hη hν hB hBH, measureReal_def,
          horizonIntensity_rect hL.le hc.le ha le_rfl, ENNReal.toReal_ofReal (by positivity)]
        congr 3
        dsimp [H]
        ring
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hdiv := hn.const_mul_atTop (mul_pos hc (pow_pos hL d))
  have hz := (ENNReal.continuous_ofReal.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
  rw [ENNReal.ofReal_zero] at hz
  exact ae_iff.mpr (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hz hbound) bot_le)

private theorem volume_cube_pos {d : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < volume (cube d L) := by
  rw [cube, volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hL.le]
  exact ENNReal.ofReal_pos.mpr (pow_pos hL _)

private theorem ae_exists_positive_volume {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) :
    ∀ᵐ ω ∂P, ∀ j, {s : ℝ | 0 < s ∧
      0 < volume (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) j s)}.Nonempty := by
  let L := torusSide d N
  have hL : 0 < L := torusSide_pos_at hN
  have hall (i : ℕ) : ∀ᵐ ω ∂P, ∀ a : ℕ,
      ((cube d L ×ˢ Ioi (a : ℝ)) ∩ atoms (η N (i + 1) ω)).Nonempty :=
    ae_all_iff.mpr fun a => ae_mutation_atoms_unbounded (hM.poisson N (i + 1) (by omega))
      hL (hμ _ (by omega)) a
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  let pts := fun i => atoms (η N i ω)
  have hevent (j : ℕ) : ∃ s : ℝ, 0 < s ∧ typeAtLeast L (α N) pts j s = cube d L := by
    induction j with
    | zero => exact ⟨1, one_pos, rfl⟩
    | succ j ih =>
      obtain ⟨s, hs, hs'⟩ := ih
      obtain ⟨a, ha⟩ := exists_nat_ge s
      obtain ⟨p, hp, hpatom⟩ := hω j a
      have hp' : p.1 ∈ typeAtLeast L (α N) pts j p.2 :=
        typeAtLeast_mono hα.le _ (ha.trans hp.2.le) (hs' ▸ hp.1)
      refine ⟨p.2 + Real.sqrt d * L / (2 * α N), ?_,
        typeAtLeast_eq_cube hL hα hpatom hp' le_rfl⟩
      exact add_pos_of_pos_of_nonneg (hs.trans_le (ha.trans hp.2.le)) (by positivity)
  intro j
  obtain ⟨s, hs, hs'⟩ := hevent j
  exact ⟨s, hs, hs' ▸ volume_cube_pos hL⟩

private theorem ae_waitingTime_mono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) :
    ∀ᵐ ω ∂P, Monotone (fun j => waitingTime α η N j ω) := by
  filter_upwards [ae_exists_positive_volume hM hN hα hμ] with _ hω
  exact monotone_nat_of_le_succ fun j => firstTime_le_firstTime_succ j (hω (j + 1))

private theorem torusDist_le_of_coordinate_le {L r : ℝ} (hr : 0 ≤ r)
    {x y : Fin d → ℝ} (h : ∀ i, |x i - y i| ≤ r) :
    torusDist L x y ≤ Real.sqrt d * r := by
  rw [torusDist_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, r ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (QuotientAddGroup.norm_mk_le_norm
        (S := AddSubgroup.zmultiples L) (m := x i - y i)).trans (h i)
    _ = _ := by
      simp [Finset.sum_const, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

private def centeredCube (L : ℝ) (x : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  univ.pi fun i => Ico (min (x i) (L - r)) (min (x i) (L - r) + r)

private theorem centeredCube_subset {L r : ℝ} {x : Fin d → ℝ} (hx : x ∈ cube d L)
    (hr : r ≤ L) : centeredCube L x r ⊆ cube d L := by
  intro y hy i hi
  have hx' := hx i hi
  have hy' := hy i hi
  exact ⟨(le_min hx'.1 (sub_nonneg.mpr hr)).trans hy'.1,
    hy'.2.trans_le (by linarith [min_le_right (x i) (L - r)])⟩

private theorem torusDist_le_of_mem_centeredCube {L r : ℝ} (hr : 0 ≤ r)
    {x y : Fin d → ℝ} (hx : x ∈ cube d L) (hy : y ∈ centeredCube L x r) :
    torusDist L y x ≤ Real.sqrt d * r := by
  apply torusDist_le_of_coordinate_le hr
  intro i
  have hy' := hy i (mem_univ i)
  have hx' := hx i (mem_univ i)
  have hxlo := min_le_left (x i) (L - r)
  have hxhi : x i ≤ min (x i) (L - r) + r := by
    have h : x i - r ≤ min (x i) (L - r) :=
      le_min (by linarith) (by linarith [hx'.2])
    linarith
  exact abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩

private theorem volume_centeredCube {L r : ℝ} (x : Fin d → ℝ) :
    volume (centeredCube L x r) = ENNReal.ofReal r ^ d := by
  rw [centeredCube, volume_pi_pi]
  simp [Real.volume_Ico]

private theorem horizonIntensity_centeredCube {L c H a b r : ℝ}
    {x : Fin d → ℝ} (hx : x ∈ cube d L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : b ≤ H) :
    horizonIntensity d L c H (centeredCube L x r ×ˢ Ioc a b) =
      ENNReal.ofReal (c * r ^ d * (b - a)) := by
  have htime : Ioc a b ∩ Icc 0 H = Ioc a b :=
    inter_eq_left.mpr fun t ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  rw [horizonIntensity, smul_apply, Measure.prod_prod, centeredCube, Measure.pi_pi,
    Measure.restrict_apply measurableSet_Ioc, htime, Real.volume_Ioc]
  have hspace (i : Fin d) :
      Ico (min (x i) (L - r)) (min (x i) (L - r) + r) ⊆ Ico 0 L := by
    intro y hy
    exact ⟨(le_min (hx i (mem_univ i)).1 (sub_nonneg.mpr hrL)).trans hy.1,
      hy.2.trans_le (by linarith [min_le_right (x i) (L - r)])⟩
  simp only [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr (hspace _),
    Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr]
  change ENNReal.ofReal c * (ENNReal.ofReal (r ^ d) * ENNReal.ofReal (b - a)) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (pow_nonneg hr _))]

private theorem typeAtLeast_restrict_horizon {L a H : ℝ} (m : ℕ → Measure (SpaceTime d))
    (j : ℕ) {t : ℝ} (ht : t ≤ H) :
    typeAtLeast L a (fun i => atoms ((m i).restrict {p | p.2 ≤ H})) j t =
      typeAtLeast L a (fun i => atoms (m i)) j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have hatom (p : SpaceTime d) (hp : p.2 ≤ H) :
        p ∈ atoms ((m (j + 1)).restrict {q | q.2 ≤ H}) ↔ p ∈ atoms (m (j + 1)) := by
      unfold atoms
      change (m (j + 1)).restrict _ {p} ≠ 0 ↔ _
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      have he : {p} ∩ {q : SpaceTime d | q.2 ≤ H} = {p} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr hp)
      rw [he]
      rfl
    ext x
    constructor <;> rintro ⟨hx, p, hp, hpt, hpre, hdist⟩
    · exact ⟨hx, p, (hatom p (hpt.trans ht)).mp hp, hpt, ih (hpt.trans ht) ▸ hpre, hdist⟩
    · exact ⟨hx, p, (hatom p (hpt.trans ht)).mpr hp, hpt, (ih (hpt.trans ht)).symm ▸ hpre, hdist⟩

private theorem firstTime_le_of_occupied {L a : ℝ} {pts : ℕ → Set (SpaceTime d)}
    (hL : 0 < L) (ha : 0 < a) {j : ℕ} {s t : ℝ} (ht : 0 < t) (hst : s < t)
    (h : (typeAtLeast L a pts j s).Nonempty) : firstTime L a pts j ≤ t := by
  obtain ⟨x, hx⟩ := h
  have hxc := typeAtLeast_subset_cube j s hx
  let r := min L (a * (t - s) / (Real.sqrt d + 1))
  have hr : 0 < r := lt_min hL (div_pos (mul_pos ha (sub_pos.mpr hst)) (by positivity))
  have hrL : r ≤ L := min_le_left _ _
  have hsubset : centeredCube L x r ⊆ typeAtLeast L a pts j t := by
    intro y hy
    apply mem_typeAtLeast_of_torusDist_le hx hst.le (centeredCube_subset hxc hrL hy)
    apply (torusDist_le_of_mem_centeredCube hr.le hxc hy).trans
    have h₁ : r * (Real.sqrt d + 1) ≤ a * (t - s) :=
      (le_div_iff₀ (show 0 < Real.sqrt d + 1 by positivity)).mp (min_le_right _ _)
    nlinarith [hr.le]
  unfold firstTime
  have hbdd : BddBelow {u : ℝ | 0 < u ∧ 0 < volume (typeAtLeast L a pts j u)} :=
    ⟨0, fun _ hu => hu.1.le⟩
  refine csInf_le hbdd ⟨ht, ?_⟩
  apply lt_of_lt_of_le _ (measure_mono hsubset)
  rw [volume_centeredCube, ← ENNReal.ofReal_pow hr.le]
  exact ENNReal.ofReal_pos.mpr (pow_pos hr _)

private theorem measurableSet_hasPoint {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {g : X → Measure E} (hg : Measurable g) {S : Set (X × E)} (hS : MeasurableSet S) :
    MeasurableSet {x | normalizedKernel E (g x) (Prod.mk x ⁻¹' S) ≠ 0} := by
  let κ : Kernel X E := (normalizedKernel E).comap g hg
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  exact ((measurableSet_singleton _).preimage h).compl

private theorem measurableSet_cube {L : ℝ} : MeasurableSet (cube d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem continuous_torusDist {X : Type*} [TopologicalSpace X] (L : ℝ)
    {f g : X → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => torusDist L (f x) (g x)) := by
  simp_rw [torusDist_eq]
  refine (continuous_finsetSum _ fun i _ => ?_).sqrt
  have h₁ := (continuous_apply i).comp hf
  have h₂ := (continuous_apply i).comp hg
  exact (((AddCircle.continuous_mk' L).comp (h₁.sub h₂)).norm).pow _

private def occupied (L a : ℝ) (m : ℕ → Measure (SpaceTime d)) : ℕ → SpaceTime d → Prop
  | 0, p => p.1 ∈ cube d L
  | j + 1, p => p.1 ∈ cube d L ∧
      normalizedKernel (SpaceTime d) (m j)
        {q | q.2 ≤ p.2 ∧ occupied L a m j q ∧ torusDist L p.1 q.1 ≤ a * (p.2 - q.2)} ≠ 0

private theorem measurableSet_influence (L a : ℝ) :
    MeasurableSet {p : SpaceTime d × SpaceTime d |
      torusDist L p.1.1 p.2.1 ≤ a * (p.1.2 - p.2.2)} := by
  have hf : Continuous (fun p : SpaceTime d × SpaceTime d => p.1.1) := continuous_fst.fst
  have hg : Continuous (fun p : SpaceTime d × SpaceTime d => p.2.1) := continuous_snd.fst
  have h₁ := continuous_torusDist L hf hg
  have ht₁ : Continuous (fun p : SpaceTime d × SpaceTime d => p.1.2) := continuous_fst.snd
  have ht₂ : Continuous (fun p : SpaceTime d × SpaceTime d => p.2.2) := continuous_snd.snd
  have h₂ := continuous_const (y := a) |>.mul (ht₁.sub ht₂)
  exact (isClosed_le h₁ h₂).measurableSet

private theorem measurableSet_occupied (L a : ℝ) (j : ℕ) :
    MeasurableSet {mp : (ℕ → Measure (SpaceTime d)) × SpaceTime d |
      occupied L a mp.1 j mp.2} := by
  induction j with
  | zero => exact measurableSet_cube.preimage measurable_snd.fst
  | succ j ih =>
    let X := (ℕ → Measure (SpaceTime d)) × SpaceTime d
    let S : Set (X × SpaceTime d) := {pq | pq.2.2 ≤ pq.1.2.2 ∧
      occupied L a pq.1.1 j pq.2 ∧ torusDist L pq.1.2.1 pq.2.1 ≤ a * (pq.1.2.2 - pq.2.2)}
    have h₁ : MeasurableSet {pq : X × SpaceTime d | pq.2.2 ≤ pq.1.2.2} :=
      measurableSet_le measurable_snd.snd measurable_fst.snd.snd
    have h₂ : MeasurableSet {pq : X × SpaceTime d | occupied L a pq.1.1 j pq.2} :=
      ih.preimage (measurable_fst.fst.prodMk measurable_snd)
    have h₃ := (measurableSet_influence (d := d) L a).preimage (measurable_fst.snd.prodMk
      (measurable_snd : Measurable (Prod.snd : X × SpaceTime d → SpaceTime d)))
    exact (measurableSet_cube.preimage measurable_snd.fst).inter
      (measurableSet_hasPoint ((measurable_pi_apply j).comp measurable_fst)
        (S := S) (h₁.inter (h₂.inter h₃)))

private theorem occupied_iff_mem_typeAtLeast {L a : ℝ} {m : ℕ → Measure (SpaceTime d)}
    (hm : ∀ j, IsAtomicConfiguration (m j)) (j : ℕ) (p : SpaceTime d) :
    occupied L a m j p ↔
      p.1 ∈ typeAtLeast L a (fun i => atoms (m (i - 1))) j p.2 := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [occupied, typeAtLeast, atomicConfiguration_nonzero (hm j)]
    simp only [Nat.add_sub_cancel, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨q, ⟨hqt, hq, hpq⟩, hqa⟩
      exact ⟨q, hqa, hqt, (ih q).mp hq, hpq⟩
    · rintro ⟨q, hqa, hqt, hq, hpq⟩
      exact ⟨q, ⟨hqt, (ih q).mpr hq, hpq⟩, hqa⟩

private def occurred (L a t : ℝ) (m : ℕ → Measure (SpaceTime d)) : ℕ → Prop
  | 0 => (cube d L).Nonempty
  | j + 1 => normalizedKernel (SpaceTime d) (m j)
      {q | q.2 ≤ t ∧ occupied L a m j q} ≠ 0

private theorem measurableSet_occurred (L a t : ℝ) (j : ℕ) :
    MeasurableSet {m : ℕ → Measure (SpaceTime d) | occurred L a t m j} := by
  cases j with
  | zero => exact MeasurableSet.const _
  | succ j =>
    have h := measurableSet_le (measurable_snd.snd :
      Measurable (fun p : (ℕ → Measure (SpaceTime d)) × SpaceTime d => p.2.2))
      (measurable_const (a := t))
    exact measurableSet_hasPoint (measurable_pi_apply j)
      (h.inter (measurableSet_occupied L a j))

private theorem occurred_iff_nonempty_typeAtLeast {L a t : ℝ} {m : ℕ → Measure (SpaceTime d)}
    (hm : ∀ j, IsAtomicConfiguration (m j)) (ha : 0 ≤ a) (j : ℕ) :
    occurred L a t m j ↔
      (typeAtLeast L a (fun i => atoms (m (i - 1))) j t).Nonempty := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [occurred, atomicConfiguration_nonzero (hm j)]
    constructor
    · rintro ⟨q, ⟨hqt, hq⟩, hqa⟩
      have hx := (occupied_iff_mem_typeAtLeast hm j q).mp hq
      refine ⟨q.1, typeAtLeast_subset_cube j q.2 hx, q, hqa, hqt, hx, ?_⟩
      simpa [torusDist] using mul_nonneg ha (sub_nonneg.mpr hqt)
    · rintro ⟨p, hp, q, hqa, hqt, hq, hpq⟩
      exact ⟨q, ⟨hqt, (occupied_iff_mem_typeAtLeast hm j q).mpr hq⟩, hqa⟩

private theorem occupied_congr {L a : ℝ} {m m' : ℕ → Measure (SpaceTime d)} {j : ℕ}
    (heq : ∀ i < j, m i = m' i) (p : SpaceTime d) :
    occupied L a m j p ↔ occupied L a m' j p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [occupied, occupied, heq j (Nat.lt_succ_self _)]
    have hset : {q | q.2 ≤ p.2 ∧ occupied L a m j q ∧ torusDist L p.1 q.1 ≤ a * (p.2 - q.2)} =
        {q | q.2 ≤ p.2 ∧ occupied L a m' j q ∧ torusDist L p.1 q.1 ≤ a * (p.2 - q.2)} := by
      ext q
      simp only [mem_ofPred_eq, ih (fun i hi => heq i (by omega)) q]
    rw [hset]

private theorem occurred_congr {L a t : ℝ} {m m' : ℕ → Measure (SpaceTime d)} {j : ℕ}
    (heq : ∀ i < j, m i = m' i) :
    occurred L a t m j ↔ occurred L a t m' j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [occurred, occurred, heq j (Nat.lt_succ_self _)]
    have hset : {q | q.2 ≤ t ∧ occupied L a m j q} =
        {q | q.2 ≤ t ∧ occupied L a m' j q} := by
      ext q
      exact and_congr_right fun _ => occupied_congr (fun i hi => heq i (by omega)) q
    rw [hset]

private theorem typeAtLeast_congr_types {L a : ℝ} {pts pts' : ℕ → Set (SpaceTime d)}
    (heq : ∀ i, 1 ≤ i → pts i = pts' i) (j : ℕ) (t : ℝ) :
    typeAtLeast L a pts j t = typeAtLeast L a pts' j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => simp only [typeAtLeast, heq (j + 1) (by omega), ih]

private theorem occurred_iff_horizon {L a t H : ℝ} {m : ℕ → Measure (SpaceTime d)}
    (hm : ∀ j, IsAtomicConfiguration ((m (j + 1)).restrict {p | p.2 ≤ H}))
    (ha : 0 ≤ a) (ht : t ≤ H) (j : ℕ) :
    occurred L a t (fun j => (m (j + 1)).restrict {p | p.2 ≤ H}) j ↔
      (typeAtLeast L a (fun i => atoms (m i)) j t).Nonempty := by
  rw [occurred_iff_nonempty_typeAtLeast hm ha,
    typeAtLeast_congr_types (pts' := fun i => atoms ((m i).restrict {p | p.2 ≤ H})),
    typeAtLeast_restrict_horizon _ _ ht]
  intro i hi
  rw [Nat.sub_add_cancel hi]

private theorem measurable_restrict_horizon (H : ℝ) :
    Measurable (fun m : Measure (SpaceTime d) => m.restrict {p | p.2 ≤ H}) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter (measurableSet_le measurable_snd measurable_const))

private noncomputable def combineConfiguration (j : ℕ)
    (p : ((Finset.range j) → Measure (SpaceTime d)) × Measure (SpaceTime d))
    (i : ℕ) : Measure (SpaceTime d) :=
  if hi : i ∈ Finset.range j then p.1 ⟨i, hi⟩ else if i = j then p.2 else 0

private theorem measurable_combineConfiguration (j : ℕ) :
    Measurable (combineConfiguration (d := d) j) := by
  refine .of_eval fun i => ?_
  unfold combineConfiguration
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · split
    · exact measurable_snd
    · exact measurable_const

private theorem atomicConfiguration_zero : IsAtomicConfiguration (0 : Measure (SpaceTime d)) := by
  constructor
  · simp
  · change ((0 : ℝ≥0∞)⁻¹ * 0) = 0
    exact mul_zero _

private theorem atomicConfiguration_combine {j : ℕ}
    {p : ((Finset.range j) → Measure (SpaceTime d)) × Measure (SpaceTime d)}
    (h₁ : ∀ i, IsAtomicConfiguration (p.1 i)) (h₂ : IsAtomicConfiguration p.2) :
    ∀ i, IsAtomicConfiguration (combineConfiguration j p i) := by
  intro i
  unfold combineConfiguration
  split
  · exact h₁ _
  · split
    · exact h₂
    · exact atomicConfiguration_zero

/- A site occupied at time `s` can reach the whole local cube by time `s + Δ`.
A point of the next independent process in that cube during `(s + Δ, s + 2 * Δ]`
therefore suffices for the next type to occur. -/
set_option maxHeartbeats 400000 in
-- The conditional bound elaborates nested product measures and their measurable sections.
private theorem measure_occupied_step_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (j : ℕ) {s Δ r H : ℝ} (hs : 0 ≤ s) (hΔ : 0 < Δ)
    (hH : s + 2 * Δ ≤ H) (hr : 0 < r) (hrL : r ≤ torusSide d N)
    (hrdist : Real.sqrt d * r ≤ α N * Δ) :
    P {ω | (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) j s).Nonempty ∧
      ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) (j + 1)
        (s + 2 * Δ)).Nonempty} ≤
      ENNReal.ofReal (Real.exp (-(μ N (j + 1) * r ^ d * Δ))) := by
  let L := torusSide d N
  let a := α N
  let b := s + 2 * Δ
  let R (i : ℕ) (ω : Ω) := (η N (i + 1) ω).restrict {p | p.2 ≤ H}
  let ν := horizonIntensity d L (μ N (j + 1)) H
  let Early := (Finset.range j) → Measure (SpaceTime d)
  let early (ω : Ω) : Early := fun i => R i ω
  let C := ENNReal.ofReal (Real.exp (-(μ N (j + 1) * r ^ d * Δ)))
  have hL : 0 < L := torusSide_pos_at hN
  have hH' : 0 < H := by linarith
  have hc (i : ℕ) : 0 < μ N (i + 1) := hμ _ (by omega)
  have hmeas (i : ℕ) : AEMeasurable (R i) P :=
    aemeasurable_mutation_restrict (hM.poisson N _ (by omega))
      (horizonIntensity_pos hL (hc i) hH')
  have hindep : iIndepFun R P :=
    (hM.indep N).comp (fun _ m => m.restrict {p | p.2 ≤ H})
      (fun _ => measurable_restrict_horizon H)
  have hearly : AEMeasurable early P := .of_eval fun i => hmeas i
  have hind : IndepFun early (R j) P := by
    have hdis : Disjoint (Finset.range j) {j} := Finset.disjoint_singleton_right.mpr (by simp)
    exact (hindep.indepFun_finset₀ _ _ hdis hmeas).comp measurable_id
      (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
  have hlaw : P.map (fun ω => (early ω, R j ω)) = (P.map early).prod (poissonPointProcess ν) := by
    rw [hind.map_prod_eq_prod_map_map hearly (hmeas j), hM.poisson N (j + 1) (by omega) H]
  let D : Set (Early × Measure (SpaceTime d)) :=
    {p | occurred L a s (combineConfiguration j p) j ∧
      ¬ occurred L a b (combineConfiguration j p) (j + 1)}
  have hD : MeasurableSet D :=
    ((measurableSet_occurred L a s j).preimage (measurable_combineConfiguration j)).inter
      ((measurableSet_occurred L a b (j + 1)).preimage (measurable_combineConfiguration j)).compl
  have hatomic : ∀ᵐ ω ∂P, ∀ i, IsAtomicConfiguration (R i ω) := by
    refine ae_all_iff.mpr fun i => ?_
    apply (ae_map_iff (hmeas i) measurableSet_atomicConfiguration).mp
    change ∀ᵐ m ∂P.map (fun ω => (η N (i + 1) ω).restrict {p | p.2 ≤ H}),
      IsAtomicConfiguration m
    rw [hM.poisson N (i + 1) (by omega) H]
    exact ae_poisson_atomicConfiguration _
  have hearlyAtomic : ∀ᵐ p ∂P.map early, ∀ i, IsAtomicConfiguration (p i) := by
    refine ae_all_iff.mpr fun i => ?_
    have hm : MeasurableSet {p : Early | IsAtomicConfiguration (p i)} :=
      measurableSet_atomicConfiguration.preimage (measurable_pi_apply i)
    exact (ae_map_iff hearly hm).mpr (hatomic.mono fun ω hω => hω i)
  have hmeasure : (P.map early).prod (poissonPointProcess ν) D ≤ C := by
    rw [Measure.prod_apply hD]
    calc
      _ ≤ ∫⁻ p, C ∂P.map early := by
        apply lintegral_mono_ae
        filter_upwards [hearlyAtomic] with p hp
        by_cases hocc : occurred L a s (combineConfiguration j (p, 0)) j
        · obtain ⟨x, hx⟩ := (occurred_iff_nonempty_typeAtLeast
            (atomicConfiguration_combine hp atomicConfiguration_zero) hα.le j).mp hocc
          have hxc := typeAtLeast_subset_cube j s hx
          let B := centeredCube L x r ×ˢ Ioc (s + Δ) b
          have hB : MeasurableSet B :=
            (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod measurableSet_Ioc
          calc
            poissonPointProcess ν (Prod.mk p ⁻¹' D) ≤ poissonPointProcess ν {q | q B = 0} := by
              apply measure_mono_ae
              filter_upwards [ae_poisson_has_atom ν B, ae_poisson_atomicConfiguration ν]
                with q hq hq' hDq
              by_contra hqB
              obtain ⟨z, hzB, hza⟩ := hq hqB
              have ha' := atomicConfiguration_combine (p := (p, q)) hp hq'
              have hx' : x ∈ typeAtLeast L a
                  (fun i => atoms (combineConfiguration j (p, q) (i - 1))) j s := by
                have hocc' := (occupied_iff_mem_typeAtLeast
                  (atomicConfiguration_combine hp atomicConfiguration_zero) j (x, s)).mpr hx
                have heq (i : ℕ) (hi : i < j) :
                    combineConfiguration j (p, 0) i = combineConfiguration j (p, q) i := by
                  simp [combineConfiguration, hi]
                exact (occupied_iff_mem_typeAtLeast ha' j (x, s)).mp
                  ((occupied_congr heq (x, s)).mp hocc')
              have hzprev : z.1 ∈ typeAtLeast L a
                  (fun i => atoms (combineConfiguration j (p, q) (i - 1))) j z.2 := by
                refine mem_typeAtLeast_of_torusDist_le hx' (by linarith [hzB.2.1])
                  (centeredCube_subset hxc hrL hzB.1) ?_
                exact (torusDist_le_of_mem_centeredCube hr.le hxc hzB.1).trans
                  (hrdist.trans (mul_le_mul_of_nonneg_left (by linarith [hzB.2.1]) hα.le))
              have hza' : z ∈ atoms (combineConfiguration j (p, q) j) := by
                simpa [combineConfiguration] using hza
              have hnew : occurred L a b (combineConfiguration j (p, q)) (j + 1) := by
                rw [occurred, atomicConfiguration_nonzero (ha' j)]
                exact ⟨z, ⟨hzB.2.2, (occupied_iff_mem_typeAtLeast ha' j z).mpr hzprev⟩, hza'⟩
              exact hDq.2 hnew
            _ = C := by
              have hΔ' : b - (s + Δ) = Δ := by dsimp [b]; ring
              rw [poisson_void _ hB, measureReal_def,
                horizonIntensity_centeredCube hxc hr.le hrL (hc j).le (by linarith) hH,
                hΔ', ENNReal.toReal_ofReal
                  (mul_nonneg (mul_nonneg (hc j).le (pow_nonneg hr.le _)) hΔ.le)]
        · have he : Prod.mk p ⁻¹' D = ∅ := by
            ext q
            refine iff_false_intro fun hq => hocc ?_
            exact (occurred_congr (fun i hi => by simp [combineConfiguration, hi])).mp hq.1
          rw [he, measure_empty]
          exact zero_le
      _ = C := by rw [lintegral_const, measure_univ, mul_one]
  have hA : {ω | (typeAtLeast L a (fun i => atoms (η N i ω)) j s).Nonempty ∧
      ¬ (typeAtLeast L a (fun i => atoms (η N i ω)) (j + 1) b).Nonempty} =ᵐ[P]
      (fun ω => (early ω, R j ω)) ⁻¹' D := by
    filter_upwards [hatomic] with ω hω
    have hcfg (i : ℕ) (hi : i < j + 1) : combineConfiguration j (early ω, R j ω) i = R i ω := by
      by_cases hij : i < j
      · simp [combineConfiguration, hij, early]
      · have he : i = j := by omega
        subst i
        simp [combineConfiguration]
    change (typeAtLeast L a (fun i => atoms (η N i ω)) j s).Nonempty ∧
      ¬ (typeAtLeast L a (fun i => atoms (η N i ω)) (j + 1) b).Nonempty ↔
      occurred L a s (combineConfiguration j (early ω, R j ω)) j ∧
      ¬ occurred L a b (combineConfiguration j (early ω, R j ω)) (j + 1)
    have hpre : occurred L a s (R · ω) j ↔
        (typeAtLeast L a (fun i => atoms (η N i ω)) j s).Nonempty :=
      occurred_iff_horizon (L := L) (a := a) (t := s) (H := H) (m := fun i => η N i ω)
        hω hα.le (by linarith) j
    have hpost : occurred L a b (R · ω) (j + 1) ↔
        (typeAtLeast L a (fun i => atoms (η N i ω)) (j + 1) b).Nonempty :=
      occurred_iff_horizon (L := L) (a := a) (t := b) (H := H) (m := fun i => η N i ω)
        hω hα.le hH _
    exact and_congr ((occurred_congr (fun i hi => hcfg i (by omega))).trans hpre).symm
      (not_congr ((occurred_congr hcfg).trans hpost).symm)
  rw [measure_congr hA, ← Measure.map_apply_of_aemeasurable (hearly.prodMk (hmeas j)) hD, hlaw]
  exact hmeasure

private theorem measure_occupied_gap_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (l p : ℕ) {s Δ r : ℝ} (hs : 0 ≤ s) (hΔ : 0 < Δ)
    (hr : 0 < r) (hrL : r ≤ torusSide d N) (hdist : Real.sqrt d * r ≤ α N * Δ) :
    P {ω | (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) l s).Nonempty ∧
      ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) (l + p)
        (s + 2 * (p : ℝ) * Δ)).Nonempty} ≤
      ∑ i ∈ Finset.range p, ENNReal.ofReal (Real.exp (-(μ N (l + i + 1) * r ^ d * Δ))) := by
  let C (i : ℕ) := ENNReal.ofReal (Real.exp (-(μ N (l + i + 1) * r ^ d * Δ)))
  let A (j : ℕ) := {ω | (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω))
    (l + j) (s + 2 * (j : ℝ) * Δ)).Nonempty}
  have hA0 : A 0 = {ω | (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω))
      l s).Nonempty} := by simp [A]
  change P ({ω | (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω))
      l s).Nonempty} \ A p) ≤ ∑ i ∈ Finset.range p, C i
  rw [← hA0]
  induction p with
  | zero => simp
  | succ p ih =>
    have htime : s + 2 * ((p + 1 : ℕ) : ℝ) * Δ = s + 2 * (p : ℝ) * Δ + 2 * Δ := by
      push_cast
      ring
    have hstep : P (A p \ A (p + 1)) ≤ C p := by
      change P {ω | ω ∈ A p ∧ ω ∉ A (p + 1)} ≤ C p
      simpa only [A, C, mem_ofPred_eq, htime, ← Nat.add_assoc] using
        measure_occupied_step_le hM hN hα hμ (l + p)
          (s := s + 2 * (p : ℝ) * Δ) (H := s + 2 * (p : ℝ) * Δ + 2 * Δ)
          (add_nonneg hs (by positivity)) hΔ le_rfl hr hrL hdist
    rw [Finset.sum_range_succ]
    calc
      P (A 0 \ A (p + 1)) ≤ P ((A 0 \ A p) ∪ (A p \ A (p + 1))) := by
        apply measure_mono
        intro ω hω
        by_cases hp : ω ∈ A p
        · exact Or.inr ⟨hp, hω.2⟩
        · exact Or.inl ⟨hω.1, hp⟩
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add ih hstep)

private theorem tendsto_mixed_delay {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) (hd : 1 ≤ d) (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) {l k : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    Tendsto (fun N => P.real {ω | waitingTime α η N l ω ≤ beta d α μ l N * s ∧
      beta d α μ l N * t < waitingTime α η N k ω}) atTop (𝓝 0) := by
  let p := k - l
  have hp : l + p = k := Nat.add_sub_of_le hlk
  let δ := (t - s) / (2 * ((p : ℝ) + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hst) (by positivity)
  let B := beta d α μ l
  let T (N : ℕ) := B N * (s + δ)
  let Δ (N : ℕ) := B N * δ
  let r (N : ℕ) := α N * Δ N / (Real.sqrt d + 1)
  let D (N : ℕ) := {ω | waitingTime α η N l ω ≤ B N * s ∧ B N * t < waitingTime α η N k ω}
  have hρ : Tendsto (fun N => r N / torusSide d N) atTop (𝓝 0) := by
    have h := (tendsto_normalized_radius hd hα hμ hinc hfill hl).mul_const (δ / (Real.sqrt d + 1))
    rw [zero_mul] at h
    refine h.congr fun N => ?_
    dsimp [B, Δ, r]
    ring
  have hbound : ∀ᶠ N in atTop, P (D N) ≤
      ∑ i ∈ Finset.range p, ENNReal.ofReal (Real.exp (-(μ N (l + i + 1) * r N ^ d * Δ N))) := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hρ).2 1 zero_lt_one] with N hN hR
    have hb : 0 < B N := beta_pos_at hN (hα N) (hμ N)
    have hL : 0 < torusSide d N := torusSide_pos_at hN
    have hΔ : 0 < Δ N := mul_pos hb hδ
    have hT : 0 < T N := mul_pos hb (add_pos hs hδ)
    have hr : 0 < r N := div_pos (mul_pos (hα N) hΔ) (by positivity)
    have hrL : r N ≤ torusSide d N := by
      have hle := (div_le_iff₀ hL).mp hR.le
      simpa only [one_mul] using hle
    have hdist : Real.sqrt d * r N ≤ α N * Δ N := by
      have hprod : r N * (Real.sqrt d + 1) = α N * Δ N :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [hr.le]
    have hstart : B N * s < T N := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hδ) hb
    have hend : T N + 2 * (p : ℝ) * Δ N < B N * t := by
      have he : δ * (2 * ((p : ℝ) + 1)) = t - s := div_mul_cancel₀ _ (by positivity)
      dsimp [T, Δ]
      nlinarith [mul_pos hb hδ, congrArg (fun x : ℝ => B N * x) he]
    let occ (ω : Ω) (j : ℕ) (u : ℝ) :=
      typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) j u
    calc
      P (D N) ≤ P {ω | (occ ω l (T N)).Nonempty ∧
          ¬ (occ ω (l + p) (T N + 2 * (p : ℝ) * Δ N)).Nonempty} := by
        apply measure_mono_ae
        filter_upwards [ae_exists_positive_volume hM hN (hα N) (hμ N)] with ω hω hw
        have hlt : firstTime (torusSide d N) (α N) (fun i => atoms (η N i ω)) l < T N :=
          hw.1.trans_lt hstart
        obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (hω l) hlt
        have hu' : 0 < volume (occ ω l u) := hu.2
        refine ⟨(nonempty_of_measure_ne_zero hu'.ne').mono (typeAtLeast_mono (hα N).le _ hut.le),
          fun hk => ?_⟩
        have hle := firstTime_le_of_occupied hL (hα N) (mul_pos hb (hs.trans hst)) hend hk
        exact hw.2.not_ge (by rwa [hp] at hle)
      _ ≤ _ := measure_occupied_gap_le hM hN (hα N) (hμ N) l p hT.le hΔ hr hrL hdist
  have hterm (i : ℕ) : Tendsto (fun N =>
      ENNReal.ofReal (Real.exp (-(μ N (l + i + 1) * r N ^ d * Δ N)))) atTop (𝓝 0) := by
    let C := δ ^ (d + 1) / (Real.sqrt d + 1) ^ d
    have hC : 0 < C := by dsimp [C]; positivity
    have hh := (tendsto_later_intensity hα hμ hinc hnext (show l + 1 ≤ l + i + 1 by omega))
      |>.const_mul_atTop hC
    have hdiv : Tendsto (fun N => μ N (l + i + 1) * r N ^ d * Δ N) atTop atTop := by
      refine hh.congr fun N => ?_
      change C * (μ N (l + i + 1) * (α N ^ d * B N ^ (d + 1))) =
        μ N (l + i + 1) * (α N * (B N * δ) / (Real.sqrt d + 1)) ^ d * (B N * δ)
      simp only [C, div_pow, mul_pow, pow_succ δ, pow_succ (B N)]
      ring
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
  have hsum : Tendsto (fun N =>
      ∑ i ∈ Finset.range p, ENNReal.ofReal (Real.exp (-(μ N (l + i + 1) * r N ^ d * Δ N))))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s := Finset.range p)
      (fun i _ => hterm i)
  have hlim : Tendsto (fun N => P (D N)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le zero_le, ?_⟩
    intro b hb
    filter_upwards [hbound, (tendsto_order.mp hsum).2 b hb] with N hn hn'
    exact hn.trans_lt hn'
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

private theorem continuous_nucleationLimit (d l : ℕ) : Continuous (nucleationLimit d l) := by
  unfold nucleationLimit
  fun_prop

/-- A vanishing probability of a delay transfers the type-`l` tail limit to type `k`. -/
private theorem tendsto_waitingTime_mixed_of_nucleation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hd : 1 ≤ d) (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l))
    (hearly : ∀ s : ℝ, 0 < s →
      Tendsto (fun N => P.real {ω | beta d α μ l N * s < waitingTime α η N l ω}) atTop
        (𝓝 (nucleationLimit d l s)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ l N * t < waitingTime α η N k ω}) atTop
      (𝓝 (nucleationLimit d l t)) := by
  let tail (j : ℕ) (s : ℝ) (N : ℕ) :=
    {ω | beta d α μ l N * s < waitingTime α η N j ω}
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp (hearly t ht)).1 a ha] with N hN haN
    have hle : P (tail l t N) ≤ P (tail k t N) := by
      apply measure_mono_ae
      filter_upwards [ae_waitingTime_mono hM hN (hα N) (hμ N)] with ω hω he
      exact he.trans_le (hω hlk)
    exact haN.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hle)
  · have hlt : {s | nucleationLimit d l s < b} ∈ 𝓝[<] t :=
      ((continuous_nucleationLimit d l).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Iio_mem_nhds hb)
    have hnear : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
    obtain ⟨s, hs, hsb⟩ := (hnear.and hlt).exists
    let delay (N : ℕ) := {ω | waitingTime α η N l ω ≤ beta d α μ l N * s ∧
        beta d α μ l N * t < waitingTime α η N k ω}
    have hlim : Tendsto (fun N => P.real (tail l s N) + P.real (delay N)) atTop
        (𝓝 (nucleationLimit d l s)) := by
      simpa only [add_zero] using (hearly s hs.1).add
        (tendsto_mixed_delay hM hd hα hμ hinc hfill hl hlk hnext hs.1 hs.2)
    filter_upwards [(tendsto_order.mp hlim).2 b hsb] with N hN
    apply lt_of_le_of_lt _ hN
    calc
      P.real (tail k t N) ≤ P.real (tail l s N ∪ delay N) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_cases he : ω ∈ tail l s N
        · exact Or.inl he
        · exact Or.inr ⟨le_of_not_gt he, hω⟩
      _ ≤ P.real (tail l s N) + P.real (delay N) := measureReal_union_le _ _


open scoped NNReal Nat

/-! ### Volumes of torus balls -/

private noncomputable def torusNorm (L : ℝ) (z : Fin d → AddCircle L) : ℝ :=
  √(∑ i, ‖z i‖ ^ 2)

private theorem continuous_torusNorm (L : ℝ) : Continuous (torusNorm (d := d) L) := by
  unfold torusNorm
  fun_prop

private theorem measurePreserving_shift {L : ℝ} [Fact (0 < L)] (c : ℝ) :
    MeasurePreserving (fun x : ℝ => ((x - c : ℝ) : AddCircle L))
      (volume.restrict (Ico 0 L)) volume := by
  have h1 : MeasurePreserving (fun x : ℝ => x - c) (volume.restrict (Ioc 0 L))
      (volume.restrict (Ioc (-c) (-c + L))) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) c).restrict_preimage
      (measurableSet_Ioc (a := -c) (b := -c + L))
    have he : (fun x : ℝ => x - c) ⁻¹' Ioc (-c) (-c + L) = Ioc 0 L := by
      ext x
      simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rwa [he] at h
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk L (-c)).comp h1

private theorem measurePreserving_torusShift {L : ℝ} [Fact (0 < L)] (y : Fin d → ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => ((x i - y i : ℝ) : AddCircle L))
      (volume.restrict (cube d L)) volume := by
  have h := measurePreserving_pi (fun _ : Fin d => volume.restrict (Ico (0 : ℝ) L))
    (fun _ : Fin d => (volume : Measure (AddCircle L)))
    (fun i => measurePreserving_shift (y i))
  rwa [cube, volume_pi, Measure.restrict_pi_pi, volume_pi]

private theorem measurePreserving_torusBox {L : ℝ} [Fact (0 < L)] :
    MeasurePreserving (fun w : Fin d → ℝ => fun i => ((w i : ℝ) : AddCircle L))
      (volume.restrict (univ.pi fun _ => Ioc (-(L / 2)) (-(L / 2) + L))) volume := by
  have h := measurePreserving_pi (fun _ : Fin d => volume.restrict (Ioc (-(L / 2)) (-(L / 2) + L)))
    (fun _ : Fin d => (volume : Measure (AddCircle L)))
    (fun _ => AddCircle.measurePreserving_mk L (-(L / 2)))
  rwa [volume_pi, Measure.restrict_pi_pi, volume_pi]

private theorem measurableSet_torusNorm_le (L ρ : ℝ) :
    MeasurableSet {z : Fin d → AddCircle L | torusNorm L z ≤ ρ} :=
  (isClosed_le (continuous_torusNorm L) continuous_const).measurableSet

/-- The torus ball around `y` has the same volume as the ball around the origin of the torus. -/
private theorem volume_torusBall_eq {L : ℝ} [Fact (0 < L)] (y : Fin d → ℝ) (ρ : ℝ) :
    volume {x | x ∈ cube d L ∧ torusDist L x y ≤ ρ} =
      volume {z : Fin d → AddCircle L | torusNorm L z ≤ ρ} := by
  rw [← (measurePreserving_torusShift y).measure_preimage
    (measurableSet_torusNorm_le L ρ).nullMeasurableSet, Measure.restrict_apply' measurableSet_cube]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, torusDist_eq, torusNorm]
  exact and_comm

private theorem euclidean_ball_eq (ρ : ℝ) :
    {w : Fin d → ℝ | √(∑ i, w i ^ 2) ≤ ρ} =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        Metric.closedBall 0 ρ := by
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs]

private theorem volume_euclidean_ball {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {w : Fin d → ℝ | √(∑ i, w i ^ 2) ≤ ρ} =
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * ρ ^ d) := by
  rw [euclidean_ball_eq, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    Measure.addHaar_closedBall _ _ hρ, finrank_euclideanSpace_fin,
    EuclideanLaplacian.unitBallVolume, ← ofReal_measureReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]


private theorem volume_torusNormBall {L : ℝ} [hL : Fact (0 < L)] (ρ : ℝ) :
    volume {z : Fin d → AddCircle L | torusNorm L z ≤ ρ} =
      volume {w : Fin d → ℝ | w ∈ univ.pi (fun _ => Ioc (-(L / 2)) (-(L / 2) + L)) ∧
        √(∑ i, w i ^ 2) ≤ ρ} := by
  rw [← (measurePreserving_torusBox (d := d)).measure_preimage
    (measurableSet_torusNorm_le L ρ).nullMeasurableSet,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  congr 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, torusNorm]
  rw [and_comm]
  refine and_congr_right fun hw => ?_
  have he : ∀ i, ‖((w i : ℝ) : AddCircle L)‖ ^ 2 = w i ^ 2 := fun i => by
    have hwi := hw i (mem_univ i)
    rw [(AddCircle.norm_coe_eq_abs_iff L hL.out.ne').2, sq_abs]
    rw [abs_of_pos hL.out, abs_le]
    constructor <;> linarith [hwi.1, hwi.2]
  simp only [he]

private theorem abs_le_sqrt_sum_sq (w : Fin d → ℝ) (i : Fin d) : |w i| ≤ √(∑ j, w j ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg (w j))
    (Finset.mem_univ i))

/-- A torus ball of radius `ρ` has volume at most `γ_d ρ^d`. -/
private theorem volume_torusBall_le {L : ℝ} (hL : 0 < L) (y : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {x | x ∈ cube d L ∧ torusDist L x y ≤ ρ} ≤
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * ρ ^ d) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [volume_torusBall_eq, volume_torusNormBall, ← volume_euclidean_ball hρ]
  exact measure_mono fun w hw => hw.2

/-- A torus ball of radius `ρ < L / 2` has volume exactly `γ_d ρ^d`. -/
private theorem volume_torusBall_eq_of_lt {L : ℝ} (hL : 0 < L) (y : Fin d → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρL : ρ < L / 2) :
    volume {x | x ∈ cube d L ∧ torusDist L x y ≤ ρ} =
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * ρ ^ d) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [volume_torusBall_eq, volume_torusNormBall, ← volume_euclidean_ball hρ]
  congr 1
  ext w
  refine ⟨fun hw => hw.2, fun hw => ⟨fun i _ => ?_, hw⟩⟩
  have h := (abs_le_sqrt_sum_sq w i).trans (show √(∑ j, w j ^ 2) ≤ ρ from hw)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-! ### Poisson point processes on counting measures -/

section PoissonTools

variable {E : Type*} [MeasurableSpace E]

private theorem ae_poisson_of_counting (ν : Measure E) [IsFiniteMeasure ν]
    {p : Measure E → Prop} (hp : MeasurableSet {m | p m})
    (h : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), p (countingMeasure x)) :
    ∀ᵐ m ∂poissonPointProcess ν, p m := by
  rw [poissonPointProcess, Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  exact (ae_map_iff (measurable_countingMeasure n).aemeasurable hp).2 (h n)

private theorem countingMeasure_univ_ne_top {n : ℕ} (x : Fin n → E) :
    countingMeasure x univ ≠ ∞ := by
  simp [countingMeasure_apply _ MeasurableSet.univ]

private theorem ae_poisson_finite (ν : Measure E) [IsFiniteMeasure ν] :
    ∀ᵐ m ∂poissonPointProcess ν, m univ ≠ ∞ :=
  ae_poisson_of_counting ν
    ((measurableSet_singleton _).preimage (Measure.measurable_coe MeasurableSet.univ)).compl
    fun _ => Eventually.of_forall fun x => countingMeasure_univ_ne_top x

/-- A measurable surrogate for `∫⁻ f dm`, equal to it for finite `m`. -/
private noncomputable def nlint (m : Measure E) (f : E → ℝ≥0∞) : ℝ≥0∞ :=
  m univ * ∫⁻ x, f x ∂(normalizedKernel E m)

private theorem nlint_eq {m : Measure E} (hm : m univ ≠ ∞) (f : E → ℝ≥0∞) :
    nlint m f = ∫⁻ x, f x ∂m := by
  unfold nlint
  change m univ * ∫⁻ x, f x ∂((m univ)⁻¹ • m) = _
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases h0 : m univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h0]
    simp
  · rw [ENNReal.mul_inv_cancel h0 hm, one_mul]

private theorem measurable_nlint {X : Type*} [MeasurableSpace X] {g : X → Measure E}
    (hg : Measurable g) {f : X → E → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun x => nlint (g x) (f x) := by
  unfold nlint
  have h1 : Measurable fun x => g x univ := (Measure.measurable_coe MeasurableSet.univ).comp hg
  let κ : Kernel X E := (normalizedKernel E).comap g hg
  have h2 : Measurable fun x => ∫⁻ y, f x y ∂κ x :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) (f := Function.uncurry f) hf
  exact h1.mul h2

/-- **Laplace functional, lower bound.** `E exp(-∫ f dm) ≥ exp(-∫ f dν)`. -/
private theorem poisson_laplace_ge (ν : Measure E) [IsFiniteMeasure ν] {f : E → ℝ≥0}
    (hf : Measurable f) (hfi : ∫⁻ x, (f x : ℝ≥0∞) ∂ν ≠ ∞) :
    ENNReal.ofReal (Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂ν).toReal)) ≤
      ∫⁻ m, ENNReal.ofReal (Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal))
        ∂poissonPointProcess ν := by
  have hfE : Measurable fun x => (f x : ℝ≥0∞) := hf.coe_nnreal_ennreal
  have hgm : Measurable fun m : Measure E => Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal) :=
    Real.measurable_exp.comp ((Measure.measurable_lintegral hfE).ennreal_toReal.neg)
  have hint : Integrable (fun m : Measure E => Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal))
      (poissonPointProcess ν) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)
  have hfint : Integrable (fun x => (f x : ℝ)) ν := by
    refine ⟨hf.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, eNorm] using hfi.lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg ν hf]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  apply neg_le_neg
  have hle : ∫ x, (1 - Real.exp (-(f x : ℝ))) ∂ν ≤ ∫ x, (f x : ℝ) ∂ν := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) hfint
      (Eventually.of_forall fun x => ?_)
    · simp only [Pi.zero_apply, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
      exact (f x).2
    · have := Real.add_one_le_exp (-(f x : ℝ))
      simp only
      linarith
  refine hle.trans_eq ?_
  rw [lintegral_coe_eq_integral f hfint, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => (f x).2

/-- **Laplace functional, upper bound.** If `f ≤ δ ≤ 1`, then
`E exp(-∫ f dm) ≤ exp(-(1 - δ) ∫ f dν)`. -/
private theorem poisson_laplace_le (ν : Measure E) [IsFiniteMeasure ν] {f : E → ℝ≥0}
    (hf : Measurable f) (hfi : ∫⁻ x, (f x : ℝ≥0∞) ∂ν ≠ ∞) {δ : ℝ} (hδ : δ ≤ 1)
    (hfδ : ∀ x, (f x : ℝ) ≤ δ) :
    ∫⁻ m, ENNReal.ofReal (Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal))
        ∂poissonPointProcess ν ≤
      ENNReal.ofReal (Real.exp (-((1 - δ) * (∫⁻ x, (f x : ℝ≥0∞) ∂ν).toReal))) := by
  have hfE : Measurable fun x => (f x : ℝ≥0∞) := hf.coe_nnreal_ennreal
  have hgm : Measurable fun m : Measure E => Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal) :=
    Real.measurable_exp.comp ((Measure.measurable_lintegral hfE).ennreal_toReal.neg)
  have hint : Integrable (fun m : Measure E => Real.exp (-(∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal))
      (poissonPointProcess ν) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)
  have hfint : Integrable (fun x => (f x : ℝ)) ν := by
    refine ⟨hf.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, eNorm] using hfi.lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg ν hf]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  apply neg_le_neg
  have hI : 0 ≤ ∫ x, (f x : ℝ) ∂ν := integral_nonneg fun x => (f x).2
  rw [lintegral_coe_eq_integral f hfint, ENNReal.toReal_ofReal hI, ← integral_const_mul]
  have hint2 : Integrable (fun x => 1 - Real.exp (-(f x : ℝ))) ν := by
    refine Integrable.of_bound ((measurable_const.sub
      (Real.measurable_exp.comp hf.coe_nnreal_real.neg))).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    have h1 : 0 ≤ 1 - Real.exp (-(f x : ℝ)) := by
      simp only [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
      exact (f x).2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    linarith [Real.exp_pos (-(f x : ℝ))]
  refine integral_mono (hfint.const_mul _) hint2 fun x => ?_
  have h0 : (0 : ℝ) ≤ f x := (f x).2
  have hx1 : |(-(f x : ℝ))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg h0]
    exact (hfδ x).trans hδ
  have hb := Real.abs_exp_sub_one_sub_id_le hx1
  rw [abs_le] at hb
  have : (f x : ℝ) * f x ≤ δ * f x := mul_le_mul_of_nonneg_right (hfδ x) h0
  nlinarith [hb.2]

/-- **Second factorial moment** via the Mecke equation. For bounded measurable `h`, the expected
sum of `h(p, q)` over ordered pairs of distinct points is `∫∫ h dν dν`. -/
private theorem poisson_pair_lintegral (ν : Measure E) [IsFiniteMeasure ν]
    {h : E → E → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hhC : ∀ p q, h p q ≤ C) :
    ∫⁻ m, nlint m (fun p => nlint m (h p) - h p p) ∂poissonPointProcess ν =
      ∫⁻ p, ∫⁻ q, h p q ∂ν ∂ν := by
  have hhp (p : E) : Measurable (h p) := hh.comp (measurable_const.prodMk measurable_id)
  let g : E → Measure E → ℝ≥0∞ := fun p m => nlint m (h p) - h p p
  have hg : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun x : E × Measure E => nlint x.2 (h x.1) :=
      measurable_nlint measurable_snd (f := fun x => h x.1)
        (hh.comp (measurable_fst.fst.prodMk measurable_snd))
    have h2 : Measurable fun x : E × Measure E => h x.1 x.1 :=
      hh.comp (measurable_fst.prodMk measurable_fst)
    exact h1.sub h2
  calc
    ∫⁻ m, nlint m (fun p => g p m) ∂poissonPointProcess ν =
        ∫⁻ m, ∫⁻ p, g p m ∂m ∂poissonPointProcess ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_poisson_finite ν] with m hm
      exact nlint_eq hm _
    _ = ∫⁻ p, ∫⁻ m, g p (m + Measure.dirac p) ∂poissonPointProcess ν ∂ν :=
      lintegral_lintegral_mecke ν hg
    _ = ∫⁻ p, ∫⁻ m, ∫⁻ q, h p q ∂m ∂poissonPointProcess ν ∂ν := by
      refine lintegral_congr fun p => lintegral_congr_ae ?_
      filter_upwards [ae_poisson_finite ν] with m hm
      have hfin : (m + Measure.dirac p) univ ≠ ∞ := by
        simp only [add_apply, measure_univ]
        exact ENNReal.add_ne_top.2 ⟨hm, ENNReal.one_ne_top⟩
      simp only [g]
      rw [nlint_eq hfin, lintegral_add_measure, lintegral_dirac' _ (hhp p)]
      exact ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top hC (hhC p p))
    _ = ∫⁻ p, ∫⁻ q, h p q ∂ν ∂ν :=
      lintegral_congr fun p => lintegral_lintegral ν (hhp p)

private theorem nlint_countingMeasure {n : ℕ} (x : Fin n → E) {f : E → ℝ≥0∞}
    (hf : Measurable f) : nlint (countingMeasure x) f = ∑ i, f (x i) := by
  rw [nlint_eq (countingMeasure_univ_ne_top x), lintegral_countingMeasure _ hf]

end PoissonTools

/-! ### Bonferroni's inequality -/

private theorem bonferroni {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι : Type*}
    [DecidableEq ι] (I : Finset ι) (B : ι → Set X) (hB : ∀ i, MeasurableSet (B i)) :
    ∑ i ∈ I, ν (B i) ≤ ν (⋃ i ∈ I, B i) + ∑ i ∈ I, ∑ j ∈ I.erase i, ν (B i ∩ B j) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hU : MeasurableSet (⋃ i ∈ I, B i) := Finset.measurableSet_biUnion I fun i _ => hB i
    have hunion := measure_union_add_inter (B a) hU (μ := ν)
    have hinter : ν (B a ∩ ⋃ i ∈ I, B i) ≤ ∑ j ∈ I, ν (B a ∩ B j) := by
      rw [inter_iUnion₂]
      exact measure_biUnion_finset_le I _
    have hpairs : ∑ i ∈ insert a I, ∑ j ∈ (insert a I).erase i, ν (B i ∩ B j) =
        ∑ j ∈ I, ν (B a ∩ B j) +
          ∑ i ∈ I, (ν (B i ∩ B a) + ∑ j ∈ I.erase i, ν (B i ∩ B j)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hia), Finset.sum_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_insert ha, hpairs, Finset.set_biUnion_insert]
    calc
      ν (B a) + ∑ i ∈ I, ν (B i) ≤ ν (B a) + (ν (⋃ i ∈ I, B i) +
          ∑ i ∈ I, ∑ j ∈ I.erase i, ν (B i ∩ B j)) := by gcongr
      _ = (ν (B a ∪ ⋃ i ∈ I, B i) + ν (B a ∩ ⋃ i ∈ I, B i)) +
          ∑ i ∈ I, ∑ j ∈ I.erase i, ν (B i ∩ B j) := by rw [← add_assoc, hunion]
      _ ≤ (ν (B a ∪ ⋃ i ∈ I, B i) + ∑ j ∈ I, ν (B a ∩ B j)) +
          ∑ i ∈ I, ∑ j ∈ I.erase i, ν (B i ∩ B j) := by gcongr
      _ ≤ ν (B a ∪ ⋃ i ∈ I, B i) + (∑ j ∈ I, ν (B a ∩ B j) +
          ∑ i ∈ I, (ν (B i ∩ B a) + ∑ j ∈ I.erase i, ν (B i ∩ B j))) := by
        rw [add_assoc]
        gcongr
        exact le_add_self

/-! ### Elementary integrals -/

private theorem integral_pow_mul_sub_pow' (a n : ℕ) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, r ^ a * (t - r) ^ n =
      ((a ! * n ! : ℕ) : ℝ) / ((a + n + 1)! : ℝ) * t ^ (a + n + 1) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) ^ (a + 1) = 0 := zero_pow (by omega)
    rw [this, sub_zero]
    field_simp
  | succ n ih =>
    have hu : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r => (t - r) ^ (n + 1))
        (-(((n + 1 : ℕ) : ℝ) * (t - r) ^ n)) r := by
      intro r _
      have := (hasDerivAt_pow (n + 1) (t - r)).comp r ((hasDerivAt_id r).const_sub t)
      refine this.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      ring
    have hv : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r : ℝ => r ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
        (r ^ a) r := by
      intro r _
      have := (hasDerivAt_pow (a + 1) r).div_const ((a + 1 : ℕ) : ℝ)
      convert this using 1
      push_cast
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have h1 : (fun r : ℝ => r ^ a * (t - r) ^ (n + 1)) =
        fun r => (t - r) ^ (n + 1) * r ^ a := by
      funext r; ring
    have h2 : (fun r : ℝ => -(((n + 1 : ℕ) : ℝ) * (t - r) ^ n) * (r ^ (a + 1) /
        ((a + 1 : ℕ) : ℝ))) = fun r => (-(((n + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) *
          (r ^ (a + 1) * (t - r) ^ n) := by
      funext r; field_simp
    rw [h1, h, h2, intervalIntegral.integral_const_mul, ih (a + 1)]
    have h3 : a + 1 + n + 1 = a + (n + 1) + 1 := by ring
    rw [h3]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_pow (Nat.succ_ne_zero a),
      zero_div, mul_zero, sub_zero]
    rw [Nat.factorial_succ a, Nat.factorial_succ n]
    push_cast
    field_simp
    ring

/-- `∫_r^T (s - r)^a (T - s)^n ds = a! n! / (a + n + 1)! (T - r)^{a+n+1}`. -/
private theorem integral_shifted_pow (a n : ℕ) (r T : ℝ) :
    ∫ s in r..T, (s - r) ^ a * (T - s) ^ n =
      ((a ! * n ! : ℕ) : ℝ) / ((a + n + 1)! : ℝ) * (T - r) ^ (a + n + 1) := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => u ^ a * ((T - r) - u) ^ n) (a := r) (b := T) r
  simp only [sub_self, sub_sub_sub_cancel_right] at h
  rw [← integral_pow_mul_sub_pow', ← h]

/-! ### Weighted occupied volumes -/

private abbrev Config (d : ℕ) := ℕ → Measure (SpaceTime d)

private theorem occupied_mem_cube {L a : ℝ} {m : Config d} {j : ℕ} {p : SpaceTime d}
    (h : occupied L a m j p) : p.1 ∈ cube d L := by
  cases j with
  | zero => exact h
  | succ j => exact h.1

private noncomputable def occVol (L a : ℝ) (m : Config d) (j : ℕ) (s : ℝ) : ℝ≥0∞ :=
  volume {y : Fin d → ℝ | occupied L a m j (y, s)}

private noncomputable def wt (A : ℝ) (n : ℕ) (T s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (A * (T - s) ^ n)

/-- `Φ_j(A, n) = ∫_0^T |ψ_j(s)| A (T - s)^n ds`. -/
private noncomputable def Phi (L a T A : ℝ) (n j : ℕ) (m : Config d) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 T, occVol L a m j s * wt A n T s

private theorem measurableSet_occupied_section (L a : ℝ) (m : Config d) (j : ℕ) :
    MeasurableSet {p : SpaceTime d | occupied L a m j p} :=
  (measurableSet_occupied L a j).preimage (measurable_const.prodMk measurable_id)

private theorem measurable_occVol (L a : ℝ) (j : ℕ) :
    Measurable fun ms : Config d × ℝ => occVol L a ms.1 j ms.2 := by
  have hS : MeasurableSet {x : (Config d × ℝ) × (Fin d → ℝ) |
      occupied L a x.1.1 j (x.2, x.1.2)} :=
    (measurableSet_occupied L a j).preimage
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  exact measurable_measure_prodMk_left hS

private theorem measurable_wt (A : ℝ) (n : ℕ) (T : ℝ) : Measurable (wt A n T) := by
  unfold wt
  fun_prop

private theorem measurable_Phi (L a T A : ℝ) (n j : ℕ) :
    Measurable (Phi (d := d) L a T A n j) := by
  unfold Phi
  exact ((measurable_occVol L a j).mul
    ((measurable_wt A n T).comp measurable_snd)).lintegral_prod_right'

private theorem wt_const_mul {c : ℝ} (hc : 0 ≤ c) (A : ℝ) (n : ℕ) (T s : ℝ) :
    wt (c * A) n T s = ENNReal.ofReal c * wt A n T s := by
  unfold wt
  rw [mul_assoc, ENNReal.ofReal_mul hc]

private theorem Phi_const_mul {L a T c : ℝ} (hc : 0 ≤ c) (A : ℝ) (n j : ℕ) (m : Config d) :
    Phi L a T (c * A) n j m = ENNReal.ofReal c * Phi L a T A n j m := by
  unfold Phi
  simp_rw [wt_const_mul hc, mul_left_comm _ (ENNReal.ofReal c)]
  have hm : Measurable fun s => occVol L a m j s * wt A n T s :=
    ((measurable_occVol L a j).comp (measurable_const.prodMk measurable_id)).mul
      (measurable_wt A n T)
  exact lintegral_const_mul _ hm

private theorem occVol_congr {L a : ℝ} {m m' : Config d} {j : ℕ} (heq : ∀ i < j, m i = m' i)
    (s : ℝ) : occVol L a m j s = occVol L a m' j s := by
  unfold occVol
  congr 1
  ext y
  exact occupied_congr heq (y, s)

private theorem Phi_congr {L a T A : ℝ} {n j : ℕ} {m m' : Config d} (heq : ∀ i < j, m i = m' i) :
    Phi L a T A n j m = Phi L a T A n j m' := by
  unfold Phi
  simp_rw [occVol_congr heq]

private theorem volume_cube_eq {L : ℝ} (hL : 0 ≤ L) :
    volume (cube d L) = ENNReal.ofReal (L ^ d) := by
  rw [cube, volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hL]

private theorem occVol_le {L a : ℝ} (hL : 0 ≤ L) (m : Config d) (j : ℕ) (s : ℝ) :
    occVol L a m j s ≤ ENNReal.ofReal (L ^ d) := by
  rw [← volume_cube_eq hL]
  exact measure_mono fun y hy => occupied_mem_cube hy

/-- `∫⁻_{[r, T]} ofReal (g s) ds = ofReal (∫_r^T g)` for continuous `g ≥ 0`. -/
private theorem setLIntegral_Icc_ofReal {g : ℝ → ℝ} (hg : Continuous g) {r T : ℝ}
    (hg0 : ∀ s ∈ Icc r T, 0 ≤ g s) (hrT : r ≤ T) :
    ∫⁻ s in Icc r T, ENNReal.ofReal (g s) = ENNReal.ofReal (∫ s in r..T, g s) := by
  rw [intervalIntegral.integral_of_le hrT, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => hg0 s (Ioc_subset_Icc_self hs))

private theorem setLIntegral_wt {A : ℝ} (hA : 0 ≤ A) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ s in Icc 0 T, wt A n T s = ENNReal.ofReal (A * T ^ (n + 1) / (n + 1)) := by
  have h := setLIntegral_Icc_ofReal (g := fun s => A * (T - s) ^ n) (by fun_prop)
    (fun s hs => mul_nonneg hA (pow_nonneg (sub_nonneg.2 hs.2) _)) hT
  · unfold wt
    rw [h, intervalIntegral.integral_const_mul]
    have h2 := integral_shifted_pow 0 n 0 T
    simp only [pow_zero, one_mul, sub_zero, zero_add, Nat.factorial_zero] at h2
    rw [h2]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp

private theorem Phi_zero {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A) (n : ℕ)
    (m : Config d) :
    Phi L a T A n 0 m = ENNReal.ofReal (L ^ d * (A * T ^ (n + 1) / (n + 1))) := by
  have hv (s : ℝ) : occVol L a m 0 s = ENNReal.ofReal (L ^ d) := by
    unfold occVol
    rw [← volume_cube_eq hL]
    rfl
  unfold Phi
  simp_rw [hv]
  rw [lintegral_const_mul _ (measurable_wt A n T), setLIntegral_wt hA n hT,
    ← ENNReal.ofReal_mul (by positivity)]

private theorem Phi_le {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A) (n j : ℕ)
    (m : Config d) :
    Phi L a T A n j m ≤ ENNReal.ofReal (L ^ d * (A * T ^ (n + 1) / (n + 1))) := by
  calc
    Phi L a T A n j m ≤ Phi L a T A n 0 m := by
      unfold Phi
      refine lintegral_mono fun s => ?_
      gcongr
      exact (occVol_le hL m j s).trans_eq (by
        unfold occVol; rw [← volume_cube_eq hL]; rfl)
    _ = _ := Phi_zero hL hT hA n m

private theorem Phi_ne_top {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A) (n j : ℕ)
    (m : Config d) : Phi L a T A n j m ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Phi_le hL hT hA n j m)

/-! ### Ball kernels -/

/-- The integrand of the ball kernel: `γ_d (a (s - r))^d A (T - s)^n` for `s ≥ r`. -/
private noncomputable def ballInt (d : ℕ) (a T A : ℝ) (n : ℕ) (r s : ℝ) : ℝ≥0∞ :=
  {s : ℝ | r ≤ s}.indicator
    (fun s => ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * (a * (s - r)) ^ d) *
      wt A n T s) s

private theorem measurable_ballInt (d : ℕ) (a T A : ℝ) (n : ℕ) :
    Measurable fun rs : ℝ × ℝ => ballInt d a T A n rs.1 rs.2 := by
  have hset : MeasurableSet {rs : ℝ × ℝ | rs.1 ≤ rs.2} :=
    measurableSet_le measurable_fst measurable_snd
  have h : Measurable fun rs : ℝ × ℝ =>
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * (a * (rs.2 - rs.1)) ^ d) *
        wt A n T rs.2 := by
    unfold wt
    fun_prop
  have he : (fun rs : ℝ × ℝ => ballInt d a T A n rs.1 rs.2) = {rs : ℝ × ℝ | rs.1 ≤ rs.2}.indicator
      (fun rs => ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * (a * (rs.2 - rs.1)) ^ d) *
        wt A n T rs.2) := by
    funext rs
    simp only [ballInt, indicator, mem_ofPred_eq]
  rw [he]
  exact h.indicator hset

/-- `Kup r = ∫_{[0, T]} 1{r ≤ s} γ_d (a (s - r))^d A (T - s)^n ds`. -/
private noncomputable def Kup (d : ℕ) (a T A : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 T, ballInt d a T A n r s

/-- `Kdn r`, the same integral restricted to radii `a (s - r) < L / 2`. -/
private noncomputable def Kdn (d : ℕ) (L a T A : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 T, {s : ℝ | a * (s - r) < L / 2}.indicator (ballInt d a T A n r) s

/-- The constant of the ball kernel: `A γ_d a^d d! n! / (d + n + 1)!`. -/
private noncomputable def Kc (d : ℕ) (a A : ℝ) (n : ℕ) : ℝ :=
  A * EuclideanLaplacian.unitBallVolume d * a ^ d * (((d ! * n ! : ℕ) : ℝ) / ((d + n + 1)! : ℝ))

private theorem Kc_nonneg (d : ℕ) {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ Kc d a A n := by
  have := (unitBallVolume_pos d).le
  unfold Kc
  positivity

private theorem Kc_const_mul (d : ℕ) (a c A : ℝ) (n : ℕ) : Kc d a (c * A) n = c * Kc d a A n := by
  unfold Kc
  ring

private theorem setLIntegral_ballInt {a T A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (n : ℕ) {r : ℝ}
    (hr : r ≤ T) :
    ∫⁻ s in Icc r T, ballInt d a T A n r s =
      ENNReal.ofReal (Kc d a A n * (T - r) ^ (d + n + 1)) := by
  have hγ := (unitBallVolume_pos d).le
  have hcongr : ∀ s ∈ Icc r T, ballInt d a T A n r s =
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * a ^ d * A *
        ((s - r) ^ d * (T - s) ^ n)) := by
    intro s hs
    have h1 : 0 ≤ s - r := sub_nonneg.2 hs.1
    have h2 : 0 ≤ T - s := sub_nonneg.2 hs.2
    unfold ballInt wt
    rw [indicator_of_mem (show r ≤ s from hs.1),
      ← ENNReal.ofReal_mul (mul_nonneg hγ (pow_nonneg (mul_nonneg ha h1) d))]
    congr 1
    rw [mul_pow]
    ring
  rw [setLIntegral_congr_fun measurableSet_Icc hcongr,
    setLIntegral_Icc_ofReal (by fun_prop) (fun s hs => by
      have h1 : 0 ≤ s - r := sub_nonneg.2 hs.1
      have h2 : 0 ≤ T - s := sub_nonneg.2 hs.2
      exact mul_nonneg (mul_nonneg (mul_nonneg hγ (pow_nonneg ha d)) hA)
        (mul_nonneg (pow_nonneg h1 d) (pow_nonneg h2 n))) hr,
    intervalIntegral.integral_const_mul, integral_shifted_pow]
  congr 1
  unfold Kc
  ring

private theorem Kup_le {a T A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (n : ℕ) (r : ℝ) :
    Kup d a T A n r ≤ ENNReal.ofReal (Kc d a A n * (max (T - r) 0) ^ (d + n + 1)) := by
  by_cases hr : r ≤ T
  · rw [max_eq_left (sub_nonneg.2 hr), ← setLIntegral_ballInt ha hA n hr]
    unfold Kup
    calc
      ∫⁻ s in Icc 0 T, ballInt d a T A n r s =
          ∫⁻ s in Icc 0 T ∩ Ici r, ballInt d a T A n r s := by
        rw [← lintegral_indicator (measurableSet_Icc.inter measurableSet_Ici),
          ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Icc 0 T <;> by_cases hrs : r ≤ s <;>
          simp [indicator, hs, hrs, ballInt]
      _ ≤ ∫⁻ s in Icc r T, ballInt d a T A n r s :=
        lintegral_mono_set fun s hs => ⟨hs.2, hs.1.2⟩
  · have h0 : Kup d a T A n r = 0 := by
      unfold Kup
      rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ≥0∞)) (fun s hs => by
        unfold ballInt
        exact indicator_of_notMem (fun h : r ≤ s => hr (h.trans hs.2)) _), lintegral_zero]
    rw [h0]
    exact zero_le

private theorem Kdn_ge {L a T A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hTL : a * T < L / 2) (n : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ T) :
    ENNReal.ofReal (Kc d a A n * (T - r) ^ (d + n + 1)) ≤ Kdn d L a T A n r := by
  rw [← setLIntegral_ballInt ha hA n hr]
  unfold Kdn
  calc
    ∫⁻ s in Icc r T, ballInt d a T A n r s =
        ∫⁻ s in Icc r T, {s : ℝ | a * (s - r) < L / 2}.indicator (ballInt d a T A n r) s := by
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hlt : a * (s - r) < L / 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [hs.2]) ha) hTL
      rw [indicator_of_mem (show s ∈ {s : ℝ | a * (s - r) < L / 2} from hlt)]
    _ ≤ _ := lintegral_mono_set (Icc_subset_Icc hr0 le_rfl)

private theorem measurable_Kup (d : ℕ) (a T A : ℝ) (n : ℕ) : Measurable (Kup d a T A n) :=
  (measurable_ballInt d a T A n).lintegral_prod_right'

private theorem measurable_Kdn (d : ℕ) (L a T A : ℝ) (n : ℕ) : Measurable (Kdn d L a T A n) := by
  unfold Kdn
  have hset : MeasurableSet {rs : ℝ × ℝ | a * (rs.2 - rs.1) < L / 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h := ((measurable_ballInt d a T A n).indicator hset).lintegral_prod_right'
    (ν := volume.restrict (Icc 0 T))
  convert h using 1
  funext r
  refine lintegral_congr fun s => ?_
  simp only [indicator, mem_ofPred_eq]

/-! ### Occupied regions generated by counting measures -/

private theorem normalizedKernel_countingMeasure_ne_zero {n : ℕ} (x : Fin n → SpaceTime d)
    {S : Set (SpaceTime d)} (hS : MeasurableSet S) :
    normalizedKernel (SpaceTime d) (countingMeasure x) S ≠ 0 ↔ ∃ i, x i ∈ S := by
  change (countingMeasure x univ)⁻¹ * countingMeasure x S ≠ 0 ↔ _
  rw [mul_ne_zero_iff, ENNReal.inv_ne_zero, countingMeasure_apply _ hS]
  simp only [countingMeasure_univ_ne_top x, ne_eq, not_false_eq_true, true_and,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
  refine exists_congr fun i => ?_
  by_cases h : x i ∈ S <;> simp [h]

/-- The ball `{y ∈ [0, L)ᵈ | d_L(y, q₁) ≤ a (s - q₂)}` grown by the event `q` until time `s`. -/
private def bset (L a : ℝ) (q : SpaceTime d) (s : ℝ) : Set (Fin d → ℝ) :=
  {y | y ∈ cube d L ∧ torusDist L y q.1 ≤ a * (s - q.2)}

private theorem measurableSet_bset_prod (L a : ℝ) :
    MeasurableSet {x : (SpaceTime d × ℝ) × (Fin d → ℝ) | x.2 ∈ bset L a x.1.1 x.1.2} := by
  have h1 : MeasurableSet {x : (SpaceTime d × ℝ) × (Fin d → ℝ) | x.2 ∈ cube d L} :=
    measurableSet_cube.preimage measurable_snd
  have h2 : MeasurableSet {x : (SpaceTime d × ℝ) × (Fin d → ℝ) |
      torusDist L x.2 x.1.1.1 ≤ a * (x.1.2 - x.1.1.2)} :=
    (isClosed_le (continuous_torusDist L continuous_snd continuous_fst.fst.fst)
      (continuous_const.mul (continuous_fst.snd.sub continuous_fst.fst.snd))).measurableSet
  exact h1.inter h2

private theorem measurableSet_bset (L a : ℝ) (q : SpaceTime d) (s : ℝ) :
    MeasurableSet (bset L a q s) := by
  have h2 : MeasurableSet {y : Fin d → ℝ | torusDist L y q.1 ≤ a * (s - q.2)} :=
    (isClosed_le (continuous_torusDist L continuous_id continuous_const)
      continuous_const).measurableSet
  exact measurableSet_cube.inter h2

private theorem measurable_volume_bset_inter (L a : ℝ) :
    Measurable fun x : (SpaceTime d × SpaceTime d) × ℝ =>
      volume (bset L a x.1.1 x.2 ∩ bset L a x.1.2 x.2) := by
  have h1 := (measurableSet_bset_prod (d := d) L a).preimage
    ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd :
      Measurable fun x : ((SpaceTime d × SpaceTime d) × ℝ) × (Fin d → ℝ) =>
        ((x.1.1.1, x.1.2), x.2))
  have h2 := (measurableSet_bset_prod (d := d) L a).preimage
    ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd :
      Measurable fun x : ((SpaceTime d × SpaceTime d) × ℝ) × (Fin d → ℝ) =>
        ((x.1.1.2, x.1.2), x.2))
  exact measurable_measure_prodMk_left (h1.inter h2)

private theorem occupied_succ_countingMeasure {L a : ℝ} {M : Config d} {j n : ℕ}
    {x : Fin n → SpaceTime d} (hM : M j = countingMeasure x) (s : ℝ) :
    {y | occupied L a M (j + 1) (y, s)} =
      ⋃ i, ⋃ (_ : (x i).2 ≤ s ∧ occupied L a M j (x i)), bset L a (x i) s := by
  ext y
  have h1 : MeasurableSet {q : SpaceTime d | q.2 ≤ s} :=
    measurableSet_le measurable_snd measurable_const
  have h3 : MeasurableSet {q : SpaceTime d | torusDist L y q.1 ≤ a * (s - q.2)} :=
    (isClosed_le (continuous_torusDist L continuous_const continuous_fst)
      (continuous_const.mul (continuous_const.sub continuous_snd))).measurableSet
  have hS : MeasurableSet {q : SpaceTime d | q.2 ≤ s ∧ occupied L a M j q ∧
      torusDist L y q.1 ≤ a * (s - q.2)} :=
    h1.inter ((measurableSet_occupied_section L a M j).inter h3)
  simp only [mem_ofPred_eq, occupied, hM, normalizedKernel_countingMeasure_ne_zero x hS,
    mem_iUnion, bset, exists_prop]
  constructor
  · rintro ⟨hy, i, hi1, hi2, hi3⟩
    exact ⟨i, ⟨hi1, hi2⟩, hy, hi3⟩
  · rintro ⟨i, ⟨hi1, hi2⟩, hy, hi3⟩
    exact ⟨hy, i, hi1, hi2, hi3⟩

/-- The indicator `1{q ∈ ψ_j(q₂)}` of an event lying in the occupied region of its own time. -/
private noncomputable def occInd (L a : ℝ) (M : Config d) (j : ℕ) (q : SpaceTime d) : ℝ≥0∞ :=
  {q | occupied L a M j q}.indicator 1 q

private theorem measurable_occInd (L a : ℝ) (M : Config d) (j : ℕ) :
    Measurable (occInd L a M j) :=
  measurable_one.indicator (measurableSet_occupied_section L a M j)

private theorem occInd_congr {L a : ℝ} {M M' : Config d} {j : ℕ} (heq : ∀ i < j, M i = M' i)
    (q : SpaceTime d) : occInd L a M j q = occInd L a M' j q := by
  unfold occInd
  rw [show {q | occupied L a M j q} = {q | occupied L a M' j q} from
    Set.ext fun q => occupied_congr heq q]

private theorem occVol_succ_mul_le {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {M : Config d}
    {j n k : ℕ} {x : Fin k → SpaceTime d} (hM : M j = countingMeasure x) (s : ℝ) :
    occVol L a M (j + 1) s * wt A n T s ≤
      ∑ i, occInd L a M j (x i) * ballInt d a T A n (x i).2 s := by
  classical
  unfold occVol
  set I := Finset.univ.filter (fun i => (x i).2 ≤ s ∧ occupied L a M j (x i))
  have hU : {y | occupied L a M (j + 1) (y, s)} = ⋃ i ∈ I, bset L a (x i) s := by
    rw [occupied_succ_countingMeasure hM s]
    ext y
    simp [I]
  rw [hU]
  calc
    volume (⋃ i ∈ I, bset L a (x i) s) * wt A n T s ≤
        (∑ i ∈ I, volume (bset L a (x i) s)) * wt A n T s := by
      gcongr
      exact measure_biUnion_finset_le _ _
    _ ≤ (∑ i ∈ I, ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d *
          (a * (s - (x i).2)) ^ d)) * wt A n T s := by
      gcongr with i hi
      exact volume_torusBall_le hL _ (mul_nonneg ha (sub_nonneg.2 (Finset.mem_filter.1 hi).2.1))
    _ = ∑ i, occInd L a M j (x i) * ballInt d a T A n (x i).2 s := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hocc : occupied L a M j (x i) <;> by_cases hs : (x i).2 ≤ s <;>
        simp [occInd, ballInt, hocc, hs]

/-- **Union bound** for the weighted occupied volume of the next type. -/
private theorem Phi_succ_le {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {M : Config d}
    {j n k : ℕ} {x : Fin k → SpaceTime d} (hM : M j = countingMeasure x) :
    Phi L a T A n (j + 1) M ≤ ∑ i, occInd L a M j (x i) * Kup d a T A n (x i).2 := by
  unfold Phi
  have hmeas (i : Fin k) : Measurable fun s => ballInt d a T A n (x i).2 s :=
    (measurable_ballInt d a T A n).comp (measurable_const.prodMk measurable_id)
  calc
    ∫⁻ s in Icc 0 T, occVol L a M (j + 1) s * wt A n T s ≤
        ∫⁻ s in Icc 0 T, ∑ i, occInd L a M j (x i) * ballInt d a T A n (x i).2 s :=
      lintegral_mono fun s => occVol_succ_mul_le hL ha hM s
    _ = ∑ i, ∫⁻ s in Icc 0 T, occInd L a M j (x i) * ballInt d a T A n (x i).2 s :=
      lintegral_finsetSum _ fun i _ => (hmeas i).const_mul _
    _ = ∑ i, occInd L a M j (x i) * Kup d a T A n (x i).2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul _ (hmeas i)]
      rfl

/-- The indicator of the pairs `(q, s)` with `0 ≤ q₂ ≤ s` and `q ∈ ψ_j(q₂)`. -/
private noncomputable def jInd (L a : ℝ) (M : Config d) (j : ℕ) (q : SpaceTime d) (s : ℝ) :
    ℝ≥0∞ :=
  {qs : SpaceTime d × ℝ | 0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M j qs.1}.indicator 1 (q, s)

private theorem measurable_jInd (L a : ℝ) (M : Config d) (j : ℕ) :
    Measurable fun qs : SpaceTime d × ℝ => jInd L a M j qs.1 qs.2 := by
  have h : MeasurableSet {qs : SpaceTime d × ℝ |
      0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M j qs.1} :=
    (measurableSet_le measurable_const measurable_fst.snd).inter
      ((measurableSet_le measurable_fst.snd measurable_snd).inter
        ((measurableSet_occupied_section L a M j).preimage measurable_fst))
  exact measurable_one.indicator h

private theorem jInd_congr {L a : ℝ} {M M' : Config d} {j : ℕ} (heq : ∀ i < j, M i = M' i)
    (q : SpaceTime d) (s : ℝ) : jInd L a M j q s = jInd L a M' j q s := by
  unfold jInd
  rw [show {qs : SpaceTime d × ℝ | 0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M j qs.1} =
      {qs : SpaceTime d × ℝ | 0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M' j qs.1} from
    Set.ext fun qs => by simp only [mem_ofPred_eq, occupied_congr heq qs.1]]

/-- The overlap kernel `h(p, q) = ∫_0^T 1_p 1_q |B_p(s) ∩ B_q(s)| A (T - s)^n ds`. -/
private noncomputable def Hpair (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ)
    (p q : SpaceTime d) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 T, jInd L a M j p s * jInd L a M j q s *
    volume (bset L a p s ∩ bset L a q s) * wt A n T s

private theorem measurable_Hpair (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ) :
    Measurable (Function.uncurry (Hpair L a T A n M j)) := by
  have h1 : Measurable fun x : (SpaceTime d × SpaceTime d) × ℝ => jInd L a M j x.1.1 x.2 :=
    (measurable_jInd L a M j).comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable fun x : (SpaceTime d × SpaceTime d) × ℝ => jInd L a M j x.1.2 x.2 :=
    (measurable_jInd L a M j).comp (measurable_fst.snd.prodMk measurable_snd)
  have h3 : Measurable fun x : (SpaceTime d × SpaceTime d) × ℝ => wt A n T x.2 :=
    (measurable_wt A n T).comp measurable_snd
  exact (((h1.mul h2).mul (measurable_volume_bset_inter L a)).mul h3).lintegral_prod_right'

private theorem Hpair_congr {L a T A : ℝ} {n : ℕ} {M M' : Config d} {j : ℕ}
    (heq : ∀ i < j, M i = M' i) (p q : SpaceTime d) :
    Hpair L a T A n M j p q = Hpair L a T A n M' j p q := by
  unfold Hpair
  simp_rw [jInd_congr heq]

/-! ### Bonferroni bound for the weighted occupied volume -/

private theorem bonferroni_ite {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (B : ι → Set X)
    (hB : ∀ i, MeasurableSet (B i)) :
    ∑ i, (if p i then ν (B i) else 0) ≤ ν (⋃ i ∈ Finset.univ.filter p, B i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, (if p i ∧ p j then ν (B i ∩ B j) else 0) := by
  have h := bonferroni ν (Finset.univ.filter p) B hB
  rw [Finset.sum_filter] at h
  refine h.trans_eq ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i
  · rw [ite_eq_left hi, ← Finset.filter_erase, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j <;> simp [hi, hj]
  · rw [ite_eq_right hi]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [hi]

private theorem jInd_eq_ite (L a : ℝ) (M : Config d) (j : ℕ) (q : SpaceTime d) (s : ℝ)
    [Decidable (0 ≤ q.2 ∧ q.2 ≤ s ∧ occupied L a M j q)] :
    jInd L a M j q s = if 0 ≤ q.2 ∧ q.2 ≤ s ∧ occupied L a M j q then 1 else 0 := by
  unfold jInd
  by_cases h : 0 ≤ q.2 ∧ q.2 ≤ s ∧ occupied L a M j q
  · rw [ite_eq_left h, indicator_of_mem (show (q, s) ∈ {qs : SpaceTime d × ℝ |
      0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M j qs.1} from h)]
    rfl
  · rw [ite_eq_right h, indicator_of_notMem (show (q, s) ∉ {qs : SpaceTime d × ℝ |
      0 ≤ qs.1.2 ∧ qs.1.2 ≤ qs.2 ∧ occupied L a M j qs.1} from h)]

/-- The truncated ball integrand, nonzero only for radii `a (s - r) < L / 2`. -/
private noncomputable def ballLow (d : ℕ) (L a T A : ℝ) (n : ℕ) (r s : ℝ) : ℝ≥0∞ :=
  {s : ℝ | a * (s - r) < L / 2}.indicator (ballInt d a T A n r) s

private theorem measurable_ballLow (d : ℕ) (L a T A : ℝ) (n : ℕ) (r : ℝ) :
    Measurable (ballLow d L a T A n r) := by
  unfold ballLow
  exact ((measurable_ballInt d a T A n).comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_lt (by fun_prop) measurable_const)

private theorem occVol_succ_bonferroni {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {M : Config d}
    {j n k : ℕ} {x : Fin k → SpaceTime d} (hM : M j = countingMeasure x) (s : ℝ) :
    ∑ i, jInd L a M j (x i) s * ballLow d L a T A n (x i).2 s ≤
      occVol L a M (j + 1) s * wt A n T s + ∑ i, ∑ i' ∈ Finset.univ.erase i,
        jInd L a M j (x i) s * jInd L a M j (x i') s *
          volume (bset L a (x i) s ∩ bset L a (x i') s) * wt A n T s := by
  classical
  let p : Fin k → Prop := fun i => 0 ≤ (x i).2 ∧ (x i).2 ≤ s ∧ occupied L a M j (x i)
  have hB := bonferroni_ite volume p (fun i => bset L a (x i) s)
    (fun i => measurableSet_bset L a (x i) s)
  have hU : volume (⋃ i ∈ Finset.univ.filter p, bset L a (x i) s) ≤ occVol L a M (j + 1) s := by
    unfold occVol
    rw [occupied_succ_countingMeasure hM s]
    refine measure_mono fun y hy => ?_
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hy ⊢
    obtain ⟨i, hi, hy⟩ := hy
    exact ⟨i, ⟨hi.2.1, hi.2.2⟩, hy⟩
  calc
    ∑ i, jInd L a M j (x i) s * ballLow d L a T A n (x i).2 s ≤
        (∑ i, (if p i then volume (bset L a (x i) s) else 0)) * wt A n T s := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [jInd_eq_ite]
      by_cases hi : p i
      · rw [ite_eq_left hi, ite_eq_left hi, one_mul]
        unfold ballLow
        by_cases hr : a * (s - (x i).2) < L / 2
        · rw [indicator_of_mem (show s ∈ {s : ℝ | a * (s - (x i).2) < L / 2} from hr)]
          unfold ballInt
          rw [indicator_of_mem (show (x i).2 ≤ s from hi.2.1)]
          gcongr
          exact (volume_torusBall_eq_of_lt hL _ (mul_nonneg ha (sub_nonneg.2 hi.2.1)) hr).ge
        · rw [indicator_of_notMem (show s ∉ {s : ℝ | a * (s - (x i).2) < L / 2} from hr)]
          exact zero_le
      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul, zero_mul]
    _ ≤ (occVol L a M (j + 1) s + ∑ i, ∑ i' ∈ Finset.univ.erase i,
          (if p i ∧ p i' then volume (bset L a (x i) s ∩ bset L a (x i') s) else 0)) *
            wt A n T s := by
      gcongr
      exact hB.trans (add_le_add_left hU _)
    _ = _ := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [jInd_eq_ite, jInd_eq_ite]
      by_cases hi : p i
      · by_cases hi' : p i'
        · rw [ite_eq_left ⟨hi, hi'⟩, ite_eq_left hi, ite_eq_left hi', one_mul, one_mul]
        · rw [ite_eq_right (fun h => hi' h.2), ite_eq_right hi']
          simp only [mul_zero, zero_mul]
      · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]
        simp only [zero_mul]

private theorem jInd_mul_ballLow (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ)
    (q : SpaceTime d) (s : ℝ) :
    jInd L a M j q s * ballLow d L a T A n q.2 s =
      {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator 1 q *
        ballLow d L a T A n q.2 s := by
  classical
  rw [jInd_eq_ite]
  by_cases hs : q.2 ≤ s
  · by_cases h : occupied L a M j q ∧ 0 ≤ q.2
    · rw [ite_eq_left ⟨h.2, hs, h.1⟩, indicator_of_mem (show q ∈ {q : SpaceTime d |
        occupied L a M j q ∧ 0 ≤ q.2} from h)]
      rfl
    · rw [ite_eq_right (fun h' => h ⟨h'.2.2, h'.1⟩), indicator_of_notMem (show q ∉
        {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2} from h)]
  · have h0 : ballLow d L a T A n q.2 s = 0 := by
      unfold ballLow ballInt
      by_cases hr : a * (s - q.2) < L / 2
      · rw [indicator_of_mem (show s ∈ {s : ℝ | a * (s - q.2) < L / 2} from hr),
          indicator_of_notMem (show s ∉ {s : ℝ | q.2 ≤ s} from hs)]
      · rw [indicator_of_notMem (show s ∉ {s : ℝ | a * (s - q.2) < L / 2} from hr)]
    rw [h0, mul_zero, mul_zero]

private theorem lintegral_jInd_ballLow (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ)
    (q : SpaceTime d) :
    ∫⁻ s in Icc 0 T, jInd L a M j q s * ballLow d L a T A n q.2 s =
      {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator 1 q * Kdn d L a T A n q.2 := by
  simp_rw [jInd_mul_ballLow]
  rw [lintegral_const_mul _ (measurable_ballLow d L a T A n _)]
  unfold Kdn ballLow
  rfl

private theorem lintegral_pair_term (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ)
    (q q' : SpaceTime d) :
    ∫⁻ s in Icc 0 T, jInd L a M j q s * jInd L a M j q' s *
      volume (bset L a q s ∩ bset L a q' s) * wt A n T s = Hpair L a T A n M j q q' := by
  unfold Hpair
  rfl

private theorem measurable_pair_term (L a T A : ℝ) (n : ℕ) (M : Config d) (j : ℕ)
    (q q' : SpaceTime d) :
    Measurable fun s => jInd L a M j q s * jInd L a M j q' s *
      volume (bset L a q s ∩ bset L a q' s) * wt A n T s := by
  have hj1 : Measurable fun s => jInd L a M j q s :=
    (measurable_jInd L a M j).comp (measurable_const.prodMk measurable_id)
  have hj2 : Measurable fun s => jInd L a M j q' s :=
    (measurable_jInd L a M j).comp (measurable_const.prodMk measurable_id)
  have hvm : Measurable fun s => volume (bset L a q s ∩ bset L a q' s) := by
    have h1 : MeasurableSet {x : ℝ × (Fin d → ℝ) | x.2 ∈ bset L a q x.1} :=
      (measurableSet_bset_prod (d := d) L a).preimage
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have h2 : MeasurableSet {x : ℝ × (Fin d → ℝ) | x.2 ∈ bset L a q' x.1} :=
      (measurableSet_bset_prod (d := d) L a).preimage
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact measurable_measure_prodMk_left (h1.inter h2)
  exact ((hj1.fun_mul hj2).fun_mul hvm).fun_mul (measurable_wt A n T)

/-- **Bonferroni bound** for the weighted occupied volume of the next type. -/
private theorem sum_Kdn_le {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {M : Config d}
    {j n k : ℕ} {x : Fin k → SpaceTime d} (hM : M j = countingMeasure x) :
    ∑ i, {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator 1 (x i) *
        Kdn d L a T A n (x i).2 ≤
      Phi L a T A n (j + 1) M +
        ∑ i, ∑ i' ∈ Finset.univ.erase i, Hpair L a T A n M j (x i) (x i') := by
  have hjm (q : SpaceTime d) : Measurable fun s => jInd L a M j q s :=
    (measurable_jInd L a M j).comp (measurable_const.prodMk measurable_id)
  have hm (i : Fin k) : Measurable fun s => jInd L a M j (x i) s * ballLow d L a T A n (x i).2 s :=
    (hjm (x i)).mul (measurable_ballLow d L a T A n _)
  have hocc : Measurable fun s => occVol L a M (j + 1) s * wt A n T s :=
    ((measurable_occVol L a (j + 1)).comp (measurable_const.prodMk measurable_id)).mul
      (measurable_wt A n T)
  have h1 : ∑ i, {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator 1 (x i) *
        Kdn d L a T A n (x i).2 =
      ∫⁻ s in Icc 0 T, ∑ i, jInd L a M j (x i) s * ballLow d L a T A n (x i).2 s := by
    rw [lintegral_finsetSum _ fun i _ => hm i]
    exact Finset.sum_congr rfl fun i _ => (lintegral_jInd_ballLow L a T A n M j (x i)).symm
  have h2 : ∫⁻ s in Icc 0 T, (occVol L a M (j + 1) s * wt A n T s +
      ∑ i, ∑ i' ∈ Finset.univ.erase i, jInd L a M j (x i) s * jInd L a M j (x i') s *
        volume (bset L a (x i) s ∩ bset L a (x i') s) * wt A n T s) =
      Phi L a T A n (j + 1) M +
        ∑ i, ∑ i' ∈ Finset.univ.erase i, Hpair L a T A n M j (x i) (x i') := by
    rw [lintegral_add_left hocc, lintegral_finsetSum _ fun i _ =>
      Finset.measurable_sum _ fun i' _ =>
        measurable_pair_term L a T A n M j (x i) (x i')]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum _ fun i' _ => measurable_pair_term L a T A n M j (x i) (x i')]
    exact Finset.sum_congr rfl fun i' _ => lintegral_pair_term L a T A n M j (x i) (x i')
  rw [h1, ← h2]
  exact lintegral_mono fun s => occVol_succ_bonferroni hL ha hM s

private theorem exp_neg_le_exp_neg_add {Φ S O : ℝ} (hΦ : 0 ≤ Φ) (hO : 0 ≤ O)
    (h : S ≤ Φ + O) : Real.exp (-Φ) ≤ Real.exp (-S) + O := by
  by_cases hSO : S ≤ O
  · have h1 : Real.exp (-Φ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.add_one_le_exp (-S)
    linarith
  · have h3 : Real.exp (-Φ) ≤ Real.exp (-S) * Real.exp O := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-S) ≤ Real.exp (-O) := Real.exp_le_exp.2 (by linarith)
    have h5 : 0 ≤ Real.exp O - 1 := by linarith [Real.add_one_le_exp O]
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : Real.exp (-O) * Real.exp O = 1 := by rw [← Real.exp_add]; simp
    have h8 := Real.add_one_le_exp (-O)
    nlinarith

/-! ### Integrals against the mutation intensity -/

private theorem pi_restrict_cube (L : ℝ) :
    (Measure.pi fun _ : Fin d => volume.restrict (Ico (0 : ℝ) L)) =
      volume.restrict (cube d L) := by
  rw [cube, volume_pi, Measure.restrict_pi_pi]

private theorem lintegral_horizonIntensity {L c T : ℝ} {F : SpaceTime d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F q ∂(horizonIntensity d L c T) =
      ENNReal.ofReal c * ∫⁻ s in Icc 0 T, ∫⁻ y in cube d L, F (y, s) := by
  unfold horizonIntensity
  rw [lintegral_smul_measure, pi_restrict_cube, lintegral_prod_symm _ hF.aemeasurable]
  rfl

private theorem occInd_apply (L a : ℝ) (M : Config d) (j : ℕ) (y : Fin d → ℝ) (s : ℝ) :
    occInd L a M j (y, s) = {y : Fin d → ℝ | occupied L a M j (y, s)}.indicator 1 y := by
  unfold occInd
  by_cases h : occupied L a M j (y, s)
  · rw [indicator_of_mem (show (y, s) ∈ {q | occupied L a M j q} from h),
      indicator_of_mem (show y ∈ {y : Fin d → ℝ | occupied L a M j (y, s)} from h)]
    rfl
  · rw [indicator_of_notMem (show (y, s) ∉ {q | occupied L a M j q} from h),
      indicator_of_notMem (show y ∉ {y : Fin d → ℝ | occupied L a M j (y, s)} from h)]

private theorem lintegral_occInd_mul {L a c T A : ℝ} {n j : ℕ} (M : Config d)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hgw : ∀ s ∈ Icc 0 T, g s = wt A n T s) :
    ∫⁻ q, occInd L a M j q * g q.2 ∂(horizonIntensity d L c T) =
      ENNReal.ofReal c * Phi L a T A n j M := by
  have hF : Measurable fun q : SpaceTime d => occInd L a M j q * g q.2 :=
    (measurable_occInd L a M j).fun_mul (hg.comp measurable_snd)
  rw [lintegral_horizonIntensity hF]
  congr 1
  unfold Phi
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hset : MeasurableSet {y : Fin d → ℝ | occupied L a M j (y, s)} :=
    (measurableSet_occupied_section L a M j).preimage (measurable_id.prodMk measurable_const)
  simp_rw [occInd_apply]
  rw [lintegral_mul_const _ (measurable_one.indicator hset), lintegral_indicator_one hset,
    Measure.restrict_apply hset, inter_eq_left.2 fun y hy => occupied_mem_cube hy, hgw s hs]
  rfl

private theorem horizonIntensity_ball_le {L c T R : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (y₀ : Fin d → ℝ) :
    horizonIntensity d L c T {q : SpaceTime d | torusDist L q.1 y₀ ≤ R} ≤
      ENNReal.ofReal (c * (EuclideanLaplacian.unitBallVolume d * R ^ d) * T) := by
  have hS : MeasurableSet {y : Fin d → ℝ | torusDist L y y₀ ≤ R} :=
    (isClosed_le (continuous_torusDist L continuous_id continuous_const)
      continuous_const).measurableSet
  have he : {q : SpaceTime d | torusDist L q.1 y₀ ≤ R} =
      {y : Fin d → ℝ | torusDist L y y₀ ≤ R} ×ˢ (univ : Set ℝ) := by
    ext q
    simp
  have hγ := (unitBallVolume_pos d).le
  have key : horizonIntensity d L c T ({y : Fin d → ℝ | torusDist L y y₀ ≤ R} ×ˢ (univ : Set ℝ)) =
      ENNReal.ofReal c * (volume ({y : Fin d → ℝ | torusDist L y y₀ ≤ R} ∩ cube d L) *
        ENNReal.ofReal T) := by
    rw [horizonIntensity, smul_apply, Measure.prod_prod, pi_restrict_cube,
      Measure.restrict_apply hS, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, sub_zero]
    rfl
  have hball : volume ({y : Fin d → ℝ | torusDist L y y₀ ≤ R} ∩ cube d L) ≤
      ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * R ^ d) :=
    le_trans (measure_mono (show {y : Fin d → ℝ | torusDist L y y₀ ≤ R} ∩ cube d L ⊆
      {x | x ∈ cube d L ∧ torusDist L x y₀ ≤ R} from fun y hy => ⟨hy.2, hy.1⟩))
      (volume_torusBall_le hL y₀ hR)
  rw [he, key]
  calc
    ENNReal.ofReal c * (volume ({y : Fin d → ℝ | torusDist L y y₀ ≤ R} ∩ cube d L) *
        ENNReal.ofReal T) ≤ ENNReal.ofReal c *
          (ENNReal.ofReal (EuclideanLaplacian.unitBallVolume d * R ^ d) * ENNReal.ofReal T) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
      congr 1
      ring

private theorem torusDist_symm (L : ℝ) (x y : Fin d → ℝ) : torusDist L x y = torusDist L y x :=
  dist_comm _ _

/-- The overlap kernel vanishes unless the two events are within `2 a T`. -/
private theorem Hpair_le {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {n : ℕ} (M : Config d) {j : ℕ}
    (p q : SpaceTime d) :
    Hpair L a T A n M j p q ≤ {q : SpaceTime d | torusDist L q.1 p.1 ≤ 2 * a * T}.indicator 1 q *
      (occInd L a M j p * Kup d a T A n p.2) := by
  classical
  have hb : Measurable fun s => ballInt d a T A n p.2 s :=
    (measurable_ballInt d a T A n).comp (measurable_const.prodMk measurable_id)
  unfold Hpair Kup
  rw [← lintegral_const_mul _ hb, ← lintegral_const_mul _ (hb.const_mul _)]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  rw [jInd_eq_ite, jInd_eq_ite]
  by_cases hp : 0 ≤ p.2 ∧ p.2 ≤ s ∧ occupied L a M j p
  · by_cases hq : 0 ≤ q.2 ∧ q.2 ≤ s ∧ occupied L a M j q
    · rw [ite_eq_left hp, ite_eq_left hq, one_mul, one_mul]
      by_cases hd : torusDist L q.1 p.1 ≤ 2 * a * T
      · rw [indicator_of_mem (show q ∈ {q : SpaceTime d | torusDist L q.1 p.1 ≤ 2 * a * T}
          from hd), occInd, indicator_of_mem (show p ∈ {q | occupied L a M j q} from hp.2.2)]
        simp only [Pi.one_apply, one_mul]
        unfold ballInt
        rw [indicator_of_mem (show p.2 ≤ s from hp.2.1)]
        gcongr
        exact (measure_mono inter_subset_left).trans
          (volume_torusBall_le hL p.1 (mul_nonneg ha (sub_nonneg.2 hp.2.1)))
      · have he : bset L a p s ∩ bset L a q s = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hyp hyq
          apply hd
          have h1 : torusDist L y p.1 ≤ a * T :=
            hyp.2.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2, hp.1]) ha)
          have h2 : torusDist L y q.1 ≤ a * T :=
            hyq.2.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2, hq.1]) ha)
          have h3 := torusDist_triangle L q.1 y p.1
          rw [torusDist_symm L q.1 y] at h3
          linarith
        rw [he, measure_empty, zero_mul]
        exact zero_le
    · rw [ite_eq_right hq, mul_zero, zero_mul, zero_mul]
      exact zero_le
  · rw [ite_eq_right hp, zero_mul, zero_mul, zero_mul]
    exact zero_le

private theorem lintegral_occInd_Kup_le {L a c T A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) {n j : ℕ}
    (M : Config d) :
    ∫⁻ p, occInd L a M j p * Kup d a T A n p.2 ∂(horizonIntensity d L c T) ≤
      ENNReal.ofReal c * Phi L a T (Kc d a A n) (d + n + 1) j M := by
  have hg : Measurable fun r : ℝ =>
      ENNReal.ofReal (Kc d a A n * (max (T - r) 0) ^ (d + n + 1)) := by fun_prop
  rw [← lintegral_occInd_mul M hg fun s hs => by
    unfold wt
    rw [max_eq_left (sub_nonneg.2 hs.2)]]
  refine lintegral_mono fun p => ?_
  gcongr
  exact Kup_le ha hA n p.2

/-- **Expected overlap** of the balls of distinct events of the same type. -/
private theorem lintegral_Hpair_le {L a c T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hT : 0 ≤ T) (hA : 0 ≤ A) {n j : ℕ} (M : Config d) :
    ∫⁻ p, ∫⁻ q, Hpair L a T A n M j p q ∂(horizonIntensity d L c T)
        ∂(horizonIntensity d L c T) ≤
      ENNReal.ofReal (c * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T) *
        (ENNReal.ofReal c * Phi L a T (Kc d a A n) (d + n + 1) j M) := by
  have hR : 0 ≤ 2 * a * T := by positivity
  calc
    ∫⁻ p, ∫⁻ q, Hpair L a T A n M j p q ∂(horizonIntensity d L c T)
        ∂(horizonIntensity d L c T) ≤
        ∫⁻ p, ENNReal.ofReal (c * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T) *
          (occInd L a M j p * Kup d a T A n p.2) ∂(horizonIntensity d L c T) := by
      refine lintegral_mono fun p => ?_
      have hS : MeasurableSet {q : SpaceTime d | torusDist L q.1 p.1 ≤ 2 * a * T} :=
        (isClosed_le (continuous_torusDist L continuous_fst continuous_const)
          continuous_const).measurableSet
      calc
        ∫⁻ q, Hpair L a T A n M j p q ∂(horizonIntensity d L c T) ≤
            ∫⁻ q, {q : SpaceTime d | torusDist L q.1 p.1 ≤ 2 * a * T}.indicator 1 q *
              (occInd L a M j p * Kup d a T A n p.2) ∂(horizonIntensity d L c T) :=
          lintegral_mono fun q => Hpair_le hL ha M p q
        _ = horizonIntensity d L c T {q : SpaceTime d | torusDist L q.1 p.1 ≤ 2 * a * T} *
              (occInd L a M j p * Kup d a T A n p.2) := by
          rw [lintegral_mul_const _ (measurable_one.indicator hS), lintegral_indicator_one hS]
        _ ≤ _ := by
          gcongr
          exact horizonIntensity_ball_le hL hc hR p.1
    _ = ENNReal.ofReal (c * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T) *
          ∫⁻ p, occInd L a M j p * Kup d a T A n p.2 ∂(horizonIntensity d L c T) :=
      lintegral_const_mul _ ((measurable_occInd L a M j).mul
        ((measurable_Kup d a T A n).comp measurable_snd))
    _ ≤ _ := by
      gcongr
      exact lintegral_occInd_Kup_le ha hA M

/-! ### One level of the Poisson recursion -/

private theorem update_lt (e : Config d) {j i : ℕ} (m : Measure (SpaceTime d)) (hi : i < j) :
    Function.update e j m i = e i :=
  Function.update_of_ne hi.ne _ _

private theorem measurable_config_update (e : Config d) (j : ℕ) :
    Measurable (Function.update e j) :=
  measurable_update e

private theorem occInd_le_one (L a : ℝ) (M : Config d) (j : ℕ) (q : SpaceTime d) :
    occInd L a M j q ≤ 1 := by
  unfold occInd
  exact indicator_le_self' (fun _ _ => zero_le) q |>.trans (le_refl _)

private theorem lintegral_countingMeasure_ne_top {n : ℕ} (x : Fin n → SpaceTime d)
    {f : SpaceTime d → ℝ≥0} (hf : Measurable f) :
    ∫⁻ q, (f q : ℝ≥0∞) ∂(countingMeasure x) ≠ ∞ := by
  rw [lintegral_countingMeasure _ hf.coe_nnreal_ennreal]
  exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top

/-- The upper weight `max (T - r) 0`-version of the ball kernel. -/
private noncomputable def gUp (d : ℕ) (a T A : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Kc d a A n * (max (T - r) 0) ^ (d + n + 1))

private theorem measurable_gUp (d : ℕ) (a T A : ℝ) (n : ℕ) : Measurable (gUp d a T A n) := by
  unfold gUp
  fun_prop

private theorem gUp_eq_wt {a T A : ℝ} {n : ℕ} {s : ℝ} (hs : s ∈ Icc 0 T) :
    gUp d a T A n s = wt (Kc d a A n) (d + n + 1) T s := by
  unfold gUp wt
  rw [max_eq_left (sub_nonneg.2 hs.2)]

private theorem measurable_occInd_gUp (L a T A : ℝ) (n : ℕ) (e : Config d) (j : ℕ) :
    Measurable fun q : SpaceTime d => occInd L a e j q * gUp d a T A n q.2 :=
  (measurable_occInd L a e j).fun_mul ((measurable_gUp d a T A n).comp measurable_snd)

private theorem phi_succ_le_counting {L a T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (n j : ℕ) (e : Config d) {k : ℕ} (x : Fin k → SpaceTime d) :
    Phi L a T A n (j + 1) (Function.update e j (countingMeasure x)) ≤
      ∫⁻ q, occInd L a e j q * gUp d a T A n q.2 ∂(countingMeasure x) := by
  rw [lintegral_countingMeasure _ (measurable_occInd_gUp L a T A n e j)]
  refine (Phi_succ_le hL ha (Function.update_self j (countingMeasure x) e)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [occInd_congr (fun i hi => update_lt e _ hi)]
  gcongr
  exact Kup_le ha hA n _

/-- **Mean step**: Campbell's formula for one level. -/
private theorem mean_step {L a c T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (n j : ℕ) (e : Config d) :
    ∫⁻ m, Phi L a T A n (j + 1) (Function.update e j m)
        ∂poissonPointProcess (horizonIntensity d L c T) ≤
      Phi L a T (c * Kc d a A n) (d + n + 1) j e := by
  have hF : Measurable fun q : SpaceTime d => occInd L a e j q * gUp d a T A n q.2 :=
    (measurable_occInd L a e j).fun_mul ((measurable_gUp d a T A n).comp measurable_snd)
  calc
    ∫⁻ m, Phi L a T A n (j + 1) (Function.update e j m)
        ∂poissonPointProcess (horizonIntensity d L c T) ≤
        ∫⁻ m, ∫⁻ q, occInd L a e j q * gUp d a T A n q.2 ∂m
          ∂poissonPointProcess (horizonIntensity d L c T) := by
      refine lintegral_mono_ae (ae_poisson_of_counting _ (measurableSet_le
        ((measurable_Phi L a T A n (j + 1)).comp (measurable_config_update e j))
        (Measure.measurable_lintegral hF)) fun k => Eventually.of_forall fun x => ?_)
      exact phi_succ_le_counting hL ha hA n j e x
    _ = ∫⁻ q, occInd L a e j q * gUp d a T A n q.2 ∂(horizonIntensity d L c T) :=
      lintegral_lintegral _ hF
    _ = ENNReal.ofReal c * Phi L a T (Kc d a A n) (d + n + 1) j e :=
      lintegral_occInd_mul e (measurable_gUp d a T A n) fun s hs => gUp_eq_wt hs
    _ = _ := (Phi_const_mul hc _ _ _ _).symm

/-- **Upper step**: the Laplace functional of one level and the union bound. -/
private theorem up_step {L a c T A : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (n j : ℕ) (e : Config d) :
    ENNReal.ofReal (Real.exp (-(Phi L a T (c * Kc d a A n) (d + n + 1) j e).toReal)) ≤
      ∫⁻ m, ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal))
        ∂poissonPointProcess (horizonIntensity d L c T) := by
  have hKc := Kc_nonneg d ha hA n
  let f : SpaceTime d → ℝ≥0 := fun q => (occInd L a e j q * gUp d a T A n q.2).toNNReal
  have hfE (q : SpaceTime d) : (f q : ℝ≥0∞) = occInd L a e j q * gUp d a T A n q.2 :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (occInd_le_one L a e j q)) ENNReal.ofReal_ne_top)
  have hF : Measurable fun q : SpaceTime d => occInd L a e j q * gUp d a T A n q.2 :=
    (measurable_occInd L a e j).fun_mul ((measurable_gUp d a T A n).comp measurable_snd)
  have hf : Measurable f := hF.ennreal_toNNReal
  have hfν : ∫⁻ q, (f q : ℝ≥0∞) ∂(horizonIntensity d L c T) =
      Phi L a T (c * Kc d a A n) (d + n + 1) j e := by
    simp_rw [hfE]
    rw [lintegral_occInd_mul e (measurable_gUp d a T A n) fun s hs => gUp_eq_wt hs,
      Phi_const_mul hc]
  have hfin : ∫⁻ q, (f q : ℝ≥0∞) ∂(horizonIntensity d L c T) ≠ ∞ := by
    rw [hfν]
    exact Phi_ne_top hL.le hT (mul_nonneg hc hKc) _ _ _
  rw [← hfν]
  refine (poisson_laplace_ge _ hf hfin).trans (lintegral_mono_ae ?_)
  have hm1 : Measurable fun m : Measure (SpaceTime d) =>
      ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂m).toReal)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Measure.measurable_lintegral hf.coe_nnreal_ennreal).ennreal_toReal.neg)
  have hm2 : Measurable fun m : Measure (SpaceTime d) =>
      ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_Phi L a T A n (j + 1)).comp
        (measurable_config_update e j)).ennreal_toReal.neg))
  refine ae_poisson_of_counting _ (measurableSet_le hm1 hm2) fun k =>
    Eventually.of_forall fun x => ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  apply neg_le_neg
  apply ENNReal.toReal_mono (lintegral_countingMeasure_ne_top x hf)
  simp_rw [hfE]
  exact phi_succ_le_counting hL ha hA n j e x

/-- The lower weight, the ball kernel at times in `[0, T]`. -/
private noncomputable def gLow (d : ℕ) (a T A : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Icc 0 T).indicator (fun r => Kc d a A n * (T - r) ^ (d + n + 1)) r)

private theorem measurable_gLow (d : ℕ) (a T A : ℝ) (n : ℕ) : Measurable (gLow d a T A n) :=
  ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun r : ℝ =>
    Kc d a A n * (T - r) ^ (d + n + 1)).indicator measurableSet_Icc)

private theorem gLow_eq_wt {a T A : ℝ} {n : ℕ} {s : ℝ} (hs : s ∈ Icc 0 T) :
    gLow d a T A n s = wt (Kc d a A n) (d + n + 1) T s := by
  unfold gLow wt
  rw [indicator_of_mem hs]

private theorem gLow_le {a T A δ : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hT : 0 ≤ T) {n : ℕ}
    (hsmall : Kc d a A n * T ^ (d + n + 1) ≤ δ) (r : ℝ) : gLow d a T A n r ≤ ENNReal.ofReal δ := by
  unfold gLow
  apply ENNReal.ofReal_le_ofReal
  by_cases hr : r ∈ Icc 0 T
  · rw [indicator_of_mem hr]
    refine le_trans ?_ hsmall
    have h1 : 0 ≤ T - r := sub_nonneg.2 hr.2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 (by linarith [hr.1]) _)
      (Kc_nonneg d ha hA n)
  · rw [indicator_of_notMem hr]
    exact (mul_nonneg (Kc_nonneg d ha hA n) (pow_nonneg hT _)).trans hsmall

private theorem occInd_gLow_le_Kdn {L a T A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hTL : a * T < L / 2)
    {n : ℕ} (M : Config d) (j : ℕ) (q : SpaceTime d) :
    occInd L a M j q * gLow d a T A n q.2 ≤
      {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator 1 q * Kdn d L a T A n q.2 := by
  unfold occInd
  by_cases hocc : occupied L a M j q
  · by_cases hr : q.2 ∈ Icc 0 T
    · rw [indicator_of_mem (show q ∈ {q | occupied L a M j q} from hocc),
        indicator_of_mem (show q ∈ {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2} from
          ⟨hocc, hr.1⟩)]
      simp only [Pi.one_apply, one_mul]
      unfold gLow
      rw [indicator_of_mem hr]
      exact Kdn_ge ha hA hTL n hr.1 hr.2
    · unfold gLow
      rw [indicator_of_notMem hr, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
  · rw [indicator_of_notMem (show q ∉ {q | occupied L a M j q} from hocc), zero_mul]
    exact zero_le

private theorem jInd_le_one (L a : ℝ) (M : Config d) (j : ℕ) (q : SpaceTime d) (s : ℝ) :
    jInd L a M j q s ≤ 1 := by
  unfold jInd
  exact indicator_le_self _ _ _

private theorem Hpair_le_const {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A) (n : ℕ)
    (M : Config d) (j : ℕ) (p q : SpaceTime d) :
    Hpair L a T A n M j p q ≤
      ENNReal.ofReal (L ^ d) * ENNReal.ofReal (A * T ^ (n + 1) / (n + 1)) := by
  unfold Hpair
  rw [← setLIntegral_wt hA n hT, ← lintegral_const_mul _ (measurable_wt A n T)]
  refine lintegral_mono fun s => ?_
  have h1 := jInd_le_one L a M j p s
  have h2 := jInd_le_one L a M j q s
  have h3 : volume (bset L a p s ∩ bset L a q s) ≤ ENNReal.ofReal (L ^ d) := by
    rw [← volume_cube_eq hL]
    exact measure_mono fun y hy => hy.1.1
  calc
    jInd L a M j p s * jInd L a M j q s * volume (bset L a p s ∩ bset L a q s) * wt A n T s ≤
        1 * 1 * ENNReal.ofReal (L ^ d) * wt A n T s := by gcongr
    _ = _ := by rw [one_mul, one_mul]

private theorem Hpair_ne_top {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A) (n : ℕ)
    (M : Config d) (j : ℕ) (p q : SpaceTime d) : Hpair L a T A n M j p q ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (Hpair_le_const hL hT hA n M j p q)

/-- The expected-overlap functional `∑_{i ≠ i'} h(x_i, x_{i'})` of a configuration. -/
private noncomputable def overlap (L a T A : ℝ) (n : ℕ) (e : Config d) (j : ℕ)
    (m : Measure (SpaceTime d)) : ℝ≥0∞ :=
  nlint m (fun p => nlint m (Hpair L a T A n e j p) - Hpair L a T A n e j p p)

private theorem measurable_overlap (L a T A : ℝ) (n : ℕ) (e : Config d) (j : ℕ) :
    Measurable (overlap L a T A n e j) := by
  have hH := measurable_Hpair L a T A n e j
  have h1 : Measurable fun x : Measure (SpaceTime d) × SpaceTime d =>
      nlint x.1 (Hpair L a T A n e j x.2) :=
    measurable_nlint measurable_fst (f := fun x q => Hpair L a T A n e j x.2 q)
      (hH.comp (measurable_fst.snd.prodMk measurable_snd))
  have h2 : Measurable fun x : Measure (SpaceTime d) × SpaceTime d =>
      Hpair L a T A n e j x.2 x.2 :=
    hH.comp (measurable_snd.prodMk measurable_snd)
  exact measurable_nlint measurable_id (f := fun m p =>
    nlint m (Hpair L a T A n e j p) - Hpair L a T A n e j p p) (h1.sub h2)

private theorem overlap_countingMeasure {L a T A : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (n : ℕ) (e : Config d) (j : ℕ) {k : ℕ} (x : Fin k → SpaceTime d) :
    overlap L a T A n e j (countingMeasure x) =
      ∑ i, ∑ i' ∈ Finset.univ.erase i, Hpair L a T A n e j (x i) (x i') := by
  have hH := measurable_Hpair L a T A n e j
  have hp (p : SpaceTime d) : Measurable (Hpair L a T A n e j p) :=
    hH.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable fun p => nlint (countingMeasure x) (Hpair L a T A n e j p) -
      Hpair L a T A n e j p p :=
    (measurable_nlint measurable_const (f := fun p q => Hpair L a T A n e j p q) hH).sub
      (hH.comp (measurable_id.prodMk measurable_id))
  unfold overlap
  rw [nlint_countingMeasure x hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nlint_countingMeasure x (hp (x i)), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ENNReal.add_sub_cancel_left (Hpair_ne_top hL hT hA n e j _ _)]

/-- **Lower step**: the Laplace functional of one level and the Bonferroni bound. -/
private theorem low_step {L a c T A δ : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hTL : a * T < L / 2) (hδ : δ ≤ 1) {n : ℕ}
    (hsmall : Kc d a A n * T ^ (d + n + 1) ≤ δ) (j : ℕ) (e : Config d) :
    ∫⁻ m, ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal))
        ∂poissonPointProcess (horizonIntensity d L c T) ≤
      ENNReal.ofReal (Real.exp (-((1 - δ) *
          (Phi L a T (c * Kc d a A n) (d + n + 1) j e).toReal))) +
        ENNReal.ofReal (c * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T) *
          Phi L a T (c * Kc d a A n) (d + n + 1) j e := by
  have hKc := Kc_nonneg d ha hA n
  have hδ0 : 0 ≤ δ := (mul_nonneg hKc (pow_nonneg hT _)).trans hsmall
  let ν := horizonIntensity d L c T
  let f : SpaceTime d → ℝ≥0 := fun q => (occInd L a e j q * gLow d a T A n q.2).toNNReal
  have hfE (q : SpaceTime d) : (f q : ℝ≥0∞) = occInd L a e j q * gLow d a T A n q.2 :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (occInd_le_one L a e j q)) ENNReal.ofReal_ne_top)
  have hF : Measurable fun q : SpaceTime d => occInd L a e j q * gLow d a T A n q.2 :=
    (measurable_occInd L a e j).fun_mul ((measurable_gLow d a T A n).comp measurable_snd)
  have hf : Measurable f := hF.ennreal_toNNReal
  have hfν : ∫⁻ q, (f q : ℝ≥0∞) ∂ν = Phi L a T (c * Kc d a A n) (d + n + 1) j e := by
    simp_rw [hfE]
    rw [lintegral_occInd_mul e (measurable_gLow d a T A n) fun s hs => gLow_eq_wt hs,
      Phi_const_mul hc]
  have hfin : ∫⁻ q, (f q : ℝ≥0∞) ∂ν ≠ ∞ := by
    rw [hfν]
    exact Phi_ne_top hL.le hT (mul_nonneg hc hKc) _ _ _
  have hfδ (q : SpaceTime d) : (f q : ℝ) ≤ δ := by
    have h1 : (f q : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
      rw [hfE]
      calc
        occInd L a e j q * gLow d a T A n q.2 ≤ 1 * ENNReal.ofReal δ :=
          mul_le_mul' (occInd_le_one L a e j q) (gLow_le ha hA hT hsmall q.2)
        _ = ENNReal.ofReal δ := one_mul _
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hδ0, ENNReal.coe_toReal] at h2
  have hm1 : Measurable fun m : Measure (SpaceTime d) =>
      ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂m).toReal)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Measure.measurable_lintegral hf.coe_nnreal_ennreal).ennreal_toReal.neg)
  have hm2 : Measurable fun m : Measure (SpaceTime d) =>
      ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_Phi L a T A n (j + 1)).comp
        (measurable_config_update e j)).ennreal_toReal.neg))
  have hpt : ∀ᵐ m ∂poissonPointProcess ν,
      ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal)) ≤
        ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂m).toReal)) +
          overlap L a T A n e j m := by
    refine ae_poisson_of_counting _ (measurableSet_le hm2
      (hm1.add (measurable_overlap L a T A n e j))) fun k => Eventually.of_forall fun x => ?_
    set M := Function.update e j (countingMeasure x)
    have hM : M j = countingMeasure x := Function.update_self j _ e
    have hlt : ∀ i < j, M i = e i := fun i hi => update_lt e _ hi
    have hS : ∫⁻ q, (f q : ℝ≥0∞) ∂(countingMeasure x) ≤
        Phi L a T A n (j + 1) M + overlap L a T A n e j (countingMeasure x) := by
      rw [lintegral_countingMeasure _ hf.coe_nnreal_ennreal,
        overlap_countingMeasure hL.le hT hA n e j x]
      calc
        ∑ i, (f (x i) : ℝ≥0∞) ≤ ∑ i, {q : SpaceTime d | occupied L a M j q ∧ 0 ≤ q.2}.indicator
            1 (x i) * Kdn d L a T A n (x i).2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hfE, ← occInd_congr hlt]
          exact occInd_gLow_le_Kdn ha hA hTL M j (x i)
        _ ≤ Phi L a T A n (j + 1) M +
            ∑ i, ∑ i' ∈ Finset.univ.erase i, Hpair L a T A n M j (x i) (x i') :=
          sum_Kdn_le hL ha hM
        _ = _ := by simp_rw [Hpair_congr hlt]
    have hΦ := Phi_ne_top (a := a) hL.le hT hA n (j + 1) M
    have hO : overlap L a T A n e j (countingMeasure x) ≠ ∞ := by
      rw [overlap_countingMeasure hL.le hT hA n e j x]
      exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun i' _ =>
        Hpair_ne_top hL.le hT hA n e j _ _
    have hSr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hΦ, hO⟩) hS
    rw [ENNReal.toReal_add hΦ hO] at hSr
    calc
      ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) M).toReal)) ≤
          ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂(countingMeasure x)).toReal) +
            (overlap L a T A n e j (countingMeasure x)).toReal) :=
        ENNReal.ofReal_le_ofReal (exp_neg_le_exp_neg_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg hSr)
      _ = _ := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hO]
  have hHC : ∀ p q, Hpair L a T A n e j p q ≤
      ENNReal.ofReal (L ^ d) * ENNReal.ofReal (A * T ^ (n + 1) / (n + 1)) :=
    Hpair_le_const hL.le hT hA n e j
  calc
    ∫⁻ m, ENNReal.ofReal (Real.exp (-(Phi L a T A n (j + 1) (Function.update e j m)).toReal))
        ∂poissonPointProcess ν ≤
        ∫⁻ m, (ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂m).toReal)) +
          overlap L a T A n e j m) ∂poissonPointProcess ν := lintegral_mono_ae hpt
    _ = ∫⁻ m, ENNReal.ofReal (Real.exp (-(∫⁻ q, (f q : ℝ≥0∞) ∂m).toReal))
          ∂poissonPointProcess ν + ∫⁻ m, overlap L a T A n e j m ∂poissonPointProcess ν :=
      lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal (Real.exp (-((1 - δ) * (∫⁻ q, (f q : ℝ≥0∞) ∂ν).toReal))) +
          ∫⁻ p, ∫⁻ q, Hpair L a T A n e j p q ∂ν ∂ν := by
      gcongr
      · exact poisson_laplace_le ν hf hfin hδ hfδ
      · exact (poisson_pair_lintegral ν (measurable_Hpair L a T A n e j)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hHC).le
    _ ≤ _ := by
      rw [hfν]
      gcongr
      refine (lintegral_Hpair_le hL ha hc hT hA e).trans_eq ?_
      rw [Phi_const_mul hc]

/-! ### Integrating out one level of the model -/

/-- The configuration of the mutation processes up to the horizon `T`. -/
private noncomputable def horizonConfig {Ω : Type*} (η : ℕ → ℕ → Ω → Measure (SpaceTime d))
    (N : ℕ) (T : ℝ) (ω : Ω) : Config d :=
  fun i => (η N (i + 1) ω).restrict {p | p.2 ≤ T}

private theorem aemeasurable_horizonConfig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {T : ℝ} (hT : 0 < T) : AEMeasurable (horizonConfig η N T) P :=
  AEMeasurable.of_eval fun i => aemeasurable_mutation_restrict (hM.poisson N _ (by omega))
    (horizonIntensity_pos (torusSide_pos_at hN) (hμ _ (by omega)) hT)

private theorem lintegral_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {T : ℝ} (hT : 0 < T) (j : ℕ) {F : Config d → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ m m' : Config d, (∀ i ≤ j, m i = m' i) → F m = F m') :
    ∫⁻ ω, F (horizonConfig η N T ω) ∂P =
      ∫⁻ ω, ∫⁻ m, F (Function.update (horizonConfig η N T ω) j m)
        ∂poissonPointProcess (horizonIntensity d (torusSide d N) (μ N (j + 1)) T) ∂P := by
  let L := torusSide d N
  let R (i : ℕ) (ω : Ω) := (η N (i + 1) ω).restrict {p | p.2 ≤ T}
  let ν := horizonIntensity d L (μ N (j + 1)) T
  let Early := (Finset.range j) → Measure (SpaceTime d)
  let early (ω : Ω) : Early := fun i => R i ω
  have hL : 0 < L := torusSide_pos_at hN
  have hc (i : ℕ) : 0 < μ N (i + 1) := hμ _ (by omega)
  have hmeas (i : ℕ) : AEMeasurable (R i) P :=
    aemeasurable_mutation_restrict (hM.poisson N _ (by omega)) (horizonIntensity_pos hL (hc i) hT)
  have hindep : iIndepFun R P :=
    (hM.indep N).comp (fun _ m => m.restrict {p | p.2 ≤ T})
      (fun _ => measurable_restrict_horizon T)
  have hearly : AEMeasurable early P := .of_eval fun i => hmeas i
  have hind : IndepFun early (R j) P := by
    have hdis : Disjoint (Finset.range j) {j} := Finset.disjoint_singleton_right.mpr (by simp)
    exact (hindep.indepFun_finset₀ _ _ hdis hmeas).comp measurable_id
      (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
  have hlaw : P.map (fun ω => (early ω, R j ω)) =
      (P.map early).prod (poissonPointProcess ν) := by
    rw [hind.map_prod_eq_prod_map_map hearly (hmeas j), hM.poisson N (j + 1) (by omega) T]
  let G : Early × Measure (SpaceTime d) → ℝ≥0∞ := fun p => F (combineConfiguration j p)
  have hG : Measurable G := hF.comp (measurable_combineConfiguration j)
  have h1 (ω : Ω) : F (horizonConfig η N T ω) = G (early ω, R j ω) := by
    refine hdep _ _ fun i hi => ?_
    by_cases hij : i < j
    · simp [combineConfiguration, hij, early, R, horizonConfig]
    · have he : i = j := by omega
      subst i
      simp [combineConfiguration, R, horizonConfig]
  have h2 (ω : Ω) (m : Measure (SpaceTime d)) :
      F (Function.update (horizonConfig η N T ω) j m) = G (early ω, m) := by
    refine hdep _ _ fun i hi => ?_
    by_cases hij : i < j
    · rw [update_lt _ _ hij]
      simp [combineConfiguration, hij, early, R, horizonConfig]
    · have he : i = j := by omega
      subst i
      simp [combineConfiguration]
  calc
    ∫⁻ ω, F (horizonConfig η N T ω) ∂P = ∫⁻ ω, G (early ω, R j ω) ∂P := by simp_rw [h1]
    _ = ∫⁻ p, G p ∂(P.map fun ω => (early ω, R j ω)) :=
      (lintegral_map' hG.aemeasurable (hearly.prodMk (hmeas j))).symm
    _ = ∫⁻ p, G p ∂((P.map early).prod (poissonPointProcess ν)) := by rw [hlaw]
    _ = ∫⁻ e, ∫⁻ m, G (e, m) ∂poissonPointProcess ν ∂(P.map early) :=
      lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ ω, ∫⁻ m, G (early ω, m) ∂poissonPointProcess ν ∂P :=
      lintegral_map' hG.lintegral_prod_right'.aemeasurable hearly
    _ = _ := by
      simp_rw [h2]
      rfl

/-! ### The recursion over the levels -/

/-- The deterministic value `V_j(A, n)` of the recursion, with rates `c i` of the level `i`. -/
private noncomputable def Vrec (d : ℕ) (L a T : ℝ) (c : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, A, n => L ^ d * (A * T ^ (n + 1) / (n + 1))
  | j + 1, A, n => Vrec d L a T c j (c j * Kc d a A n) (d + n + 1)

private theorem Vrec_const_mul (d : ℕ) (L a T : ℝ) (c : ℕ → ℝ) (j : ℕ) (t A : ℝ) (n : ℕ) :
    Vrec d L a T c j (t * A) n = t * Vrec d L a T c j A n := by
  induction j generalizing A n with
  | zero => simp only [Vrec]; ring
  | succ j ih =>
    simp only [Vrec]
    rw [Kc_const_mul, show c j * (t * Kc d a A n) = t * (c j * Kc d a A n) by ring, ih]

private theorem Vrec_nonneg {L a T : ℝ} {c : ℕ → ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hc : ∀ i, 0 ≤ c i) (j : ℕ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ Vrec d L a T c j A n := by
  induction j generalizing A n with
  | zero => simp only [Vrec]; positivity
  | succ j ih => exact ih (mul_nonneg (hc j) (Kc_nonneg d ha hA n)) _

/-- The smallness conditions of the lower recursion at every level. -/
private def Small (d : ℕ) (a T δ : ℝ) (c : ℕ → ℝ) : ℕ → ℝ → ℕ → Prop
  | 0, _, _ => True
  | j + 1, A, n => Kc d a A n * T ^ (d + n + 1) ≤ δ ∧
      Small d a T δ c j (c j * Kc d a A n) (d + n + 1)

private theorem Small_mono {a T δ : ℝ} {c : ℕ → ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hc : ∀ i, 0 ≤ c i) (j : ℕ) {A A' : ℝ} {n : ℕ} (hA' : 0 ≤ A') (hAA : A' ≤ A)
    (h : Small d a T δ c j A n) : Small d a T δ c j A' n := by
  induction j generalizing A A' n with
  | zero => trivial
  | succ j ih =>
    have hK : Kc d a A' n ≤ Kc d a A n := by
      unfold Kc
      have := (unitBallVolume_pos d).le
      gcongr
    refine ⟨le_trans (mul_le_mul_of_nonneg_right hK (pow_nonneg hT _)) h.1, ?_⟩
    exact ih (mul_nonneg (hc j) (Kc_nonneg d ha hA' n))
      (mul_le_mul_of_nonneg_left hK (hc j)) h.2

section Recursion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} {N : ℕ} {T a : ℝ}

private theorem measurable_expPhi (L a T A : ℝ) (n j : ℕ) :
    Measurable fun m : Config d => ENNReal.ofReal (Real.exp (-(Phi L a T A n j m).toReal)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_Phi L a T A n j).ennreal_toReal.neg)

private theorem Phi_dep (L a T A : ℝ) (n j : ℕ) (m m' : Config d) (h : ∀ i ≤ j, m i = m' i) :
    Phi L a T A (n) (j + 1) m = Phi L a T A n (j + 1) m' :=
  Phi_congr fun i hi => h i (by omega)

/-- **Mean recursion.** `E Φ_j(A, n) ≤ V_j(A, n)`. -/
private theorem mean_rec (hM : IsSpatialMutationModel P d μ η) (hN : 1 ≤ N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (hT : 0 < T) (ha : 0 ≤ a) (j : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (n : ℕ) :
    ∫⁻ ω, Phi (torusSide d N) a T A n j (horizonConfig η N T ω) ∂P ≤
      ENNReal.ofReal (Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j A n) := by
  have hL := torusSide_pos_at (d := d) hN
  induction j generalizing A n with
  | zero =>
    simp_rw [Phi_zero hL.le hT.le hA n]
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  | succ j ih =>
    have hc : 0 ≤ μ N (j + 1) := (hμ _ (by omega)).le
    rw [lintegral_level hM hN hμ hT j (measurable_Phi _ _ _ _ _ _) (Phi_dep _ _ _ _ _ _)]
    calc
      _ ≤ ∫⁻ ω, Phi (torusSide d N) a T (μ N (j + 1) * Kc d a A n) (d + n + 1) j
          (horizonConfig η N T ω) ∂P :=
        lintegral_mono fun ω => mean_step hL ha hc hA n j _
      _ ≤ _ := ih (mul_nonneg hc (Kc_nonneg d ha hA n)) _

/-- **Upper recursion.** `E exp(-Φ_j(A, n)) ≥ exp(-V_j(A, n))`. -/
private theorem up_rec (hM : IsSpatialMutationModel P d μ η) (hN : 1 ≤ N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (hT : 0 < T) (ha : 0 ≤ a) (j : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (n : ℕ) :
    ENNReal.ofReal (Real.exp (-Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j A n)) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T A n j
        (horizonConfig η N T ω)).toReal)) ∂P := by
  have hL := torusSide_pos_at (d := d) hN
  induction j generalizing A n with
  | zero =>
    simp_rw [Phi_zero hL.le hT.le hA n]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]
    rfl
  | succ j ih =>
    have hc : 0 ≤ μ N (j + 1) := (hμ _ (by omega)).le
    rw [lintegral_level hM hN hμ hT j (measurable_expPhi _ _ _ _ _ _) fun m m' h => by
      rw [Phi_dep _ _ _ _ _ _ m m' h]]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T (μ N (j + 1) * Kc d a A n)
          (d + n + 1) j (horizonConfig η N T ω)).toReal)) ∂P :=
        ih (mul_nonneg hc (Kc_nonneg d ha hA n)) _
      _ ≤ _ := lintegral_mono fun ω => up_step hL ha hc hT.le hA n j _

/-- **Lower recursion.**
`E exp(-Φ_j(A, n)) ≤ exp(-(1 - δ)^j V_j(A, n)) + j ε V_j(A, n)`. -/
private theorem low_rec (hM : IsSpatialMutationModel P d μ η) (hN : 1 ≤ N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (hT : 0 < T) (ha : 0 ≤ a) {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1) (hTL : a * T < torusSide d N / 2)
    (j : ℕ)
    (hε : ∀ i < j, μ N (i + 1) * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T ≤ ε)
    {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (hS : Small d a T δ (fun i => μ N (i + 1)) j A n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T A n j
        (horizonConfig η N T ω)).toReal)) ∂P ≤
      ENNReal.ofReal (Real.exp (-((1 - δ) ^ j *
          Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j A n))) +
        ENNReal.ofReal (j * ε * Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j A n) := by
  have hL := torusSide_pos_at (d := d) hN
  have hcall (i : ℕ) : 0 ≤ μ N (i + 1) := (hμ _ (by omega)).le
  have hRm := aemeasurable_horizonConfig hM hN hμ hT
  induction j generalizing A n with
  | zero =>
    simp_rw [Phi_zero hL.le hT.le hA n]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, add_zero]
    rfl
  | succ j ih =>
    have hc := hcall j
    have hγ := (unitBallVolume_pos d).le
    have hεj0 : 0 ≤ μ N (j + 1) * (EuclideanLaplacian.unitBallVolume d * (2 * a * T) ^ d) * T := by
      have : 0 ≤ 2 * a * T := by positivity
      positivity
    have hK := Kc_nonneg d ha hA n
    set X := μ N (j + 1) * Kc d a A n with hX
    have hX0 : 0 ≤ X := mul_nonneg hc hK
    set V := Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j X (d + n + 1) with hV
    have hV0 : 0 ≤ V := Vrec_nonneg hL.le ha hT.le hcall j hX0 _
    have hVs : Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) (j + 1) A n = V := rfl
    have h1δ : 0 ≤ 1 - δ := by linarith
    rw [lintegral_level hM hN hμ hT j (measurable_expPhi _ _ _ _ _ _) fun m m' h => by
      rw [Phi_dep _ _ _ _ _ _ m m' h], hVs]
    have hconv (m : Config d) : (1 - δ) * (Phi (torusSide d N) a T X (d + n + 1) j m).toReal =
        (Phi (torusSide d N) a T ((1 - δ) * X) (d + n + 1) j m).toReal := by
      rw [Phi_const_mul h1δ, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δ]
    have hS' : Small d a T δ (fun i => μ N (i + 1)) j ((1 - δ) * X) (d + n + 1) :=
      Small_mono ha hT.le hcall j (mul_nonneg h1δ hX0) (by nlinarith) hS.2
    calc
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T ((1 - δ) * X) (d + n + 1) j
            (horizonConfig η N T ω)).toReal)) +
          ENNReal.ofReal (μ N (j + 1) * (EuclideanLaplacian.unitBallVolume d *
            (2 * a * T) ^ d) * T) *
            Phi (torusSide d N) a T X (d + n + 1) j (horizonConfig η N T ω)) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (low_step hL ha hc hT.le hA hTL hδ hS.1 j _).trans_eq ?_
        rw [hconv]
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T ((1 - δ) * X) (d + n + 1) j
            (horizonConfig η N T ω)).toReal)) ∂P +
          ENNReal.ofReal (μ N (j + 1) * (EuclideanLaplacian.unitBallVolume d *
            (2 * a * T) ^ d) * T) *
            ∫⁻ ω, Phi (torusSide d N) a T X (d + n + 1) j (horizonConfig η N T ω) ∂P := by
        have hae : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T
            ((1 - δ) * X) (d + n + 1) j (horizonConfig η N T ω)).toReal))) P :=
          (measurable_expPhi _ _ _ _ _ _).comp_aemeasurable hRm
        rw [lintegral_add_left' hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (ENNReal.ofReal (Real.exp (-((1 - δ) ^ j *
            Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j ((1 - δ) * X) (d + n + 1)))) +
          ENNReal.ofReal (j * ε *
            Vrec d (torusSide d N) a T (fun i => μ N (i + 1)) j ((1 - δ) * X) (d + n + 1))) +
          ENNReal.ofReal (μ N (j + 1) * (EuclideanLaplacian.unitBallVolume d *
            (2 * a * T) ^ d) * T) * ENNReal.ofReal V := by
        gcongr
        · exact ih (fun i hi => hε i (by omega)) (mul_nonneg h1δ hX0) _ hS'
        · exact mean_rec hM hN hμ hT ha j hX0 _
      _ ≤ _ := by
        rw [Vrec_const_mul, ← hV, add_assoc]
        refine add_le_add (le_of_eq ?_) ?_
        · congr 3
          ring
        · have hε0 : 0 ≤ ε := hεj0.trans (hε j (by omega))
          rw [← ENNReal.ofReal_mul hεj0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h2 := hε j (by omega)
          push_cast
          have h3 : (j : ℝ) * ε * ((1 - δ) * V) ≤ j * ε * V := by
            have : (0 : ℝ) ≤ j * ε := by positivity
            have h4 : (1 - δ) * V ≤ V := by nlinarith
            exact mul_le_mul_of_nonneg_left h4 this
          nlinarith

end Recursion

/-! ### The probability that no type-`(j + 1)` site exists by time `T` -/

private theorem ae_horizonConfig_atomic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ i, IsAtomicConfiguration (horizonConfig η N T ω i) := by
  refine ae_all_iff.mpr fun i => ?_
  have hmeas : AEMeasurable (fun ω => (η N (i + 1) ω).restrict {p | p.2 ≤ T}) P :=
    aemeasurable_mutation_restrict (hM.poisson N _ (by omega))
      (horizonIntensity_pos (torusSide_pos_at hN) (hμ _ (by omega)) hT)
  apply (ae_map_iff hmeas measurableSet_atomicConfiguration).mp
  rw [hM.poisson N (i + 1) (by omega) T]
  exact ae_poisson_atomicConfiguration _

private theorem normalizedKernel_eq_zero_iff {E : Type*} [MeasurableSpace E] {m : Measure E}
    (hm : m univ ≠ ∞) (A : Set E) : normalizedKernel E m A = 0 ↔ m A = 0 := by
  change (m univ)⁻¹ * m A = 0 ↔ _
  rw [mul_eq_zero, ENNReal.inv_eq_zero]
  simp [hm]

private theorem horizonIntensity_occupied_le_time {L a c T : ℝ} (hc : 0 ≤ c) (j : ℕ)
    (e : Config d) :
    horizonIntensity d L c T {q : SpaceTime d | q.2 ≤ T ∧ occupied L a e j q} =
      Phi L a T c 0 j e := by
  have hA : MeasurableSet {q : SpaceTime d | q.2 ≤ T ∧ occupied L a e j q} :=
    (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_occupied_section L a e j)
  have hg : Measurable ((Iic T).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Iic
  have hpt (q : SpaceTime d) : {q : SpaceTime d | q.2 ≤ T ∧ occupied L a e j q}.indicator 1 q =
      occInd L a e j q * (Iic T).indicator 1 q.2 := by
    unfold occInd
    by_cases h1 : q.2 ≤ T <;> by_cases h2 : occupied L a e j q <;>
      simp [indicator, h1, h2]
  rw [← lintegral_indicator_one hA]
  simp_rw [hpt]
  rw [lintegral_occInd_mul (A := 1) (n := 0) e hg fun s hs => by
    rw [indicator_of_mem (show s ∈ Iic T from hs.2)]
    simp [wt], ← Phi_const_mul hc, mul_one]

/-- `P(ψ_{j+1}(T) = ∅) = E exp(-μ_{j+1} ∫_0^T |ψ_j(s)| ds)`. -/
private theorem measure_typeAtLeast_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (j : ℕ) :
    P {ω | ¬(typeAtLeast (torusSide d N) a (fun i => atoms (η N i ω)) (j + 1) T).Nonempty} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Phi (torusSide d N) a T (μ N (j + 1)) 0 j
        (horizonConfig η N T ω)).toReal)) ∂P := by
  let L := torusSide d N
  let R := horizonConfig η N T
  let S : Set (Config d) := {m | ¬occurred L a T m (j + 1)}
  have hS : MeasurableSet S := (measurableSet_occurred L a T (j + 1)).compl
  have hRm := aemeasurable_horizonConfig hM hN hμ hT
  have hc : 0 ≤ μ N (j + 1) := (hμ _ (by omega)).le
  have h1 : P {ω | ¬(typeAtLeast L a (fun i => atoms (η N i ω)) (j + 1) T).Nonempty} =
      P (R ⁻¹' S) := by
    refine measure_congr ?_
    filter_upwards [ae_horizonConfig_atomic hM hN hμ hT] with ω hω
    change (¬(typeAtLeast L a (fun i => atoms (η N i ω)) (j + 1) T).Nonempty) ↔
      ¬occurred L a T (horizonConfig η N T ω) (j + 1)
    exact not_congr (occurred_iff_horizon (L := L) (a := a) (t := T) (H := T)
      (m := fun i => η N i ω) hω ha.le le_rfl (j + 1)).symm
  have h2 : P (R ⁻¹' S) = ∫⁻ ω, S.indicator 1 (R ω) ∂P := by
    rw [← lintegral_map' (measurable_one.indicator hS).aemeasurable hRm,
      lintegral_indicator_one hS, Measure.map_apply_of_aemeasurable hRm hS]
  have hdep : ∀ m m' : Config d, (∀ i ≤ j, m i = m' i) →
      S.indicator (1 : Config d → ℝ≥0∞) m = S.indicator 1 m' := by
    intro m m' h
    have he : m ∈ S ↔ m' ∈ S := not_congr (occurred_congr fun i hi => h i (by omega))
    by_cases hm : m ∈ S
    · rw [indicator_of_mem hm, indicator_of_mem (he.1 hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h' => hm (he.2 h'))]
  rw [h1, h2, lintegral_level hM hN hμ hT j (measurable_one.indicator hS) hdep]
  refine lintegral_congr fun ω => ?_
  let e := R ω
  let A : Set (SpaceTime d) := {q | q.2 ≤ T ∧ occupied L a e j q}
  have hA : MeasurableSet A := (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_occupied_section L a e j)
  have hpre : MeasurableSet (Function.update e j ⁻¹' S) :=
    hS.preimage (measurable_config_update e j)
  have hset : Function.update e j ⁻¹' S =ᵐ[poissonPointProcess (horizonIntensity d L
      (μ N (j + 1)) T)] {m : Measure (SpaceTime d) | m A = 0} := by
    filter_upwards [ae_poisson_finite (horizonIntensity d L (μ N (j + 1)) T)] with m hm
    have hocc : occurred L a T (Function.update e j m) (j + 1) ↔
        normalizedKernel (SpaceTime d) m A ≠ 0 := by
      have hA' : {q | q.2 ≤ T ∧ occupied L a (Function.update e j m) j q} = A := by
        ext q
        exact and_congr_right fun _ => occupied_congr (fun i hi => update_lt e m hi) q
      change normalizedKernel (SpaceTime d) (Function.update e j m j)
        {q | q.2 ≤ T ∧ occupied L a (Function.update e j m) j q} ≠ 0 ↔ _
      rw [Function.update_self, hA']
    change (¬occurred L a T (Function.update e j m) (j + 1)) ↔ (m A = 0)
    rw [hocc, not_not, normalizedKernel_eq_zero_iff hm]
  change ∫⁻ m, S.indicator 1 (Function.update e j m) ∂_ = _
  have hind : (fun m => S.indicator (1 : Config d → ℝ≥0∞) (Function.update e j m)) =
      (Function.update e j ⁻¹' S).indicator 1 := by
    funext m
    by_cases hm : Function.update e j m ∈ S
    · rw [indicator_of_mem hm, indicator_of_mem (show m ∈ Function.update e j ⁻¹' S from hm)]
      rfl
    · rw [indicator_of_notMem hm,
        indicator_of_notMem (show m ∉ Function.update e j ⁻¹' S from hm)]
  rw [hind, lintegral_indicator_one hpre, measure_congr hset, poisson_void _ hA, measureReal_def,
    horizonIntensity_occupied_le_time hc j e]

/-! ### Closed form of the recursion -/

private theorem Vrec_eq (L a T : ℝ) (c : ℕ → ℝ) (j : ℕ) (A : ℝ) (n : ℕ) :
    Vrec d L a T c j A n = L ^ d * A * (∏ i ∈ Finset.range j, c i) *
      (EuclideanLaplacian.unitBallVolume d * a ^ d) ^ j *
      (((n ! * (d !) ^ j : ℕ) : ℝ) / ((n + j * (d + 1) + 1)! : ℝ)) *
      T ^ (n + j * (d + 1) + 1) := by
  induction j generalizing A n with
  | zero =>
    simp only [Vrec, Finset.range_zero, Finset.prod_empty, pow_zero, zero_mul, add_zero, mul_one]
    rw [Nat.factorial_succ]
    push_cast
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  | succ j ih =>
    simp only [Vrec]
    rw [ih, Finset.prod_range_succ]
    have he : d + n + 1 + j * (d + 1) + 1 = n + (j + 1) * (d + 1) + 1 := by ring
    rw [he]
    unfold Kc
    push_cast
    have h1 : ((d + n + 1)! : ℝ) ≠ 0 := by positivity
    have h2 : ((n + (j + 1) * (d + 1) + 1)! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem prod_Icc_one_eq_prod_range (f : ℕ → ℝ) (m : ℕ) :
    ∏ i ∈ Finset.Icc 1 m, f i = ∏ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- The value of the recursion at the time scale `β_K` is the exponent of `nucleationLimit`. -/
private theorem Vrec_beta {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    Vrec d (torusSide d N) (α N) (beta d α μ K N * t) (fun i => μ N (i + 1)) (K - 1) (μ N K) 0 =
      EuclideanLaplacian.unitBallVolume d ^ (K - 1) * (d ! : ℝ) ^ (K - 1) /
        (((K - 1) * d + K)! : ℝ) * t ^ ((K - 1) * d + K) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod := Finset.prod_pos (s := Finset.Icc 1 (m + 1))
    (fun i hi => hμ i (Finset.mem_Icc.mp hi).1)
  have hb := beta_nat_pow (d := d) (α := α) (μ := μ) (j := m + 1) (by omega) hN hα hμ
  simp only [Nat.add_sub_cancel] at hb
  have hexp : 0 + m * (d + 1) + 1 = m * d + (m + 1) := by ring
  rw [Vrec_eq, hexp, mul_pow (beta d α μ (m + 1) N) t, hb, torusSide_nat_pow hd,
    show ∏ i ∈ Finset.range m, μ N (i + 1) = (∏ i ∈ Finset.Icc 1 (m + 1), μ N i) / μ N (m + 1) by
      rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ]
      have := hμ (m + 1) (by omega)
      field_simp]
  have hμm := hμ (m + 1) (by omega)
  push_cast
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  have h1 : ((m * d + (m + 1))! : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← pow_mul]
  field_simp
  ring

private theorem nucleationLimit_eq (d K : ℕ) (t : ℝ) :
    nucleationLimit d K t = Real.exp (-(EuclideanLaplacian.unitBallVolume d ^ (K - 1) *
      (d ! : ℝ) ^ (K - 1) / (((K - 1) * d + K)! : ℝ) * t ^ ((K - 1) * d + K))) := rfl

/-! ### Smallness of the weights -/

private theorem Kc_rec_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {c A : ℝ} (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hc1 : c * (EuclideanLaplacian.unitBallVolume d * a ^ d * T ^ (d + 1)) ≤ 1)
    (n : ℕ) :
    Kc d a (c * Kc d a A n) (d + n + 1) * T ^ (d + (d + n + 1) + 1) ≤
      Kc d a A n * T ^ (d + n + 1) := by
  have hγ := (unitBallVolume_pos d).le
  have hK := Kc_nonneg d ha hA n
  have hr0 : (0 : ℝ) ≤ ((d ! * (d + n + 1)! : ℕ) : ℝ) / ((d + (d + n + 1) + 1)! : ℝ) := by
    positivity
  have hr1 : ((d ! * (d + n + 1)! : ℕ) : ℝ) / ((d + (d + n + 1) + 1)! : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add d (d + n + 1))).trans
      (Nat.factorial_le (by omega))
  have heq : Kc d a (c * Kc d a A n) (d + n + 1) * T ^ (d + (d + n + 1) + 1) =
      (c * (EuclideanLaplacian.unitBallVolume d * a ^ d * T ^ (d + 1))) *
        (Kc d a A n * T ^ (d + n + 1)) *
        (((d ! * (d + n + 1)! : ℕ) : ℝ) / ((d + (d + n + 1) + 1)! : ℝ)) := by
    unfold Kc
    rw [show d + (d + n + 1) + 1 = (d + n + 1) + (d + 1) by ring, pow_add]
    ring
  rw [heq]
  have hx0 : 0 ≤ c * (EuclideanLaplacian.unitBallVolume d * a ^ d * T ^ (d + 1)) := by
    positivity
  have hy0 : 0 ≤ Kc d a A n * T ^ (d + n + 1) := mul_nonneg hK (pow_nonneg hT _)
  calc
    _ ≤ 1 * (Kc d a A n * T ^ (d + n + 1)) * 1 := by gcongr
    _ = _ := by ring

private theorem Small_of_le {a T δ : ℝ} {c : ℕ → ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (j : ℕ)
    (hc : ∀ i < j, 0 ≤ c i ∧ c i * (EuclideanLaplacian.unitBallVolume d * a ^ d * T ^ (d + 1)) ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (htop : Kc d a A n * T ^ (d + n + 1) ≤ δ) :
    Small d a T δ c j A n := by
  induction j generalizing A n with
  | zero => trivial
  | succ j ih =>
    refine ⟨htop, ih (fun i hi => hc i (by omega))
      (mul_nonneg (hc j (by omega)).1 (Kc_nonneg d ha hA n)) ?_⟩
    exact (Kc_rec_le ha hT (hc j (by omega)).1 hA (hc j (by omega)).2 n).trans htop

/-! ### The nucleation limit at the last nucleation index -/

section Nucleation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}

omit [MeasurableSpace Ω] in
private theorem waitingTime_gt_subset {N K : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) {s t : ℝ}
    (ht : 0 < t) (hst : s < t) :
    {ω | t < waitingTime α η N K ω} ⊆
      {ω | ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) K s).Nonempty} := by
  intro ω hω hne
  exact (not_le.2 hω) (firstTime_le_of_occupied (torusSide_pos_at hN) hα ht hst hne)

private theorem empty_ae_subset_waitingTime_gt (hM : IsSpatialMutationModel P d μ η) {N K : ℕ}
    (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) {s t : ℝ} (hst : t < s) :
    {ω | ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) K s).Nonempty} ≤ᵐ[P]
      {ω | t < waitingTime α η N K ω} := by
  filter_upwards [ae_exists_positive_volume hM hN hα hμ] with ω hω hempty
  change t < firstTime (torusSide d N) (α N) (fun i => atoms (η N i ω)) K
  refine hst.trans_le (le_csInf (hω K) fun u hu => ?_)
  by_contra hus
  push Not at hus
  have hsub := typeAtLeast_mono (L := torusSide d N) (pts := fun i => atoms (η N i ω)) hα.le K
    hus.le
  have h0 : typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) K s = ∅ :=
    not_nonempty_iff_eq_empty.mp hempty
  rw [h0, subset_empty_iff] at hsub
  have hu2 : 0 < volume (typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) K u) :=
    hu.2
  rw [hsub, measure_empty] at hu2
  exact lt_irrefl _ hu2

/-- **Lower bound at a fixed `N`.** `P(σ_K > β_K t) ≥ nucleationLimit d K t'` for `t < t'`. -/
private theorem prob_waitingTime_gt_ge (hd : 1 ≤ d) (hM : IsSpatialMutationModel P d μ η)
    {N K : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (hK : 1 ≤ K)
    {t t' : ℝ} (ht' : 0 < t') (htt : t < t') :
    nucleationLimit d K t' ≤ P.real {ω | beta d α μ K N * t < waitingTime α η N K ω} := by
  have hb : 0 < beta d α μ K N := beta_pos_at hN hα hμ
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hT : 0 < beta d α μ (j + 1) N * t' := mul_pos hb ht'
  have hP := measure_typeAtLeast_empty (η := η) (P := P) hM hN hμ hα hT j
  have hup := up_rec (P := P) (η := η) hM hN hμ hT hα.le j (A := μ N (j + 1))
    (hμ _ (by omega)).le 0
  have hV := Vrec_beta (μ := μ) hd hN hα hμ (K := j + 1) (by omega) t'
  simp only [Nat.add_sub_cancel] at hV
  rw [hV, ← hP] at hup
  have hmono : P {ω | ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) (j + 1)
      (beta d α μ (j + 1) N * t')).Nonempty} ≤
      P {ω | beta d α μ (j + 1) N * t < waitingTime α η N (j + 1) ω} :=
    measure_mono_ae (empty_ae_subset_waitingTime_gt hM hN hα hμ
      (mul_lt_mul_of_pos_left htt hb))
  rw [nucleationLimit_eq]
  simp only [Nat.add_sub_cancel]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hup.trans hmono)

/-- **Upper bound at a fixed `N`**, under the smallness conditions at the time scale `β_K t'`. -/
private theorem prob_waitingTime_gt_le (hd : 1 ≤ d) (hM : IsSpatialMutationModel P d μ η)
    {N K : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (hK : 1 ≤ K)
    {t t' : ℝ} (ht' : 0 < t') (htt : t' < t)
    (hTL : α N * (beta d α μ K N * t') < torusSide d N / 2)
    (hδ : Kc d (α N) (μ N K) 0 * (beta d α μ K N * t') ^ (d + 0 + 1) ≤ 1)
    (hlev : ∀ i < K - 1, μ N (i + 1) * (EuclideanLaplacian.unitBallVolume d * α N ^ d *
      (beta d α μ K N * t') ^ (d + 1)) ≤ 1) :
    P.real {ω | beta d α μ K N * t < waitingTime α η N K ω} ≤
      Real.exp (-((1 - Kc d (α N) (μ N K) 0 * (beta d α μ K N * t') ^ (d + 0 + 1)) ^ (K - 1) *
        (EuclideanLaplacian.unitBallVolume d ^ (K - 1) * (d ! : ℝ) ^ (K - 1) /
          (((K - 1) * d + K)! : ℝ) * t' ^ ((K - 1) * d + K)))) +
      (K - 1 : ℕ) * (∑ i ∈ Finset.range (K - 1), μ N (i + 1) *
          (EuclideanLaplacian.unitBallVolume d * (2 * α N * (beta d α μ K N * t')) ^ d) *
            (beta d α μ K N * t')) *
        (EuclideanLaplacian.unitBallVolume d ^ (K - 1) * (d ! : ℝ) ^ (K - 1) /
          (((K - 1) * d + K)! : ℝ) * t' ^ ((K - 1) * d + K)) := by
  have hb : 0 < beta d α μ K N := beta_pos_at hN hα hμ
  set T := beta d α μ K N * t' with hTdef
  have hT : 0 < T := mul_pos hb ht'
  set δ := Kc d (α N) (μ N K) 0 * T ^ (d + 0 + 1) with hδdef
  set ε := ∑ i ∈ Finset.range (K - 1), μ N (i + 1) *
    (EuclideanLaplacian.unitBallVolume d * (2 * α N * T) ^ d) * T with hεdef
  have hδ0 : 0 ≤ δ := mul_nonneg (Kc_nonneg d hα.le (hμ K hK).le 0) (pow_nonneg hT.le _)
  have hγ := (unitBallVolume_pos d).le
  have hterm (i : ℕ) : 0 ≤ μ N (i + 1) *
      (EuclideanLaplacian.unitBallVolume d * (2 * α N * T) ^ d) * T := by
    have := (hμ (i + 1) (by omega)).le
    have : 0 ≤ 2 * α N * T := by have := hα.le; positivity
    positivity
  have hε (i : ℕ) (hi : i < K - 1) : μ N (i + 1) *
      (EuclideanLaplacian.unitBallVolume d * (2 * α N * T) ^ d) * T ≤ ε :=
    Finset.single_le_sum (f := fun i => μ N (i + 1) *
      (EuclideanLaplacian.unitBallVolume d * (2 * α N * T) ^ d) * T)
      (fun i _ => hterm i) (Finset.mem_range.2 hi)
  have hS : Small d (α N) T δ (fun i => μ N (i + 1)) (K - 1) (μ N K) 0 :=
    Small_of_le hα.le hT.le (K - 1) (fun i hi => ⟨(hμ _ (by omega)).le, hlev i hi⟩)
      (hμ K hK).le le_rfl
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hS hε ⊢
  have hlow := low_rec (P := P) (η := η) hM hN hμ hT hα.le hδ0 hδ hTL j hε
    (hμ _ (by omega)).le 0 hS
  have hV := Vrec_beta (μ := μ) hd hN hα hμ (K := j + 1) (by omega) t'
  simp only [Nat.add_sub_cancel] at hV
  rw [← hTdef] at hV
  rw [hV, ← measure_typeAtLeast_empty hM hN hμ hα hT j] at hlow
  have hsub := waitingTime_gt_subset (η := η) (K := j + 1) hN hα (mul_pos hb (ht'.trans htt))
    (mul_lt_mul_of_pos_left htt hb)
  have hVnn : 0 ≤ EuclideanLaplacian.unitBallVolume d ^ j * (d ! : ℝ) ^ j /
      ((j * d + (j + 1))! : ℝ) * t' ^ (j * d + (j + 1)) := by positivity
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun i _ => hterm i
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)] at hlow
  calc
    P.real {ω | beta d α μ (j + 1) N * t < waitingTime α η N (j + 1) ω} ≤
        P.real {ω | ¬(typeAtLeast (torusSide d N) (α N) (fun i => atoms (η N i ω)) (j + 1)
          T).Nonempty} := measureReal_mono hsub
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) hlow

end Nucleation

/-- **Waiting time at a nucleation index.** Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all
`N` and all `i ≥ 1`, and let `η` be a spatial mutation model (`IsSpatialMutationModel`) under
a probability measure `P`, with asymptotically increasing rates (`AsympIncreasing`) and
`μ_1 ≫ α / N^{(d+1)/d}`. If `K ∈ nucleationSet d α μ`, that is, `K ≥ 2` and
`μ_K ≪ 1 / (α^d β_{K-1}^{d+1})`, then for every `t > 0`,
`P(σ_K > β_K t) → nucleationLimit d K t` as `N → ∞`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 3. -/
public theorem tendsto_waitingTime_nucleation_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hd : 1 ≤ d) (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) {K : ℕ}
    (hK : K ∈ nucleationSet d α μ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ K N * t < waitingTime α η N K ω}) atTop
      (𝓝 (nucleationLimit d K t)) := by
  have hK1 : 1 ≤ K := by have := hK.1; omega
  have hcont := continuous_nucleationLimit d K
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun b hb => ?_⟩
  · have h1 : ∀ᶠ s in 𝓝[>] t, a' < nucleationLimit d K s :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds ha')
    have h2 : ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t := self_mem_nhdsWithin
    obtain ⟨t', ht'a, ht't⟩ := (h1.and h2).exists
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact lt_of_lt_of_le ht'a
      (prob_waitingTime_gt_ge hd hM hN (hα N) (hμ N) hK1 (ht.trans ht't) ht't)
  · have h1 : ∀ᶠ s in 𝓝[<] t, nucleationLimit d K s < b :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hb)
    have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
    obtain ⟨t', ht'b, ht't⟩ := (h1.and h2).exists
    have ht'0 : 0 < t' := ht't.1
    set V := EuclideanLaplacian.unitBallVolume d ^ (K - 1) * (d ! : ℝ) ^ (K - 1) /
      (((K - 1) * d + K)! : ℝ) * t' ^ ((K - 1) * d + K) with hVdef
    have hγ := (unitBallVolume_pos d).le
    have hr (i : ℕ) (hi : 1 ≤ i) (hiK : i ≤ K) :
        Tendsto (fun N => μ N i * (α N ^ d * beta d α μ K N ^ (d + 1))) atTop (𝓝 0) :=
      tendsto_early_intensity hK hα hμ hinc hi hiK
    let δN : ℕ → ℝ := fun N => Kc d (α N) (μ N K) 0 * (beta d α μ K N * t') ^ (d + 0 + 1)
    let εN : ℕ → ℝ := fun N => ∑ i ∈ Finset.range (K - 1), μ N (i + 1) *
      (EuclideanLaplacian.unitBallVolume d * (2 * α N * (beta d α μ K N * t')) ^ d) *
        (beta d α μ K N * t')
    have hδN : Tendsto δN atTop (𝓝 0) := by
      have h := (hr K hK1 le_rfl).const_mul (EuclideanLaplacian.unitBallVolume d *
        (((d ! * 0 ! : ℕ) : ℝ) / ((d + 0 + 1)! : ℝ)) * t' ^ (d + 1))
      rw [mul_zero] at h
      refine h.congr fun N => ?_
      simp only [δN, Kc]
      ring
    have hεN : Tendsto εN atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.range (K - 1)) fun i hi =>
        (hr (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)).const_mul
          (EuclideanLaplacian.unitBallVolume d * 2 ^ d * t' ^ (d + 1))
      simp only [mul_zero, Finset.sum_const_zero] at h
      refine h.congr fun N => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hg : Tendsto (fun N => Real.exp (-((1 - δN N) ^ (K - 1) * V)) +
        (K - 1 : ℕ) * εN N * V) atTop (𝓝 (nucleationLimit d K t')) := by
      have h1 : Tendsto (fun N => (1 - δN N) ^ (K - 1)) atTop (𝓝 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδN).pow (K - 1)
        rwa [sub_zero, one_pow] at h
      have h2 := ((Real.continuous_exp.tendsto _).comp ((h1.mul_const V).neg))
      have h3 := (hεN.const_mul ((K - 1 : ℕ) : ℝ)).mul_const V
      simp only [mul_zero, zero_mul, one_mul] at h2 h3
      have h4 := h2.add h3
      rw [add_zero] at h4
      rw [nucleationLimit_eq]
      exact h4.congr fun N => rfl
    have hTL : ∀ᶠ N in atTop, α N * (beta d α μ K N * t') < torusSide d N / 2 := by
      have h := (tendsto_normalized_radius hd hα hμ hinc hfill hK1).mul_const t'
      rw [zero_mul] at h
      filter_upwards [(tendsto_order.1 h).2 (1 / 2) one_half_pos, eventually_ge_atTop 1] with
        N hN hN1
      have hL := torusSide_pos_at (d := d) hN1
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL] at hN
      linarith
    have hlev : ∀ᶠ N in atTop, ∀ i < K - 1, μ N (i + 1) *
        (EuclideanLaplacian.unitBallVolume d * α N ^ d * (beta d α μ K N * t') ^ (d + 1)) ≤ 1 := by
      have hall : ∀ i ∈ Finset.range (K - 1), ∀ᶠ N in atTop, μ N (i + 1) *
          (EuclideanLaplacian.unitBallVolume d * α N ^ d *
            (beta d α μ K N * t') ^ (d + 1)) ≤ 1 := by
        intro i hi
        have h := (hr (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)).const_mul
          (EuclideanLaplacian.unitBallVolume d * t' ^ (d + 1))
        rw [mul_zero] at h
        filter_upwards [(tendsto_order.1 h).2 1 one_pos] with N hN
        refine le_of_lt (lt_of_eq_of_lt ?_ hN)
        ring
      filter_upwards [(Filter.eventually_all_finset _).2 hall] with N hN i hi
      exact hN i (Finset.mem_range.2 hi)
    filter_upwards [eventually_ge_atTop 1, hTL, (tendsto_order.1 hδN).2 1 one_pos, hlev,
      (tendsto_order.1 hg).2 b ht'b] with N hN hN1 hN2 hN3 hN4
    exact (prob_waitingTime_gt_le hd hM hN (hα N) (hμ N) hK1 ht'0 ht't.2 hN1 hN2.le hN3).trans_lt
      hN4
end Helpers

/-- **Waiting time for `k` mutations in the mixed regime** (Theorem 4 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with
`2 ≤ l < k`, and let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})`. Then for every `t > 0`,
`P(σ_k > β_l t) → exp(-γ_d^{l-1} (d!)^{l-1} t^{(l-1)d+l} / ((l-1)d+l)!)` (`nucleationLimit`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 4. -/
public theorem tendsto_waitingTime_mixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    {l k : ℕ} (hl : IsGreatest (nucleationSet d α μ) l) (hl2 : 2 ≤ l) (hlk : l < k)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l)) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ l N * t < waitingTime α η N k ω}) atTop
      (𝓝 (nucleationLimit d l t))
    :=
  tendsto_waitingTime_mixed_of_nucleation (by omega) hlk.le hd hα hμ hM hinc hfill hnext
    (fun _ hs => tendsto_waitingTime_nucleation_at hd hα hμ hM hinc hfill hl.1 hs) ht

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
