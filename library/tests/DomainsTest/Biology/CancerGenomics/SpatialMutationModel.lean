/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the spatial mutation model

Concrete positive and negative examples for every definition of
`Domains.Biology.CancerGenomics.SpatialMutationModel`: torus geometry on the circle of length
`1`, mutation events in dimensions `1` and `0` (with exact first times, first sites and
distances for a type-`1` event at `(0, 1)` and a type-`2` event at `(1/4, 2)`), the zero mutation
process (the only Poisson process with an explicit law here) against a Dirac process and against
a positive rate, the asymptotic relations on `1`, `N` and `N³`, and closed values of the time
scales, thresholds and limit laws, including a split form of the radius distribution function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open EuclideanLaplacian (unitBallVolume)

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationModel

/-! ### Torus geometry -/

example : SpaceTime 1 = ((Fin 1 → ℝ) × ℝ) := rfl

example : (0 : Fin 1 → ℝ) ∈ cube 1 1 := fun _ _ => ⟨le_rfl, one_pos⟩

example : (fun _ => 1 : Fin 1 → ℝ) ∉ cube 1 1 := fun h => by
  have := (h 0 (mem_univ _)).2
  norm_num at this

theorem norm_half : ‖(((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
  rw [AddCircle.norm_half_period_eq]
  norm_num

theorem torusDist_half : torusDist 1 (fun _ => 1 / 2 : Fin 1 → ℝ) 0 = 1 / 2 := by
  rw [torusDist_eq]
  simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero, norm_half]
  rw [Real.sqrt_sq (by norm_num)]

example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1 / 2) = 1 / 2 := by
  rw [torusDist, dist_comm]
  exact torusDist_half

theorem torusDist_wrap : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) = 0 := by
  rw [torusDist_eq]
  simp [AddCircle.coe_period]

/- Opposite faces of the cube are identified: the torus distance is `0`, not `1`. -/
example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) = 0 := torusDist_wrap

example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) ≠ 1 := by
  rw [torusDist_wrap]
  norm_num

/-! ### Mutant regions with one type-`1` event at `(0, 1)` -/

def ev : ℕ → Set (SpaceTime 1) := fun i => if i = 1 then {((0 : Fin 1 → ℝ), (1 : ℝ))}
  else ∅

example : typeAtLeast 1 1 ev 0 5 = cube 1 1 := rfl

example : (0 : Fin 1 → ℝ) ∈ typeAtLeast 1 1 ev 1 1 :=
  ⟨fun _ _ => ⟨le_rfl, one_pos⟩, ((0 : Fin 1 → ℝ), (1 : ℝ)), by simp [ev], le_rfl,
    fun _ _ => ⟨le_rfl, one_pos⟩, by simp [torusDist]⟩

example : (fun _ => 1 / 2 : Fin 1 → ℝ) ∈ typeAtLeast 1 1 ev 1 2 :=
  ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ((0 : Fin 1 → ℝ), (1 : ℝ)), by simp [ev],
    by norm_num, fun _ _ => ⟨le_rfl, one_pos⟩, by rw [torusDist_half]; norm_num⟩

example : (fun _ => 1 / 2 : Fin 1 → ℝ) ∉ typeAtLeast 1 1 ev 1 1 := by
  rintro ⟨-, p, hp, -, -, hd⟩
  simp only [ev, ite_true, mem_singleton_iff] at hp
  subst hp
  rw [torusDist_half] at hd
  norm_num at hd

example (t : ℝ) : typeAtLeast 1 1 ev 2 t = ∅ := by
  ext x
  simp [typeAtLeast, ev]

/-! ### First times and sites in dimension `0` -/

def ev0 : ℕ → Set (SpaceTime 0) := fun i => if i = 1 then {((0 : Fin 0 → ℝ), (1 : ℝ))}
  else ∅

theorem mem_cube0 (L : ℝ) (x : Fin 0 → ℝ) : x ∈ cube 0 L := fun i => Fin.elim0 i

theorem torusDist0 (L : ℝ) (x y : Fin 0 → ℝ) : torusDist L x y = 0 := by
  simp [torusDist_eq]

theorem typeAtLeast_ev0 (L : ℝ) (t : ℝ) :
    typeAtLeast L 1 ev0 1 t = if 1 ≤ t then univ else ∅ := by
  ext x
  split_ifs with ht
  · simp only [mem_univ, iff_true]
    exact ⟨mem_cube0 L x, ((0 : Fin 0 → ℝ), (1 : ℝ)), by simp [ev0], ht, mem_cube0 L _,
      by rw [torusDist0]; linarith⟩
  · simp only [mem_empty_iff_false, iff_false]
    rintro ⟨-, p, hp, hpt, -, -⟩
    simp only [ev0, ite_true, mem_singleton_iff] at hp
    subst hp
    exact ht hpt

theorem volume_univ0 : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

theorem firstTime_ev0 (L : ℝ) : firstTime L 1 ev0 1 = 1 := by
  have h : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L 1 ev0 1 t)} = Ici 1 := by
    ext t
    simp only [typeAtLeast_ev0, mem_ofPred_eq, mem_Ici]
    split_ifs with ht
    · simp [ht, volume_univ0, lt_of_lt_of_le one_pos ht]
    · simp [ht]
  rw [firstTime, h, csInf_Ici]

example : firstTime 1 1 ev0 1 = 1 := firstTime_ev0 1

example : firstTime 1 1 ev0 1 ≠ 2 := by rw [firstTime_ev0]; norm_num

/- Without events of type `2`, `σ_2` takes Lean's junk value `sInf ∅ = 0`. -/
example : firstTime 1 1 ev0 2 = 0 := by
  have h : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast 1 1 ev0 2 t)} = ∅ := by
    ext t
    simp [typeAtLeast, ev0]
  rw [firstTime, h, Real.sInf_empty]

example : (firstSite 1 1 ev0 1, firstTime 1 1 ev0 1) ∈ ev0 1 := by
  have h : ∃ y, (y, firstTime 1 1 ev0 1) ∈ ev0 1 ∧
      y ∈ typeAtLeast 1 1 ev0 (1 - 1) (firstTime 1 1 ev0 1) :=
    ⟨0, by simp [ev0, firstTime_ev0], mem_cube0 1 _⟩
  exact (Classical.epsilon_spec h).1

example : (firstSite 1 1 ev0 2, firstTime 1 1 ev0 2) ∉ ev0 2 := by simp [ev0]

example : mutationDistance 1 1 ev0 1 2 = 0 := torusDist0 _ _ _

example : mutationDistance 1 1 ev0 1 2 ≠ 1 := by rw [mutationDistance, torusDist0]; norm_num

/-! ### Atoms, intensities and Poisson mutation processes -/

example (p : SpaceTime 1) : p ∈ atoms (Measure.dirac p) := by
  simp [atoms]

example (p q : SpaceTime 1) (h : q ≠ p) : q ∉ atoms (Measure.dirac p) := by
  simpa [atoms] using h

example : horizonIntensity 1 1 2 3 univ = 6 := by
  rw [horizonIntensity, smul_apply, ← univ_prod_univ, Measure.prod_prod,
    Measure.pi_univ]
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico,
    Real.volume_Icc, Finset.univ_unique, Finset.prod_singleton]
  norm_num
  rw [ENNReal.smul_def, smul_eq_mul]
  norm_num

example (d : ℕ) (L H : ℝ) : horizonIntensity d L (-1) H = 0 := by
  simp [horizonIntensity]

theorem ppp_eq_dirac {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (h : μ univ = 0) :
    MathlibExt.Probability.PoissonPointProcess.poissonPointProcess μ = Measure.dirac 0 := by
  ext s hs
  rw [MathlibExt.Probability.PoissonPointProcess.poissonPointProcess,
    Measure.sum_apply _ hs, tsum_eq_single 0]
  · have hr : μ.real univ = 0 := by simp [Measure.real, h]
    have hc : (MathlibExt.Probability.PoissonPointProcess.countingMeasure :
        (Fin 0 → E) → Measure E) = fun _ => 0 := by
      funext x
      simp [MathlibExt.Probability.PoissonPointProcess.countingMeasure]
    rw [hr, hc, Measure.map_const]
    simp
  · intro n hn
    have hpi : (Measure.pi fun _ : Fin n => μ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [h, Finset.prod_const, zero_pow hn]
    simp [hpi]

theorem zero_isMutationProcess (d : ℕ) (L : ℝ) :
    IsMutationProcess (Measure.dirac ()) L 0 (fun _ : Unit => (0 : Measure (SpaceTime d))) := by
  intro H
  rw [ppp_eq_dirac _ (by simp [horizonIntensity]), Measure.map_const]
  simp

theorem not_isMutationProcess_dirac (d : ℕ) (L : ℝ) :
    ¬ IsMutationProcess (Measure.dirac ()) L 0
      (fun _ : Unit => Measure.dirac ((0 : Fin d → ℝ), (0 : ℝ))) := by
  intro h
  have h0 := h 0
  rw [ppp_eq_dirac _ (by simp [horizonIntensity]), Measure.map_const] at h0
  have hA : MeasurableSet {m : Measure (SpaceTime d) | m univ = 0} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have h1 := congrArg (fun m => m {m : Measure (SpaceTime d) | m univ = 0}) h0
  simp only [measure_univ, one_smul, Measure.dirac_apply' _ hA] at h1
  simp [Set.indicator] at h1

example : IsMutationProcess (Measure.dirac ()) 1 0
    (fun _ : Unit => (0 : Measure (SpaceTime 1))) :=
  zero_isMutationProcess 1 1

example : ¬ IsMutationProcess (Measure.dirac ()) 1 0
    (fun _ : Unit => Measure.dirac ((0 : Fin 1 → ℝ), (0 : ℝ))) :=
  not_isMutationProcess_dirac 1 1

example : torusSide 2 4 = 2 := by
  rw [torusSide, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

example : torusSide 2 4 ≠ 4 := by
  rw [torusSide, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

theorem iIndepFun_unit {β : Type*} [MeasurableSpace β] (f : ℕ → Unit → β) :
    iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, () ∈ f i ⁻¹' sets i
  · rw [Measure.dirac_apply_of_mem (mem_iInter₂.2 h)]
    exact (Finset.prod_eq_one fun i hi => Measure.dirac_apply_of_mem (h i hi)).symm
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    have hni' : () ∉ ⋂ j ∈ S, f j ⁻¹' sets j := fun hm => hni (mem_iInter₂.1 hm i hi)
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hni']
    refine (Finset.prod_eq_zero hi ?_).symm
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hni]

example : IsSpatialMutationModel (Measure.dirac ()) 1 (fun _ _ => 0)
    (fun _ _ (_ : Unit) => (0 : Measure (SpaceTime 1))) :=
  ⟨fun _ _ _ => zero_isMutationProcess 1 _, fun _ => iIndepFun_unit _⟩

example : ¬ IsSpatialMutationModel (Measure.dirac ()) 1 (fun _ _ => 0)
    (fun _ _ (_ : Unit) => Measure.dirac ((0 : Fin 1 → ℝ), (0 : ℝ))) := fun h =>
  not_isMutationProcess_dirac 1 _ (h.poisson 1 1 le_rfl)

/-! ### Waiting times and distances of a sample -/

noncomputable def η0 : ℕ → ℕ → Unit → Measure (SpaceTime 0) := fun _ i _ =>
  if i = 1 then Measure.dirac ((0 : Fin 0 → ℝ), (1 : ℝ)) else 0

theorem atoms_η0 (N : ℕ) : (fun i => atoms (η0 N i ())) = ev0 := by
  funext i
  ext p
  by_cases hi : i = 1
  · simp only [η0, ev0, hi, ite_true, atoms, mem_ofPred_eq, mem_singleton_iff]
    rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
    simp [Set.indicator, eq_comm]
  · simp [η0, ev0, hi, atoms]

example : waitingTime (fun _ => 1) η0 3 1 () = 1 := by
  rw [waitingTime, atoms_η0]
  exact firstTime_ev0 _

example : waitingTime (fun _ => 1) η0 3 1 () ≠ 2 := by
  rw [waitingTime, atoms_η0, firstTime_ev0]
  norm_num

example : firstMutationDistance (fun _ => 1) η0 3 1 2 () = 0 := torusDist0 _ _ _

example : firstMutationDistance (fun _ => 1) η0 3 1 2 () ≠ 1 := by
  rw [firstMutationDistance, mutationDistance, torusDist0]
  norm_num

/-! ### Asymptotic relations -/

example : MuchLess (fun _ => 1) (fun N => (N : ℝ)) := by
  change Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

example : ¬ MuchLess (fun N => (N : ℝ)) (fun _ => 1) := fun h => by
  have h' : Tendsto (fun N : ℕ => (N : ℝ) / 1) atTop (𝓝 0) := h
  simp only [div_one] at h'
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) 0 h'

example : MuchGreater (fun N => (N : ℝ)) (fun _ => 1) := by
  change Tendsto (fun N : ℕ => (N : ℝ) / 1) atTop atTop
  simpa only [div_one] using tendsto_natCast_atTop_atTop (R := ℝ)

example : ¬ MuchGreater (fun _ => 1) (fun N => (N : ℝ)) := fun h => by
  have h' : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop atTop := h
  simp only [one_div] at h'
  exact not_tendsto_atTop_of_tendsto_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))) h'

example : AsympLE (fun _ => 2) (fun _ => 1) :=
  isBoundedUnder_of ⟨2, fun _ => by norm_num⟩

example : ¬ AsympLE (fun N => (N : ℝ)) (fun _ => 1) := fun h =>
  not_isBoundedUnder_of_tendsto_atTop (by simpa using tendsto_natCast_atTop_atTop) h

example : AsympIncreasing (fun _ i => (i : ℝ)) := fun i hi =>
  isBoundedUnder_of ⟨1, fun _ => by
    rw [div_le_one (by positivity)]
    push_cast
    linarith⟩

example : ¬ AsympIncreasing (fun N i => if i = 1 then (N : ℝ) else 1) := fun h => by
  have h1 := h 1 le_rfl
  have h2 : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (N : ℝ)) := by
    simpa [AsympLE] using h1
  exact not_isBoundedUnder_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) h2

/-! ### Time scales and thresholds -/

theorem beta_eight :
    beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 1 / 2 := by
  rw [beta]
  norm_num

example : beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 1 / 2 := beta_eight

example : beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 ≠ 1 := by rw [beta_eight]; norm_num

example (d N : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) : beta d α μ 0 N = 1 := by
  simp [beta]

example : kappa 1 (fun _ => 1) (fun _ _ => 4) 1 0 = 1 / 2 := by
  rw [kappa]
  norm_num

example : kappa 1 (fun _ => 1) (fun _ _ => 4) 1 0 ≠ 1 := by
  rw [kappa]
  norm_num

theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

example : unitBallVolume 2 = Real.pi := unitBallVolume_two

example : unitBallVolume 2 ≠ 3 := by rw [unitBallVolume_two]; exact Real.pi_gt_three.ne'

example : fillingThreshold 1 (fun _ => 1) 2 = 1 / 4 := by
  rw [fillingThreshold]
  norm_num

example : fillingThreshold 1 (fun _ => 1) 2 ≠ 1 / 2 := by
  rw [fillingThreshold]
  norm_num

example : sweepThreshold 1 (fun _ => 1) (fun _ _ => 1) 3 = 9 := by
  norm_num [sweepThreshold]

example : sweepThreshold 1 (fun _ => 1) (fun _ _ => 1) 3 ≠ 3 := by
  norm_num [sweepThreshold]

example : nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 4 := by
  rw [nucleationThreshold, beta_eight]
  norm_num

example : nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) 2 8 ≠ 1 := by
  rw [nucleationThreshold, beta_eight]
  norm_num

theorem beta_one (μ : ℕ → ℕ → ℝ) (hμ : ∀ N, μ N 1 = 1) (N : ℕ) :
    beta 1 (fun _ => 1) μ 1 N = (N : ℝ)⁻¹ := by
  simp [beta, hμ, Real.rpow_neg_one]

example : 2 ∈ nucleationSet 1 (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨le_rfl, ?_⟩
  have h : (fun N : ℕ => (fun _ _ => (1 : ℝ)) N 2 /
      nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) (2 - 1) N) =
        fun N : ℕ => ((N : ℝ)⁻¹) ^ 2 := by
    funext N
    rw [nucleationThreshold, show 2 - 1 = 1 from rfl, beta_one _ (fun _ => rfl)]
    simp
  rw [MuchLess, h]
  have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  simpa [Function.comp_def] using this

example : 2 ∉ nucleationSet 1 (fun _ => 1) (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1) := by
  rintro ⟨-, h⟩
  have he : (fun N : ℕ => (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1) N 2 /
      nucleationThreshold 1 (fun _ => 1) (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1)
        (2 - 1) N) = fun N : ℕ => (N : ℝ) := by
    funext N
    rw [nucleationThreshold, show 2 - 1 = 1 from rfl, beta_one _ (fun _ => by simp)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (N : ℝ) ≠ 0 := by positivity
      simp
      field_simp
  rw [MuchLess, he] at h
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 h

example : 1 ∉ nucleationSet 1 (fun _ => 1) (fun _ _ => 1) := fun h => by
  have := h.1
  omega

/-! ### Limit laws and volumes -/

example (d : ℕ) (t : ℝ) : nucleationLimit d 1 t = Real.exp (-t) := by
  simp [nucleationLimit]

example : nucleationLimit 2 2 1 ≠ 1 := by
  rw [nucleationLimit, unitBallVolume_two, Ne, Real.exp_eq_one_iff]
  norm_num

example (d : ℕ) (hd : 1 ≤ d) : radiusCDF d 0 = 0 := by
  rw [radiusCDF]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (integral_zero _ _)
  simp only [min_eq_right (le_of_lt (mem_Ioi.1 ht)), zero_pow (by omega : d ≠ 0), mul_zero,
    zero_mul]

example (d : ℕ) : ∃ s, radiusCDF d s ≠ 0 := by
  obtain ⟨s, hs⟩ := ((tendsto_radiusCDF_atTop d).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  exact ⟨s, by linarith⟩

example (t : ℝ) : volumeApprox 2 5 1 (fun _ => 1) 0 t = 5 := rfl

theorem volumeApprox_two : volumeApprox 2 1 1 (fun _ => 1) 1 1 = Real.pi / 3 := by
  rw [volumeApprox_eq, unitBallVolume_two]
  norm_num [Nat.factorial]
  ring

example : volumeApprox 2 1 1 (fun _ => 1) 1 1 = Real.pi / 3 := volumeApprox_two

example : volumeApprox 2 1 1 (fun _ => 1) 1 1 ≠ 1 := by
  rw [volumeApprox_two]
  have := Real.pi_gt_three
  intro h
  linarith

/-! ### Two events in dimension `1`: type `1` at `(0, 1)` and type `2` at `(1/4, 2)` -/

noncomputable def ev2 : ℕ → Set (SpaceTime 1) := fun i =>
  if i = 1 then {((0 : Fin 1 → ℝ), (1 : ℝ))}
  else if i = 2 then {((fun _ => 1 / 4 : Fin 1 → ℝ), (2 : ℝ))} else ∅

theorem norm_coe_small {r : ℝ} (h : |r| < 1 / 2) : ‖(r : AddCircle (1 : ℝ))‖ = |r| := by
  simp only [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have hr : round r = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h
    exact ⟨by linarith, h.2⟩
  rw [hr, Int.cast_zero, sub_zero]

theorem torusDist_one (x c : Fin 1 → ℝ) :
    torusDist 1 x c = ‖((x 0 - c 0 : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [torusDist_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

theorem zero_mem_cube : (0 : Fin 1 → ℝ) ∈ cube 1 1 := fun _ _ => ⟨le_rfl, one_pos⟩

theorem quarter_mem_cube : (fun _ => 1 / 4 : Fin 1 → ℝ) ∈ cube 1 1 :=
  fun _ _ => ⟨by norm_num, by norm_num⟩

/- The region of one event `(c, s)`: sites of `[0, 1)` within distance `t - s` of `c`. -/
def eventBall (c : Fin 1 → ℝ) (s t : ℝ) : Set (Fin 1 → ℝ) :=
  {x | x ∈ cube 1 1 ∧ s ≤ t ∧ torusDist 1 x c ≤ 1 * (t - s)}

theorem eq_of_torusDist_eq_zero {x c : Fin 1 → ℝ} (hx : x ∈ cube 1 1) (hc : c ∈ cube 1 1)
    (h : torusDist 1 x c = 0) : x = c := by
  rw [torusDist_one, norm_eq_zero, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hx0 := hx 0 (mem_univ _)
  have hc0 := hc 0 (mem_univ _)
  rw [zsmul_eq_mul, mul_one] at hn
  have h1 : (n : ℝ) < 1 := by linarith [hx0.2, hc0.1]
  have h2 : (-1 : ℝ) < n := by linarith [hx0.1, hc0.2]
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  subst hn0
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  push_cast at hn
  linarith

theorem volume_eventBall_pos_iff {c : Fin 1 → ℝ} (hc : c ∈ cube 1 1) {s t : ℝ} :
    0 < volume (eventBall c s t) ↔ s < t := by
  constructor
  · intro h
    by_contra hst
    push Not at hst
    have hsub : eventBall c s t ⊆ {c} := by
      rintro x ⟨hx, hst', hd⟩
      have ht : t = s := le_antisymm hst hst'
      subst ht
      have h0 : torusDist 1 x c = 0 :=
        le_antisymm (by simpa using hd) (by rw [torusDist]; exact dist_nonneg)
      exact eq_of_torusDist_eq_zero hx hc h0
    exact h.ne' (measure_mono_null hsub (measure_singleton c))
  · intro hst
    have hc0 := hc 0 (mem_univ _)
    have hδpos : 0 < min (min (t - s) (1 - c 0)) (1 / 2) :=
      lt_min (lt_min (by linarith) (by linarith [hc0.2])) (by norm_num)
    have hδ1 : min (min (t - s) (1 - c 0)) (1 / 2) ≤ t - s :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : min (min (t - s) (1 - c 0)) (1 / 2) ≤ 1 - c 0 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : min (min (t - s) (1 - c 0)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hU : IsOpen {x : Fin 1 → ℝ |
        x 0 ∈ Ioo (c 0) (c 0 + min (min (t - s) (1 - c 0)) (1 / 2))} :=
      isOpen_Ioo.preimage (continuous_apply 0)
    have hne : {x : Fin 1 → ℝ |
        x 0 ∈ Ioo (c 0) (c 0 + min (min (t - s) (1 - c 0)) (1 / 2))}.Nonempty :=
      ⟨fun _ => c 0 + min (min (t - s) (1 - c 0)) (1 / 2) / 2, by
        constructor <;> simp only <;> linarith⟩
    refine (hU.measure_pos volume hne).trans_le (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun i _ => ?_, hst.le, ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨by linarith [hc0.1], by linarith⟩
    · rw [torusDist_one, norm_coe_small (by rw [abs_lt]; constructor <;> linarith),
        abs_of_pos (by linarith)]
      linarith

theorem sInf_eventBall {c : Fin 1 → ℝ} (hc : c ∈ cube 1 1) {s : ℝ} (hs : 0 ≤ s) :
    sInf {t : ℝ | 0 < t ∧ 0 < volume (eventBall c s t)} = s := by
  have h : {t : ℝ | 0 < t ∧ 0 < volume (eventBall c s t)} = Ioi s := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioi, volume_eventBall_pos_iff hc]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt hs h, h⟩⟩
  rw [h, csInf_Ioi]

theorem typeAtLeast_ev2_one (t : ℝ) : typeAtLeast 1 1 ev2 1 t = eventBall 0 1 t := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, hpt, -, hd⟩
    simp only [ev2] at hp
    subst hp
    exact ⟨hx, hpt, hd⟩
  · rintro ⟨hx, ht, hd⟩
    exact ⟨hx, ((0 : Fin 1 → ℝ), (1 : ℝ)), by simp [ev2], ht,
      zero_mem_cube, hd⟩

theorem torusDist_quarter_zero :
    torusDist 1 (fun _ => 1 / 4 : Fin 1 → ℝ) 0 = 1 / 4 := by
  rw [torusDist_one]
  simp only [Pi.zero_apply, sub_zero]
  rw [norm_coe_small (by rw [abs_of_pos (by norm_num)]; norm_num), abs_of_pos (by norm_num)]

theorem quarter_mem_ev2_one : (fun _ => 1 / 4 : Fin 1 → ℝ) ∈ typeAtLeast 1 1 ev2 1 2 := by
  rw [typeAtLeast_ev2_one]
  refine ⟨quarter_mem_cube, by norm_num, ?_⟩
  rw [torusDist_quarter_zero]
  norm_num

theorem typeAtLeast_ev2_two (t : ℝ) :
    typeAtLeast 1 1 ev2 2 t = eventBall (fun _ => 1 / 4) 2 t := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, hpt, -, hd⟩
    simp only [ev2] at hp
    subst hp
    exact ⟨hx, hpt, hd⟩
  · rintro ⟨hx, ht, hd⟩
    exact ⟨hx, ((fun _ => 1 / 4 : Fin 1 → ℝ), (2 : ℝ)), by simp [ev2],
      ht, quarter_mem_ev2_one, hd⟩

theorem firstTime_ev2_one : firstTime 1 1 ev2 1 = 1 := by
  rw [firstTime]
  simp_rw [typeAtLeast_ev2_one]
  exact sInf_eventBall zero_mem_cube zero_le_one

theorem firstTime_ev2_two : firstTime 1 1 ev2 2 = 2 := by
  rw [firstTime]
  simp_rw [typeAtLeast_ev2_two]
  exact sInf_eventBall quarter_mem_cube (by norm_num)

example : firstTime 1 1 ev2 1 = 1 := firstTime_ev2_one

example : firstTime 1 1 ev2 2 = 2 := firstTime_ev2_two

example : firstTime 1 1 ev2 2 ≠ 1 := by rw [firstTime_ev2_two]; norm_num

theorem firstSite_ev2_one : firstSite 1 1 ev2 1 = 0 := by
  have h : ∃ y, (y, firstTime 1 1 ev2 1) ∈ ev2 1 ∧
      y ∈ typeAtLeast 1 1 ev2 (1 - 1) (firstTime 1 1 ev2 1) :=
    ⟨0, by simp [ev2, firstTime_ev2_one], zero_mem_cube⟩
  have hs := (Classical.epsilon_spec h).1
  change (firstSite 1 1 ev2 1, firstTime 1 1 ev2 1) ∈ ev2 1 at hs
  simp only [ev2] at hs
  exact congrArg Prod.fst hs

theorem firstSite_ev2_two : firstSite 1 1 ev2 2 = fun _ => 1 / 4 := by
  have h : ∃ y, (y, firstTime 1 1 ev2 2) ∈ ev2 2 ∧
      y ∈ typeAtLeast 1 1 ev2 (2 - 1) (firstTime 1 1 ev2 2) :=
    ⟨fun _ => 1 / 4, by simp [ev2, firstTime_ev2_two], by
      rw [firstTime_ev2_two]; exact quarter_mem_ev2_one⟩
  have hs := (Classical.epsilon_spec h).1
  change (firstSite 1 1 ev2 2, firstTime 1 1 ev2 2) ∈ ev2 2 at hs
  simp only [ev2] at hs
  exact congrArg Prod.fst hs

example : firstSite 1 1 ev2 2 = fun _ => 1 / 4 := firstSite_ev2_two

example : firstSite 1 1 ev2 2 ≠ firstSite 1 1 ev2 1 := by
  rw [firstSite_ev2_one, firstSite_ev2_two]
  intro h
  have := congrFun h 0
  norm_num at this

theorem mutationDistance_ev2 : mutationDistance 1 1 ev2 1 2 = 1 / 4 := by
  rw [mutationDistance, firstSite_ev2_one, firstSite_ev2_two, torusDist, dist_comm]
  exact torusDist_quarter_zero

example : mutationDistance 1 1 ev2 1 2 = 1 / 4 := mutationDistance_ev2

example : mutationDistance 1 1 ev2 1 2 ≠ 0 := by rw [mutationDistance_ev2]; norm_num

noncomputable def η2 : ℕ → ℕ → Unit → Measure (SpaceTime 1) := fun _ i _ =>
  if i = 1 then Measure.dirac ((0 : Fin 1 → ℝ), (1 : ℝ))
  else if i = 2 then Measure.dirac ((fun _ => 1 / 4 : Fin 1 → ℝ), (2 : ℝ)) else 0

theorem atoms_η2 (N : ℕ) : (fun i => atoms (η2 N i ())) = ev2 := by
  funext i
  ext p
  by_cases h1 : i = 1
  · subst h1
    simp only [η2, ev2, ite_true, atoms, mem_ofPred_eq, mem_singleton_iff]
    rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
    simp [Set.indicator, eq_comm]
  · by_cases h2 : i = 2
    · subst h2
      simp only [η2, ev2, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, atoms, mem_ofPred_eq,
        mem_singleton_iff]
      rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
      simp [Set.indicator, eq_comm]
    · simp [η2, ev2, h1, h2, atoms]

example : firstMutationDistance (fun _ => 1) η2 1 1 2 () = 1 / 4 := by
  rw [firstMutationDistance, atoms_η2, show torusSide 1 1 = 1 by simp [torusSide]]
  exact mutationDistance_ev2

example : firstMutationDistance (fun _ => 1) η2 1 1 2 () ≠ 0 := by
  rw [firstMutationDistance, atoms_η2, show torusSide 1 1 = 1 by simp [torusSide],
    mutationDistance_ev2]
  norm_num

/-! ### A positive rate excludes the zero process -/

theorem horizonIntensity_mass_one : horizonIntensity 1 1 1 1 univ = 1 := by
  rw [horizonIntensity, smul_apply, ← univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico,
    Real.volume_Icc, Finset.univ_unique, Finset.prod_singleton]
  norm_num

example : ¬ IsMutationProcess (Measure.dirac ()) 1 1
    (fun _ : Unit => (0 : Measure (SpaceTime 1))) := by
  intro h
  have h1 := h 1
  rw [Measure.map_const] at h1
  have hA : MeasurableSet {m : Measure (SpaceTime 1) | m univ = 0} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have hlaw := MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure
    (horizonIntensity 1 1 1 1) (B := univ) MeasurableSet.univ
  have hev := congrArg (fun m => m {0}) hlaw
  rw [Measure.map_apply (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at hev
  have hpre : (Nat.cast : ℕ → ENNReal) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [hpre, poissonMeasure_singleton, horizonIntensity_mass_one] at hev
  have h2 := congrArg (fun m => m {m : Measure (SpaceTime 1) | m univ = 0}) h1
  simp only [measure_univ, one_smul, Measure.dirac_apply' _ hA] at h2
  change _ = MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
    (horizonIntensity 1 1 1 1) ((fun η : Measure (SpaceTime 1) => η univ) ⁻¹' {0}) at h2
  rw [hev] at h2
  simp [Set.indicator] at h2
  have h3 := (ENNReal.ofReal_eq_one.1 h2.symm)
  rw [Real.exp_eq_one_iff] at h3
  norm_num at h3

/-! ### Discriminating values of the limit laws -/

example : nucleationLimit 2 2 1 = Real.exp (-(Real.pi / 12)) := by
  rw [nucleationLimit, unitBallVolume_two]
  congr 1
  norm_num [Nat.factorial]
  ring

theorem hasDerivAt_tail (d : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))))
      (unitBallVolume d * t ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) t := by
  have hg : HasDerivAt (fun t : ℝ => -(unitBallVolume d * t ^ (d + 1) / (d + 1)))
      (-(unitBallVolume d * t ^ d)) t := by
    have := (((hasDerivAt_pow (d + 1) t).const_mul (unitBallVolume d)).div_const
      ((d : ℝ) + 1)).neg
    refine this.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have := ((Real.hasDerivAt_exp _).comp t hg).neg
  refine this.congr_deriv ?_
  ring

theorem integrableOn_density (d : ℕ) :
    IntegrableOn (fun t : ℝ => unitBallVolume d * t ^ d *
      Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) (Ioi 0) := by
  have h1 : Tendsto (fun t : ℝ => unitBallVolume d * t ^ (d + 1) / (d + 1)) atTop atTop :=
    ((tendsto_pow_atTop (Nat.succ_ne_zero d)).const_mul_atTop
      (unitBallVolume_pos d)).atTop_div_const (by positivity)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
  refine integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => hasDerivAt_tail d t)
    (fun t ht => ?_) (by simpa using h2)
  have := unitBallVolume_pos d
  have ht' : 0 ≤ t := le_of_lt ht
  positivity

/-- **Split form of the radius distribution function.** For `s ≥ 0`,
`F_d(s) = 1 - e^{-γ_d s^{d+1} / (d+1)} + γ_d s^d ∫_s^∞ e^{-γ_d t^{d+1} / (d+1)} dt`. -/
theorem radiusCDF_eq (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    radiusCDF d s = 1 - Real.exp (-(unitBallVolume d * s ^ (d + 1) / (d + 1))) +
      unitBallVolume d * s ^ d *
        ∫ t in Ioi s, Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) := by
  have hγ := unitBallVolume_pos d
  have hcont : Continuous fun t : ℝ =>
      unitBallVolume d * min t s ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) := by
    fun_prop
  have hint1 : IntegrableOn (fun t : ℝ =>
      unitBallVolume d * min t s ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))))
      (Ioc 0 s) := (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ =>
      unitBallVolume d * min t s ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))))
      (Ioi s) := by
    refine Integrable.mono' ((integrableOn_density d).mono_set (Ioi_subset_Ioi hs))
      hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : s < t := ht
    rw [min_eq_right ht'.le, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hγ.le (pow_nonneg hs d)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs ht'.le d) hγ.le) (Real.exp_pos _).le
  have hdisj : Disjoint (Ioc 0 s) (Ioi s) :=
    disjoint_left.2 fun t h1 h2 => (not_lt.2 h1.2) h2
  rw [radiusCDF, ← Ioc_union_Ioi_eq_Ioi hs, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have h1 : ∫ t in Ioc 0 s, unitBallVolume d * min t s ^ d *
      Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) =
        1 - Real.exp (-(unitBallVolume d * s ^ (d + 1) / (d + 1))) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t (ht : t ∈ Ioc 0 s) =>
      (show unitBallVolume d * min t s ^ d *
          Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) =
        unitBallVolume d * t ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) by
          rw [min_eq_left ht.2])),
      ← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_tail d t)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [zero_pow (Nat.succ_ne_zero d)]
    ring
  have h2 : ∫ t in Ioi s, unitBallVolume d * min t s ^ d *
      Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) =
        unitBallVolume d * s ^ d *
          ∫ t in Ioi s, Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp only [min_eq_right (le_of_lt (mem_Ioi.1 ht))]
  rw [h1, h2]

example : radiusCDF 2 1 ≥ 1 - Real.exp (-(Real.pi / 3)) := by
  rw [radiusCDF_eq 2 zero_le_one, unitBallVolume_two]
  have : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-(Real.pi * t ^ (2 + 1) / (2 + 1))) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hπ := Real.pi_pos
  norm_num
  nlinarith

end DomainsTest.Biology.CancerGenomics.SpatialMutationModel
