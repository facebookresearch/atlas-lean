/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Nat

/-!
# Interarrival times of a Poisson process

Let `N` be a Poisson process of rate `r > 0` in the sense of `IsPoissonProcess` (Kingman 1993,
ch. 4): `N 0 = 0` and nondecreasing paths almost surely, independent increments, and Poisson
increments of mean `r (t - s)`. Its `k`-th hitting time `PoissonProcess.hittingTime N k` is the
first time its path reaches `k`, and its interarrival times are the gaps
`PoissonProcess.interarrival N k` between successive hitting times. This file proves that the
interarrival times are i.i.d. exponential of rate `r` (`IsPoissonProcess.iIndepFun_interarrival`,
`IsPoissonProcess.hasLaw_interarrival`), so that the `k`-th hitting time, their partial sum, has
the Gamma law of shape `k` and rate `r` (`IsPoissonProcess.hasLaw_hittingTime`). This is the
converse of `PoissonProcess.isPoissonProcess_count`.

## Implementation notes

`IsPoissonProcess` fixes only the finite-dimensional laws of `N` and almost-sure monotonicity, not
right-continuity. The proof compares `N` with the counting process of i.i.d. exponential
interarrival times, which is a Poisson process of the same rate. Along the dyadic times
`j / 2 ^ m`, both paths have laws determined by their independent Poisson increments, hence the
same law on `ℕ → ℕ → ℕ` (equality on measurable cylinders). On monotone paths that reach every
level, the hitting times are infima over dyadic times, measurable functions of the dyadic path, so
the interarrival times of `N` have the law of the exponential ones.

## References

* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4.
* S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
  (1975), ch. 4.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace PoissonProcess

/-- **Interarrival times of a counting process.** `interarrival N k ω` is the gap
`hittingTime N (k + 1) ω - hittingTime N k ω` between the times at which the path of `N` first
reaches `k + 1` and `k`.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic
Press (1975), ch. 4. -/
noncomputable def interarrival (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  (hittingTime N (k + 1) ω : ℝ) - hittingTime N k ω

/-- **Hitting times as arrival times.** The `k`-th hitting time of a counting process is the sum
of its first `k` interarrival times.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic
Press (1975), ch. 4. -/
theorem arrivalTime_interarrival (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) :
    arrivalTime (interarrival N) k ω = hittingTime N k ω := by
  simp [arrivalTime, interarrival, Finset.sum_range_sub (fun k ↦ (hittingTime N k ω : ℝ))]

end PoissonProcess

namespace IsPoissonProcess

open PoissonProcess

variable {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

-- The dyadic time `j / 2 ^ m`.
private noncomputable def dyadic (m j : ℕ) : ℝ≥0 :=
  j / 2 ^ m

private lemma monotone_dyadic (m : ℕ) : Monotone (dyadic m) := fun a b h ↦ by
  unfold dyadic
  gcongr

private lemma dyadic_succ_sub (m j : ℕ) : dyadic m (j + 1) - dyadic m j = dyadic m 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_sub (monotone_dyadic m (Nat.le_succ j))]
  unfold dyadic
  push_cast
  ring

private lemma dyadic_zero (m : ℕ) : dyadic m 0 = 0 := by
  simp [dyadic]

private lemma dyadic_mul_pow {i M : ℕ} (h : i ≤ M) (j : ℕ) :
    dyadic M (j * 2 ^ (M - i)) = dyadic i j := by
  unfold dyadic
  rw [← NNReal.coe_inj]
  push_cast
  rw [show (2 : ℝ) ^ M = 2 ^ (M - i) * 2 ^ i by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

lemma aemeasurable_apply (hN : IsPoissonProcess N r P) (t : ℝ≥0) : AEMeasurable (N t) P := by
  refine (hN.hasLaw_sub (zero_le (a := t))).aemeasurable.congr ?_
  filter_upwards [hN.ae_zero] with ω hω
  simp [hω]

-- The increments of `N` along the dyadic times of level `m` are i.i.d. Poisson.
private lemma hasLaw_rowIncr (hN : IsPoissonProcess N r P) (m : ℕ) :
    HasLaw (fun ω j ↦ N (dyadic m (j + 1)) ω - N (dyadic m j) ω)
      (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (r * dyadic m 1)) P := by
  refine (hN.hasIndepIncrements.nat (monotone_dyadic m)).hasLaw_infinitePi (fun j ↦ ?_) ?_
  · have h := hN.hasLaw_sub (monotone_dyadic m (Nat.le_succ j))
    rwa [dyadic_succ_sub] at h
  · exact aemeasurable_pi_iff.2 fun j ↦
      (measurable_of_countable fun p : ℕ × ℕ ↦ p.1 - p.2).comp_aemeasurable
        ((hN.aemeasurable_apply _).prodMk (hN.aemeasurable_apply _))

-- Partial sums of a sequence of natural numbers.
private def cumsum (x : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, x i

private lemma measurable_cumsum : Measurable cumsum :=
  measurable_pi_iff.2 fun _ ↦ Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

-- The path of `N` along the dyadic times of level `m`.
private noncomputable def row (N : ℝ≥0 → Ω → ℕ) (m : ℕ) (ω : Ω) : ℕ → ℕ :=
  fun j ↦ N (dyadic m j) ω

private lemma map_row (hN : IsPoissonProcess N r P) (m : ℕ) :
    P.map (row N m) =
      (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (r * dyadic m 1)).map cumsum := by
  rw [← (hN.hasLaw_rowIncr m).map_eq, AEMeasurable.map_map_of_aemeasurable
    measurable_cumsum.aemeasurable (hN.hasLaw_rowIncr m).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hN.ae_zero, hN.ae_monotone] with ω h0 hmono
  funext k
  simp only [Function.comp_apply, cumsum, row]
  rw [Finset.sum_range_tsub (f := fun j ↦ N (dyadic m j) ω)
    (fun a b h ↦ hmono (monotone_dyadic m h)), dyadic_zero, h0, Nat.sub_zero]

lemma isProbabilityMeasure (hN : IsPoissonProcess N r P) : IsProbabilityMeasure P :=
  (hN.hasLaw_sub (le_refl 0)).isProbabilityMeasure

private lemma aemeasurable_row (hN : IsPoissonProcess N r P) (m : ℕ) : AEMeasurable (row N m) P :=
  aemeasurable_pi_iff.2 fun _ ↦ hN.aemeasurable_apply _

-- The path of `N` along all dyadic times, level by level.
private noncomputable def dyadicPath (N : ℝ≥0 → Ω → ℕ) (ω : Ω) : ℕ → ℕ → ℕ :=
  fun m ↦ row N m ω

private lemma aemeasurable_dyadicPath (hN : IsPoissonProcess N r P) :
    AEMeasurable (dyadicPath N) P :=
  aemeasurable_pi_iff.2 fun m ↦ hN.aemeasurable_row m

-- The levels of a finite set `s`, read off the finest of them.
private def coarsen (s : Finset ℕ) (y : ℕ → ℕ) : ∀ _ : s, ℕ → ℕ :=
  fun i j ↦ y (j * 2 ^ (s.sup id - i))

private lemma measurable_coarsen (s : Finset ℕ) : Measurable (coarsen s) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

private lemma restrict_dyadicPath {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (s : Finset ℕ) (ω : Ω) :
    s.restrict (dyadicPath N ω) = coarsen s (row N (s.sup id) ω) := by
  funext i j
  simp only [Finset.restrict, dyadicPath, row, coarsen]
  exact congrArg (N · ω) (dyadic_mul_pow (Finset.le_sup (f := id) i.2) j).symm

-- Two Poisson processes of the same rate have the same law along the dyadic times.
private theorem map_dyadicPath_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {N' : ℝ≥0 → Ω' → ℕ} (hN : IsPoissonProcess N r P) (hN' : IsPoissonProcess N' r P') :
    P.map (dyadicPath N) = P'.map (dyadicPath N') := by
  have := hN.isProbabilityMeasure
  have := hN'.isProbabilityMeasure
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ ℕ → ℕ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun t ht ↦ ?_)
    (by rw [Measure.map_apply_of_aemeasurable hN.aemeasurable_dyadicPath MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hN'.aemeasurable_dyadicPath MeasurableSet.univ]
        simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
  have e1 : dyadicPath N ⁻¹' cylinder s S = row N (s.sup id) ⁻¹' (coarsen s ⁻¹' S) := by
    ext ω
    simp [cylinder, restrict_dyadicPath]
  have e2 : dyadicPath N' ⁻¹' cylinder s S = row N' (s.sup id) ⁻¹' (coarsen s ⁻¹' S) := by
    ext ω
    simp [cylinder, restrict_dyadicPath]
  have hc : MeasurableSet (cylinder s S) :=
    MeasurableSet.cylinder (α := fun _ : ℕ ↦ ℕ → ℕ) s hS
  rw [Measure.map_apply_of_aemeasurable hN.aemeasurable_dyadicPath hc,
    Measure.map_apply_of_aemeasurable hN'.aemeasurable_dyadicPath hc, e1, e2,
    ← Measure.map_apply_of_aemeasurable (hN.aemeasurable_row _) (measurable_coarsen s hS),
    ← Measure.map_apply_of_aemeasurable (hN'.aemeasurable_row _) (measurable_coarsen s hS),
    hN.map_row, hN'.map_row]

/-! ### Hitting times read off the dyadic path -/

-- The infimum of the dyadic times at which a dyadic path has reached `k`.
private noncomputable def dyadicHit (k : ℕ) (x : ℕ → ℕ → ℕ) : ℝ≥0∞ :=
  ⨅ m, ⨅ j, ⨅ (_ : k ≤ x m j), (dyadic m j : ℝ≥0∞)

private lemma measurable_dyadicHit (k : ℕ) : Measurable (dyadicHit k) := by
  refine Measurable.iInf fun m ↦ Measurable.iInf fun j ↦ ?_
  simp_rw [iInf_eq_if]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_Ici (a := k)).preimage ((measurable_pi_apply j).comp (measurable_pi_apply m))

-- A dyadic time just above `t`.
private lemma exists_dyadic_mem_Ioc (t : ℝ≥0) (m : ℕ) :
    ∃ j, t < dyadic m j ∧ (dyadic m j : ℝ) ≤ t + 1 / 2 ^ m := by
  refine ⟨⌊(t : ℝ) * 2 ^ m⌋₊ + 1, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    unfold dyadic
    push_cast
    rw [lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  · unfold dyadic
    push_cast
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    gcongr
    exact Nat.floor_le (by positivity)

private lemma coe_hittingTime_eq_dyadicHit {N : ℝ≥0 → Ω → ℕ} {k : ℕ} {ω : Ω}
    (hmono : Monotone fun t ↦ N t ω) (hne : {t | k ≤ N t ω}.Nonempty) :
    (hittingTime N k ω : ℝ≥0∞) = dyadicHit k (dyadicPath N ω) := by
  apply le_antisymm
  · refine le_iInf fun m ↦ le_iInf fun j ↦ le_iInf fun hj ↦ ENNReal.coe_le_coe.2 ?_
    exact csInf_le (OrderBot.bddBelow _) hj
  · rw [hittingTime, ENNReal.coe_sInf hne]
    refine le_iInf₂ fun t ht ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ≥0) < 1)
    obtain ⟨j, htj, hj⟩ := exists_dyadic_mem_Ioc t m
    have hmem : k ≤ dyadicPath N ω m j := ht.trans (hmono htj.le)
    calc dyadicHit k (dyadicPath N ω) ≤ dyadic m j :=
          iInf_le_of_le m (iInf_le_of_le j (iInf_le_of_le hmem le_rfl))
      _ ≤ t + ε := by
          rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
          refine hj.trans ?_
          push_cast
          gcongr
          have := NNReal.coe_lt_coe.2 hm
          push_cast at this
          rw [one_div, ← inv_pow] at *
          linarith

/-! ### Interarrival times -/

-- The gaps read off the dyadic path.
private noncomputable def dyadicGap (x : ℕ → ℕ → ℕ) (k : ℕ) : ℝ :=
  (dyadicHit (k + 1) x).toReal - (dyadicHit k x).toReal

private lemma measurable_dyadicGap : Measurable dyadicGap :=
  measurable_pi_iff.2 fun k ↦
    (measurable_dyadicHit (k + 1)).ennreal_toReal.sub (measurable_dyadicHit k).ennreal_toReal

-- Dyadic paths that reach every level.
private def reachesAll : Set (ℕ → ℕ → ℕ) :=
  {x | ∀ k, ∃ m j, k ≤ x m j}

private lemma measurableSet_reachesAll : MeasurableSet reachesAll := by
  simp only [reachesAll, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun j ↦
    (measurableSet_Ici (a := k)).preimage ((measurable_pi_apply j).comp (measurable_pi_apply m))

private lemma interarrival_eq_dyadicGap {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hmono : Monotone fun t ↦ N t ω)
    (hx : dyadicPath N ω ∈ reachesAll) :
    (fun k ↦ interarrival N k ω) = dyadicGap (dyadicPath N ω) := by
  have hne : ∀ k, {t | k ≤ N t ω}.Nonempty := fun k ↦
    let ⟨m, j, h⟩ := hx k
    ⟨dyadic m j, h⟩
  funext k
  simp only [interarrival, dyadicGap, ← coe_hittingTime_eq_dyadicHit hmono (hne _),
    ENNReal.coe_toReal]

private theorem interarrival_iid (hN : IsPoissonProcess N r P) (hr : 0 < r) :
    iIndepFun (interarrival N) P ∧ ∀ k, HasLaw (interarrival N k) (expMeasure r) P := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have := isProbabilityMeasure_expMeasure hr'
  have hP := hN.isProbabilityMeasure
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ expMeasure (r : ℝ) with hμ
  set T : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i with hTdef
  have hT : ∀ i, HasLaw (T i) (expMeasure r) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hind : iIndepFun T μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hN' := PoissonProcess.isPoissonProcess_count hr hT hind
  have hpos := PoissonProcess.ae_interarrival_pos hr hT
  have hreach' : ∀ᵐ ω ∂μ, dyadicPath (PoissonProcess.count T) ω ∈ reachesAll := by
    filter_upwards [hpos] with ω hω k
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (hω k) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨j, hj1, hj2⟩ := exists_dyadic_mem_Ioc
      ⟨PoissonProcess.arrivalTime T k ω, Finset.sum_nonneg fun i _ ↦ (hω i).le⟩ m
    refine ⟨m, j, (PoissonProcess.count_of_gap T (dyadic m j) ω (fun i ↦ (hω i).le) k
      ⟨(NNReal.coe_lt_coe.2 hj1).le, ?_⟩).ge⟩
    have hj2' : (dyadic m j : ℝ) ≤ PoissonProcess.arrivalTime T k ω + 1 / 2 ^ m := hj2
    rw [PoissonProcess.arrivalTime_succ]
    rw [one_div, ← inv_pow] at hj2'
    linarith
  have hlaw := map_dyadicPath_eq hN hN'
  have hreach : ∀ᵐ ω ∂P, dyadicPath N ω ∈ reachesAll := by
    have h1 : μ.map (dyadicPath (PoissonProcess.count T)) reachesAllᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hN'.aemeasurable_dyadicPath
        measurableSet_reachesAll.compl]
      exact ae_iff.1 hreach'
    rw [← hlaw, Measure.map_apply_of_aemeasurable hN.aemeasurable_dyadicPath
      measurableSet_reachesAll.compl] at h1
    exact ae_iff.2 h1
  have hgap : (fun ω k ↦ interarrival N k ω) =ᵐ[P] dyadicGap ∘ dyadicPath N := by
    filter_upwards [hN.ae_monotone, hreach] with ω hmono hx
    exact interarrival_eq_dyadicGap hmono hx
  have hgap' : (fun ω k ↦ T k ω) =ᵐ[μ] dyadicGap ∘ dyadicPath (PoissonProcess.count T) := by
    filter_upwards [hN'.ae_monotone, hreach', hpos] with ω hmono hx hω
    rw [Function.comp_apply, ← interarrival_eq_dyadicGap hmono hx]
    funext k
    simp only [interarrival, PoissonProcess.hittingTime_count hω, PoissonProcess.arrivalTime_succ]
    ring
  have hmeas : AEMeasurable (fun ω k ↦ interarrival N k ω) P :=
    (measurable_dyadicGap.comp_aemeasurable hN.aemeasurable_dyadicPath).congr hgap.symm
  have hmap : P.map (fun ω k ↦ interarrival N k ω) = μ := by
    rw [Measure.map_congr hgap, ← AEMeasurable.map_map_of_aemeasurable
      measurable_dyadicGap.aemeasurable hN.aemeasurable_dyadicPath, hlaw,
      AEMeasurable.map_map_of_aemeasurable measurable_dyadicGap.aemeasurable
        hN'.aemeasurable_dyadicPath, ← Measure.map_congr hgap']
    exact Measure.map_id
  have hk : ∀ k, HasLaw (interarrival N k) (expMeasure r) P := fun k ↦ by
    refine ⟨(measurable_pi_apply k).comp_aemeasurable hmeas, ?_⟩
    rw [show interarrival N k = (fun x : ℕ → ℝ ↦ x k) ∘ (fun ω k ↦ interarrival N k ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable hmeas, hmap]
    exact Measure.infinitePi_map_eval _ k
  refine ⟨?_, hk⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hmeas, hmap, hμ]
  congr 1
  funext k
  exact (hk k).map_eq.symm

/-- **Independent interarrival times of a Poisson process.** For a Poisson process `N` of rate
`r > 0`, the gaps `PoissonProcess.interarrival N k` between its successive hitting times are
independent.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem iIndepFun_interarrival (hN : IsPoissonProcess N r P) (hr : 0 < r) :
    iIndepFun (interarrival N) P :=
  (hN.interarrival_iid hr).1

/-- **Exponential interarrival times of a Poisson process.** For a Poisson process `N` of rate
`r > 0`, each gap `PoissonProcess.interarrival N k` between its successive hitting times has the
exponential law of rate `r`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem hasLaw_interarrival (hN : IsPoissonProcess N r P) (hr : 0 < r) (k : ℕ) :
    HasLaw (interarrival N k) (expMeasure r) P :=
  (hN.interarrival_iid hr).2 k

/-- **Gamma law of the hitting times of a Poisson process.** For a Poisson process `N` of rate
`r > 0`, the time `PoissonProcess.hittingTime N (n + 1)` at which its path first reaches `n + 1`
has the Gamma (Erlang) law of shape `n + 1` and rate `r`.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic
Press (1975), §4.2. -/
theorem hasLaw_hittingTime (hN : IsPoissonProcess N r P) (hr : 0 < r) (n : ℕ) :
    HasLaw (fun ω ↦ (hittingTime N (n + 1) ω : ℝ)) (gammaMeasure (n + 1) r) P := by
  have h := hasLaw_arrivalTime hr (hN.hasLaw_interarrival hr) (hN.iIndepFun_interarrival hr) n
  rwa [show arrivalTime (interarrival N) (n + 1) = fun ω ↦ (hittingTime N (n + 1) ω : ℝ) from
    funext fun ω ↦ arrivalTime_interarrival N (n + 1) ω] at h

end IsPoissonProcess

end ProbabilityTheory
