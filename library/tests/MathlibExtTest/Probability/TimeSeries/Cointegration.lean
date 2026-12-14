/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TimeSeries.Cointegration
public import MathlibExt.Probability.TimeSeries.RandomWalkVariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

/-!
# Tests for integrated processes and cointegration

Four witnesses, all built from the coordinate projections of i.i.d. standard Gaussians
(`whiteNoise`) on `Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)`:

* `whiteNoise` itself is `I(0)` (`whiteNoise_isI0`), via a trivial `k = 1`-dimensional
  representation whose nondegenerate-covariance clause is checked directly.
* The random walk `randomWalk` built from `whiteNoise`, together with its one-step lag,
  `pairProcess t = (randomWalk t, randomWalk (t - 1))`, is `I(1)` (`pairProcess_isI1`):
  nonstationary (a variance mismatch between `randomWalk 0` and `randomWalk 1`, pulled back
  along `IdentDistrib.comp` and `IdentDistrib.variance_eq`), with `I(0)` first difference
  `(whiteNoise t, whiteNoise (t-1))` (a genuine, nondegenerate 2-dimensional MA(1)
  representation driven by the same scalar innovations, embedding them into the two
  coordinates at lags `0` and `1`).
* `pairProcess` is cointegrated (`pairProcess_isCointegrated`) with cointegrating vector
  `(1, -1)`: `(1, -1) · pairProcess t = randomWalk t - randomWalk (t - 1) = whiteNoise t`,
  reusing `whiteNoise_isI0` directly.
* `whiteNoise` itself is *not* `I(1)` (`whiteNoise_not_isI1`): it is strictly stationary
  (invariant under every integer shift, since it is i.i.d.), so the first (nonstationarity)
  conjunct of `IsI1` fails outright.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.TimeSeries.Cointegration
open MathlibExt.Probability.TimeSeries.RandomWalkVariance (randomWalk_variance_of_iIndepFun)
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

/-! ## A. `whiteNoise` is `I(0)` -/

/-- The coordinate projections of i.i.d. standard Gaussians, `whiteNoise s ω = ω s`. -/
noncomputable def whiteNoise : ℤ → (ℤ → ℝ) → ℝ := fun s ω => ω s

/-- The probability measure making `whiteNoise`'s coordinates i.i.d. standard Gaussian. -/
noncomputable def whiteNoiseMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)

instance : IsProbabilityMeasure whiteNoiseMeasure := by
  unfold whiteNoiseMeasure; infer_instance

private lemma whiteNoise_iIndepFun : iIndepFun whiteNoise whiteNoiseMeasure :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

/-- Shorthand for the measurability of evaluation at a fixed time. -/
private lemma whiteNoise_measurable (t : ℤ) : Measurable (whiteNoise t) :=
  measurable_pi_apply (X := fun _ : ℤ => ℝ) t

private lemma whiteNoise_memLp (t : ℤ) : MemLp (whiteNoise t) 2 whiteNoiseMeasure := by
  have h1 : MemLp id ((2 : NNReal) : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact h1.comp_measurePreserving (measurePreserving_eval_infinitePi _ t)

private lemma whiteNoise_variance (t : ℤ) : variance (whiteNoise t) whiteNoiseMeasure = 1 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 1) t).variance_fun_comp
    (f := id) aemeasurable_id
  rwa [variance_id_gaussianReal] at h

private lemma whiteNoise_integral_eq_zero (t : ℤ) :
    (∫ ω, whiteNoise t ω ∂whiteNoiseMeasure) = 0 := by
  have heq := integral_map (μ := whiteNoiseMeasure)
    (whiteNoise_measurable t).aemeasurable aestronglyMeasurable_id
  show (∫ ω, id (whiteNoise t ω) ∂whiteNoiseMeasure) = 0
  rw [← heq]
  show (∫ y, id y ∂(Measure.map (fun ω : ℤ → ℝ => ω t) whiteNoiseMeasure)) = 0
  unfold whiteNoiseMeasure
  rw [Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) t]
  exact integral_id_gaussianReal

private lemma whiteNoise_identDistrib (t : ℤ) :
    IdentDistrib (whiteNoise t) (whiteNoise 0) whiteNoiseMeasure whiteNoiseMeasure :=
  ⟨(whiteNoise_measurable t).aemeasurable, (whiteNoise_measurable 0).aemeasurable,
    (Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) t).trans
      (Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) 0).symm⟩

/-- `whiteNoise` is strictly stationary: it is invariant under every integer shift, since
shifting an i.i.d. sequence by a fixed amount only reindexes it by a bijection. -/
private lemma whiteNoise_isStationary : IsStationary whiteNoise whiteNoiseMeasure := by
  intro k
  have hinj : Function.Injective (fun t : ℤ => t + k) := fun a b hab => by simpa using hab
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => gaussianReal 0 1) hinj
  exact ⟨(Measurable.of_eval
      (X := fun _ : ℤ => ℝ) fun t => measurable_pi_apply (t + k)).aemeasurable,
    (Measurable.of_eval (X := fun _ : ℤ => ℝ) fun t => measurable_pi_apply t).aemeasurable,
    by simpa [whiteNoise, whiteNoiseMeasure] using h⟩

/-- `whiteNoise` packaged into the single-dimensional innovation space `Fin 1 → ℝ`. -/
private noncomputable def wrapNoise : ℤ → (ℤ → ℝ) → (Fin 1 → ℝ) := fun t ω _ => whiteNoise t ω

/-- The embedding `ℝ →L[ℝ] (Fin 1 → ℝ)`, `x ↦ fun _ => x`: an isometry (the target's sup norm
of a constant function is that constant's absolute value). -/
private noncomputable def embNoise : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi (fun _ : Fin 1 => LinearMap.id))

/-- The projection `(Fin 1 → ℝ) →L[ℝ] ℝ`, evaluation at the only coordinate. -/
private noncomputable def proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj (0 : Fin 1))

private lemma wrapNoise_iIndepFun : iIndepFun wrapNoise whiteNoiseMeasure :=
  whiteNoise_iIndepFun.comp (g := fun _ : ℤ => fun x : ℝ => fun _ : Fin 1 => x)
    (fun _ => by fun_prop)

private lemma wrapNoise_memLp (t : ℤ) : MemLp (wrapNoise t) 2 whiteNoiseMeasure := by
  have hmeas : Measurable (wrapNoise t) :=
    measurable_pi_iff.mpr fun _ => whiteNoise_measurable t
  have hnormeq : ∀ ω, ‖wrapNoise t ω‖ = ‖whiteNoise t ω‖ := fun ω => pi_norm_const _
  rw [MemLp, eLpNorm_congr_norm_ae hmeas.aestronglyMeasurable
    (whiteNoise_measurable t).aestronglyMeasurable (Filter.Eventually.of_forall hnormeq)]
  exact whiteNoise_memLp t

private lemma wrapNoise_integral_eq_zero : (∫ ω, wrapNoise 0 ω ∂whiteNoiseMeasure) = 0 := by
  have heq : wrapNoise 0 = fun ω => embNoise (whiteNoise 0 ω) := rfl
  rw [heq, ContinuousLinearMap.integral_comp_comm embNoise
    ((whiteNoise_memLp 0).integrable (by norm_num)), whiteNoise_integral_eq_zero]
  simp

private lemma wrapNoise_identDistrib (t : ℤ) :
    IdentDistrib (wrapNoise t) (wrapNoise 0) whiteNoiseMeasure whiteNoiseMeasure :=
  (whiteNoise_identDistrib t).comp (u := fun x : ℝ => fun _ : Fin 1 => x) (by fun_prop)

/-- Nondegenerate covariance of `wrapNoise 0`: every nonzero linear functional of it has
positive variance, since `(Fin 1 → ℝ)` is one-dimensional and `whiteNoise 0` has variance `1`. -/
private lemma wrapNoise_nondegenerate (v : (Fin 1 → ℝ) →L[ℝ] ℝ) (hv : v ≠ 0) :
    0 < variance (fun ω => v (wrapNoise 0 ω)) whiteNoiseMeasure := by
  set c : ℝ := v (fun _ => 1) with hc
  have hc0 : c ≠ 0 := by
    intro h
    refine hv (ContinuousLinearMap.ext fun w => ?_)
    have hw : w = w 0 • (fun _ : Fin 1 => (1 : ℝ)) := by funext i; fin_cases i; simp
    rw [hw, map_smul, ← hc, h, smul_eq_mul, mul_zero, zero_apply]
  have heq : (fun ω => v (wrapNoise 0 ω)) = fun ω => c * whiteNoise 0 ω := by
    funext ω
    have hw : wrapNoise 0 ω = whiteNoise 0 ω • (fun _ : Fin 1 => (1 : ℝ)) := by
      funext i; simp [wrapNoise]
    show v (wrapNoise 0 ω) = c * whiteNoise 0 ω
    rw [hw, map_smul, smul_eq_mul, hc]; ring
  rw [heq, variance_const_mul, whiteNoise_variance, mul_one]
  exact (pow_pos (abs_pos.mpr hc0) 2).trans_eq (sq_abs c)

/-- `whiteNoise` satisfies `IsI0`, with a trivial `k = 1`-dimensional representation whose
single nonzero weight is the projection `proj0`. -/
theorem whiteNoise_isI0 : IsI0 whiteNoise whiteNoiseMeasure := by
  refine ⟨1, 0, fun j => if j = 0 then proj0 else 0, wrapNoise, wrapNoise_iIndepFun,
    wrapNoise_identDistrib, wrapNoise_memLp 0, wrapNoise_integral_eq_zero,
    fun v hv => wrapNoise_nondegenerate v hv, ?_, ?_, ?_⟩
  · have h : (fun j : ℕ => (j : ℝ) * ‖(if j = 0 then proj0 else (0 : (Fin 1 → ℝ) →L[ℝ] ℝ))‖)
        = fun _ => 0 := by
      funext j; rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp [hj]
    rw [h]; exact summable_zero
  · have h : (∑' j : ℕ, (if j = 0 then proj0 else (0 : (Fin 1 → ℝ) →L[ℝ] ℝ))) = proj0 := by
      rw [tsum_eq_single 0 (fun j hj => by simp [hj])]; simp
    rw [h]
    intro hc
    have := DFunLike.congr_fun hc (fun _ => (1 : ℝ))
    simp [proj0, LinearMap.proj] at this
  · intro t
    apply Filter.Eventually.of_forall
    intro ω
    have h := hasSum_single (f := fun j : ℕ =>
      (if j = 0 then proj0 else (0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) (wrapNoise (t - (j : ℤ)) ω)) 0
      (fun j hj => by simp [hj])
    simpa [proj0, LinearMap.proj, wrapNoise] using h

/-! ## B. A random walk is `I(1)` -/

/-- The two-sided random walk built from `whiteNoise`: `randomWalk 0 = 0`, and
`randomWalk t - randomWalk (t - 1) = whiteNoise t` for every `t` (`randomWalk_sub`). -/
noncomputable def randomWalk (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  if 0 ≤ t then ∑ k ∈ Finset.range t.toNat, whiteNoise ((k : ℤ) + 1) ω
  else -∑ k ∈ Finset.range (-t).toNat, whiteNoise (-(k : ℤ)) ω

/-- The defining telescoping identity: `randomWalk t - randomWalk (t - 1) = whiteNoise t`,
for every `t : ℤ` (not just `t ≥ 0`). -/
theorem randomWalk_sub (t : ℤ) (ω : ℤ → ℝ) :
    randomWalk t ω - randomWalk (t - 1) ω = whiteNoise t ω := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · unfold randomWalk
    have h1 : ¬0 ≤ t := by omega
    have h2 : ¬0 ≤ t - 1 := by omega
    simp only [h1, h2, ite_false]
    have hn : (-(t - 1)).toNat = (-t).toNat + 1 := by omega
    rw [hn, Finset.sum_range_succ]
    have hcast : -(((-t).toNat : ℕ) : ℤ) = t := by omega
    rw [hcast]; ring
  · subst ht
    unfold randomWalk
    norm_num [whiteNoise]
  · unfold randomWalk
    have h1 : 0 ≤ t := le_of_lt ht
    have h2 : 0 ≤ t - 1 := by omega
    simp only [h1, h2, ite_true]
    have hn : (t - 1).toNat + 1 = t.toNat := by omega
    rw [← hn, Finset.sum_range_succ]
    have hcast : (((t - 1).toNat : ℕ) : ℤ) + 1 = t := by omega
    rw [hcast]; ring

private lemma randomWalk_variance_pos (t : ℤ) (ht : 0 < t) :
    variance (randomWalk t) whiteNoiseMeasure = (t.toNat : ℝ) := by
  have heq : randomWalk t
      = randomWalkPartialSum (fun k : ℕ => whiteNoise ((k : ℤ) + 1)) t.toNat := by
    funext ω; unfold randomWalk randomWalkPartialSum
    simp [ht.le]
  rw [heq]
  have hindep : iIndepFun (fun k : ℕ => whiteNoise ((k : ℤ) + 1)) whiteNoiseMeasure :=
    whiteNoise_iIndepFun.precomp (g := fun k : ℕ => (k : ℤ) + 1)
      (fun a b hab => by simpa using hab)
  have hLp : ∀ k : ℕ, MemLp (whiteNoise ((k : ℤ) + 1)) 2 whiteNoiseMeasure :=
    fun k => whiteNoise_memLp _
  have hVar : ∀ k : ℕ, variance (whiteNoise ((k : ℤ) + 1)) whiteNoiseMeasure
      = variance (whiteNoise (((0 : ℕ) : ℤ) + 1)) whiteNoiseMeasure :=
    fun k => by rw [whiteNoise_variance, whiteNoise_variance]
  rw [randomWalk_variance_of_iIndepFun _ hLp hindep hVar t.toNat, whiteNoise_variance, mul_one]

private lemma randomWalk_variance_zero : variance (randomWalk 0) whiteNoiseMeasure = 0 := by
  have h : randomWalk 0 = fun _ => (0 : ℝ) := by funext ω; simp [randomWalk]
  rw [h]; exact variance_zero _

/-- The pair process `(randomWalk t, randomWalk (t - 1))`. -/
noncomputable def pairProcess (t : ℤ) (ω : ℤ → ℝ) : Fin 2 → ℝ :=
  ![randomWalk t ω, randomWalk (t - 1) ω]

private lemma pairProcess_sub (t : ℤ) (ω : ℤ → ℝ) :
    pairProcess t ω - pairProcess (t - 1) ω = ![whiteNoise t ω, whiteNoise (t - 1) ω] := by
  funext i
  fin_cases i
  · exact randomWalk_sub t ω
  · exact randomWalk_sub (t - 1) ω

/-- Embeds the lag-`0` innovation into the first coordinate of `Fin 2 → ℝ`. -/
private noncomputable def inj0 : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi (fun i : Fin 2 => if i = 0 then LinearMap.proj (0 : Fin 1) else 0))

/-- Embeds the lag-`1` innovation into the second coordinate of `Fin 2 → ℝ`. -/
private noncomputable def inj1 : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi (fun i : Fin 2 => if i = 1 then LinearMap.proj (0 : Fin 1) else 0))

/-- The moving-average weights of `ΔpairProcess`: lag `0` embeds into the first coordinate,
lag `1` into the second, every other lag is `0`. -/
private noncomputable def pairPsi (j : ℕ) : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  if j = 0 then inj0 else if j = 1 then inj1 else 0

private lemma pairPsi_not_mem {j : ℕ} (hj : j ∉ ({0, 1} : Finset ℕ)) : pairPsi j = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [pairPsi, hj.1, hj.2]

private lemma pairPsi_tsum_eq : (∑' j : ℕ, pairPsi j) = inj0 + inj1 := by
  rw [tsum_eq_sum (s := {0, 1}) (fun j hj => pairPsi_not_mem hj)]; simp [pairPsi]

/-- `ΔpairProcess` satisfies `IsI0`, via a genuine (nondegenerate) 2-dimensional MA(1)
representation driven by `wrapNoise`: lag `0` gives the first coordinate, lag `1` the second. -/
theorem pairProcess_sub_isI0 :
    IsI0 (fun t ω => pairProcess t ω - pairProcess (t - 1) ω) whiteNoiseMeasure := by
  refine ⟨1, 0, pairPsi, wrapNoise, wrapNoise_iIndepFun, wrapNoise_identDistrib,
    wrapNoise_memLp 0, wrapNoise_integral_eq_zero, fun v hv => wrapNoise_nondegenerate v hv, ?_,
    ?_, ?_⟩
  · have h : (fun j : ℕ => (j : ℝ) * ‖pairPsi j‖)
        = fun j => if j ∈ ({0, 1} : Finset ℕ) then (j : ℝ) * ‖pairPsi j‖ else 0 := by
      funext j
      by_cases hj : j ∈ ({0, 1} : Finset ℕ)
      · simp [hj]
      · simp [hj, pairPsi_not_mem hj]
    rw [h]
    exact summable_of_ne_finset_zero (s := {0, 1}) (fun j hj => by simp [hj])
  · rw [pairPsi_tsum_eq]
    intro hc
    have := DFunLike.congr_fun hc (fun _ => (1 : ℝ))
    simp [inj0, inj1, LinearMap.pi, LinearMap.proj] at this
    have h0 := congrFun this 0
    simp at h0
  · intro t
    apply Filter.Eventually.of_forall
    intro ω
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := ({0, 1} : Finset ℕ))
      (f := fun j : ℕ => pairPsi j (wrapNoise (t - (j : ℤ)) ω))
      (fun j hj => by rw [pairPsi_not_mem hj]; simp)
    have hsum : ∑ j ∈ ({0, 1} : Finset ℕ), pairPsi j (wrapNoise (t - (j : ℤ)) ω)
        = inj0 (wrapNoise t ω) + inj1 (wrapNoise (t - 1) ω) := by simp [pairPsi]
    rw [hsum] at h
    have hw0 : inj0 (wrapNoise t ω) = ![whiteNoise t ω, 0] := by
      funext i; fin_cases i <;> simp [inj0, wrapNoise, LinearMap.pi, LinearMap.proj]
    have hw1 : inj1 (wrapNoise (t - 1) ω) = ![0, whiteNoise (t - 1) ω] := by
      funext i; fin_cases i <;> simp [inj1, wrapNoise, LinearMap.pi, LinearMap.proj]
    rw [hw0, hw1] at h
    have hsimp : (![whiteNoise t ω, (0:ℝ)]) + (![(0:ℝ), whiteNoise (t - 1) ω])
        = ![whiteNoise t ω, whiteNoise (t - 1) ω] := by
      funext i; fin_cases i <;> simp
    rw [hsimp] at h
    simpa only [sub_zero, pairProcess_sub] using h

/-- `pairProcess` is not strictly stationary: its first coordinate, `randomWalk`, has
mismatched variance at times `0` and `1`. -/
private lemma pairProcess_not_isStationary : ¬ IsStationary pairProcess whiteNoiseMeasure := by
  intro hstat
  have h1 := hstat 1
  have heval : IdentDistrib (fun ω => pairProcess (0 + 1) ω 0) (fun ω => pairProcess 0 ω 0)
      whiteNoiseMeasure whiteNoiseMeasure :=
    h1.comp (u := fun f : ℤ → (Fin 2 → ℝ) => f 0 0) (by fun_prop)
  have hveq := heval.variance_eq
  simp only [zero_add] at hveq
  have hv1 : variance (fun ω => pairProcess 1 ω 0) whiteNoiseMeasure = 1 := by
    have h := randomWalk_variance_pos 1 one_pos
    simp only [Int.toNat_one, Nat.cast_one] at h
    convert h using 2 with ω
    simp [pairProcess]
  have hv0 : variance (fun ω => pairProcess 0 ω 0) whiteNoiseMeasure = 0 := by
    have h := randomWalk_variance_zero
    convert h using 2 with ω
    simp [pairProcess]
  rw [hv1, hv0] at hveq
  norm_num at hveq

/-- The random walk's one-step pair `pairProcess` is `I(1)`. -/
theorem pairProcess_isI1 : IsI1 pairProcess whiteNoiseMeasure :=
  ⟨pairProcess_not_isStationary, pairProcess_sub_isI0⟩

/-! ## C. `pairProcess` is cointegrated -/

/-- `(1, -1)` is a cointegrating vector: it recovers `whiteNoise`, already known `I(0)`. -/
theorem pairProcess_isCointegrated : IsCointegrated pairProcess whiteNoiseMeasure := by
  refine ⟨pairProcess_isI1, ![1, -1], ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num [Matrix.cons_val_zero] at this
  · have heq : (fun t ω => ∑ i, (![1, -1] : Fin 2 → ℝ) i * pairProcess t ω i) = whiteNoise := by
      funext t ω
      have : ∑ i, (![1, -1] : Fin 2 → ℝ) i * pairProcess t ω i
          = pairProcess t ω 0 - pairProcess t ω 1 := by
        simp [Fin.sum_univ_two]; ring
      rw [this]
      show randomWalk t ω - randomWalk (t - 1) ω = whiteNoise t ω
      exact randomWalk_sub t ω
    rw [heq]
    exact whiteNoise_isI0

/-! ## D. `whiteNoise` is *not* `I(1)` -/

/-- `whiteNoise` fails `IsI1`: it is strictly stationary, so the nonstationarity conjunct
fails outright. -/
theorem whiteNoise_not_isI1 : ¬ IsI1 whiteNoise whiteNoiseMeasure :=
  fun h => h.1 whiteNoise_isStationary
