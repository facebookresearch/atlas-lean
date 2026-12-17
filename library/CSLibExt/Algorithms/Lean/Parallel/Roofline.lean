/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Roofline model

For a positive peak floating-point rate and a positive peak memory bandwidth, the roofline is
a performance ceiling at positive operational intensity: the minimum of the compute and bandwidth
roofs. The rising bandwidth roof meets the flat compute roof at the ridge point. The intensity
of a run is its positive operation count divided by its positive cache–DRAM traffic in bytes,
not by the number of operands touched. Execution times enter only through the roofline bound:
for positive peak rate, bandwidth, operation count and traffic, a run of positive duration that
is no faster than its operations at the peak rate and its traffic at the peak bandwidth attains
at most the roofline at its intensity. This module does not model the additional
optimization-specific ceilings.

## Main results

- `roofline_bound`: for positive peak rate, bandwidth, operation count and traffic, the roofline
  bound on the attained rate, with equality at the larger of the compute and traffic times and
  strict inequality at their sum; the memory-bound and compute-bound regimes on either side of
  the ridge point; and the continuity and monotonicity of the roofline in the intensity.

## References

- Samuel Webb Williams, Andrew Waterman and David A. Patterson, *Roofline: An Insightful Visual
  Performance Model for Floating-Point Programs and Multicore Architectures*, Technical Report
  UCB/EECS-2008-134 (2008), §§2–3, especially the displayed minimum and Figure 1 in §3.
  The published version is *Roofline: an insightful visual performance model for multicore
  architectures*, Communications of the ACM 52(4) (2009), 65–76.
-/

namespace Cslib.Algorithms.Lean.Parallel

/-- **Roofline model.** The total real-valued formula `min peak (bandwidth * intensity)`.
Its performance interpretation is for positive `peak` (floating-point operations per second),
`bandwidth` (bytes per second), and `intensity` (floating-point operations per byte). With
positive work and positive traffic, `intensity` is the work divided by the bytes transferred
between the processor caches and DRAM, after cache filtering, not an operand count.
The ridge is `peak / bandwidth`: intensities strictly below it are memory bound, and those
at or above it are compute bound. The formula also evaluates on nonpositive arguments, without
asserting a performance interpretation there.

Source: Williams, Waterman and Patterson, *Roofline: An Insightful Visual Performance Model
for Floating-Point Programs and Multicore Architectures*, UCB/EECS-2008-134, §§2–3, displayed
attainable-performance formula and Figure 1. -/
@[expose] public noncomputable def rooflineModel (peak bandwidth intensity : ℝ) : ℝ :=
  min peak (bandwidth * intensity)

/-- **Roofline evaluation.** For any real peak, bandwidth, and intensity, the roofline is the
minimum of the peak and the product of bandwidth and intensity. -/
public theorem rooflineModel_eq_min (peak bandwidth intensity : ℝ) :
    rooflineModel peak bandwidth intensity = min peak (bandwidth * intensity) := rfl

/-- **Memory roof below the ridge.** For positive bandwidth, an intensity strictly below
`peak / bandwidth` gives `bandwidth * intensity`, strictly less than the peak rate. -/
public theorem rooflineModel_of_lt_ridge {peak bandwidth intensity : ℝ}
    (bandwidth_pos : 0 < bandwidth) (h : intensity < peak / bandwidth) :
    rooflineModel peak bandwidth intensity = bandwidth * intensity ∧
      bandwidth * intensity < peak := by
  have hmul : bandwidth * intensity < peak := by
    simpa only [mul_comm] using (lt_div_iff₀ bandwidth_pos).mp h
  rw [rooflineModel_eq_min]
  exact ⟨min_eq_right hmul.le, hmul⟩

/-- **Compute roof at and above the ridge.** For positive bandwidth, if
`peak / bandwidth ≤ intensity` then the roofline equals the peak rate. -/
public theorem rooflineModel_of_ridge_le {peak bandwidth intensity : ℝ}
    (bandwidth_pos : 0 < bandwidth) (h : peak / bandwidth ≤ intensity) :
    rooflineModel peak bandwidth intensity = peak := by
  rw [rooflineModel_eq_min]
  exact min_eq_left (by simpa only [mul_comm] using (div_le_iff₀ bandwidth_pos).mp h)

/-- **Roofline from measured traffic.** For positive bandwidth and positive cache–DRAM
traffic `traffic`, use intensity `work / traffic`. The result is `bandwidth * (work / traffic)`
when `work < (peak / bandwidth) * traffic`, and `peak` otherwise. The identity holds for any
real peak rate and work. -/
public theorem rooflineModel_of_traffic {peak bandwidth work traffic : ℝ}
    (bandwidth_pos : 0 < bandwidth) (traffic_pos : 0 < traffic) :
    rooflineModel peak bandwidth (work / traffic) =
      if work < peak / bandwidth * traffic then bandwidth * (work / traffic) else peak := by
  split_ifs with h
  · exact (rooflineModel_of_lt_ridge bandwidth_pos ((div_lt_iff₀ traffic_pos).2 h)).1
  · exact rooflineModel_of_ridge_le bandwidth_pos ((le_div_iff₀ traffic_pos).2 (le_of_not_gt h))

/-- **Roofline bound, regimes and shape.** Let $\pi > 0$ and $\beta > 0$ be real numbers, read
as a machine's peak floating-point rate and peak memory bandwidth, let
$P(I) = \min(\pi, \beta I)$ be the roofline at a real operational intensity $I$, and let
$I^\ast = \pi/\beta$ be its ridge point. Then:

1. for all real $W > 0$ and $Q > 0$, read as the floating-point operations and the bytes of
   memory traffic of a kernel, whose operational intensity is $W/Q$, and for every real $T > 0$
   with $T \ge W/\pi$ and $T \ge Q/\beta$, read as an execution time no shorter than the
   operations take at the peak rate and the traffic takes at the peak bandwidth, the attained
   rate $W/T$ is at most $P(W/Q)$; it equals $P(W/Q)$ for $T = \max(W/\pi, Q/\beta)$ and is
   strictly smaller than $P(W/Q)$ for $T = W/\pi + Q/\beta$;
2. $P(I) = \beta I < \pi$ for every real $I$ with $0 < I < I^\ast$, and $P(I) = \pi$ for every
   real $I \ge I^\ast$;
3. $P$ is continuous and nondecreasing on $(0, \infty)$, and strictly increasing on
   $(0, I^\ast]$.

Source: [S. W. Williams, A. Waterman and D. A. Patterson, *Roofline: An Insightful Visual
Performance Model for Floating-Point Programs and Multicore Architectures* (§3; §4, first
paragraph)][williams2008roofline], which defines the roofline and its ridge point, calls a
kernel memory bound on the sloped part of the roofline and compute bound on its flat part, and
presents the roofline as an upper bound on the attainable performance of a kernel; the statement
through execution times, its equality and strict cases, and item 3 are derived here. -/
public theorem roofline_bound {peak bandwidth : ℝ} (peak_pos : 0 < peak)
    (bandwidth_pos : 0 < bandwidth) :
    (∀ work traffic : ℝ, 0 < work → 0 < traffic →
      (∀ time : ℝ, 0 < time → work / peak ≤ time → traffic / bandwidth ≤ time →
        work / time ≤ rooflineModel peak bandwidth (work / traffic)) ∧
      work / max (work / peak) (traffic / bandwidth) =
        rooflineModel peak bandwidth (work / traffic) ∧
      work / (work / peak + traffic / bandwidth) <
        rooflineModel peak bandwidth (work / traffic)) ∧
    (∀ intensity ∈ Set.Ioo 0 (peak / bandwidth),
      rooflineModel peak bandwidth intensity = bandwidth * intensity ∧
        bandwidth * intensity < peak) ∧
    (∀ intensity, peak / bandwidth ≤ intensity → rooflineModel peak bandwidth intensity = peak) ∧
    ContinuousOn (rooflineModel peak bandwidth) (Set.Ioi 0) ∧
    MonotoneOn (rooflineModel peak bandwidth) (Set.Ioi 0) ∧
    StrictMonoOn (rooflineModel peak bandwidth) (Set.Ioc 0 (peak / bandwidth)) := by
  refine ⟨fun work traffic work_pos traffic_pos => ?_,
    fun _ h => rooflineModel_of_lt_ridge bandwidth_pos h.2,
    fun _ h => rooflineModel_of_ridge_le bandwidth_pos h, ?_, ?_, ?_⟩
  · have compute_pos : 0 < work / peak := div_pos work_pos peak_pos
    have memory_pos : 0 < traffic / bandwidth := div_pos traffic_pos bandwidth_pos
    have at_compute : work / (work / peak) = peak := div_div_cancel₀ work_pos.ne'
    have at_memory : work / (traffic / bandwidth) = bandwidth * (work / traffic) := by
      rw [div_div_eq_mul_div]
      ring
    have attained : work / max (work / peak) (traffic / bandwidth) =
        rooflineModel peak bandwidth (work / traffic) := by
      rw [rooflineModel_eq_min]
      rcases le_total (work / peak) (traffic / bandwidth) with h | h
      · rw [max_eq_right h, at_memory, min_eq_right]
        calc bandwidth * (work / traffic) = work / (traffic / bandwidth) := at_memory.symm
          _ ≤ work / (work / peak) := div_le_div_of_nonneg_left work_pos.le compute_pos h
          _ = peak := at_compute
      · rw [max_eq_left h, at_compute, min_eq_left]
        calc peak = work / (work / peak) := at_compute.symm
          _ ≤ work / (traffic / bandwidth) := div_le_div_of_nonneg_left work_pos.le memory_pos h
          _ = bandwidth * (work / traffic) := at_memory
    refine ⟨fun time time_pos h_compute h_memory => ?_, attained, ?_⟩
    · rw [rooflineModel_eq_min, le_min_iff, div_le_iff₀ time_pos, div_le_iff₀ time_pos]
      refine ⟨by simpa only [mul_comm] using (div_le_iff₀ peak_pos).mp h_compute, ?_⟩
      calc work = work / traffic * traffic := (div_mul_cancel₀ work traffic_pos.ne').symm
        _ ≤ work / traffic * (time * bandwidth) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ bandwidth_pos).mp h_memory)
              (div_pos work_pos traffic_pos).le
        _ = bandwidth * (work / traffic) * time := by ring
    · rw [← attained]
      exact div_lt_div_of_pos_left work_pos (lt_max_of_lt_left compute_pos)
        (max_lt (lt_add_of_pos_right _ memory_pos) (lt_add_of_pos_left _ compute_pos))
  · exact (continuous_const.min (continuous_const.mul continuous_id)).continuousOn
  · intro x _ y _ hxy
    rw [rooflineModel_eq_min, rooflineModel_eq_min]
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left hxy bandwidth_pos.le)
  · intro x _ y hy hxy
    rw [(rooflineModel_of_lt_ridge bandwidth_pos (hxy.trans_le hy.2)).1, rooflineModel_eq_min,
      min_eq_right ((le_div_iff₀' bandwidth_pos).mp hy.2)]
    exact mul_lt_mul_of_pos_left hxy bandwidth_pos

end Cslib.Algorithms.Lean.Parallel
