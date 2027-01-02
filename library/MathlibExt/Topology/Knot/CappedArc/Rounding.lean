/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-!
# Sampling a loop with smooth joins

On each mesh cell the velocity passes smoothly between successive chord
velocities. The formulas from neighboring cells agree on a collar of their
common endpoint. Strict growth of a projection on the three sample points
gives a positive projected derivative throughout the cell.
-/

public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff
open intervalIntegral

private def weight (t : ℝ) := Real.smoothTransition (3 * t - 1)
private def prim (t : ℝ) := ∫ x in (0 : ℝ)..t, weight x

private theorem smooth_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 3 * t - 1))

private theorem dprim (t : ℝ) : HasDerivAt prim (weight t) t :=
  integral_hasDerivAt_right (smooth_weight.continuous.intervalIntegrable _ _)
    (smooth_weight.continuous.stronglyMeasurableAtFilter _ _) smooth_weight.continuous.continuousAt

private theorem smooth_prim : ContDiff ℝ ∞ prim := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (dprim x).differentiableAt, ?_⟩
  rw [show deriv prim = weight from funext fun x => (dprim x).deriv]
  exact smooth_weight

private theorem collars {t : ℝ} (hl : -(1 / 3) < t) (hr : t ≤ 0) :
    prim t = 0 ∧ prim (t + 1) = prim 1 + t := by
  constructor
  · have h : EqOn weight (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_ge hr]
      exact fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
    unfold prim
    rw [integral_congr h, integral_const, smul_zero]
  · have h : EqOn weight (fun _ => 1) (uIcc 1 (t + 1)) := by
      rw [uIcc_of_ge (by linarith : t + 1 ≤ 1)]
      exact fun x hx => Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    unfold prim
    rw [← integral_add_adjacent_intervals (smooth_weight.continuous.intervalIntegrable 0 1)
      (smooth_weight.continuous.intervalIntegrable 1 (t + 1)), integral_congr h, integral_const]
    simp

private def cell (a b c : R3) (x : ℝ) :=
  a + prim 1 • (b - a) + (x - prim x) • (b - a) + prim x • (c - b)

private def piece (F : ℝ → R3) (k x : ℝ) :=
  cell (F k) (F (k + 1)) (F (k + 2)) (x - k)

private theorem near_piece (F : ℝ → R3) (t : ℝ) :
    (fun x : ℝ => piece F ⌊x⌋ x) =ᶠ[𝓝 t] piece F ⌊t⌋ := by
  filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) - 1 / 3 < t by linarith [Int.floor_le t])
    (Int.lt_floor_add_one t)] with x hx
  rcases le_or_gt (⌊t⌋ : ℝ) x with h | h
  · rw [Int.floor_eq_iff.mpr ⟨h, hx.2⟩]
  have h' : ⌊x⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hx.1])
  obtain ⟨h₀, h₁⟩ := collars (t := x - ⌊t⌋) (by linarith [hx.1]) (by linarith)
  rw [h']
  unfold piece cell
  push_cast
  rw [sub_add_cancel, show (⌊t⌋ : ℝ) - 1 + 2 = ⌊t⌋ + 1 by ring,
    show x - (⌊t⌋ - 1 : ℝ) = x - ⌊t⌋ + 1 by ring, h₀, h₁]
  module

/-- Sample `f` at integer multiples of `1 / n` and smoothly interpolate the
successive chord velocities on each cell. For `n = 0` this is constant at `f 0`. -/
def rounding (n : ℕ) (f : ℝ → R3) (x : ℝ) : R3 :=
  piece (fun j => f (j / n)) ⌊x * n⌋ (x * n)

/-- For every natural number `n` and every map `f` from the real line to three-space,
`rounding n f` is smooth. -/
theorem smooth_rounding (n : ℕ) (f : ℝ → R3) : ContDiff ℝ ∞ (rounding n f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let F := fun j : ℝ => f (j / n)
  have h : ContDiff ℝ ∞ (piece F ⌊x * n⌋) := by
    unfold piece cell
    have := smooth_prim
    fun_prop
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ => y * n) x := by fun_prop
  exact (h.contDiffAt.comp x hc).congr_of_eventuallyEq
    ((continuousAt_id.mul_const (n : ℝ)).eventually (near_piece F (x * n)))

/-- If `f` has period one and `n` is a positive natural number, then `rounding n f` has period
one. -/
theorem periodic_rounding {f : ℝ → R3} (hp : Function.Periodic f 1) {n : ℕ} (hn : 0 < n) :
    Function.Periodic (rounding n f) 1 := by
  intro x
  have h : (n : ℝ) ≠ 0 := by positivity
  have e (t : ℝ) : f ((t + n) / n) = f (t / n) := by rw [add_div, div_self h, hp]
  unfold rounding piece
  rw [add_mul, one_mul, Int.floor_add_natCast]
  push_cast
  rw [add_sub_add_right_eq_sub, e, add_right_comm _ (n : ℝ) 1, e, add_right_comm _ (n : ℝ) 2, e]

private theorem projected {n : ℕ} (hn : 0 < n) (f : ℝ → R3) (x : ℝ) (L : R3 →L[ℝ] ℝ)
    (h : L (f (⌊x * n⌋ / (n : ℝ))) < L (f ((⌊x * n⌋ + 1) / (n : ℝ))))
    (k : L (f ((⌊x * n⌋ + 1) / (n : ℝ))) < L (f ((⌊x * n⌋ + 2) / (n : ℝ)))) :
    0 < L (deriv (rounding n f) x) := by
  let F := fun j : ℝ => f (j / n)
  let i : ℝ := ⌊x * n⌋
  let v := F (i + 1) - F i
  let w := F (i + 2) - F (i + 1)
  let q := weight (x * n - i)
  have hc : HasDerivAt (cell (F i) (F (i + 1)) (F (i + 2))) ((1 - q) • v + q • w)
      (x * n - i) :=
    ((((hasDerivAt_id' _).sub (dprim _)).smul_const v).const_add
      (F i + prim 1 • v)).add ((dprim _).smul_const w)
  have hd : HasDerivAt (rounding n f) ((n : ℝ) • ((1 - q) • v + q • w)) x := by
    have hx : HasDerivAt (fun t : ℝ => t * n - i) (n : ℝ) x := by
      simpa using ((hasDerivAt_id' x).mul_const (n : ℝ)).sub_const i
    exact (hc.scomp x hx).congr_of_eventuallyEq
      ((continuousAt_id.mul_const (n : ℝ)).eventually (near_piece F (x * n)))
  have hv : 0 < L v := by unfold v; rw [map_sub]; exact sub_pos.mpr h
  have hw : 0 < L w := by unfold w; rw [map_sub]; exact sub_pos.mpr k
  rw [hd.deriv, map_smul, smul_eq_mul]
  apply mul_pos (by positivity)
  have hq : 0 ≤ q := Real.smoothTransition.nonneg _
  have hq' : q ≤ 1 := Real.smoothTransition.le_one _
  simp only [map_add, map_smul, smul_eq_mul]
  rcases hq.eq_or_lt with h₀ | h₀
  · rw [← h₀]; simpa using hv
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq') hv.le) (mul_pos h₀ hw)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {x : ι → ℝ} {t : ℝ} {f : ι → ℝ → R3}

private theorem sample_limit (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 t)) (c : ℝ) :
    Tendsto (fun i => (⌊x i * n i⌋ + c) / (n i : ℝ)) l (𝓝 t) := by
  have hz : Tendsto (fun i => (c - Int.fract (x i * n i)) / (n i : ℝ)) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun _ => sub_le_sub_left (Int.fract_lt_one _).le c)
      (Eventually.of_forall fun _ => sub_le_self c (Int.fract_nonneg _))
      (tendsto_natCast_atTop_atTop.comp hn)
  have h := hx.add hz
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have : (n i : ℝ) ≠ 0 := by positivity
  unfold Int.fract
  field_simp
  ring

/-- As the number of cells tends to infinity and the evaluation parameter tends
to `t`, the rounded values tend to `v` if the original values tend to `v` along
every choice of parameters tending to `t` on the same filter. -/
theorem tendsto_rounding (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 t)) {v : R3}
    (hf : ∀ y : ι → ℝ, Tendsto y l (𝓝 t) → Tendsto (fun i => f i (y i)) l (𝓝 v)) :
    Tendsto (fun i => rounding (n i) (f i) (x i)) l (𝓝 v) := by
  have h₀ := hf _ (sample_limit hn hx 0)
  simp only [add_zero] at h₀
  have h₁ := hf _ (sample_limit hn hx 1)
  have h₂ := hf _ (sample_limit hn hx 2)
  have hv := h₁.sub h₀
  have hw := h₂.sub h₁
  rw [sub_self] at hv hw
  let r := fun i => Int.fract (x i * n i)
  have hb (g : ℝ → ℝ) (hg : Continuous g) :
      IsBoundedUnder (· ≤ ·) l (norm ∘ (fun i => g (r i))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    exact ⟨C, eventually_map.mpr (Eventually.of_forall fun i =>
      hC (r i) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)⟩
  have h := ((h₀.add (tendsto_const_nhds (x := prim 1) |>.smul hv)).add
    ((hb (fun s => s - prim s) (continuous_id.sub smooth_prim.continuous)).smul_tendsto_zero
      hv)).add
      ((hb prim smooth_prim.continuous).smul_tendsto_zero hw)
  simp only [smul_zero, add_zero] at h
  exact h

/-- If a fixed linear projection of the input curves is eventually strictly
increasing on a common neighborhood of `t`, the projected derivatives of their
roundings are eventually positive along parameters tending to `t` as the
number of cells tends to infinity. -/
theorem positive_rounding (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 t))
    {U : Set ℝ} (hu : U ∈ 𝓝 t) {L : R3 →L[ℝ] ℝ}
    (hf : ∀ᶠ i in l, StrictMonoOn (L ∘ f i) U) :
    ∀ᶠ i in l, 0 < L (deriv (rounding (n i) (f i)) (x i)) := by
  have h₀ := (sample_limit hn hx 0).eventually_mem hu
  simp only [add_zero] at h₀
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hf, h₀,
    (sample_limit hn hx 1).eventually_mem hu, (sample_limit hn hx 2).eventually_mem hu]
    with i hi hm ha hb hc
  have hp : (0 : ℝ) < n i := by positivity
  exact projected hi _ _ _ (hm ha hb (div_lt_div_of_pos_right (by linarith) hp))
    (hm hb hc (div_lt_div_of_pos_right (by linarith) hp))

end MathlibExt.Topology.Knot.CappedArc
