/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synaptic input from regularly interleaved spiking strips

In an ordered lift of a single arc of a ring, divide each of `m > 0` cells into three equal
strips: refractory, quiescent, then spiking. Outside the arc the tissue is quiescent. Only the
spiking strips contribute to the synaptic input, integrated against **arc length**, not a
probability measure. For the continuous, periodically extended difference of Gaussians and a
fixed arc, this input converges uniformly in observation position to one third of the full
interval convolution with the same positive gain. A width satisfying the integral threshold
equation gives equal threshold values at both ends; this says nothing about the rest of the
superlevel set or about stability.

Source: D. Avitabile and K. C. A. Wedgwood, *Macroscopic coherent structures in a stochastic
neural network*, J. Math. Biol. (2017), Eqs. (1), (3), (13)–(16), Proposition 1,
<https://doi.org/10.1007/s00285-016-1070-9>.
-/

namespace Domains.Biology.Neuroscience.ThreeStateAutomaton

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- The synaptic difference of Gaussians on the ring of circumference `2L`, for `L > 0`.
The quotient norm is distance to zero, so this extends the even profile from the fundamental
interval, rather than summing Gaussian tails over different turns. -/
@[expose] public def synapticKernel (L A₁ B₁ A₂ B₂ : ℝ) (z : AddCircle (2 * L)) : ℝ :=
  A₁ * Real.sqrt (B₁ / L) * Real.exp (-4 * B₁ * ‖z‖ ^ 2) -
    A₂ * Real.sqrt (B₂ / L) * Real.exp (-4 * B₂ * ‖z‖ ^ 2)

/-- On the closed fundamental interval of a ring of positive half-length, the circular kernel
is exactly the unperiodized difference of Gaussians, including at either seam representative. -/
public theorem synapticKernel_fundamental {L : ℝ} (hL : 0 < L) (A₁ B₁ A₂ B₂ : ℝ)
    {r : ℝ} (hr : |r| ≤ L) : synapticKernel L A₁ B₁ A₂ B₂ r =
      A₁ * Real.sqrt (B₁ / L) * Real.exp (-4 * B₁ * r ^ 2) -
        A₂ * Real.sqrt (B₂ / L) * Real.exp (-4 * B₂ * r ^ 2) := by
  have hp : 0 < 2 * L := by positivity
  have hn := (AddCircle.norm_coe_eq_abs_iff (2 * L) hp.ne').2 (by simpa [abs_of_pos hp] using hr)
  simp [synapticKernel, hn, sq_abs]

/-- For fixed real Gaussian parameters and positive half-length, the kernel lifted to a real
observation coordinate is uniformly continuous across all period boundaries. -/
public theorem uniformContinuous_synapticKernel {L : ℝ} (hL : 0 < L) (A₁ B₁ A₂ B₂ : ℝ) :
    UniformContinuous (fun r : ℝ ↦ synapticKernel L A₁ B₁ A₂ B₂ r) := by
  have : Fact (0 < 2 * L) := ⟨by positivity⟩
  have hc : Continuous (synapticKernel L A₁ B₁ A₂ B₂) := by
    unfold synapticKernel
    fun_prop
  exact (CompactSpace.uniformContinuous_of_continuous hc).comp
    (AddSubgroup.normedMk (AddSubgroup.zmultiples (2 * L))).uniformContinuous

/-- Lifted sites in phase `r` of a regular striped interval. For `a < b` and `m > 0`, offsets
`0,1,2` select refractory, quiescent and spiking strips respectively; sites outside the interval
are also quiescent. Each strip includes its left endpoint only. With no triples the set is empty. -/
@[expose] public def phaseStrips (a b : ℝ) (m : ℕ) (r : Fin 3) : Set ℝ :=
  let d := (b - a) / (3 * m)
  ⋃ j ∈ Finset.range m, Ico (a + (3 * (j : ℝ) + r) * d) (a + (3 * (j : ℝ) + r + 1) * d)

/-- Synaptic input at observation lift `x` from the actual spiking thirds of `[a,b)`: gain `κ`
times their set integral in unnormalized arc length. A single arc uses ordered lifts at most one
circumference apart, positive gain, and `m > 0`; the raw zero-triple input is zero. -/
@[expose] public def stripInput (W : ℝ → ℝ) (κ a b : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  κ * ∫ y in phaseStrips a b m 2, W (x - y)

/-- The proposed macroscopic input on an ordered lift `[a,b)`: one third of the full interval
convolution, with gain `κ` and unnormalized arc length. -/
@[expose] public def bumpInput (W : ℝ → ℝ) (κ a b x : ℝ) : ℝ :=
  κ / 3 * ∫ y in a..b, W (x - y)

private def piece (f : ℝ → ℝ) (s d : ℝ) : ℝ := ∫ t in s..s + d, f t

private theorem spiking_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f) :
    let d := (b - a) / (3 * m)
    (∫ y in phaseStrips a b m 2, f y) =
      ∑ j ∈ Finset.range m, piece f (a + 3 * (j : ℝ) * d + 2 * d) d := by
  classical
  intro d
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  let s (j : ℕ) := a + (3 * (j : ℝ) + 2) * d
  change (∫ y in ⋃ j ∈ Finset.range m, Ico (s j) (a + (3 * (j : ℝ) + 2 + 1) * d), f y) = _
  have upper (j : ℕ) : a + (3 * (j : ℝ) + 2 + 1) * d = s j + d := by dsimp [s]; ring
  simp_rw [upper]
  have sep {i j : ℕ} (h : i < j) : Disjoint (Ico (s i) (s i + d)) (Ico (s j) (s j + d)) := by
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hgap : s i + d ≤ s j := by dsimp [s]; nlinarith [mul_nonneg (sub_nonneg.mpr hij) hd]
    exact Set.disjoint_left.mpr fun _ hi hj ↦ (not_lt_of_ge (hgap.trans hj.1)) hi.2
  rw [integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ico) (fun _ _ _ _ h ↦
    h.lt_or_gt.elim (fun hij ↦ sep hij) (fun hji ↦ (sep hji).symm))
    (fun j _ ↦ (hf.integrableOn_Icc).mono_set Ico_subset_Icc_self)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hd)]
  have hs : s j = a + 3 * (j : ℝ) * d + 2 * d := by dsimp [s]; ring
  rw [hs, piece]

private theorem piece_shift_bound {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) {d C : ℝ}
    (hd : 0 ≤ d) (h : ∀ y, |f (y + t) - f y| ≤ C) :
    |piece f (s + t) d - piece f s d| ≤ C * d := by
  have ht : Continuous (fun y ↦ f (y + t)) := hf.comp (continuous_id.add continuous_const)
  have hshift : piece f (s + t) d = ∫ y in s..s + d, f (y + t) := by
    rw [piece, intervalIntegral.integral_comp_add_right, add_right_comm s d t]
  rw [hshift, piece, ← intervalIntegral.integral_sub (ht.intervalIntegrable ..)
    (hf.intervalIntegrable ..)]
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hd] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + d)
      (f := fun y ↦ f (y + t) - f y) (fun y _ ↦ h y))

private theorem cell_error {f : ℝ → ℝ} (hf : Continuous f) {d C₁ C₂ : ℝ} (hd : 0 ≤ d)
    (h₁ : ∀ y, |f (y + d) - f y| ≤ C₁) (h₂ : ∀ y, |f (y + 2 * d) - f y| ≤ C₂) (s : ℝ) :
    |3 * piece f (s + 2 * d) d - ∫ y in s..s + 3 * d, f y| ≤ (C₁ + C₂) * d := by
  have hsum : piece f s d + piece f (s + d) d + piece f (s + 2 * d) d =
      ∫ y in s..s + 3 * d, f y := by
    simp only [piece, show s + d + d = s + 2 * d by ring,
      show s + 2 * d + d = s + 3 * d by ring]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..), intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  have hmid := piece_shift_bound hf (s + d) d hd h₁
  rw [show s + d + d = s + 2 * d by ring] at hmid
  rw [← hsum, show ∀ u v w : ℝ, 3 * w - (u + v + w) = (w - v) + (w - u) by intros; ring,
    add_mul]
  exact (abs_add_le ..).trans (add_le_add hmid (piece_shift_bound hf s (2 * d) hd h₂))

private theorem input_error {W : ℝ → ℝ} (hW : Continuous W) {κ a b : ℝ} (hκ : 0 ≤ κ)
    (hab : a ≤ b) {m : ℕ} (hm : 0 < m) (x : ℝ) (C₁ C₂ : ℝ) :
    let d := (b - a) / (3 * m)
    (∀ z, |W (z - d) - W z| ≤ C₁) → (∀ z, |W (z - 2 * d) - W z| ≤ C₂) →
    |stripInput W κ a b m x - bumpInput W κ a b x| ≤ κ * (b - a) * (C₁ + C₂) / 9 := by
  intro d h₁ h₂
  let f (y : ℝ) := W (x - y)
  have hf : Continuous f := hW.comp (continuous_const.sub continuous_id)
  let s (j : ℕ) := a + 3 * (j : ℝ) * d
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hmd : 3 * (m : ℝ) * d = b - a := by dsimp [d]; field_simp
  have hends : s m = b := by dsimp [s]; linarith
  have next (j : ℕ) : s (j + 1) = s j + 3 * d := by simp [s]; ring
  let v (j : ℕ) := piece f (s j + 2 * d) d
  let u (j : ℕ) := ∫ y in s j..s (j + 1), f y
  have hu : ∑ j ∈ Finset.range m, u j = ∫ y in a..b, f y := by
    dsimp only [u]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ hf.intervalIntegrable ..),
      hends]
    simp [s]
  have hv : stripInput W κ a b m x = κ * ∑ j ∈ Finset.range m, v j :=
    congrArg (κ * ·) (spiking_integral hab f hf)
  have hcell (j : ℕ) : |3 * v j - u j| ≤ (C₁ + C₂) * d := by
    dsimp only [v, u]; rw [next]
    apply cell_error hf hd
    · intro y; simpa [f, sub_add_eq_sub_sub] using h₁ (x - y)
    · intro y; simpa [f, sub_add_eq_sub_sub] using h₂ (x - y)
  have htotal : |∑ j ∈ Finset.range m, (3 * v j - u j)| ≤ (m : ℝ) * ((C₁ + C₂) * d) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq (by simp)
  have heq : stripInput W κ a b m x - bumpInput W κ a b x =
      κ / 3 * ∑ j ∈ Finset.range m, (3 * v j - u j) := by
    rw [hv, bumpInput, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]; dsimp [f]; ring
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hκ (by norm_num))]
  refine (mul_le_mul_of_nonneg_left htotal (div_nonneg hκ (by norm_num))).trans_eq ?_
  rw [← hmd]; ring

/-- With nonnegative gain, ordered endpoints and a positive number of triples, any global
modulus bound for a continuous lifted kernel gives an error bound at **every** observation lift.
Here `d = (b-a)/(3m)` is a single strip width, not a whole cell width. -/
public theorem stripInput_error_le {W : ℝ → ℝ} (hW : Continuous W) {κ a b : ℝ} (hκ : 0 ≤ κ)
    (hab : a ≤ b) {m : ℕ} (hm : 0 < m) (ω : ℝ → ℝ)
    (hω : ∀ u v, |W u - W v| ≤ ω |u - v|) (x : ℝ) :
    let d := (b - a) / (3 * m)
    |stripInput W κ a b m x - bumpInput W κ a b x| ≤ κ * (b - a) * (ω d + ω (2 * d)) / 9 := by
  intro d
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  apply input_error hW hκ hab hm
  · intro z; simpa [sub_sub_cancel_left, abs_of_nonneg hd] using hω (z - d) z
  · intro z; simpa [sub_sub_cancel_left, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)]
      using hω (z - 2 * d) z

/-- For a uniformly continuous lifted kernel, positive gain and a fixed nonempty ordered
interval, the actual spiking-strip inputs converge uniformly on all real observation lifts.
The initial zero-triple value has no bearing on the limit along positive integers. -/
public theorem tendstoUniformly_stripInput {W : ℝ → ℝ} (hW : UniformContinuous W)
    {κ a b : ℝ} (hκ : 0 < κ) (hab : a < b) :
    TendstoUniformly (stripInput W κ a b) (bumpInput W κ a b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let c := ε / (κ * (b - a))
  have hc : 0 < c := div_pos hε (mul_pos hκ (sub_pos.mpr hab))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff_le.mp hW c hc
  have hlim := tendsto_const_div_atTop_nhds_zero_nat ((b - a) / 3)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds (half_pos hδ))]
    with m hm hsmall x
  let d := (b - a) / (3 * m)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have h2d : 2 * d ≤ δ := by
    change (b - a) / 3 / (m : ℝ) < δ / 2 at hsmall
    rw [div_div] at hsmall
    change d < δ / 2 at hsmall
    linarith
  have bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ δ) (z : ℝ) : |W (z - t) - W z| ≤ c := by
    apply hclose (a := z - t) (b := z)
    simpa [Real.dist_eq, abs_of_nonneg ht] using ht'
  have he := input_error hW.continuous hκ.le hab.le hm x c c (bound d hd (by linarith))
    (bound (2 * d) (by positivity) h2d)
  rw [Real.dist_eq, abs_sub_comm]
  refine he.trans_lt ?_
  have hkc : κ * (b - a) * c = ε := by
    dsimp [c]; field_simp
  linarith [show κ * (b - a) * (c + c) = 2 * ε by rw [← hkc]; ring]

/-- Proposition 1(i) on the circle: for positive half-length and gain and fixed ordered lifts
of an arc, the input integrated over the actual spiking thirds converges uniformly over all
circle points to one third of the full interval convolution. Integration is in real arc length;
`x` is a quotient point and does not carry a preferred representative. -/
public theorem tendstoUniformly_synapticStripInput {L κ a b : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hab : a < b) (A₁ B₁ A₂ B₂ : ℝ) :
    let W := synapticKernel L A₁ B₁ A₂ B₂
    TendstoUniformly (fun m (x : AddCircle (2 * L)) ↦ κ * ∫ y in phaseStrips a b m 2, W (x - y))
      (fun x ↦ κ / 3 * ∫ y in a..b, W (x - y)) atTop := by
  intro W
  have h := tendstoUniformly_stripInput (uniformContinuous_synapticKernel hL A₁ B₁ A₂ B₂) hκ hab
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with m hm x
  obtain ⟨r⟩ := x
  exact hm r

/-- Translating the two arc lifts and the observation lift by the same amount preserves the
macroscopic input for any lifted kernel and gain. -/
public theorem bumpInput_translate (W : ℝ → ℝ) (κ a b x t : ℝ) :
    bumpInput W κ (a + t) (b + t) (x + t) = bumpInput W κ a b x := by
  simp only [bumpInput, intervalIntegral.integral_comp_sub_left, add_sub_add_right_eq_sub]

/-- For an even lifted kernel, if the width integral multiplied by the gain equals three
thresholds, the macroscopic input `bumpInput` at both ends of every translate equals the threshold.
Its interpretation as a limit uses the separate uniform convergence theorem. In the ring model
`0 < Δ < L` and `κ,h > 0`; the integral identity needs no sign assumptions. -/
public theorem bumpInput_endpoints {W : ℝ → ℝ} (heven : ∀ r, W (-r) = W r) {κ h Δ : ℝ}
    (hwidth : κ * (∫ y in (0 : ℝ)..Δ, W y) = 3 * h) (a : ℝ) :
    bumpInput W κ a (a + Δ) a = h ∧ bumpInput W κ a (a + Δ) (a + Δ) = h := by
  have hleft : (∫ y in (0 : ℝ)..Δ, W (0 - y)) = ∫ y in (0 : ℝ)..Δ, W y := by
    simp only [zero_sub, heven]
  have hright : (∫ y in (0 : ℝ)..Δ, W (Δ - y)) = ∫ y in (0 : ℝ)..Δ, W y := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  have eqn : κ / 3 * (∫ y in (0 : ℝ)..Δ, W y) = h := by linarith
  have hl := bumpInput_translate W κ 0 Δ 0 a
  have hr := bumpInput_translate W κ 0 Δ Δ a
  simp only [zero_add, add_comm Δ a] at hl hr
  rw [hl, hr, bumpInput, bumpInput, hleft, hright]
  exact ⟨eqn, eqn⟩

/-- Proposition 1(ii) for the periodic Gaussian difference and any translated lift. On a ring
with `0 < Δ < L` and positive gain and threshold, the width equation gives both endpoint levels.
The same endpoint identity in fact holds for all real widths, gains and thresholds satisfying
the equation; it asserts neither existence of such a width nor the shape of a superlevel set. -/
public theorem synapticKernel_endpoints (L A₁ B₁ A₂ B₂ : ℝ) {κ h Δ : ℝ}
    (hwidth : κ * (∫ y in (0 : ℝ)..Δ, synapticKernel L A₁ B₁ A₂ B₂ y) = 3 * h) (a : ℝ) :
    let W := fun r : ℝ ↦ synapticKernel L A₁ B₁ A₂ B₂ r
    bumpInput W κ a (a + Δ) a = h ∧ bumpInput W κ a (a + Δ) (a + Δ) = h := by
  apply bumpInput_endpoints _ hwidth
  intro r
  simp only [synapticKernel, AddCircle.coe_neg, norm_neg]

end

end Domains.Biology.Neuroscience.ThreeStateAutomaton
