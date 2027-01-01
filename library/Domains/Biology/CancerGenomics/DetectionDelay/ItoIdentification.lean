/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.GridIntegral
public import Domains.Biology.CancerGenomics.DetectionDelay.LogPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification in the original Itô integral

On a path where both endpoint integrals converge, the clipping eventually has no
effect. The integrand is constant before the start. Its contribution through the first
mesh point at or after the start differs from the elementary integral through the
start by a single Brownian increment, which tends to zero. The pathwise chain rule for
the exponential then recovers the SDE.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W H : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η x : ℝ} {a T : ℝ≥0}

private theorem terminal_cut (hT : 0 < T) (j : ℕ) : cut T j T = 2 ^ j := by
  apply le_antisymm (cut_le ..)
  by_contra! h
  have ht : mesh T j (cut T j T) < (T : ℝ) := by
    rw [mesh, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h) (NNReal.coe_pos.mpr hT)
  exact (lt_irrefl _) ((lt_cut_iff T j _ le_rfl).mpr ht)

private theorem grid_before (hH : Adapted F H) (W : ℝ≥0 → Ω → ℝ) (ha : a ≤ T)
    {c : ℝ} (ω : Ω) (hc : ∀ s ≤ a, H s ω = c) (m j : ℕ) :
    (gridStep hH T m j).itoIntegral W a ω = clampValue m c * (W a ω - W 0 ω) := by
  let g := fun k => W (min (mesh T j k).toNNReal a) ω
  have he : (∑ k ∈ Finset.range (2 ^ j), (g (k + 1) - g k)) = W a ω - W 0 ω := by
    rw [Finset.sum_range_sub]
    simp [g, min_eq_right ha]
  rw [gridStep_integral, ← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_total (mesh T j k).toNNReal a with h|h
  · rw [hc _ h]
  · have h' := h.trans (Real.toNNReal_mono (mesh_mono T j (Nat.le_succ k)))
    simp only [g, min_eq_right h, min_eq_right h', sub_self, mul_zero]

/-- At the endpoint of the mesh, the elementary integral is the left sum against the
original noise increments. -/
theorem gridStep_terminal (hH : Adapted F H) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m j : ℕ) (ω : Ω) :
    (gridStep hH T m j).itoIntegral W T ω = ∑ k ∈ Finset.range (2 ^ j),
      clampValue m (H (mesh T j k).toNNReal ω) * jump T (fun t => W t.toNNReal ω) j k := by
  rw [gridStep_integral]
  apply Finset.sum_congr rfl
  intro k hk
  have h (i) (hi : i ≤ 2 ^ j) : (mesh T j i).toNNReal ≤ T :=
    Real.toNNReal_le_iff_le_coe.mpr (mesh_mem T hi).2
  have hk' := Finset.mem_range.mp hk
  rw [min_eq_left (h _ hk'), min_eq_left (h _ hk'.le)]
  rfl

private theorem grid_diff (hH : Adapted F H) (W : ℝ≥0 → Ω → ℝ) (ha : a < T) {c : ℝ}
    (ω : Ω) (hc : ∀ s ≤ a, H s ω = c) (m j : ℕ)
    (hm : ∀ s ≤ T, |H s ω| ≤ m) :
    (gridStep hH T m j).itoIntegral W T ω - (gridStep hH T m j).itoIntegral W a ω =
      (∑ k ∈ cells T j a T, H (mesh T j k).toNNReal ω * jump T (fun t => W t.toNNReal ω) j k) +
        c * (W (mesh T j (cut T j a)).toNNReal ω - W a ω) := by
  have hT : 0 < T := lt_of_le_of_lt zero_le ha
  have hm' : |c| ≤ m := by rw [← hc a le_rfl]; exact hm a ha.le
  have he : (gridStep hH T m j).itoIntegral W T ω = ∑ k ∈ Finset.range (2 ^ j),
      H (mesh T j k).toNNReal ω * jump T (fun t => W t.toNNReal ω) j k := by
    rw [gridStep_terminal]
    apply Finset.sum_congr rfl
    intro k hk
    rw [clampValue_eq (hm _ (Real.toNNReal_le_iff_le_coe.mpr
      (mesh_mem T (Finset.mem_range.mp hk).le).2))]
  have hp : (∑ k ∈ Finset.range (cut T j a),
      H (mesh T j k).toNNReal ω * jump T (fun t => W t.toNNReal ω) j k) =
      c * (W (mesh T j (cut T j a)).toNNReal ω - W 0 ω) := by
    let g := fun k => W (mesh T j k).toNNReal ω
    have eq := Finset.sum_range_sub g (cut T j a)
    have e : g 0 = W 0 ω := by simp [g]
    rw [e] at eq
    change _ = c * (g (cut T j a) - W 0 ω)
    rw [← eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hs := (lt_cut_iff T j k (NNReal.coe_le_coe.mpr ha.le)).mp (Finset.mem_range.mp hk)
    rw [hc _ (Real.toNNReal_le_iff_le_coe.mpr hs.le)]
    rfl
  rw [he, grid_before hH W ha.le ω hc, clampValue_eq hm', cells, terminal_cut hT,
    Finset.sum_Ico_eq_sub _ (cut_le ..), hp]
  ring

private theorem grid_identification [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hH : IsProgressive F H) (hHc : ∀ ω, Continuous (H · ω)) (ha : a < T)
    (hfin : integrandDist P H (fun _ _ => 0) T ≠ ⊤) {c : ℝ} (hc : ∀ s ≤ a, ∀ ω, H s ω = c)
    {L : Ω → ℝ} (hL : ∀ᵐ ω ∂P, Tendsto (fun j => ∑ k ∈ cells T j a T,
      H (mesh T j k).toNNReal ω * jump T (fun t => W t.toNNReal ω) j k) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂P, itoIntegral P F W H T ω - itoIntegral P F W H a ω = L ω := by
  obtain ⟨m, j, hm, hj, hi⟩ := gridStep_subseq hW hWF hInd hH hHc ha.le hfin
  filter_upwards [hi, hL] with ω hω hl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hHc ω).continuousOn
  have he := ((hWc ω).comp continuous_real_toNNReal).tendsto (a : ℝ)
  have hd := (he.comp (cut_tendsto T ⟨a.coe_nonneg, NNReal.coe_le_coe.mpr ha.le⟩)).comp hj
  have hz := (hd.sub_const (W a ω)).const_mul c
  simp only [Function.comp_apply, Real.toNNReal_coe, sub_self, mul_zero] at hz
  have hlim := (hl.comp hj).add hz
  rw [add_zero] at hlim
  apply tendsto_nhds_unique hω
  apply hlim.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop B)]
    with i hi
  exact (grid_diff hH.adapted W ha ω (fun s hs => hc s hs ω) (m i) (j i)
    (fun s hs => (Real.norm_eq_abs _).symm.le.trans ((hB s ⟨zero_le, hs⟩).trans hi))).symm

private theorem exponential_test (a T l r : ℝ) :
    TestField a T l r (fun _ => exp) (fun _ _ => 0) (fun _ => exp) (fun _ => exp) := by
  have h : ContinuousOn (Function.uncurry (fun _ : ℝ => exp)) (Icc a T ×ˢ Icc l r) :=
    (Real.continuous_exp.comp continuous_snd).continuousOn
  exact ⟨h, continuousOn_const, h, h, fun s _ y _ =>
    ⟨(hasDerivAt_const s (exp y)).hasDerivWithinAt, Real.hasDerivAt_exp y, Real.hasDerivAt_exp y⟩⟩

private theorem exp_limit (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (ha : a ≤ T) (ω : Ω)
    (hw : HasDyadicVariation T (fun t => W t.toNNReal ω)) :
    Tendsto (fun j => ∑ k ∈ cells T j a T, σ * started W f η σ a x (mesh T j k).toNNReal ω *
      jump T (fun t => W t.toNNReal ω) j k) atTop
      (𝓝 (started W f η σ a x T ω - x -
        ∫ s in (a : ℝ)..T, f s - η * started W f η σ a x s.toNNReal ω)) := by
  let Y := logPath W f η σ a x ω
  have hY := logPath_driven hWc hf hf0 hx η σ a T ω
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (a : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
    hY.path.continuousOn
  have hb (s : ℝ) (hs : s ∈ Icc (a : ℝ) T) : Y s ∈ Ioo (-(M + 1)) (M + 1) := by
    have h : |Y s| ≤ M := (Real.norm_eq_abs _).symm.le.trans (hM s hs)
    exact abs_lt.mp (h.trans_lt (lt_add_one _))
  have h := hY.chain_rule (exponential_test _ _ _ _) hw a.coe_nonneg
    (NNReal.coe_le_coe.mpr ha) le_rfl hb
  have he (s) : exp (logPath W f η σ a x ω s) = started W f η σ a x s.toNNReal ω :=
    Real.exp_log (started_pos hf0 hx W η σ a s.toNNReal ω)
  have hh (s) : exp (logPath W f η σ a x ω s) * logDrift f η σ s (logPath W f η σ a x ω s) +
      σ ^ 2 / 2 * exp (logPath W f η σ a x ω s) = f s - η * started W f η σ a x s.toNNReal ω := by
    rw [← he, logDrift, Real.exp_neg]
    have hp := (exp_pos (logPath W f η σ a x ω s)).ne'
    field_simp
    ring
  simp only [zero_add, hh] at h
  simpa only [he, Real.toNNReal_coe, started_before le_rfl] using h

/-- On a probability space let an adapted pre-Brownian driver have continuous paths
and increments independent of the past. With continuous input nonnegative on `[0,∞)`,
the explicit path with elapsed clock `t - a` solves the multiplicative equation from
`x > 0` at time `a`. This uses the original filtration and, at each deterministic
time `t ≥ a`, the almost sure equation with the difference of the two Itô integrals. -/
theorem started_solution [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a : ℝ≥0) :
    IsSolutionFrom P F W f η (fun y => σ * y) a x (started W f η σ a x) := by
  have hp := started_progressive hWc hWF hf η σ a x
  have hc := started_continuous hWc hf η σ a x
  refine ⟨hp, ae_of_all _ hc, started_approximable hW hWc hWF hf hf0 hx η σ a,
    fun s hs => ae_of_all _ (started_before hs W f η σ x), ?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · exact ae_of_all _ fun ω => by simp [started_before le_rfl]
  have H := grid_identification hW hWc hWF hInd ((isProgressive_const F σ).mul hp)
    (fun ω => continuous_const.mul (hc ω)) ht (started_energy hW hWc hWF hf hf0 hx η σ a t)
    (c := σ * x) (fun s hs ω => by rw [started_before hs])
    (L := fun ω => started W f η σ a x t ω - x -
      ∫ s in (a : ℝ)..t, f s - η * started W f η σ a x s.toNNReal ω)
    ((ae_dyadic_variation hW t).mono fun ω hw => exp_limit hWc hf hf0 hx η σ ht.le ω hw)
  filter_upwards [H] with ω hω
  rw [hω]
  ring

end

end Domains.Biology.CancerGenomics.DetectionDelay
