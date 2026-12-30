/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannSlices
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Bounds on slices under weak convergence

For weak convergence in space-time L² along a nontrivial filter, pair with time
indicators to transfer an eventual bound for each fixed spatial test. A countable
dense subset of the graph of the bound gives one full set of times for all tests.
On a bounded spatial set, control by the L¹ norm of the test gives an essential
bound on the limit. On any spatial set, if eventually a fixed nonnegative constant
bounds the L² norm of almost every slice, the same bound holds for almost every
slice of the limit.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}
  {ι : Type*} {l : Filter ι} [l.NeBot] {u : SpaceTimeL2 U T} {f : ι → SpaceTimeL2 U T}

local notation "I" => Ioo (0 : ℝ) T

private theorem limit_one (hw : ∀ w, Tendsto (fun k => ⟪f k, w⟫) l (𝓝 ⟪u, w⟫))
    (v : ScalarL2 U) (b : ℝ)
    (h : ∀ᶠ k in l, ∀ᵐ t ∂volume.restrict I, |⟪slice (f k) t, v⟫| ≤ b) :
    ∀ᵐ t ∂volume.restrict I, |⟪slice u t, v⟫| ≤ b := by
  have hb (s : Set ℝ) (hs : MeasurableSet s) :
      |∫ t in s, ⟪slice u t, v⟫ ∂volume.restrict I| ≤ ∫ _ in s, b ∂volume.restrict I := by
    have hi : MemLp (s.indicator fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict I) :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    have he (w : SpaceTimeL2 U T) :
        ⟪w, tensor v hi⟫ = ∫ t in s, ⟪slice w t, v⟫ ∂volume.restrict I := by
      rw [(inner_tensor w v hi).2, ← integral_indicator hs]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : t ∈ s <;> simp [ht]
    rw [← he u]
    apply le_of_tendsto (hw (tensor v hi)).abs
    filter_upwards [h] with k hk
    rw [he]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae
      (pairing_integrable _ _).abs.integrableOn (integrable_const _) (ae_restrict_of_ae hk))
  have hh := pairing_integrable u v
  have hup := ae_le_of_forall_setIntegral_le hh (integrable_const b)
    (fun s hs _ => (le_abs_self _).trans (hb s hs))
  have hlo := ae_le_of_forall_setIntegral_le hh.neg (integrable_const b)
    (fun s hs _ => by
      simp only [Pi.neg_apply, integral_neg]
      exact (neg_le_abs _).trans (hb s hs))
  filter_upwards [hup, hlo] with t h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

private theorem limit_all (hw : ∀ w, Tendsto (fun k => ⟪f k, w⟫) l (𝓝 ⟪u, w⟫))
    (B : ScalarL2 U → ℝ)
    (h : ∀ v, ∀ᶠ k in l, ∀ᵐ t ∂volume.restrict I, |⟪slice (f k) t, v⟫| ≤ B v) :
    ∀ᵐ t ∂volume.restrict I, ∀ v, |⟪slice u t, v⟫| ≤ B v := by
  let S := Set.range fun v => (v, B v)
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : Nonempty S := ⟨⟨(0, B 0), 0, rfl⟩⟩
  have hs (x : S) : ∀ᵐ t ∂volume.restrict I, |⟪slice u t, x.val.1⟫| ≤ x.val.2 := by
    obtain ⟨_, v, rfl⟩ := x
    exact limit_one hw v (B v) (h v)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  filter_upwards [ae_all_iff.mpr fun i => hs (d i)] with t ht
  intro v
  exact hd.induction_on (p := fun x : S => |⟪slice u t, x.val.1⟫| ≤ x.val.2)
    ⟨(v, B v), v, rfl⟩ (isClosed_le (by fun_prop) (by fun_prop)) ht

/-- Along a nontrivial filter, an eventual common nonnegative L² bound on almost
all slices of a weakly converging family also bounds the L² norms of almost all slices
of its weak limit. -/
public theorem norm_slice_le (hw : ∀ w, Tendsto (fun k => ⟪f k, w⟫) l (𝓝 ⟪u, w⟫))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ k in l, ∀ᵐ t ∂volume.restrict I, ‖slice (f k) t‖ ≤ B) :
    ∀ᵐ t ∂volume.restrict I, ‖slice u t‖ ≤ B := by
  have he := limit_all hw (fun v => B * ‖v‖) (fun v => by
    filter_upwards [h] with k hk
    filter_upwards [hk] with t ht
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  filter_upwards [he] with t ht
  have hx := ht (slice u t)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hx
  nlinarith

private theorem bound_of_mass [IsFiniteMeasure ((volume : Measure (E n)).restrict U)]
    (w : ScalarL2 U) {B : ℝ} (h : ∀ v, |⟪w, v⟫| ≤ B * mass v) :
    ∀ᵐ x ∂volume.restrict U, |w x| ≤ B := by
  have hb (s : Set (E n)) (hs : MeasurableSet s) :
      |∫ x in s, w x ∂volume.restrict U| ≤ ∫ _ in s, B ∂volume.restrict U := by
    have hi : MemLp (s.indicator fun _ => (1 : ℝ)) 2 (volume.restrict U) :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    have h₁ : ⟪w, hi.toLp _⟫ = ∫ x in s, w x ∂volume.restrict U := by
      rw [pairing (a := w) EventuallyEq.rfl hi.coeFn_toLp, ← integral_indicator hs]
      exact integral_congr_ae (.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx])
    have h₂ : mass (hi.toLp _) = (volume.restrict U).real s := by
      unfold mass
      rw [← integral_indicator_one hs]
      refine integral_congr_ae ?_
      filter_upwards [hi.coeFn_toLp] with x hx
      rw [hx]
      by_cases h' : x ∈ s <;> simp [h']
    rw [← h₁, setIntegral_const, smul_eq_mul, mul_comm, ← h₂]
    exact h _
  have hi := (Lp.memLp w).integrable (by norm_num)
  have hup := ae_le_of_forall_setIntegral_le hi (integrable_const B)
    (fun s hs _ => (le_abs_self _).trans (hb s hs))
  have hlo := ae_le_of_forall_setIntegral_le hi.neg (integrable_const B) (fun s hs _ => by
    simp only [Pi.neg_apply, integral_neg]
    exact (neg_le_abs _).trans (hb s hs))
  filter_upwards [hup, hlo] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy, hx⟩

/-- Suppose a family converges weakly in space-time L² along a nontrivial filter
on a bounded spatial set. For each fixed spatial L² test, assume that eventually
the absolute pairing is at most `B` times the L¹ norm of the test on almost every
time slice. Then the absolute value of the limit is at most `B` almost everywhere
in space-time. -/
public theorem ae_le_of_pairings (hU : Bornology.IsBounded U)
    (hw : ∀ w, Tendsto (fun k => ⟪f k, w⟫) l (𝓝 ⟪u, w⟫))
    {B : ℝ} (h : ∀ v, ∀ᶠ k in l, ∀ᵐ t ∂volume.restrict I,
      |⟪slice (f k) t, v⟫| ≤ B * mass v) :
    ∀ᵐ z ∂(volume.restrict U).prod (volume.restrict I), |u z| ≤ B := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have hp : ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict U), |u z.swap| ≤ B := by
    have hm : MeasurableSet {z : ℝ × E n | |u z.swap| ≤ B} := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using measurableSet_le
        ((Lp.stronglyMeasurable u).measurable.comp measurable_swap).norm (measurable_const (a := B))
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [limit_all hw _ h, slice_ae u] with t ht he
    filter_upwards [bound_of_mass _ ht, he] with x hx h'
    rwa [h'] at hx
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
