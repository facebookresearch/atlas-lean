/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Pivot
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # From integrated tests to equations on the gradient graph

For a graph-valued integrable path it suffices to test against a countable dense subset
of its essential range in the graph. Thus one exceptional set works for all spatial tests.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ}
local notation "ν" => volume.restrict Ω
local notation "τ" => volume.restrict (Ioo 0 T)

/-- By `MeasureTheory.memLp_prodLp_iff`, two square-integrable paths on `(0,T)`
give a square-integrable path in the product with its `ℓ²` norm. -/
public lemma pair_mem {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X} {g : ℝ → Y} (hf : MemLp f 2 τ) (hg : MemLp g 2 τ) :
    MemLp (fun t => toLp 2 (f t, g t)) 2 τ :=
  memLp_prodLp_iff.mpr ⟨hf, hg⟩

/-- A space-time square-integrable field and square-integrable coordinate fields give a
square-integrable path of packed jets. No weak derivative identities are needed. -/
public lemma jet_mem {u : ℝ → E n → ℝ} {Du : Fin n → ℝ → E n → ℝ}
    (hu : MemL2Q Ω T u) (hd : ∀ i, MemL2Q Ω T (Du i)) :
    MemLp (fun t => jet Ω (u t) (fun i => Du i t)) 2 τ :=
  memLp_prodLp_iff.mpr ⟨mem_pack hu.prod, memLp_piLp_iff.mpr (fun i => mem_pack (hd i).prod)⟩

private lemma zero_test {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T))
    (he : ∀ θ, IsTimeTest T θ → ∫ t in Ioo 0 T, θ t * f t = 0) : ∀ᵐ t ∂τ, f t = 0 := by
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.integrable.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
    (fun θ hs hc ht => he θ ⟨hs, hc, ht⟩)
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht ht' using ht ht'

/-- Let an integrable path belong to the weak gradient graph almost everywhere. It vanishes
almost everywhere if all pairings with fixed graph vectors vanish against smooth compactly
supported time tests. -/
public theorem graph_zero {f : ℝ → V Ω} (hf : IntegrableOn f (Ioo 0 T))
    (hg : ∀ᵐ t ∂τ, f t ∈ graph Ω)
    (he : ∀ w ∈ graph Ω, ∀ θ, IsTimeTest T θ → ∫ t in Ioo 0 T, θ t * ⟪f t, w⟫ = 0) :
    ∀ᵐ t ∂τ, f t = 0 := by
  obtain ⟨s, hs, ha⟩ := hf.aestronglyMeasurable.isSeparable_ae_range
  have hs' : TopologicalSpace.IsSeparable (s ∩ (graph Ω : Set _)) := hs.mono inter_subset_left
  obtain ⟨r, hr, hc, hd⟩ := hs'.exists_countable_dense_subset
  have h (w : r) : ∀ᵐ t ∂τ, ⟪f t, (w : V Ω)⟫ = 0 :=
    zero_test (hf.integrable.inner_const (𝕜 := ℝ) _) (he _ (hr w.2).2)
  let : Countable r := hc.to_subtype
  filter_upwards [ae_all_iff.mpr h, ha, hg] with t ht hs' hg'
  have hz : closure r ⊆ {w | ⟪f t, w⟫ = 0} := closure_minimal
    (fun w hw => ht ⟨w, hw⟩) (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hz (hd ⟨hs', hg'⟩))

private lemma scalar_parts {f g : ℝ → ℝ} (hT : 0 < T) (hg : IntegrableOn g (Ioo 0 T))
    (hi : ∀ t ∈ Icc 0 T, f t - f 0 = ∫ r in 0..t, g r) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) :
    (-∫ t in Ioo 0 T, deriv θ t * f t) = ∫ t in Ioo 0 T, θ t * g t := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  let P t := (∫ r in 0..t, g r) + f 0
  have hac : AbsolutelyContinuousOnInterval P 0 T :=
    (h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
      (contDiffOn_const (𝕜 := ℝ) (c := f 0)).absolutelyContinuousOnInterval
  have hp : ∀ᵐ t ∂τ, deriv P t = g t := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [h.ae_hasDerivAt_integral] with t ht ht'
    have ht'' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht'
    exact ((ht ht'' 0 left_mem_uIcc).add_const _).deriv
  have hθ₀ (x : ℝ) (hx : x ∉ Ioo 0 T) : θ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => hx (hθ.2.2 hy)
  have he := (hθ.1.of_le (by decide)).contDiffOn.absolutelyContinuousOnInterval
    |>.integral_mul_deriv_eq_deriv_mul hac
  simp only [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    hθ₀ 0 (by simp), hθ₀ T (by simp), zero_mul, sub_self, zero_sub] at he
  have hf : f =ᵐ[τ] P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact sub_eq_iff_eq_add.mp (hi t (Ioo_subset_Icc_self ht))
  refine Eq.trans (congrArg Neg.neg (integral_congr_ae
    ((EventuallyEq.refl _ (deriv θ)).mul hf))) ?_
  exact he.symm.trans (integral_congr_ae ((EventuallyEq.refl _ θ).mul hp))

/-- If the increments of an `L²(Ω)`-valued path on `[0,T]`, `T > 0`, are the integrals
of an integrable path `v`, every fixed spatial `L²` pairing has weak derivative given
by the corresponding pairing with `v`. -/
public theorem time_parts {u v : ℝ → H Ω} (hT : 0 < T) (hv : IntegrableOn v (Ioo 0 T))
    (hi : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, u t - u s = ∫ r in s..t, v r)
    (w : H Ω) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) :
    (-∫ t in Ioo 0 T, deriv θ t * ⟪u t, w⟫) = ∫ t in Ioo 0 T, θ t * ⟪v t, w⟫ := by
  refine scalar_parts hT (hv.integrable.inner_const (𝕜 := ℝ) w) ?_ hθ
  intro t ht
  rw [← inner_sub_left, hi 0 (left_mem_Icc.mpr hT.le) t ht]
  simp_rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, real_inner_comm w]
  exact (integral_inner (𝕜 := ℝ) (hv.mono_set (Ioo_subset_Ioo_right ht.2)) w).symm

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
