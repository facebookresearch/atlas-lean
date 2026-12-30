/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Form
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The backward equation and the nonlocal therapy adjoint

Multiplication by `exp (κ (T - t))` preserves terminal data. The derivative of the
multiplier cancels the shift in the bilinear form. In the reverse direction it suffices
to transform compactly supported tests, so no derivative of the candidate is assumed.

The two cylinder equations use different spatial tests. We recover their scalar integrals
from the two projections of the form. For uniqueness, a candidate need only supply a weak
gradient on almost every slice. We compare the two integrable scalar expressions by slices,
without assuming joint measurability of that gradient.
-/

open MeasureTheory Filter Set Topology Function
open scoped RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

section Shift

variable {T : ℝ} {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "E" => Lp Y 2 τ
local notation "H" => Lp U 2 τ

/-- Exponential time weight normalized to one at the final time. -/
@[expose] public def factor (k T t : ℝ) : ℝ := Real.exp (k * (T - t))

private lemma factor_diff (k T : ℝ) : ContDiff ℝ ∞ (factor k T) := by
  unfold factor
  fun_prop

private lemma factor_deriv (k T t : ℝ) : HasDerivAt (factor k T) (-k * factor k T t) t := by
  have h := (((hasDerivAt_id' t).const_sub T).const_mul k).exp
  unfold factor
  simpa [mul_comm] using h

private lemma factor_top (k T : ℝ) : MemLp (factor k T) ⊤ (volume.restrict (Ioo 0 T)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) (factor_diff k T).continuous.continuousOn
  exact memLp_top_of_bound (factor_diff k T).continuous.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hB _ (Ioo_subset_Icc_self ht))

/-- Multiplication of a square-integrable path on `(0,T)` by the exponential weight. -/
public def weigh (k : ℝ) (z : E) : E :=
  ((factor_top k T).smul (r := 2) (Lp.memLp z)).toLp _

/-- The a.e. value of the exponentially weighted path, by `MemLp.coeFn_toLp`. -/
public theorem weigh_ae (k : ℝ) (z : E) :
    ∀ᵐ t ∂τ, weigh k z t = factor k T t • z t := by
  exact ((factor_top k T).smul (r := 2) (Lp.memLp z)).coeFn_toLp

/-- Weighting by the opposite parameter undoes exponential weighting. -/
public theorem weigh_cancel (k : ℝ) (z : E) : weigh (-k) (weigh k z) = z := by
  apply Lp.ext
  filter_upwards [weigh_ae (-k) (weigh k z), weigh_ae k z] with t ht ht'
  rw [ht, ht', smul_smul, factor, factor, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_smul]

/-- Multiplication by the real exponential time weight is self-adjoint in `L²`. -/
public theorem weigh_inner (k : ℝ) (x y : E) : ⟪weigh k x, y⟫ = ⟪x, weigh k y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weigh_ae k x, weigh_ae k y] with t hx hy
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right]

/-- A fixed bounded linear map on the fibers commutes with exponential weighting. -/
public theorem weigh_comp (i : Y →L[ℝ] U) (k : ℝ) (x : E) :
    i.compLp (weigh k x) = weigh k (i.compLp x) := by
  apply Lp.ext
  filter_upwards [i.coeFn_compLp (weigh k x), weigh_ae k x, weigh_ae k (i.compLp x),
    i.coeFn_compLp x] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- Exponential weighting takes a forward test to a forward test with the same final
value and with the derivative given by the product rule. -/
public theorem weigh_test {i : Y →L[ℝ] U} (k : ℝ) {x : E} {y : H} {e : U}
    (h : ForwardTest i T x y e) :
    ForwardTest i T (weigh k x) (weigh k y - k • weigh k (i.compLp x)) e := by
  obtain ⟨w, hw, h₀, hT, hx, hy⟩ := h
  have ha : AbsolutelyContinuousOnInterval (factor k T) 0 T :=
    ((factor_diff k T).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn
      |>.absolutelyContinuousOnInterval
  refine ⟨factor k T • w, ha.smul hw,
    by simp [h₀], by simp [factor, hT], ?_, ?_⟩
  · filter_upwards [hx, weigh_ae k x] with t ht ht'
    change factor k T t • w t = _
    rw [ht, ht', map_smul]
  · filter_upwards [hy, hx, weigh_ae k y, weigh_ae k (i.compLp x), i.coeFn_compLp x,
      Lp.coeFn_sub (weigh k y) (k • weigh k (i.compLp x)), Lp.coeFn_smul k (weigh k (i.compLp x))]
      with t ht h₁ h₂ h₃ h₄ h₅ h₆
    have hd := (factor_deriv k T t).smul ht
    rw [neg_mul, neg_smul, mul_smul, h₁, ← sub_eq_add_neg] at hd
    rw [h₅, Pi.sub_apply, h₂, h₆, Pi.smul_apply, h₃, h₄]
    exact hd

/-- A distributional equation with the shift subtracted becomes the shifted equation
when the unknown and its uncorrected right side are weighted by the opposite parameter. -/
public theorem weigh_equation (i : Y →L[ℝ] U) (k : ℝ) (z g : E)
    (h : ∀ v : Y, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t +
        (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t = 0) :
    WeakTimeEquation i T (weigh (-k) z) (weigh (-k) g) := by
  intro v θ hθ
  have hp : IsTimeTest T (factor (-k) T * θ) :=
    ⟨(factor_diff _ _).mul hθ.1, hθ.2.1.mul_left, tsupport_mul_subset_right.trans hθ.2.2⟩
  refine (integral_congr_ae ?_).trans (h v _ hp)
  filter_upwards [weigh_ae (-k) z, weigh_ae (-k) g] with t ht ht'
  have hd := ((factor_deriv (-k) T t).mul (hθ.1.differentiable (by simp) t).hasDerivAt).deriv
  rw [ht, ht', map_smul, real_inner_smul_left, real_inner_smul_left, hd, Pi.mul_apply]
  ring

variable [CompleteSpace Y] [CompleteSpace U]

/-- Given a continuous, injective, dense Hilbert embedding, a coercive operator on
square-integrable paths commuting with the exponential weights, and positive final time,
the operator minus `k` times the pivot pairing has a backward solution with assigned
terminal value. The forward-test identity holds, and the interior equation with the
continuous terminal trace determines the path. -/
public theorem remove_shift (hT : 0 < T) (i : Y →L[ℝ] U) (hi : Injective i) (hr : DenseRange i)
    (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c) (hA : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫)
    (k : ℝ) (hw : ∀ r z, A (weigh r z) = weigh r (A z)) (f : E) (h : U) :
    ∃ (z : E) (u : ℝ → U), ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂τ, u t = i (z t)) ∧
      u T = h ∧ (∀ x y e, ForwardTest i T x y e → ⟪i.compLp z, y⟫ + ⟪A z - f, x⟫ -
        k * ⟪i.compLp z, i.compLp x⟫ = ⟪h, e⟫) ∧
      ∀ (z' : E) (u' : ℝ → U), ContinuousOn u' (Icc 0 T) →
        (∀ᵐ t ∂τ, u' t = i (z' t)) → u' T = h →
        (∀ v : Y, ∀ θ, IsTimeTest T θ →
          ∫ t in Ioo 0 T, ⟪i (z' t), i v⟫ * deriv θ t +
            (⟪(A z' - f) t, v⟫ - k * ⟪i (z' t), i v⟫) * θ t = 0) → z' = z := by
  obtain ⟨z, u, hu, he, ht, _, hd, huniq⟩ := solve_backward hT i hi hr A hc hA (weigh (-k) f) h
  refine ⟨weigh k z, fun t => factor k T t • u t,
    (factor_diff _ _).continuous.continuousOn.smul hu, ?_, by simp [factor, ht], ?_, ?_⟩
  · filter_upwards [weigh_ae k z, he] with t ht' he'
    rw [ht', he', map_smul]
  · intro x y e hxy
    have H₁ := hd _ _ _ (weigh_test k hxy)
    change ⟪i.compLp z, _⟫ + _ = _ at H₁
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left,
      weigh_inner (-k), weigh_cancel] at H₁
    rw [weigh_comp, hw, inner_sub_left, weigh_inner, weigh_inner, weigh_inner]
    linarith
  intro z' u' hu' he' ht' h'
  have heq : weigh (-k) z' = z := by
    refine huniq _ (fun t => factor (-k) T t • u' t)
      ((factor_diff _ _).continuous.continuousOn.smul hu') ?_ (by simp [factor, ht']) ?_
    · filter_upwards [weigh_ae (-k) z', he'] with t h₁ h₂
      rw [h₁, h₂, map_smul]
    · have hs : A (weigh (-k) z') - weigh (-k) f = weigh (-k) (A z' - f) := by
        rw [hw]
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (weigh (-k) (A z')) (weigh (-k) f),
          weigh_ae (-k) (A z'), weigh_ae (-k) f, weigh_ae (-k) (A z' - f),
          Lp.coeFn_sub (A z') f] with t h₁ h₂ h₃ h₄ h₅
        rw [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, Pi.sub_apply, smul_sub]
      rw [hs]
      exact weigh_equation i k z' _ h'
  rw [← heq]
  simpa only [neg_neg] using (weigh_cancel (-k) z').symm

end Shift

section Locality

variable {T : ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)

private lemma weigh_sub {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (k : ℝ) (x y : Lp Y 2 τ) : weigh k (x - y) = weigh k x - weigh k y := by
  apply Lp.ext
  filter_upwards [weigh_ae k (x - y), weigh_ae k x, weigh_ae k y,
    Lp.coeFn_sub (weigh k x) (weigh k y), Lp.coeFn_sub x y] with t ht hx hy h₁ h₂
  rw [ht, h₁, h₂, Pi.sub_apply, Pi.sub_apply, hx, hy, smul_sub]

private lemma weigh_multiplier {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {a : ℝ → X → ℝ} {P : Lp (Lp ℝ 2 σ) 2 τ →L[ℝ] Lp (Lp ℝ 2 σ) 2 τ}
    (h : ∀ z, ∀ᵐ t ∂τ, (P z t : X → ℝ) =ᵐ[σ] fun x => a t x * z t x)
    (k : ℝ) (z : Lp (Lp ℝ 2 σ) 2 τ) : P (weigh k z) = weigh k (P z) := by
  apply Lp.ext
  filter_upwards [weigh_ae k z, weigh_ae k (P z), h z, h (weigh k z)] with t hz hp h₁ h₂
  rw [hp]
  apply Lp.ext
  filter_upwards [h₁, h₂, Lp.coeFn_smul (factor k T t) (P z t),
    Lp.coeFn_smul (factor k T t) (z t)] with x hx hy h₃ h₄
  rw [hy, h₃, hz, h₄, Pi.smul_apply, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul]
  ring

end Locality

section Tensor

variable {T : ℝ} {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "E" => Lp Y 2 τ
local notation "H" => Lp U 2 τ

private lemma time_top {θ : ℝ → ℝ} (hc : Continuous θ) (T : ℝ) :
    MemLp θ ⊤ (volume.restrict (Ioo 0 T)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) hc.continuousOn
  exact memLp_top_of_bound hc.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hB _ (Ioo_subset_Icc_self ht))

private lemma tensor_map {θ : ℝ → ℝ} (hc : Continuous θ) (T : ℝ) :
    ∃ A : Y →L[ℝ] Lp Y 2 (volume.restrict (Ioo 0 T)),
      ∀ v, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), A v t = θ t • v := by
  let m := volume.restrict (Ioo 0 T)
  let B : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
  let b := (time_top hc T).toLp _
  refine ⟨((B.holderL m ⊤ 2 2) b).comp (Lp.constL 2 m ℝ), fun v => ?_⟩
  change ∀ᵐ t ∂m, (B.holder 2 b (Lp.const 2 m v)) t = θ t • v
  filter_upwards [B.coeFn_holder (r := 2) b (Lp.const 2 m v),
    (time_top hc T).coeFn_toLp, Lp.coeFn_const 2 m v] with t ht hb hv
  rw [ht, hv]
  unfold b
  rw [hb]
  rfl

private lemma tensor_forward (i : Y →L[ℝ] U) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ)
    (v : Y) (x : E) (y : H) (hx : ∀ᵐ t ∂τ, x t = θ t • v)
    (hy : ∀ᵐ t ∂τ, y t = deriv θ t • i v) : ForwardTest i T x y 0 := by
  have h₀ : θ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hθ.2.2 h).1.false
  have hT : θ T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hθ.2.2 h).2.false
  have ha : AbsolutelyContinuousOnInterval θ 0 T :=
    (hθ.1.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨fun t => θ t • i v, ha.smul contDiffOn_const.absolutelyContinuousOnInterval,
    by simp [h₀], by simp [hT], ?_, ?_⟩
  · filter_upwards [hx] with t ht
    rw [ht, map_smul]
  · filter_upwards [hy] with t ht
    rw [ht]
    exact (hθ.1.differentiable (by simp) t).hasDerivAt.smul_const _

private lemma tensor_identity (i : Y →L[ℝ] U) (k : ℝ) (z g : E) (θ : ℝ → ℝ)
    (v : Y) (x : E) (y : H) (hx : ∀ᵐ t ∂τ, x t = θ t • v)
    (hy : ∀ᵐ t ∂τ, y t = deriv θ t • i v) :
    ⟪i.compLp z, y⟫ + ⟪g, x⟫ - k * ⟪i.compLp z, i.compLp x⟫ =
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t +
        (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t := by
  have h₁ := L2.integrable_inner (𝕜 := ℝ) (i.compLp z) y
  have h₂ := L2.integrable_inner (𝕜 := ℝ) g x
  have h₃ := L2.integrable_inner (𝕜 := ℝ) (i.compLp z) (i.compLp x)
  have ha : Integrable (fun t => ⟪i.compLp z t, y t⟫ + ⟪g t, x t⟫) τ := h₁.add h₂
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add h₁ h₂,
    ← integral_const_mul, ← integral_sub ha (h₃.const_mul k)]
  apply integral_congr_ae
  filter_upwards [i.coeFn_compLp z, i.coeFn_compLp x, hx, hy] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

private lemma extend_tests (i : Y →L[ℝ] U) (k : ℝ) (z g : E) {s : Set Y} (hs : Dense s)
    (h : ∀ v ∈ s, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t +
        (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t = 0) :
    ∀ v : Y, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t +
        (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t = 0 := by
  intro v θ hθ
  obtain ⟨A, hA⟩ := tensor_map (Y := Y) hθ.1.continuous T
  obtain ⟨B, hB⟩ := tensor_map (Y := U) (hθ.1.continuous_deriv (by simp)) T
  let L (u : Y) := ⟪i.compLp z, B (i u)⟫ + ⟪g, A u⟫ - k * ⟪i.compLp z, i.compLp (A u)⟫
  have hc : Continuous L := (continuous_const.inner (B.continuous.comp i.continuous)
    |>.add (continuous_const.inner A.continuous)).sub (continuous_const.mul
      (continuous_const.inner ((i.compLpL 2 τ).continuous.comp A.continuous)))
  rw [← tensor_identity i k z g θ v _ _ (hA v) (hB (i v))]
  change L v = (0 : ℝ)
  exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr
    (fun u hu => (tensor_identity i k z g θ u _ _ (hA u) (hB (i u))).trans (h u hu θ hθ)) (hs v)

end Tensor

section Components

variable {T : ℝ} {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "EY" => Lp Y 2 τ
local notation "EU" => Lp U 2 τ
local notation "YY" => WithLp 2 (Y × Y)
local notation "UU" => WithLp 2 (U × U)

private def leftIn (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Y →L[ℝ] WithLp 2 (Y × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ Y Y)

private def rightIn (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Y →L[ℝ] WithLp 2 (Y × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ Y Y)

private lemma include_test (i : Y →L[ℝ] U) (j : YY →L[ℝ] UU)
    (a : Y →L[ℝ] YY) (b : U →L[ℝ] UU) (h : ∀ x, j (a x) = b (i x))
    {x : EY} {y : EU} (ht : ForwardTest i T x y 0) :
    ForwardTest j T (a.compLp x) (b.compLp y) 0 := by
  obtain ⟨w, hw, h₀, hT, hx, hy⟩ := ht
  refine ⟨b ∘ w, b.lipschitzWith.comp_absolutelyContinuousOnInterval hw, by simp [h₀],
    by simp [hT], ?_, ?_⟩
  · filter_upwards [hx, a.coeFn_compLp x] with t ht ht'
    rw [comp_apply, ht, ht', h]
  · filter_upwards [hy, b.coeFn_compLp y] with t ht ht'
    rw [ht']
    exact b.hasFDerivAt.comp_hasDerivAt t ht

private lemma component_dual (i : Y →L[ℝ] U) (j : YY →L[ℝ] UU)
    (a : Y →L[ℝ] YY) (b : U →L[ℝ] UU) (r : UU →L[ℝ] U)
    (h : ∀ x, j (a x) = b (i x)) (hr : ∀ x y, ⟪r x, y⟫ = ⟪x, b y⟫)
    (p : Lp UU 2 τ) (g : Lp YY 2 τ)
    (he : ∀ x y, ForwardTest j T x y 0 → ⟪p, y⟫ + ⟪g, x⟫ = 0) :
    ∀ x y, ForwardTest i T x y 0 →
      |⟪r.compLp p, y⟫| ≤ (‖g‖ * ‖a‖) * ‖x‖ := by
  intro x y ht
  have hi := he _ _ (include_test i j a b h ht)
  have hpair : ⟪r.compLp p, y⟫ = ⟪p, b.compLp y⟫ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [r.coeFn_compLp p, b.coeFn_compLp y] with t ht ht'
    rw [ht, ht', hr]
  rw [hpair, eq_neg_of_add_eq_zero_left hi, abs_neg, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (a.norm_compLp_le x) (norm_nonneg _))

end Components

section Integrals

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {σ : Measure α} {ν : Measure β}

private def Integrates (σ : Measure α) (f : α → ℝ) (c : ℝ) : Prop :=
  Integrable f σ ∧ ∫ x, f x ∂σ = c

private lemma Integrates.plus {f g : α → ℝ} {a b : ℝ} (hf : Integrates σ f a)
    (hg : Integrates σ g b) : Integrates σ (fun x => f x + g x) (a + b) := by
  exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma Integrates.minus {f g : α → ℝ} {a b : ℝ} (hf : Integrates σ f a)
    (hg : Integrates σ g b) : Integrates σ (fun x => f x - g x) (a - b) := by
  exact ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma Integrates.replace {f g : α → ℝ} {a b : ℝ} (hf : Integrates σ f a)
    (he : ∀ x, f x = g x) (hab : a = b) : Integrates σ g b := by
  rwa [← funext he, ← hab]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsFiniteMeasure σ] [IsFiniteMeasure ν]

private lemma integrates_inner {p q : Lp (Lp E 2 ν) 2 σ} {f g : α × β → E}
    (hf : MemLp f 2 (σ.prod ν)) (hg : MemLp g 2 (σ.prod ν))
    (hp : ∀ᵐ t ∂σ, (p t : β → E) =ᵐ[ν] fun x => f (t, x))
    (hq : ∀ᵐ t ∂σ, (q t : β → E) =ᵐ[ν] fun x => g (t, x)) :
    Integrates (σ.prod ν) (fun z => ⟪f z, g z⟫) ⟪p, q⟫ := by
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr ?_,
    (slice_inner hf hg hp hq).symm⟩
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
  rw [hz, hz']

private def Matches (σ : Measure α) (ν : Measure β) (p : Lp (Lp E 2 ν) 2 σ)
    (f : α → β → E) : Prop := MemLp (uncurry f) 2 (σ.prod ν) ∧
    ∀ᵐ t ∂σ, (p t : β → E) =ᵐ[ν] f t

omit [InnerProductSpace ℝ E] [IsFiniteMeasure σ] [IsFiniteMeasure ν] in
private lemma Matches.sub {p q : Lp (Lp E 2 ν) 2 σ} {f g : α → β → E}
    (hp : Matches σ ν p f) (hq : Matches σ ν q g) :
    Matches σ ν (p - q) (fun t x => f t x - g t x) := by
  refine ⟨hp.1.sub hq.1, ?_⟩
  filter_upwards [hp.2, hq.2, Lp.coeFn_sub p q] with t ht ht' he
  rw [he, Pi.sub_apply]
  exact (Lp.coeFn_sub _ _).trans (ht.sub ht')

omit [IsFiniteMeasure σ] [IsFiniteMeasure ν] in
private lemma Matches.mul {p : Lp (Lp ℝ 2 ν) 2 σ} {f a : α → β → ℝ}
    (hp : Matches σ ν p f) {P : Lp (Lp ℝ 2 ν) 2 σ →L[ℝ] Lp (Lp ℝ 2 ν) 2 σ}
    (ha : MemLp (uncurry a) ⊤ (σ.prod ν))
    (hP : ∀ z, ∀ᵐ t ∂σ, (P z t : β → ℝ) =ᵐ[ν] fun x => a t x * z t x) :
    Matches σ ν (P p) (fun t x => a t x * f t x) := by
  refine ⟨ha.mul hp.1, ?_⟩
  filter_upwards [hp.2, hP p] with t ht ht'
  filter_upwards [ht, ht'] with x hx hx'
  rw [hx', hx]

private lemma Matches.integral {p q : Lp (Lp E 2 ν) 2 σ} {f g : α → β → E}
    (hp : Matches σ ν p f) (hq : Matches σ ν q g) :
    Integrates (σ.prod ν) (fun z => ⟪f z.1 z.2, g z.1 z.2⟫) ⟪p, q⟫ := by
  exact integrates_inner (p := p) (q := q) (f := uncurry f) (g := uncurry g)
    hp.1 hq.1 hp.2 hq.2

private lemma Matches.scalar {p q : Lp (Lp ℝ 2 ν) 2 σ} {f g : α → β → ℝ}
    (hp : Matches σ ν p f) (hq : Matches σ ν q g) :
    Integrates (σ.prod ν) (fun z => f z.1 z.2 * g z.1 z.2) ⟪p, q⟫ := by
  simpa only [Real.inner_apply] using hp.integral hq

end Integrals

section ScalarTime

variable {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace Y] [CompleteSpace U] {T : ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "YY" => WithLp 2 (Y × Y)
local notation "UU" => WithLp 2 (U × U)

private lemma component_estimates (i : Y →L[ℝ] U) (p : Lp UU 2 τ) (g : Lp YY 2 τ) (k : ℝ)
    (he : ∀ x y, ForwardTest (both i) T x y 0 → ⟪p, y⟫ + ⟪g, x⟫ -
      k * ⟪p, (both i).compLp x⟫ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ForwardTest i T x y 0 →
      |⟪(WithLp.fstL 2 ℝ U U).compLp p, y⟫| ≤ C * ‖x‖ ∧
      |⟪(WithLp.sndL 2 ℝ U U).compLp p, y⟫| ≤ C * ‖x‖ := by
  let A := (both i).compLpL 2 τ
  let q := g - k • A.adjoint p
  have h₁ (x y) (h : ForwardTest (both i) T x y 0) : ⟪p, y⟫ + ⟪q, x⟫ = 0 := by
    unfold q
    rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ← add_sub_assoc]
    exact he x y h
  have hl := component_dual i (both i) (leftIn Y) (leftIn U) (WithLp.fstL 2 ℝ U U)
    (fun x => by change WithLp.toLp 2 (i x, i 0) = WithLp.toLp 2 (i x, 0); rw [map_zero])
    (fun x y => by change ⟪x.fst, y⟫ = ⟪x.fst, y⟫ + ⟪x.snd, (0 : U)⟫; simp) p q h₁
  have hr := component_dual i (both i) (rightIn Y) (rightIn U) (WithLp.sndL 2 ℝ U U)
    (fun x => by change WithLp.toLp 2 (i 0, i x) = WithLp.toLp 2 (0, i x); rw [map_zero])
    (fun x y => by change ⟪x.snd, y⟫ = ⟪x.fst, (0 : U)⟫ + ⟪x.snd, y⟫; simp) p q h₁
  refine ⟨‖q‖ * ‖leftIn Y‖ + ‖q‖ * ‖rightIn Y‖, by positivity, fun x y h => ?_⟩
  rw [add_mul]
  exact ⟨(hl x y h).trans (le_add_of_nonneg_right (by positivity)),
    (hr x y h).trans (le_add_of_nonneg_left (by positivity))⟩

end ScalarTime

section Separation

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {σ : Measure α} {ν : Measure β} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma matches_unique {p : Lp (Lp E 2 ν) 2 σ} {f g : α → β → E}
    (hf : Matches σ ν p f) (hg : Matches σ ν p g) : uncurry f =ᵐ[σ.prod ν] uncurry g := by
  have h : Matches σ ν (p - p) (fun t x => f t x - g t x) := hf.sub hg
  have he := h.integral h
  have hi := he.2
  rw [sub_self, inner_zero_left] at hi
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => real_inner_self_nonneg) he.1).mp hi
  filter_upwards [hz] with z hz'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz')

private lemma slice_integral_eq {f g : α × β → ℝ}
    (hf : Integrable f (σ.prod ν)) (hg : Integrable g (σ.prod ν))
    (he : ∀ᵐ t ∂σ, ∀ᵐ x ∂ν, f (t, x) = g (t, x)) :
    ∫ z, f z ∂σ.prod ν = ∫ z, g z ∂σ.prod ν := by
  rw [integral_prod _ hf, integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  exact integral_congr_ae ht

end Separation

section Distribution

variable {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {T : ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "YY" => WithLp 2 (Y × Y)
local notation "UU" => WithLp 2 (U × U)

private def residual (i : Y →L[ℝ] U) (k : ℝ) (z g : Lp Y 2 τ) (v : Y) (θ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t

private lemma residual_integrable (i : Y →L[ℝ] U) (k : ℝ) (z g : Lp Y 2 τ)
    (v : Y) (θ : ℝ → ℝ) (ht : IsTimeTest T θ) :
    Integrable (fun t => ⟪i (z t), i v⟫ * deriv θ t + (⟪g t, v⟫ - k * ⟪i (z t), i v⟫) * θ t) τ := by
  have hv : MemLp (fun t => ⟪i (z t), i v⟫) 2 τ :=
    ((Lp.memLp z).continuousLinearMap_comp i).inner_const _
  have hg := (Lp.memLp g).inner_const (𝕜 := ℝ) v
  exact ((hv.mul (time_top (ht.1.continuous_deriv (by simp)) T) (r := 2)).integrable
    (by norm_num)).add (((hg.sub (hv.const_mul k)).mul (time_top ht.1.continuous T)
      (r := 2)).integrable (by norm_num))

private lemma residual_pair (i : Y →L[ℝ] U) (k : ℝ) (z g : Lp YY 2 τ)
    (v : YY) (θ : ℝ → ℝ) (ht : IsTimeTest T θ) :
    residual (both i) k z g v θ = residual i k ((WithLp.fstL 2 ℝ Y Y).compLp z)
      ((WithLp.fstL 2 ℝ Y Y).compLp g) v.fst θ +
    residual i k ((WithLp.sndL 2 ℝ Y Y).compLp z) ((WithLp.sndL 2 ℝ Y Y).compLp g) v.snd θ := by
  let f := WithLp.fstL 2 ℝ Y Y
  let a := WithLp.sndL 2 ℝ Y Y
  have h₁ := residual_integrable i k (f.compLp z) (f.compLp g) v.fst θ ht
  have h₂ := residual_integrable i k (a.compLp z) (a.compLp g) v.snd θ ht
  unfold residual
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [f.coeFn_compLp z, f.coeFn_compLp g, a.coeFn_compLp z, a.coeFn_compLp g]
    with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  have hI : ⟪both i (z t), both i v⟫ =
      ⟪i (f (z t)), i v.fst⟫ + ⟪i (a (z t)), i v.snd⟫ := rfl
  have hG : ⟪g t, v⟫ = ⟪f (g t), v.fst⟫ + ⟪a (g t), v.snd⟫ := rfl
  rw [hI, hG]
  ring

private lemma residual_zero (i : Y →L[ℝ] U) (k : ℝ) (z g : Lp Y 2 τ) (θ : ℝ → ℝ) :
    residual i k z g 0 θ = 0 := by
  simp [residual]

private lemma residual_forward (i : Y →L[ℝ] U) (k : ℝ) (z g : Lp Y 2 τ)
    (h : ∀ x y, ForwardTest i T x y 0 → ⟪i.compLp z, y⟫ + ⟪g, x⟫ -
      k * ⟪i.compLp z, i.compLp x⟫ = 0) :
    ∀ v θ, IsTimeTest T θ → residual i k z g v θ = 0 := by
  intro v θ ht
  obtain ⟨A, hA⟩ := tensor_map (Y := Y) ht.1.continuous T
  obtain ⟨B, hB⟩ := tensor_map (Y := U) (ht.1.continuous_deriv (by simp)) T
  exact (tensor_identity i k z g θ v _ _ (hA v) (hB (i v))).symm.trans
    (h _ _ (tensor_forward i ht v _ _ (hA v) (hB (i v))))

private lemma pair_left (p : Lp YY 2 τ) (x : Lp Y 2 τ) :
    ⟪p, (leftIn Y).compLp x⟫ = ⟪(WithLp.fstL 2 ℝ Y Y).compLp p, x⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(leftIn Y).coeFn_compLp x, (WithLp.fstL 2 ℝ Y Y).coeFn_compLp p] with t ht hu
  rw [ht, hu]
  change ⟪(p t).fst, x t⟫ + ⟪(p t).snd, (0 : Y)⟫ = ⟪(p t).fst, x t⟫
  simp

private lemma pair_right (p : Lp YY 2 τ) (x : Lp Y 2 τ) :
    ⟪p, (rightIn Y).compLp x⟫ = ⟪(WithLp.sndL 2 ℝ Y Y).compLp p, x⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(rightIn Y).coeFn_compLp x, (WithLp.sndL 2 ℝ Y Y).coeFn_compLp p] with t ht hu
  rw [ht, hu]
  change ⟪(p t).fst, (0 : Y)⟫ + ⟪(p t).snd, x t⟫ = ⟪(p t).snd, x t⟫
  simp

private lemma pair_coordinates (x : Lp Y 2 τ) :
    (WithLp.fstL 2 ℝ Y Y).compLp ((leftIn Y).compLp x) = x ∧
    (WithLp.sndL 2 ℝ Y Y).compLp ((leftIn Y).compLp x) = 0 ∧
    (WithLp.fstL 2 ℝ Y Y).compLp ((rightIn Y).compLp x) = 0 ∧
    (WithLp.sndL 2 ℝ Y Y).compLp ((rightIn Y).compLp x) = x := by
  let f := WithLp.fstL 2 ℝ Y Y
  let g := WithLp.sndL 2 ℝ Y Y
  let l := (leftIn Y).compLp x
  let r := (rightIn Y).compLp x
  refine ⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [f.coeFn_compLp l, (leftIn Y).coeFn_compLp x] with t ht ht'
    rw [ht, show l t = _ from ht']
    rfl
  · filter_upwards [g.coeFn_compLp l, (leftIn Y).coeFn_compLp x, Lp.coeFn_zero Y 2 τ]
      with t ht ht' hz
    rw [ht, show l t = _ from ht', hz]
    rfl
  · filter_upwards [f.coeFn_compLp r, (rightIn Y).coeFn_compLp x, Lp.coeFn_zero Y 2 τ]
      with t ht ht' hz
    rw [ht, show r t = _ from ht', hz]
    rfl
  · filter_upwards [g.coeFn_compLp r, (rightIn Y).coeFn_compLp x] with t ht ht'
    rw [ht, show r t = _ from ht']
    rfl

end Distribution

section Multipliers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure α} {ν : Measure β} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma constant_match (u : Lp E 2 ν) (f : β → E) (he : (u : β → E) =ᵐ[ν] f)
    {θ : α → ℝ} (hθ : MemLp θ ⊤ σ) {p : Lp (Lp E 2 ν) 2 σ}
    (hp : ∀ᵐ t ∂σ, p t = θ t • u) : Matches σ ν p (fun t x => θ t • f x) := by
  have hm := ((Lp.memLp u).ae_eq he).comp_snd σ
  refine ⟨(hθ.comp_fst ν).smul hm, ?_⟩
  filter_upwards [hp] with t ht
  rw [ht]
  filter_upwards [he, Lp.coeFn_smul (θ t) u] with x hx hy
  rw [hy, Pi.smul_apply, hx]

omit [IsFiniteMeasure σ] in
private lemma tensor_projection {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {p : Lp Y 2 σ} {v : Y} {θ : α → ℝ}
    (hp : ∀ᵐ t ∂σ, p t = θ t • v) (i : Y →L[ℝ] U) :
    ∀ᵐ t ∂σ, i.compLp p t = θ t • i v := by
  filter_upwards [hp, i.coeFn_compLp p] with t ht ht'
  rw [ht', ht, map_smul]

end Multipliers

section LocalScale

variable {T : ℝ} {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
local notation "τ" => volume.restrict (Ioo 0 T)

private def Scales (L : Lp Y 2 τ →L[ℝ] Lp U 2 τ) : Prop :=
  ∀ x y, ∀ᵐ t ∂τ, ∀ c : ℝ, x t = c • y t → L x t = c • L y t

private lemma Scales.weigh_eq {L : Lp Y 2 τ →L[ℝ] Lp U 2 τ} (h : Scales L)
    (k : ℝ) (z : Lp Y 2 τ) : L (weigh k z) = weigh k (L z) := by
  apply Lp.ext
  filter_upwards [h (weigh k z) z, weigh_ae k z, weigh_ae k (L z)] with t ht hz hl
  exact (ht _ hz).trans hl.symm

private lemma project_scaled {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} [MeasurableSpace α] {σ : Measure α} (A : V →L[ℝ] Lp Y 2 σ)
    {v w : V} {c : ℝ} (h : v = c • w) :
    (A v : α → Y) =ᵐ[σ] c • (A w : α → Y) := by
  rw [h, map_smul]
  exact Lp.coeFn_smul _ _

private lemma slice_scaled {α : Type*} [MeasurableSpace α] {σ : Measure α} {c : ℝ}
    {p q : Lp Y 2 σ} {u : α → Y} (hp : (p : α → Y) =ᵐ[σ] c • u)
    (hq : (q : α → Y) =ᵐ[σ] u) : p = c • q := by
  apply Lp.ext
  filter_upwards [hp, hq, Lp.coeFn_smul c q] with x hx hy hz
  rw [hx, hz, Pi.smul_apply, Pi.smul_apply, hy]

end LocalScale

variable {N : ℕ} {M : Model N}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "ν" => volume.restrict M.Ω
local notation "μ" => volume.restrict (Ioo 0 M.T)
local notation "H" => Lp ℝ 2 ν
local notation "G" => Lp X 2 ν
local notation "V" => energySpace M.Ω
local notation "S" => Lp H 2 μ
local notation "R" => Lp G 2 μ
local notation "Z" => Lp V 2 μ
local notation "Y" => WithLp 2 (V × V)
local notation "I" => WithLp 2 (H × H)
local notation "E" => Lp Y 2 μ
local notation "Q" => cylinder M.Ω M.T
local notation "fst₀" => ContinuousLinearMap.compLpL 2 μ (WithLp.fstL 2 ℝ V V)
local notation "snd₀" => ContinuousLinearMap.compLpL 2 μ (WithLp.sndL 2 ℝ V V)
local notation "val₀" => ContinuousLinearMap.compLpL 2 μ (value M.Ω)
local notation "grad₀" => ContinuousLinearMap.compLpL 2 μ (slope M.Ω)

private lemma weight_smul {D : X → X} (φ : SpaceTimeField N) (t c : ℝ) (w : X → ℝ)
    (Dw : X → X) :
    M.adjointWeight (φ.val t) (c • w) = c • M.adjointWeight (φ.val t) w ∧
      weightGradient M D (φ.val t) (φ.grad t) (c • w) (c • Dw) =
        c • weightGradient M D (φ.val t) (φ.grad t) w Dw := by
  constructor
  · funext x
    have h (y : X) : M.J (x - y) * (c • w) y = c * (M.J (x - y) * w y) := by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Model.adjointWeight, Model.convolve, Pi.smul_apply, smul_eq_mul] at h ⊢
    simp_rw [h, integral_const_mul]
    ring
  · funext x
    simp only [weightGradient, Pi.smul_apply, smul_sub, smul_add]
    have h' (y : X) : (c * w y) • D (x - y) = c • w y • D (x - y) := (mul_smul _ _ _)
    simp only [smul_eq_mul, h', integral_smul, mul_smul, smul_comm c (coefficient M (φ.val t) x),
      smul_comm c M.B]

set_option maxHeartbeats 2200000 in
-- Compare the two components on spatial representatives before combining the equalities.
private lemma weigh_weight {φ : SpaceTimeField N} {D : X → X}
    {W : S →L[ℝ] S} {DW : Z →L[ℝ] R} (h : IsWeightPair (M := M) D φ W DW) :
    Scales (T := M.T) W ∧ Scales (T := M.T) DW := by
  constructor
  · intro z y
    filter_upwards [h.1 z, h.1 y] with t hz hy
    intro c he
    have he' : (z t : X → ℝ) =ᵐ[ν] c • (y t : X → ℝ) := by rw [he]; exact Lp.coeFn_smul _ _
    have hw := hz _ he'
    rw [(weight_smul (M := M) (D := D) φ t _ _ 0).1] at hw
    exact slice_scaled hw (hy _ EventuallyEq.rfl)
  · intro z y
    filter_upwards [h.2.1 z, h.2.1 y] with t hz hy
    intro c he
    have hw := hz _ _ (project_scaled (value M.Ω) he) (project_scaled (slope M.Ω) he)
    rw [(weight_smul (M := M) (D := D) φ t _ _ _).2] at hw
    exact slice_scaled hw (hy _ _ EventuallyEq.rfl EventuallyEq.rfl)

private lemma represented_fields {z : Z} {p : ℝ → X → ℝ} {Dp : ℝ → X → X}
    (hz : Represents M.Ω M.T z p Dp) : Matches μ ν (val₀ z) p ∧ Matches μ ν (grad₀ z) Dp := by
  refine ⟨⟨hz.1, ?_⟩, ⟨hz.2.1, ?_⟩⟩
  · filter_upwards [hz.2.2, (value M.Ω).coeFn_compLpL z] with t ht he
    rw [he]
    exact ht.1
  · filter_upwards [hz.2.2, (slope M.Ω).coeFn_compLpL z] with t ht he
    rw [he]
    exact ht.2

set_option maxHeartbeats 2100000 in
-- Compare both nested representatives of the gradient and its constant spatial test.
private lemma test_representatives [IsFiniteMeasure (volume.restrict M.Ω)]
    {φ : SpaceTimeField N} {D : X → X} {W : S →L[ℝ] S} {DW : Z →L[ℝ] R}
    (h : IsWeightPair (M := M) D φ W DW) {v : V} {w : X → ℝ}
    (hv : (value M.Ω v : X → ℝ) =ᵐ[ν] w) (hd : (slope M.Ω v : X → X) =ᵐ[ν] gradient w)
    (ha : MemLp (uncurry fun t => M.adjointWeight (φ.val t) w) 2 Q) :
    ∃ b : ℝ → X → X,
      (∀ᵐ t ∂μ, b t =ᵐ[ν] weightGradient M D (φ.val t) (φ.grad t) w (gradient w)) ∧
      ∀ θ : ℝ → ℝ, IsTimeTest M.T θ → ∀ x : Z, (∀ᵐ t ∂μ, x t = θ t • v) →
        Matches μ ν (W (val₀ x)) (fun t y => θ t * M.adjointWeight (φ.val t) w y) ∧
        Matches μ ν (DW x) (fun t y => θ t • b t y) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let u := Lp.const 2 μ v
  have hR := realize_path (DW u)
  let b := hR.choose
  have hb : MemLp b 2 ((μ).prod ν) := hR.choose_spec.1
  have he : ∀ᵐ t ∂μ, (DW u t : X → X) =ᵐ[ν] fun x => b (t, x) := hR.choose_spec.2
  have he' : ∀ᵐ t ∂μ, curry b t =ᵐ[ν] weightGradient M D (φ.val t) (φ.grad t) w (gradient w) := by
    filter_upwards [h.2.1 u, he, Lp.coeFn_const 2 μ v] with t hg hb' hu
    change u t = v at hu
    have h₁ : (value M.Ω (u t) : X → ℝ) =ᵐ[ν] w := by rw [hu]; exact hv
    have h₂ : (slope M.Ω (u t) : X → X) =ᵐ[ν] gradient w := by rw [hu]; exact hd
    exact hb'.symm.trans (hg _ _ h₁ h₂)
  refine ⟨curry b, he', fun θ hθ x hx => ?_⟩
  have ht := time_top hθ.1.continuous M.T
  have ha' : MemLp (uncurry fun t => M.adjointWeight (φ.val t) w) 2 ((μ).prod ν) := ha
  refine ⟨⟨(ht.comp_fst ν).mul ha', ?_⟩, ⟨(ht.comp_fst ν).smul hb, ?_⟩⟩
  · filter_upwards [h.1 (val₀ x), hx, (value M.Ω).coeFn_compLpL x] with t hg hx' hv'
    have he₀ : val₀ x t = θ t • value M.Ω v := hv'.trans ((congrArg (value M.Ω) hx').trans
      (map_smul (value M.Ω) _ _))
    have hl : (val₀ x t : X → ℝ) =ᵐ[ν] θ t • w := by
      rw [he₀]
      filter_upwards [hv, Lp.coeFn_smul (θ t) (value M.Ω v)] with y hy hy'
      rw [hy', Pi.smul_apply, Pi.smul_apply, hy]
    exact (hg _ hl).trans (EventuallyEq.of_eq (weight_smul (M := M) (D := D) φ t _ _ 0).1)
  · filter_upwards [(weigh_weight h).2 x u, hx, Lp.coeFn_const 2 μ v, he] with t ht' hx' hu h₁
    have he₀ : x t = θ t • u t := hx'.trans (congrArg (fun a : V => θ t • a) hu.symm)
    have he₁ := ht' (θ t) he₀
    rw [he₁]
    filter_upwards [h₁, Lp.coeFn_smul (θ t) (DW u t)] with y hy hy'
    rw [hy', Pi.smul_apply, hy]
    rfl

section ModelData

variable [IsFiniteMeasure (volume.restrict M.Ω)]

set_option maxHeartbeats 700000 in
-- Compare the strong representative on each slice to the cylinder coefficient.
private lemma weight_test_data {D : X → X} {φ : SpaceTimeField N}
    {ρ : X → ℝ} (hΩ : IsC2Domain M.Ω ρ) (hJ : IsWeakGradientOn univ M.J D)
    (hF : M.B2) (hφ : IsStrongClass M.Ω M.T 6 φ) {w : X → ℝ} (hw : IsTestFunction w) :
    MemLp (uncurry fun t => M.adjointWeight (φ.val t) w) 2 Q ∧
      ∀ᵐ t ∂μ, IsWeakGradientOn M.Ω (M.adjointWeight (φ.val t) w)
        (weightGradient M D (φ.val t) (φ.grad t) w (gradient w)) := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  have hfin : IsFiniteMeasure Q := by unfold cylinder; infer_instance
  obtain ⟨g, hg, he⟩ := hφ.2.2.2.2.2.2.2.2
  have hk := (isCompact_Icc (a := 0) (b := M.T)).prod hΩ.2.1.isCompact_closure
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hg
  have hb (t : ℝ) (ht : t ∈ Icc 0 M.T) : ∀ᵐ x ∂ν, ‖φ.val t x‖ ≤ B := by
    filter_upwards [he t ht, ae_restrict_mem ho.measurableSet] with x hx hx'
    rw [hx]
    exact hB (t, x) ⟨ht, subset_closure hx'⟩
  constructor
  · have hc : Continuous (iteratedDeriv 2 M.F) :=
      (show ContDiff ℝ 4 M.F from hF).continuous_iteratedDeriv 2 (by decide)
    have hm : MemLp (iteratedDeriv 2 M.F ∘ uncurry φ.val) 2 Q := by
      obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hc.comp_continuousOn hg)
      have hm := hc.comp_aestronglyMeasurable hφ.2.1.aestronglyMeasurable
      have heq : (iteratedDeriv 2 M.F ∘ uncurry φ.val) =ᵐ[(μ).prod ν] hm.mk _ := hm.ae_eq_mk
      have hj : ∀ᵐ z ∂(μ).prod ν, ‖hm.mk _ z‖ ≤ C := by
        apply (Measure.ae_prod_iff_ae_ae
          (measurableSet_le hm.stronglyMeasurable_mk.norm.measurable measurable_const)).mpr
        filter_upwards [Measure.ae_ae_of_ae_prod heq, ae_restrict_mem measurableSet_Ioo]
          with t ht hT
        filter_upwards [ht, he t (Ioo_subset_Icc_self hT), ae_restrict_mem ho.measurableSet]
          with x hx hx' hx₀
        rw [← hx, comp_apply, uncurry, hx']
        exact hC (t, x) ⟨Ioo_subset_Icc_self hT, subset_closure hx₀⟩
      refine MemLp.of_bound hm C ?_
      filter_upwards [heq, hj] with z hz hz'
      rwa [hz]
    obtain ⟨_, _, h⟩ := kernel_bound ho hΩ.2.1 (locallyIntegrableOn_univ.mp hJ.1)
    have hm₁ : MemLp M.kernelMass 2 ν := by
      unfold Model.kernelMass
      simpa only [one_smul] using (h _ (memLp_const (1 : ℝ))).1
    have hm₂ : MemLp (M.convolve w) 2 ν := by
      unfold Model.convolve
      simpa only [smul_eq_mul, mul_comm (w _)] using
        (h _ (hw.1.continuous.memLp_of_hasCompactSupport hw.2)).1
    have hw' : MemLp w ⊤ ν := hw.1.continuous.memLp_of_hasCompactSupport hw.2
    exact (((hm.const_mul M.A).add ((hm₁.comp_snd μ).const_mul M.B)).mul
      (r := 2) (hw'.comp_snd μ)).sub ((hm₂.comp_snd μ).const_mul M.B)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := (hφ.2.2.2.2.2.2.1 t (Ioo_subset_Icc_self ht))
    exact (test_weight hΩ hJ hF ⟨h.1.mono_exponent (by norm_num), h.2.1,
      h.2.2.mono_exponent (by norm_num)⟩ (hb _ (Ioo_subset_Icc_self ht)) hw).2.1

private lemma test_component {v : V} {w : X → ℝ} (hv : (value M.Ω v : X → ℝ) =ᵐ[ν] w)
    (hd : (slope M.Ω v : X → X) =ᵐ[ν] gradient w)
    {x : Z} {y : S} {θ : ℝ → ℝ} (hθ : IsTimeTest M.T θ)
    (hx : ∀ᵐ t ∂μ, x t = θ t • v) (hy : ∀ᵐ t ∂μ, y t = deriv θ t • value M.Ω v) :
    Matches μ ν (val₀ x) (fun t r => θ t * w r) ∧
    Matches μ ν (grad₀ x) (fun t r => θ t • gradient w r) ∧
    Matches μ ν y (fun t r => deriv θ t * w r) := by
  have ht := time_top hθ.1.continuous M.T
  refine ⟨constant_match _ _ hv ht (tensor_projection hx (value M.Ω)),
    constant_match _ _ hd ht (tensor_projection hx (slope M.Ω)), ?_⟩
  exact constant_match _ _ hv (time_top (hθ.1.continuous_deriv (by simp)) M.T) hy

end ModelData

private def firstTerm (M : Model N) (C : ControlProblem N)
    (u φ ψ σ p r : ℝ → X → ℝ) (Dp b : ℝ → X → X) (w : X → ℝ) (θ : ℝ → ℝ)
    (z : ℝ × X) : ℝ :=
  p z.1 z.2 * w z.2 * deriv θ z.1 +
    (⟪Dp z.1 z.2, b z.1 z.2⟫ + M.P (φ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) *
      M.adjointWeight (φ z.1) w z.2 -
      deriv M.P (φ z.1 z.2) * (σ z.1 z.2 - ψ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 +
      p z.1 z.2 * deriv M.h (φ z.1 z.2) * u z.1 z.2 * w z.2 -
      C.αQ * (φ z.1 z.2 - C.φQ z.1 z.2) * w z.2) * θ z.1

private def secondTerm (M : Model N) (C : ControlProblem N)
    (φ σ p r : ℝ → X → ℝ) (Dr : ℝ → X → X) (w : X → ℝ) (θ : ℝ → ℝ)
    (z : ℝ × X) : ℝ :=
  r z.1 z.2 * w z.2 * deriv θ z.1 +
    (fderiv ℝ w z.2 (Dr z.1 z.2) - M.P (φ z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 -
      C.βQ * (σ z.1 z.2 - C.σQ z.1 z.2) * w z.2) * θ z.1

variable {C : ControlProblem N}
  {u φ ψ σ p r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
  {Dp Dr b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {w : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
-- Collect the six integrable products before rearranging the scalar factors.
private lemma first_integral [IsFiniteMeasure (volume.restrict M.Ω)]
    {p₀ y₀ v₀ w₀ a₀ b₀ j₀ f₀ : S} {d₀ e₀ : R}
    (hp : Matches μ ν p₀ p) (hy : Matches μ ν y₀ (fun t x => deriv θ t * w x))
    (hv : Matches μ ν v₀ (fun t x => θ t * w x))
    (hw : Matches μ ν w₀ (fun t x => θ t * M.adjointWeight (φ t) w x))
    (hd : Matches μ ν d₀ Dp) (he : Matches μ ν e₀ (fun t x => θ t • b t x))
    (ha : Matches μ ν a₀ (fun t x => M.P (φ t x) * (p t x - r t x)))
    (hb : Matches μ ν b₀ (fun t x => deriv M.P (φ t x) * (σ t x - ψ t x) * (p t x - r t x)))
    (hj : Matches μ ν j₀ (fun t x => deriv M.h (φ t x) * u t x * p t x))
    (hf : Matches μ ν f₀ (fun t x => C.αQ * (φ t x - C.φQ t x))) :
    Integrates Q (firstTerm M C u φ ψ σ p r Dp b w θ)
      (⟪p₀, y₀⟫ + (⟪d₀, e₀⟫ + ⟪a₀, w₀⟫ - ⟪b₀, v₀⟫ + ⟪j₀, v₀⟫ - ⟪f₀, v₀⟫)) := by
  have h₁ := (hd.integral he).plus (ha.scalar hw)
  have h₂ := ((h₁.minus (hb.scalar hv)).plus (hj.scalar hv)).minus (hf.scalar hv)
  refine ((hp.scalar hy).plus h₂).replace ?_ rfl
  intro z
  rw [firstTerm, real_inner_smul_right]
  ring

private lemma second_integral [IsFiniteMeasure (volume.restrict M.Ω)]
    {r₀ y₀ v₀ a₀ f₀ : S} {d₀ e₀ : R}
    (hr : Matches μ ν r₀ r) (hy : Matches μ ν y₀ (fun t x => deriv θ t * w x))
    (hv : Matches μ ν v₀ (fun t x => θ t * w x))
    (hd : Matches μ ν d₀ Dr) (he : Matches μ ν e₀ (fun t x => θ t • gradient w x))
    (ha : Matches μ ν a₀ (fun t x => M.P (φ t x) * (p t x - r t x)))
    (hf : Matches μ ν f₀ (fun t x => C.βQ * (σ t x - C.σQ t x))) :
    Integrates Q (secondTerm M C φ σ p r Dr w θ)
      (⟪r₀, y₀⟫ + (⟪d₀, e₀⟫ - ⟪a₀, v₀⟫ - ⟪f₀, v₀⟫)) := by
  have h₁ := ((hd.integral he).minus (ha.scalar hv)).minus (hf.scalar hv)
  refine ((hr.scalar hy).plus h₁).replace ?_ rfl
  intro z
  rw [secondTerm, real_inner_smul_right, real_inner_comm _ (Dr _ _), inner_gradient_left]
  ring

section Algebra

variable {A B C D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

private def expression (i : A →L[ℝ] B) (j : A →L[ℝ] C) (W : B →L[ℝ] B) (DW : A →L[ℝ] C)
    (P L J : B →L[ℝ] B) (k : ℝ) (z r w l : A) : ℝ :=
  ⟪j z, DW w⟫ + ⟪j r, j l⟫ + ⟪P (i z - i r), W (i w) - i l⟫ -
    ⟪L (i z - i r), i w⟫ + ⟪J (i z), i w⟫ + k * (⟪i z, i w⟫ + ⟪i r, i l⟫)

private lemma expression_components (i : A →L[ℝ] B) (j : A →L[ℝ] C)
    (W : B →L[ℝ] B) (DW : A →L[ℝ] C) (P L J : B →L[ℝ] B) (k : ℝ)
    (f g : D →L[ℝ] A) (l r : A → D) (z : D) (w : D) (s t : B)
    (hl : ∀ x, f (l x) = x ∧ g (l x) = 0) (hr : ∀ x, f (r x) = 0 ∧ g (r x) = x)
    (h₁ : ∀ x, ⟪w, l x⟫ = ⟪f w, x⟫) (h₂ : ∀ x, ⟪w, r x⟫ = ⟪g w, x⟫)
    (h : ∀ x, ⟪w, x⟫ = expression i j W DW P L J k (f z) (g z) (f x) (g x) -
      (⟪s, i (f x)⟫ + ⟪t, i (g x)⟫)) :
    (∀ x, ⟪f w, x⟫ = ⟪j (f z), DW x⟫ + ⟪P (i (f z) - i (g z)), W (i x)⟫ -
      ⟪L (i (f z) - i (g z)), i x⟫ + ⟪J (i (f z)), i x⟫ - ⟪s, i x⟫ + k * ⟪i (f z), i x⟫) ∧
    (∀ x, ⟪g w, x⟫ = ⟪j (g z), j x⟫ - ⟪P (i (f z) - i (g z)), i x⟫ -
      ⟪t, i x⟫ + k * ⟪i (g z), i x⟫) := by
  constructor
  · intro x
    rw [← h₁, h, (hl x).1, (hl x).2]
    simp only [expression, map_zero, inner_zero_right, add_zero, sub_zero]
    ring
  · intro x
    rw [← h₂, h, (hr x).1, (hr x).2]
    simp only [expression, map_zero, inner_zero_right, add_zero, zero_add, zero_sub,
      inner_neg_right, sub_zero]
    ring

end Algebra

section Transfer

variable {T : ℝ} {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "U₁" => Lp A 2 τ
local notation "U₂" => Lp B 2 τ
local notation "U₃" => Lp C 2 τ

private lemma expression_transfer (i : A →L[ℝ] B) (j : A →L[ℝ] C)
    (W : U₂ →L[ℝ] U₂) (DW : U₁ →L[ℝ] U₃) (P L J : U₂ →L[ℝ] U₂) (κ k : ℝ)
    (hw : ∀ z, W (weigh k z) = weigh k (W z)) (hd : ∀ z, DW (weigh k z) = weigh k (DW z))
    (hp : ∀ z, P (weigh k z) = weigh k (P z)) (hl : ∀ z, L (weigh k z) = weigh k (L z))
    (hj : ∀ z, J (weigh k z) = weigh k (J z)) (x y u v : U₁) :
    expression (i.compLpL 2 τ) (j.compLpL 2 τ) W DW P L J κ (weigh k x) (weigh k y) u v =
      expression (i.compLpL 2 τ) (j.compLpL 2 τ) W DW P L J κ x y (weigh k u) (weigh k v) := by
  have hi (z : U₁) : i.compLpL 2 τ (weigh k z) = weigh k (i.compLpL 2 τ z) := weigh_comp i k z
  have hg (z : U₁) : j.compLpL 2 τ (weigh k z) = weigh k (j.compLpL 2 τ z) := weigh_comp j k z
  simp only [expression, hi, hg, ← weigh_sub, hw, hd, hp, hl, hj, weigh_inner]

end Transfer

set_option maxHeartbeats 1900000 in
-- Transfer exponential multiplication through the two projections of the product.
private lemma commute_shift {φ : SpaceTimeField N} {D : X → X}
    {W : S →L[ℝ] S} {DW : Z →L[ℝ] R} (h : IsWeightPair (M := M) D φ W DW)
    {P B J : S →L[ℝ] S} {a b j : ℝ → X → ℝ}
    (hP : ∀ z, ∀ᵐ t ∂μ, (P z t : X → ℝ) =ᵐ[ν] fun x => a t x * z t x)
    (hB : ∀ z, ∀ᵐ t ∂μ, (B z t : X → ℝ) =ᵐ[ν] fun x => b t x * z t x)
    (hJ : ∀ z, ∀ᵐ t ∂μ, (J z t : X → ℝ) =ᵐ[ν] fun x => j t x * z t x)
    {A : E →L[ℝ] E} {κ : ℝ}
    (hA : ∀ z x, ⟪A z, x⟫ = shiftedPairing (M := M) W DW P B J κ z x) :
    ∀ k z, A (weigh k z) = weigh k (A z) := by
  intro k z
  apply ext_inner_right ℝ
  intro x
  refine (hA (weigh k z) x).trans ((Eq.trans ?_ (hA z (weigh k x)).symm).trans
    (weigh_inner k (A z) x).symm)
  have h₁ : fst₀ (weigh k z) = weigh k (fst₀ z) := weigh_comp (WithLp.fstL 2 ℝ V V) k z
  have h₂ : snd₀ (weigh k z) = weigh k (snd₀ z) := weigh_comp (WithLp.sndL 2 ℝ V V) k z
  have h₃ : fst₀ (weigh k x) = weigh k (fst₀ x) := weigh_comp (WithLp.fstL 2 ℝ V V) k x
  have h₄ : snd₀ (weigh k x) = weigh k (snd₀ x) := weigh_comp (WithLp.sndL 2 ℝ V V) k x
  let a := expression (A := Z) (B := S) (C := R) val₀ grad₀ W DW P B J κ
  have hleft : a (fst₀ (weigh k z)) (snd₀ (weigh k z)) (fst₀ x) (snd₀ x) =
      a (weigh k (fst₀ z)) (weigh k (snd₀ z)) (fst₀ x) (snd₀ x) :=
    congrArg₂ (fun u v => a u v (fst₀ x) (snd₀ x)) h₁ h₂
  have hright := congrArg₂ (a (fst₀ z) (snd₀ z)) h₃ h₄
  have htr := expression_transfer (T := M.T) (A := V) (B := H) (C := G)
    (value M.Ω) (slope M.Ω) W DW P B J κ k
    ((weigh_weight h).1.weigh_eq k) ((weigh_weight h).2.weigh_eq k) (weigh_multiplier hP k)
    (weigh_multiplier hB k) (weigh_multiplier hJ k) (fst₀ z) (snd₀ z) (fst₀ x) (snd₀ x)
  exact hleft.trans (htr.trans hright.symm)

set_option maxHeartbeats 1400000 in
-- Specialize the component projections to the two copies of the spatial graph.
private lemma pair_formulas {W : S →L[ℝ] S} {DW : Z →L[ℝ] R} {P B J : S →L[ℝ] S}
    {z g : E} {k : ℝ} {f₁ f₂ : S}
    (h : ∀ x, ⟪g, x⟫ = shiftedPairing (M := M) W DW P B J k z x -
      (⟪f₁, val₀ (fst₀ x)⟫ + ⟪f₂, val₀ (snd₀ x)⟫)) :
    (∀ x, ⟪fst₀ g, x⟫ = ⟪grad₀ (fst₀ z), DW x⟫ +
      ⟪P (val₀ (fst₀ z) - val₀ (snd₀ z)), W (val₀ x)⟫ -
      ⟪B (val₀ (fst₀ z) - val₀ (snd₀ z)), val₀ x⟫ + ⟪J (val₀ (fst₀ z)), val₀ x⟫ -
      ⟪f₁, val₀ x⟫ + k * ⟪val₀ (fst₀ z), val₀ x⟫) ∧
    (∀ x, ⟪snd₀ g, x⟫ = ⟪grad₀ (snd₀ z), grad₀ x⟫ -
      ⟪P (val₀ (fst₀ z) - val₀ (snd₀ z)), val₀ x⟫ -
      ⟪f₂, val₀ x⟫ + k * ⟪val₀ (snd₀ z), val₀ x⟫) := by
  let l := fun x : Z => (leftIn V).compLp x
  let r := fun x : Z => (rightIn V).compLp x
  have hl (x : Z) : fst₀ (l x) = x ∧ snd₀ (l x) = 0 :=
    ⟨(pair_coordinates x).1, (pair_coordinates x).2.1⟩
  have hr (x : Z) : fst₀ (r x) = 0 ∧ snd₀ (r x) = x := (pair_coordinates x).2.2
  let A := expression_components val₀ grad₀ W DW P B J k fst₀ snd₀ l r z g f₁ f₂ hl hr
    (pair_left g) (pair_right g)
  exact A h

section Residuals

variable [IsFiniteMeasure (volume.restrict M.Ω)]

set_option maxHeartbeats 1250000 in
-- Pass from the integral to the tensor expression on the scalar and gradient paths.
private lemma first_residual {p₁ g : Z} {k : ℝ} {v : V}
    {W : S →L[ℝ] S} {DW : Z →L[ℝ] R} {a₀ b₀ j₀ f₀ : S}
    (hp : Represents M.Ω M.T p₁ p Dp)
    (ha : Matches μ ν a₀ (fun t x => M.P (φ t x) * (p t x - r t x)))
    (hb : Matches μ ν b₀ (fun t x => deriv M.P (φ t x) * (σ t x - ψ t x) * (p t x - r t x)))
    (hj : Matches μ ν j₀ (fun t x => deriv M.h (φ t x) * u t x * p t x))
    (hf : Matches μ ν f₀ (fun t x => C.αQ * (φ t x - C.φQ t x)))
    (he : ∀ x, ⟪g, x⟫ = ⟪grad₀ p₁, DW x⟫ + ⟪a₀, W (val₀ x)⟫ - ⟪b₀, val₀ x⟫ +
      ⟪j₀, val₀ x⟫ - ⟪f₀, val₀ x⟫ + k * ⟪val₀ p₁, val₀ x⟫)
    (hv : (value M.Ω v : X → ℝ) =ᵐ[ν] w) (hd : (slope M.Ω v : X → X) =ᵐ[ν] gradient w)
    (hθ : IsTimeTest M.T θ)
    (hW : ∀ x : Z, (∀ᵐ t ∂μ, x t = θ t • v) →
      Matches μ ν (W (val₀ x)) (fun t y => θ t * M.adjointWeight (φ t) w y) ∧
      Matches μ ν (DW x) (fun t y => θ t • b t y)) :
    Integrates Q (firstTerm M C u φ ψ σ p r Dp b w θ) (residual (value M.Ω) k p₁ g v θ) := by
  have h₁ := tensor_map («Y» := V) hθ.1.continuous M.T
  have h₂ := tensor_map («Y» := H) (hθ.1.continuous_deriv (by simp)) M.T
  let x := h₁.choose v
  let y := h₂.choose (value M.Ω v)
  have hx : ∀ᵐ t ∂μ, x t = θ t • v := h₁.choose_spec _
  have hy : ∀ᵐ t ∂μ, y t = deriv θ t • value M.Ω v := h₂.choose_spec _
  have hz := represented_fields (M := M) hp
  have ht := test_component (M := M) (v := v) (w := w) (x := x) (y := y) hv hd hθ hx hy
  have h₃ := first_integral (M := M) (C := C) (φ := φ) (u := u) (σ := σ) (ψ := ψ)
    (r := r) (p := p) (w := w) (b := b) (θ := θ) hz.1 ht.2.2 ht.1 (hW x hx).1 hz.2
      (hW x hx).2 ha hb hj hf
  have hi : residual (value M.Ω) k p₁ g v θ =
      ⟪val₀ p₁, y⟫ + ⟪g, x⟫ - k * ⟪val₀ p₁, val₀ x⟫ :=
    (tensor_identity (value M.Ω) k p₁ g θ v x y hx hy).symm
  apply h₃.replace (fun _ => rfl)
  refine Eq.trans ?_ hi.symm
  exact (add_sub_cancel_right _ _).symm.trans (congrArg₂ (· - ·)
    ((add_assoc _ _ _).trans (congrArg (fun a : ℝ => ⟪val₀ p₁, y⟫ + a) (he x).symm)) rfl)

set_option maxHeartbeats 1000000 in
-- Compare the spatial L² value and gradient paths in the tensor identity.
private lemma second_residual {p₂ g : Z} {k : ℝ} {v : V} {a₀ f₀ : S}
    (hr : Represents M.Ω M.T p₂ r Dr)
    (ha : Matches μ ν a₀ (fun t x => M.P (φ t x) * (p t x - r t x)))
    (hf : Matches μ ν f₀ (fun t x => C.βQ * (σ t x - C.σQ t x)))
    (he : ∀ x, ⟪g, x⟫ = ⟪grad₀ p₂, grad₀ x⟫ - ⟪a₀, val₀ x⟫ - ⟪f₀, val₀ x⟫ +
      k * ⟪val₀ p₂, val₀ x⟫)
    (hv : (value M.Ω v : X → ℝ) =ᵐ[ν] w) (hd : (slope M.Ω v : X → X) =ᵐ[ν] gradient w)
    (hθ : IsTimeTest M.T θ) :
    Integrates Q (secondTerm M C φ σ p r Dr w θ) (residual (value M.Ω) k p₂ g v θ) := by
  have h₁ := tensor_map («Y» := V) hθ.1.continuous M.T
  have h₂ := tensor_map («Y» := H) (hθ.1.continuous_deriv (by simp)) M.T
  let x := h₁.choose v
  let y := h₂.choose (value M.Ω v)
  have hx : ∀ᵐ t ∂μ, x t = θ t • v := h₁.choose_spec _
  have hy : ∀ᵐ t ∂μ, y t = deriv θ t • value M.Ω v := h₂.choose_spec _
  have hz := represented_fields (M := M) hr
  have ht := test_component (M := M) (v := v) (w := w) (x := x) (y := y) hv hd hθ hx hy
  have h₃ := second_integral (M := M) (C := C) (φ := φ) (σ := σ) (r := r) (p := p)
    (w := w) (θ := θ) hz.1 ht.2.2 ht.1 hz.2 ht.2.1 ha hf
  have hi : residual (value M.Ω) k p₂ g v θ =
      ⟪val₀ p₂, y⟫ + ⟪g, x⟫ - k * ⟪val₀ p₂, val₀ x⟫ :=
    (tensor_identity (value M.Ω) k p₂ g θ v x y hx hy).symm
  apply h₃.replace (fun _ => rfl)
  refine Eq.trans ?_ hi.symm
  exact (add_sub_cancel_right _ _).symm.trans (congrArg₂ (· - ·)
    ((add_assoc _ _ _).trans (congrArg (fun a : ℝ => ⟪val₀ p₂, y⟫ + a) (he x).symm)) rfl)

end Residuals

private def Equations (M : Model N) (C : ControlProblem N) (u φ ψ σ p r : ℝ → X → ℝ)
    (Dp Dr : ℝ → X → X) : Prop :=
  (∀ w : X → ℝ, IsTestFunction w → ∃ b : ℝ → X → X,
    (∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)), IsWeakGradientOn M.Ω (M.adjointWeight (φ t) w) (b t)) ∧
      ∀ θ, IsTimeTest M.T θ →
        Integrates (cylinder M.Ω M.T) (firstTerm M C u φ ψ σ p r Dp b w θ) 0) ∧
  ∀ θ, IsTimeTest M.T θ → ∀ w, IsTestFunction w →
    Integrates (cylinder M.Ω M.T) (secondTerm M C φ σ p r Dr w θ) 0

private def Interior (M : Model N) (k : ℝ)
    (z g : Lp (WithLp 2 (energySpace M.Ω × energySpace M.Ω)) 2
      (volume.restrict (Ioo 0 M.T))) : Prop :=
  ∀ v θ, IsTimeTest M.T θ → residual (both (value M.Ω)) k z g v θ = 0

private lemma change_witness [IsFiniteMeasure (volume.restrict M.Ω)]
    (ho : IsOpen M.Ω) {b' : ℝ → X → X}
    (hw : ∀ᵐ t ∂μ, IsWeakGradientOn M.Ω (M.adjointWeight (φ t) w) (b t))
    (hw' : ∀ᵐ t ∂μ, IsWeakGradientOn M.Ω (M.adjointWeight (φ t) w) (b' t))
    {c : ℝ} (hi : Integrates Q (firstTerm M C u φ ψ σ p r Dp b w θ) c)
    (hj : Integrates Q (firstTerm M C u φ ψ σ p r Dp b' w θ) 0) : c = 0 := by
  refine hi.2.symm.trans ((slice_integral_eq (σ := μ) («ν» := ν) hi.1 hj.1 ?_).trans hj.2)
  filter_upwards [hw, hw'] with t ht ht'
  filter_upwards [weak_unique ho ht ht' EventuallyEq.rfl] with x hx
  simp only [firstTerm, hx]

section DenseTests

variable {T : ℝ} {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "L" => WithLp 2 (A × A)

private lemma pair_vanish (i : A →L[ℝ] B) (k : ℝ) (z g : Lp L 2 τ) {s : Set A} (hs : Dense s) :
    (∀ v θ, IsTimeTest T θ → residual (both i) k z g v θ = 0) ↔
    (∀ v ∈ s, ∀ θ, IsTimeTest T θ → residual i k ((WithLp.fstL 2 ℝ A A).compLp z)
      ((WithLp.fstL 2 ℝ A A).compLp g) v θ = 0) ∧
    (∀ v ∈ s, ∀ θ, IsTimeTest T θ → residual i k ((WithLp.sndL 2 ℝ A A).compLp z)
      ((WithLp.sndL 2 ℝ A A).compLp g) v θ = 0) := by
  let l := (WithLp.fstL 2 ℝ A A).compLp (p := 2) («μ» := τ)
  let r := (WithLp.sndL 2 ℝ A A).compLp (p := 2) («μ» := τ)
  constructor
  · intro h
    constructor
    · intro v _ θ hθ
      have ht := (residual_pair i k z g (leftIn A v) θ hθ).symm.trans (h _ θ hθ)
      change residual i k (l z) (l g) v θ + residual i k (r z) (r g) 0 θ = 0 at ht
      rw [residual_zero, add_zero] at ht
      exact ht
    · intro v _ θ hθ
      have ht := (residual_pair i k z g (rightIn A v) θ hθ).symm.trans (h _ θ hθ)
      change residual i k (l z) (l g) 0 θ + residual i k (r z) (r g) v θ = 0 at ht
      rw [residual_zero, zero_add] at ht
      exact ht
  · rintro ⟨hl, hr⟩ v θ hθ
    have h₁ : residual i k (l z) (l g) v.fst θ = 0 := extend_tests i k _ _ hs hl _ θ hθ
    have h₂ : residual i k (r z) (r g) v.snd θ = 0 := extend_tests i k _ _ hs hr _ θ hθ
    exact (residual_pair i k z g v θ hθ).trans ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _))

end DenseTests

private def SmoothRep (M : Model N) (v : energySpace M.Ω) (w : X → ℝ) : Prop :=
  IsTestFunction w ∧ (value M.Ω v : X → ℝ) =ᵐ[volume.restrict M.Ω] w ∧
    (slope M.Ω v : X → X) =ᵐ[volume.restrict M.Ω] gradient w

set_option maxHeartbeats 1700000 in
-- The two projections of a graph path enter the distributional identity.
private lemma test_reduction [IsFiniteMeasure (volume.restrict M.Ω)]
    {ρ : X → ℝ} (hΩ : IsC2Domain M.Ω ρ) {k : ℝ} {z g : E}
    (h₁ : ∀ v w, SmoothRep M v w → ∃ b : ℝ → X → X,
      (∀ᵐ t ∂μ, IsWeakGradientOn M.Ω (M.adjointWeight (φ t) w) (b t)) ∧
        ∀ θ, IsTimeTest M.T θ → Integrates Q (firstTerm M C u φ ψ σ p r Dp b w θ)
          (residual (value M.Ω) k (fst₀ z) (fst₀ g) v θ))
    (h₂ : ∀ v w, SmoothRep M v w → ∀ θ, IsTimeTest M.T θ →
      Integrates Q (secondTerm M C φ σ p r Dr w θ)
        (residual (value M.Ω) k (snd₀ z) (snd₀ g) v θ)) :
    Equations M C u φ ψ σ p r Dp Dr ↔ Interior M k z g := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  let s := {v : V | ∃ w, SmoothRep M v w}
  have hs : Dense s := by
    intro v
    rw [Metric.mem_closure_iff]
    intro ε he
    have h := smooth_dense hΩ v ε he
    have hq := h.choose_spec.choose_spec
    refine ⟨h.choose_spec.choose, ⟨h.choose, hq.1, hq.2.1, hq.2.2.1⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hq.2.2.2
  have hx := pair_vanish (value M.Ω) k z g hs
  refine Iff.trans ?_ hx.symm
  constructor
  · intro h
    constructor
    · intro v hv θ hθ
      have hw := (show ∃ w, SmoothRep M v w from hv).choose_spec
      have h₃ := (h₁ v _ hw).choose_spec
      have h₄ := (h.1 _ hw.1).choose_spec
      exact change_witness (M := M) (C := C) (w := (show ∃ w, SmoothRep M v w from hv).choose)
        (u := u) (φ := φ) (ψ := ψ) (σ := σ) (p := p) (r := r) (Dp := Dp) (θ := θ)
        ho h₃.1 h₄.1 (h₃.2 θ hθ) (h₄.2 θ hθ)
    · intro v hv θ hθ
      have hw := (show ∃ w, SmoothRep M v w from hv).choose_spec
      exact (h₂ v _ hw θ hθ).2.symm.trans (h.2 θ hθ _ hw.1).2
  · intro h
    constructor
    · intro w hw
      have hv := test_energy_exists (Ω := M.Ω) hw
      have hrep : SmoothRep M hv.choose w := ⟨hw, hv.choose_spec⟩
      have hh := h₁ _ _ hrep
      refine ⟨hh.choose, hh.choose_spec.1, fun θ hθ => ?_⟩
      exact (hh.choose_spec.2 θ hθ).replace (fun _ => rfl) (h.1 _ ⟨w, hrep⟩ θ hθ)
    · intro θ hθ w hw
      have hv := test_energy_exists (Ω := M.Ω) hw
      have hrep : SmoothRep M hv.choose w := ⟨hw, hv.choose_spec⟩
      exact (h₂ _ _ hrep θ hθ).replace (fun _ => rfl) (h.2 _ ⟨w, hrep⟩ θ hθ)

private def Multiplies (M : Model N) (P : Lp (Lp ℝ 2 (volume.restrict M.Ω)) 2
    (volume.restrict (Ioo 0 M.T)) →L[ℝ] Lp (Lp ℝ 2 (volume.restrict M.Ω)) 2
    (volume.restrict (Ioo 0 M.T))) (a : ℝ → X → ℝ) : Prop :=
  MemLp (uncurry a) ⊤ (cylinder M.Ω M.T) ∧
    ∀ z, ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)), (P z t : X → ℝ) =ᵐ[volume.restrict M.Ω]
      fun x => a t x * z t x

section Pivot

variable {T : ℝ} {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "AA" => WithLp 2 (A × A)
local notation "BB" => WithLp 2 (B × B)

private lemma pair_lift (i : A →L[ℝ] B) (a b : Lp A 2 τ) (p r : ℝ → B)
    (hp : ContinuousOn p (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (ha : ∀ᵐ t ∂τ, p t = i (a t)) (hb : ∀ᵐ t ∂τ, r t = i (b t)) :
    ∃ (z : Lp AA 2 τ) (q : ℝ → BB), (WithLp.fstL 2 ℝ A A).compLp z = a ∧
      (WithLp.sndL 2 ℝ A A).compLp z = b ∧ ContinuousOn q (Icc 0 T) ∧
      (∀ᵐ t ∂τ, q t = both i (z t)) ∧ q T = WithLp.toLp 2 (p T, r T) := by
  let l := (leftIn A).compLp a
  let s := (rightIn A).compLp b
  let z := l + s
  let q (t : ℝ) := WithLp.toLp 2 (p t, r t)
  have hl := pair_coordinates a
  have hs := pair_coordinates b
  refine ⟨z, q, ?_, ?_, (WithLp.prod_continuous_toLp 2 B B).comp_continuousOn (hp.prodMk hr),
    ?_, rfl⟩
  · let F := (WithLp.fstL 2 ℝ A A).compLpL 2 τ
    have h₁ : F l = a := hl.1
    have h₂ : F s = 0 := hs.2.2.1
    change F (l + s) = a
    rw [map_add, h₁, h₂, add_zero]
  · let F := (WithLp.sndL 2 ℝ A A).compLpL 2 τ
    have h₁ : F l = 0 := hl.2.1
    have h₂ : F s = b := hs.2.2.2
    change F (l + s) = b
    rw [map_add, h₁, h₂, zero_add]
  · filter_upwards [ha, hb, Lp.coeFn_add l s, (leftIn A).coeFn_compLp a,
      (rightIn A).coeFn_compLp b] with t h₁ h₂ h₃ h₄ h₅
    change WithLp.toLp 2 (p t, r t) = both i ((l + s) t)
    rw [h₁, h₂, h₃, Pi.add_apply, show l t = _ from h₄, show s t = _ from h₅]
    change WithLp.toLp 2 (i (a t), i (b t)) = WithLp.toLp 2 (i (a t + 0), i (0 + b t))
    rw [add_zero, zero_add]

private lemma pair_read (i : A →L[ℝ] B) {z : Lp AA 2 τ} {q : ℝ → BB}
    (hp : ContinuousOn q (Icc 0 T)) (he : ∀ᵐ t ∂τ, q t = both i (z t)) :
    ContinuousOn (fun t => (q t).fst) (Icc 0 T) ∧ ContinuousOn (fun t => (q t).snd) (Icc 0 T) ∧
      (∀ᵐ t ∂τ, (q t).fst = i ((WithLp.fstL 2 ℝ A A).compLp z t)) ∧
      (∀ᵐ t ∂τ, (q t).snd = i ((WithLp.sndL 2 ℝ A A).compLp z t)) := by
  refine ⟨(WithLp.fstL 2 ℝ B B).continuous.comp_continuousOn hp,
    (WithLp.sndL 2 ℝ B B).continuous.comp_continuousOn hp, ?_, ?_⟩
  · filter_upwards [he, (WithLp.fstL 2 ℝ A A).coeFn_compLp z] with t ht hz
    rw [ht, hz]
    rfl
  · filter_upwards [he, (WithLp.sndL 2 ℝ A A).coeFn_compLp z] with t ht hz
    rw [ht, hz]
    rfl

end Pivot

local notation "i₀" => both (value M.Ω)
local notation "Hfst" => WithLp.fstL 2 ℝ H H
local notation "Hsnd" => WithLp.sndL 2 ℝ H H

private def AtEnd (M : Model N) (C : ControlProblem N) (φ σ : ℝ → X → ℝ)
    (h : WithLp 2 (Lp ℝ 2 (volume.restrict M.Ω) × Lp ℝ 2 (volume.restrict M.Ω))) : Prop :=
  (h.fst : X → ℝ) =ᵐ[volume.restrict M.Ω] (fun x => C.αΩ * (φ M.T x - C.φΩ x)) ∧
  (h.snd : X → ℝ) =ᵐ[volume.restrict M.Ω] (fun x => C.βΩ * (σ M.T x - C.σΩ x))

private lemma right_hand_side [IsFiniteMeasure (volume.restrict M.Ω)]
    (hT : 0 < M.T) (hc : C.C2 M) {Φ σf : SpaceTimeField N}
    (hφ : IsStrongClass M.Ω M.T 6 Φ) (hσ : IsStrongClass M.Ω M.T 6 σf) :
    ∃ (h : I) (f₁ f₂ : S), AtEnd M C Φ.val σf.val h ∧
      Matches μ ν f₁ (fun t x => C.αQ * (Φ.val t x - C.φQ t x)) ∧
      Matches μ ν f₂ (fun t x => C.βQ * (σf.val t x - C.σQ t x)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : IsFiniteMeasure Q := by unfold cylinder; infer_instance
  have h₁ : MemLp (Φ.val M.T) 2 ν :=
    (hφ.2.2.2.2.2.2.1 _ (right_mem_Icc.mpr hT.le)).1.mono_exponent (by norm_num)
  have h₂ : MemLp (σf.val M.T) 2 ν :=
    (hσ.2.2.2.2.2.2.1 _ (right_mem_Icc.mpr hT.le)).1.mono_exponent (by norm_num)
  have h₃ : MemLp (fun x => C.αΩ * (Φ.val M.T x - C.φΩ x)) 2 ν :=
    (h₁.sub hc.1).const_mul C.αΩ
  have h₄ : MemLp (fun x => C.βΩ * (σf.val M.T x - C.σΩ x)) 2 ν :=
    (h₂.sub hc.2.1).const_mul C.βΩ
  have hf : MemLp (fun z : ℝ × X => C.αQ * (Φ.val z.1 z.2 - C.φQ z.1 z.2)) 2 ((μ).prod ν) :=
    ((hφ.2.1.mono_exponent (by norm_num : (2 : ENNReal) ≤ 6)).sub hc.2.2.1).const_mul C.αQ
  have hg : MemLp (fun z : ℝ × X => C.βQ * (σf.val z.1 z.2 - C.σQ z.1 z.2)) 2 ((μ).prod ν) :=
    ((hσ.2.1.mono_exponent (by norm_num : (2 : ENNReal) ≤ 6)).sub hc.2.2.2).const_mul C.βQ
  have hl := slice_path hf
  have hr := slice_path hg
  exact ⟨WithLp.toLp 2 (h₃.toLp _, h₄.toLp _), hl.choose, hr.choose,
    ⟨h₃.coeFn_toLp, h₄.coeFn_toLp⟩, ⟨hf, hl.choose_spec⟩, hg, hr.choose_spec⟩

private lemma paired_source {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (l r : A →L[ℝ] B) (f₁ f₂ : B) : ∃ f : A, ∀ x, ⟪f, x⟫ = ⟪f₁, l x⟫ + ⟪f₂, r x⟫ := by
  refine ⟨l.adjoint f₁ + r.adjoint f₂, fun x => ?_⟩
  rw [inner_add_left, l.adjoint_inner_left, r.adjoint_inner_left]

set_option maxHeartbeats 1100000 in
-- The source acts on each component through the two nested projections.
private lemma source_path (f₁ f₂ : S) : ∃ f : E, ∀ x, ⟪f, x⟫ =
    ⟪f₁, val₀ (fst₀ x)⟫ + ⟪f₂, val₀ (snd₀ x)⟫ := by
  let l : E →L[ℝ] S := (val₀).comp fst₀
  let r : E →L[ℝ] S := (val₀).comp snd₀
  exact paired_source (A := E) (B := S) l r f₁ f₂

private lemma full_solution_iff :
    C.IsAdjointSolution M u φ ψ σ p r Dp Dr ↔ IsWeakClass M.Ω M.T p Dp ∧
      IsWeakClass M.Ω M.T r Dr ∧ Equations M C u φ ψ σ p r Dp Dr ∧
      p M.T =ᵐ[ν] (fun x => C.αΩ * (φ M.T x - C.φΩ x)) ∧
      r M.T =ᵐ[ν] (fun x => C.βΩ * (σ M.T x - C.σΩ x)) := by
  constructor
  · rintro ⟨hp, hr, hl, hq, h₁, h₂⟩
    exact ⟨hp, hr, ⟨hl, hq⟩, h₁, h₂⟩
  · rintro ⟨hp, hr, ⟨hl, hq⟩, h₁, h₂⟩
    exact ⟨hp, hr, hl, hq, h₁, h₂⟩

section Correspondence

variable [IsFiniteMeasure (volume.restrict M.Ω)]

set_option maxHeartbeats 1800000 in
-- The two weak-class paths live in separate copies of the energy graph.
private lemma candidate_path {h : I} (hT : 0 < M.T) (hh : AtEnd M C φ σ h)
    (hs : C.IsAdjointSolution M u φ ψ σ p r Dp Dr) :
    ∃ (z : E) (q : ℝ → I), ContinuousOn q (Icc 0 M.T) ∧
      (∀ᵐ t ∂μ, q t = i₀ (z t)) ∧ q M.T = h ∧
      Represents M.Ω M.T (fst₀ z) p Dp ∧ Represents M.Ω M.T (snd₀ z) r Dr ∧
      Equations M C u φ ψ σ p r Dp Dr := by
  have ha := full_solution_iff.mp hs
  have hl := weak_path ha.1
  have hr := weak_path ha.2.1
  let a := hl.choose
  let b := hr.choose
  let l := hl.choose_spec.choose
  let r₁ := hr.choose_spec.choose
  have h₁ := hl.choose_spec.choose_spec
  have h₂ := hr.choose_spec.choose_spec
  have hj := pair_lift (value M.Ω) a b l r₁ h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
  let z := hj.choose
  let q := hj.choose_spec.choose
  have ht := hj.choose_spec.choose_spec
  have hleft : fst₀ z = a := ht.1
  have hright : snd₀ z = b := ht.2.1
  refine ⟨z, q, ht.2.2.1, ht.2.2.2.1, ?_, ?_, ?_, ha.2.2.1⟩
  · have he : l M.T = h.fst := Lp.ext (((h₁.2.2.2 _ (right_mem_Icc.mpr hT.le)).trans
      ha.2.2.2.1).trans hh.1.symm)
    have hf : r₁ M.T = h.snd := Lp.ext (((h₂.2.2.2 _ (right_mem_Icc.mpr hT.le)).trans
      ha.2.2.2.2).trans hh.2.symm)
    exact ht.2.2.2.2.trans (congrArg (WithLp.toLp 2) (Prod.ext he hf))
  · exact hleft.symm ▸ h₁.1
  · exact hright.symm ▸ h₂.1

set_option maxHeartbeats 2200000 in
-- Both pivot projections and both weak-class conclusions require nested path instances.
private lemma weak_representative {z : E} {q : ℝ → I} {g : E} {k : ℝ}
    (hq : ContinuousOn q (Icc 0 M.T)) (he : ∀ᵐ t ∂μ, q t = i₀ (z t))
    (hd : ∀ x y, ForwardTest i₀ M.T x y 0 → ⟪(i₀).compLp z, y⟫ + ⟪g, x⟫ -
      k * ⟪(i₀).compLp z, (i₀).compLp x⟫ = 0) :
    ∃ (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X),
      Represents M.Ω M.T (fst₀ z) p Dp ∧ Represents M.Ω M.T (snd₀ z) r Dr ∧
      IsWeakClass M.Ω M.T p Dp ∧ IsWeakClass M.Ω M.T r Dr ∧
      (∀ t, ((q t).fst : X → ℝ) =ᵐ[ν] p t) ∧ ∀ t, ((q t).snd : X → ℝ) =ᵐ[ν] r t := by
  have hh := pair_read (value M.Ω) (z := z) (q := q) hq he
  have hl := represent_energy (fst₀ z) (fun t => (q t).fst) hh.2.2.1
  have hr := represent_energy (snd₀ z) (fun t => (q t).snd) hh.2.2.2
  let a := hl.choose
  let b := hr.choose
  have h₁ := hl.choose_spec.choose_spec
  have h₂ := hr.choose_spec.choose_spec
  let y := (i₀).compLp z
  have hC := component_estimates (value M.Ω) y g k hd
  let C := hC.choose
  have hpos : 0 ≤ C := hC.choose_spec.1
  have hleft : ∀ᵐ t ∂μ, ((Hfst).compLp y t : X → ℝ) =ᵐ[ν] a t := by
    have h₃ : (Hfst).compLp y = val₀ (fst₀ z) := first_both (value M.Ω) z
    rw [h₃]
    exact (represented_fields (M := M) h₁.1).1.2
  have hright : ∀ᵐ t ∂μ, ((Hsnd).compLp y t : X → ℝ) =ᵐ[ν] b t := by
    have h₃ : (Hsnd).compLp y = val₀ (snd₀ z) := second_both (value M.Ω) z
    rw [h₃]
    exact (represented_fields (M := M) h₂.1).1.2
  have hl' := finite_dual (Ω := M.Ω) (T := M.T) (p := (Hfst).compLp y) (f := a)
    h₁.1.1 hleft hpos (fun x y ht => (hC.choose_spec.2 x y ht).1)
  have hr' := finite_dual (Ω := M.Ω) (T := M.T) (p := (Hsnd).compLp y) (f := b)
    h₂.1.1 hright hpos (fun x y ht => (hC.choose_spec.2 x y ht).2)
  exact ⟨a, b, hl.choose_spec.choose, hr.choose_spec.choose, h₁.1, h₂.1,
    weak_of_path h₁.1 hh.1 (fun t _ => h₁.2 t) hl',
    weak_of_path h₂.1 hh.2.1 (fun t _ => h₂.2 t) hr', h₁.2, h₂.2⟩

private lemma path_unique {z : E} {p' r' : ℝ → X → ℝ} {Dp' Dr' : ℝ → X → X}
    (hp : Represents M.Ω M.T (fst₀ z) p Dp) (hr : Represents M.Ω M.T (snd₀ z) r Dr)
    (hp' : Represents M.Ω M.T (fst₀ z) p' Dp') (hr' : Represents M.Ω M.T (snd₀ z) r' Dr') :
    ∀ᵐ a ∂Q, p a.1 a.2 = p' a.1 a.2 ∧ r a.1 a.2 = r' a.1 a.2 := by
  have he := matches_unique (represented_fields (M := M) hp).1 (represented_fields (M := M) hp').1
  have hf := matches_unique (represented_fields (M := M) hr).1 (represented_fields (M := M) hr').1
  exact he.and hf

end Correspondence

private def WellPosed (M : Model N) (C : ControlProblem N) (u φ ψ σ : ℝ → X → ℝ) : Prop :=
  (∃ (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X),
    C.IsAdjointSolution M u φ ψ σ p r Dp Dr) ∧
  ∀ (p r p' r' : ℝ → X → ℝ) (Dp Dr Dp' Dr' : ℝ → X → X),
    C.IsAdjointSolution M u φ ψ σ p r Dp Dr →
    C.IsAdjointSolution M u φ ψ σ p' r' Dp' Dr' →
    ∀ᵐ a ∂(cylinder M.Ω M.T), p a.1 a.2 = p' a.1 a.2 ∧ r a.1 a.2 = r' a.1 a.2

set_option maxHeartbeats 2200000 in
-- Recover the two weak-class representatives and compare each candidate in the same graph.
private lemma solve_model [IsFiniteMeasure (volume.restrict M.Ω)] (hT : 0 < M.T)
    (ho : IsOpen M.Ω) {h : I} (hh : AtEnd M C φ σ h)
    {A : E →L[ℝ] E} {k c : ℝ} (hc : 0 < c) (hA : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫)
    (hcmt : ∀ a z, A (weigh a z) = weigh a (A z)) (f : E)
    (heq : ∀ (z : E) (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X),
      Represents M.Ω M.T (fst₀ z) p Dp → Represents M.Ω M.T (snd₀ z) r Dr →
      (Equations M C u φ ψ σ p r Dp Dr ↔ Interior M k z (A z - f))) :
    WellPosed M C u φ ψ σ := by
  have hs := remove_shift hT (both (value M.Ω)) (both_injective (value_injective ho))
    (both_dense (value_dense ho)) A hc hA k hcmt f h
  let z := hs.choose
  let q := hs.choose_spec.choose
  have H₁ := hs.choose_spec.choose_spec
  have hd : ∀ x y, ForwardTest i₀ M.T x y 0 →
      ⟪(i₀).compLp z, y⟫ + ⟪A z - f, x⟫ - k * ⟪(i₀).compLp z, (i₀).compLp x⟫ = 0 :=
    fun x y ht => (H₁.2.2.2.1 x y 0 ht).trans (inner_zero_right _)
  constructor
  · have hw := weak_representative (M := M) (z := z) (q := q) (g := A z - f) (k := k)
      H₁.1 H₁.2.1 hd
    let p := hw.choose
    let r := hw.choose_spec.choose
    let Dp := hw.choose_spec.choose_spec.choose
    let Dr := hw.choose_spec.choose_spec.choose_spec.choose
    have H₂ := hw.choose_spec.choose_spec.choose_spec.choose_spec
    have hq : q M.T = h := H₁.2.2.1
    have ht := H₂.2.2.2.2.1 M.T
    have hr := H₂.2.2.2.2.2 M.T
    change ((q M.T).fst : X → ℝ) =ᵐ[ν] p M.T at ht
    change ((q M.T).snd : X → ℝ) =ᵐ[ν] r M.T at hr
    rw [hq] at ht hr
    refine ⟨p, r, Dp, Dr, full_solution_iff.mpr ⟨H₂.2.2.1, H₂.2.2.2.1, ?_,
      ht.symm.trans hh.1, hr.symm.trans hh.2⟩⟩
    exact (heq z p r Dp Dr H₂.1 H₂.2.1).mpr (residual_forward i₀ k z (A z - f) hd)
  have hei (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X)
      (hp : C.IsAdjointSolution M u φ ψ σ p r Dp Dr) :
      Represents M.Ω M.T (fst₀ z) p Dp ∧ Represents M.Ω M.T (snd₀ z) r Dr := by
    have hv := candidate_path hT hh hp
    let z' := hv.choose
    have H₂ := hv.choose_spec.choose_spec
    have h' := (heq z' p r Dp Dr H₂.2.2.2.1 H₂.2.2.2.2.1).mp H₂.2.2.2.2.2
    have hz : z' = z := H₁.2.2.2.2 z' _ H₂.1 H₂.2.1 H₂.2.2.1 h'
    rw [← hz]
    exact ⟨H₂.2.2.2.1, H₂.2.2.2.2.1⟩
  intro p r p' r' Dp Dr Dp' Dr' ha hb
  have h₁ := hei _ _ _ _ ha
  have h₂ := hei _ _ _ _ hb
  exact path_unique (M := M) (z := z) h₁.1 h₁.2 h₂.1 h₂.2

private lemma mult_exists [IsFiniteMeasure (volume.restrict M.Ω)]
    {a : ℝ → X → ℝ} (ha : MemLp (uncurry a) ⊤ Q) : ∃ P, Multiplies M P a := by
  have h := scalar_multiplier (Ω := M.Ω) (T := M.T) (a := a) ha
  exact ⟨h.choose, ha, h.choose_spec⟩

set_option maxHeartbeats 900000 in
-- The two source adjoints must be specialized to the projected energy paths.
private lemma instantiate_form [IsFiniteMeasure (volume.restrict M.Ω)]
    {ρ : X → ℝ} {Φ : SpaceTimeField N} {D : X → X}
    (hT : 0 < M.T) (hΩ : IsC2Domain M.Ω ρ) (hJ : IsWeakGradientOn univ M.J D)
    (hF : M.B2) (hΦ : IsStrongClass M.Ω M.T 6 Φ)
    {W : S →L[ℝ] S} {DW : Z →L[ℝ] R} (hW : IsWeightPair (M := M) D Φ W DW)
    {P B J : S →L[ℝ] S} (hP : Multiplies M P (fun t x => M.P (Φ.val t x)))
    (hB : Multiplies M B (fun t x => deriv M.P (Φ.val t x) * (σ t x - ψ t x)))
    (hj : Multiplies M J (fun t x => deriv M.h (Φ.val t x) * u t x))
    {h : I} {f₁ f₂ : S} (hh : AtEnd M C Φ.val σ h)
    (hf₁ : Matches μ ν f₁ (fun t x => C.αQ * (Φ.val t x - C.φQ t x)))
    (hf₂ : Matches μ ν f₂ (fun t x => C.βQ * (σ t x - C.σQ t x))) :
    WellPosed M C u Φ.val ψ σ := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  have hs := shifted_form (M := M) hW P B J
  let A := hs.choose
  let k := hs.choose_spec.choose
  have hk := hs.choose_spec.choose_spec.choose_spec
  have ha : ∀ z x, ⟪A z, x⟫ = shiftedPairing (M := M) W DW P B J k z x := hk.2.2
  have hcmt := commute_shift (M := M) (P := P) (B := B) (J := J)
    (a := fun t x => M.P (Φ.val t x))
    (b := fun t x => deriv M.P (Φ.val t x) * (σ t x - ψ t x))
    (j := fun t x => deriv M.h (Φ.val t x) * u t x) hW hP.2 hB.2 hj.2 ha
  have hsrc := source_path (M := M) f₁ f₂
  let f := hsrc.choose
  refine solve_model (M := M) (C := C) (φ := Φ.val) (ψ := ψ) (σ := σ) (u := u)
    (A := A) (k := k) hT ho hh hk.1 hk.2.1 hcmt f ?_
  intro z p r Dp Dr hp hr
  let g := A z - f
  have h (x : E) : ⟪g, x⟫ = shiftedPairing (M := M) W DW P B J k z x -
      (⟪f₁, val₀ (fst₀ x)⟫ + ⟪f₂, val₀ (snd₀ x)⟫) :=
    (inner_sub_left (𝕜 := ℝ) (A z) f x).trans
      (congrArg₂ (· - ·) (ha z x) (hsrc.choose_spec x))
  have hp' := (represented_fields (M := M) hp).1
  have hr' := (represented_fields (M := M) hr).1
  have hi := hp'.sub hr'
  have h₁ := hi.mul hP.1 hP.2
  have h₂ := hi.mul hB.1 hB.2
  have h₃ := hp'.mul hj.1 hj.2
  have he := pair_formulas (M := M) (W := W) (DW := DW) (P := P) (B := B) (J := J)
    (z := z) (g := g) (k := k) (f₁ := f₁) (f₂ := f₂) h
  refine test_reduction (M := M) (C := C) (φ := Φ.val) (ψ := ψ) (σ := σ) (u := u)
    (z := z) (g := g) (k := k) hΩ ?_ ?_
  · intro v w hw
    have ht := weight_test_data hΩ hJ hF hΦ hw.1
    have hrep := test_representatives (M := M) (v := v) (w := w) hW hw.2.1 hw.2.2 ht.1
    let b := hrep.choose
    refine ⟨b, ?_, fun θ hθ => ?_⟩
    · filter_upwards [ht.2, hrep.choose_spec.1] with t ht' hb
      exact weak_congr ht' EventuallyEq.rfl hb.symm
    · exact first_residual (M := M) (C := C) (φ := Φ.val) (ψ := ψ) (σ := σ) (u := u)
        (r := r) (p₁ := fst₀ z) (g := fst₀ g) (k := k) (W := W) (DW := DW) (v := v)
        (w := w) (b := b) hp h₁ h₂ h₃ hf₁ he.1 hw.2.1 hw.2.2 hθ (hrep.choose_spec.2 θ hθ)
  · intro v w hw θ hθ
    exact second_residual (M := M) (C := C) (φ := Φ.val) (σ := σ) (p := p)
      (p₂ := snd₀ z) (g := snd₀ g) (k := k) (v := v) (w := w)
      hr h₁ hf₂ he.2 hw.2.1 hw.2.2 hθ

private lemma adjoint_of_strong [IsFiniteMeasure (volume.restrict M.Ω)]
    {ρ : X → ℝ} (hT : 0 < M.T) (hΩ : IsC2Domain M.Ω ρ)
    (hN : N ≤ 3) (h₂ : M.A2) (h₃ : M.A3) (hF : M.B2) (h₄ : M.C4) (hc : C.C2 M)
    (hu : MemLp (uncurry u) ⊤ Q) {Φ Ψ σf : SpaceTimeField N}
    (hΦ : IsStrongClass M.Ω M.T 6 Φ) (hΨ : IsStrongClass M.Ω M.T 6 Ψ)
    (hσ : IsStrongClass M.Ω M.T 6 σf) : WellPosed M C u Φ.val Ψ.val σf.val := by
  have hw := weight_operators hΩ hN h₂ h₃ hF hΦ
  have hw' := hw.choose_spec.2.choose_spec.choose_spec
  have hr := reaction_bounds hΩ.2.1 h₄ hu hΦ hΨ hσ
  have hP := mult_exists (M := M) (a := fun t x => M.P (Φ.val t x)) hr.1
  have hB := mult_exists (M := M)
    (a := fun t x => deriv M.P (Φ.val t x) * (σf.val t x - Ψ.val t x)) hr.2.1
  have hJ := mult_exists (M := M) (a := fun t x => deriv M.h (Φ.val t x) * u t x) hr.2.2
  have hd := right_hand_side (M := M) (C := C) hT hc hΦ hσ
  have hd' := hd.choose_spec.choose_spec.choose_spec
  exact instantiate_form (M := M) (C := C) (Φ := Φ) (ψ := Ψ.val) (σ := σf.val) (u := u)
    hT hΩ hw.choose_spec.1 hF hΦ hw' hP.choose_spec hB.choose_spec hJ.choose_spec
    hd'.1 hd'.2.1 hd'.2.2

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted

open Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)
variable {N : ℕ}

-- `adjoint_of_strong` uses the three regularity bounds in `hS`, the target data `hC2`
-- and the essential bound from `hub`. It does not use `hB1`, `hχ`, `hC1`, `hC3`, `hC5`
-- or `hvb`, which are retained in the statement of the control problem.
/-- **Well-posedness of the adjoint system** (Fornoni, Theorem 5.7). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1–C4, C5 (compatible `H²` initial data with fields), and let
`(ū, v̄) ∈ 𝒰_ad × 𝒱_ad` with strong solution `(φ̄, μ̄, σ̄)`. Then the backward adjoint system
(`ControlProblem.IsAdjointSolution`) has a weak solution `(p, r)`, and any two weak solutions
agree a.e. on `Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 5.7. -/
public theorem exists_unique_adjoint (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hχ : M.χ = 0)
    (C : ControlProblem N) (hC1 : C.C1) (hC2 : C.C2 M) (hC3 : C.C3 M) (hC4 : M.C4)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hC5 : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀) {ub vb : ℝ → (ℝ^N) → ℝ}
    (hub : ub ∈ C.Uad M) (hvb : vb ∈ C.Vad M) {φb μb σb : SpaceTimeField N}
    (hS : M.IsStrongSolution ub vb φ₀ σ₀ φb μb σb) :
    (∃ (p r : ℝ → (ℝ^N) → ℝ) (Dp Dr : ℝ → (ℝ^N) → ℝ^N),
      C.IsAdjointSolution M ub φb.val μb.val σb.val p r Dp Dr) ∧
    ∀ (p r p' r' : ℝ → (ℝ^N) → ℝ) (Dp Dr Dp' Dr' : ℝ → (ℝ^N) → ℝ^N),
      C.IsAdjointSolution M ub φb.val μb.val σb.val p r Dp Dr →
      C.IsAdjointSolution M ub φb.val μb.val σb.val p' r' Dp' Dr' →
      ∀ᵐ z ∂(cylinder M.Ω M.T), p z.1 z.2 = p' z.1 z.2 ∧ r z.1 z.2 = r' z.1 z.2 := by
  have : IsFiniteMeasure (volume.restrict M.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  exact adjoint_of_strong (M := M) (C := C) (u := ub) (Φ := φb) (Ψ := μb) (σf := σb)
    hT hΩ (by omega) hM.2.1 hM.2.2.1 hB2 hC4 hC2 hub.1 hS.2.1 hS.2.2.1 hS.2.2.2

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
