/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Carathéodory solutions of linear systems

The state space is a real Banach space. The state and input operators are bounded and constant,
and the input is Bochner integrable on the compact time interval. Solutions are absolutely
continuous and satisfy the differential equation almost everywhere. They are characterized by
an integral equation, exist by variation of constants, and obey a uniform continuous-dependence
estimate in the initial state and the input's `L¹` distance.

## Reference

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Appendix C.4, p. 488, (C.25)–(C.26) and Exercise C.4.1(e),
for the finite-dimensional variation-of-parameters formula and its constant-matrix propagator.
The quantitative stability bound below follows from integral Grönwall.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.Caratheodory

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A Carathéodory solution on `[a, b]` is absolutely continuous, has the given left initial
value, and satisfies `x' = A x + B u` almost everywhere on the interval. Functions are represented
on `ℝ`; only their values on the interval matter. -/
def IsSolution (A : E →L[ℝ] E) (B : U →L[ℝ] E) (a b : ℝ)
    (u : ℝ → U) (x₀ : E) (x : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x a b ∧ x a = x₀ ∧
    ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt x (A (x t) + B (u t)) t

variable {a b : ℝ} {A : E →L[ℝ] E} {B : U →L[ℝ] E}
  {u v : ℝ → U} {x y : ℝ → E} {x₀ y₀ : E}

omit [NormedSpace ℝ E] in
private theorem subinterval {f : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) : IntervalIntegrable f volume a t :=
  hf.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ⟨le_rfl, hab⟩ ht)

private theorem intervalIntegrable_map (L : U →L[ℝ] E) {f : ℝ → U}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private theorem ac_primitive {f : ℝ → E} {c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in c..t, f s) a b := by
  have hsub {t : ℝ} (ht : t ∈ uIcc a b) : IntervalIntegrable f volume c t :=
    hf.mono_set (uIcc_subset_Icc hc ht)
  have hnsub {t : ℝ} (ht : t ∈ uIcc a b) :
      IntervalIntegrable (fun s ↦ ‖f s‖) volume c t := (hsub ht).norm
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun Q hQ hlen ↦ lt_of_le_of_lt (Finset.sum_le_sum ?_) (h Q hQ hlen)⟩
  intro i hi
  obtain ⟨hs, ht⟩ := hQ.1 i hi
  let s := (Q.2 i).1
  let t := (Q.2 i).2
  calc
    dist (∫ r in c..s, f r) (∫ r in c..t, f r) = ‖∫ r in t..s, f r‖ := by
      rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hsub hs) (hsub ht)]
    _ ≤ |∫ r in t..s, ‖f r‖| := intervalIntegral.norm_integral_le_abs_integral_norm
    _ = dist (∫ r in c..s, ‖f r‖) (∫ r in c..t, ‖f r‖) := by
      rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left (hnsub hs) (hnsub ht)]

omit [NormedSpace ℝ E] in
private theorem ac_const_add {f : ℝ → E} (z : E) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ z + f t) a b := by
  have hz : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ z) a b :=
    (LipschitzWith.const (α := ℝ) z).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hz.add hf

private theorem ae_hasDerivAt_congr_Icc {f g d : ℝ → E} (hfg : EqOn f g (Icc a b))
    (hf : ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt f (d t) t) :
    ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt g (d t) t := by
  filter_upwards [hf, volume.ae_ne a, volume.ae_ne b] with t ht hta htb hI
  refine (ht hI).congr_of_eventuallyEq ?_
  have h : Ioo a b ∈ 𝓝 t :=
    Ioo_mem_nhds (lt_of_le_of_ne hI.1 hta.symm) (lt_of_le_of_ne hI.2 htb)
  filter_upwards [h] with s hs
  exact (hfg (mem_Icc_of_Ioo hs)).symm

variable [CompleteSpace E]

/-- The differential and integral formulations are equivalent. The integral formulation
includes integrability of its right-hand side: the totalized Bochner integral by itself does
not assert that its integrand is integrable. -/
theorem isSolution_iff_integral (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    IsSolution A B a b u x₀ x ↔
      IntervalIntegrable (fun s ↦ A (x s) + B (u s)) volume a b ∧
        ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, A (x s) + B (u s) := by
  let f := fun s ↦ A (x s) + B (u s)
  let p := fun t ↦ ∫ s in a..t, f s
  have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
  constructor
  · intro hx
    have hf : IntervalIntegrable f volume a b :=
      (A.continuous.comp_continuousOn hx.1.continuousOn).intervalIntegrable.add
        (intervalIntegrable_map B ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu))
    have hzero : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt (x - p) 0 t := by
      filter_upwards [hx.2.2, hf.ae_hasDerivAt_integral] with t ht hp hI
      have hd : HasDerivAt (fun s ↦ x s - p s) (f t - f t) t :=
        (ht (by rwa [uIcc_of_le hab] at hI)).sub (hp hI a ha)
      change HasDerivAt (fun s ↦ x s - p s) 0 t
      simpa only [sub_self] using hd
    obtain ⟨c, hc⟩ := (hx.1.sub (ac_primitive hf ha)).const_of_ae_hasDerivAt_zero hzero
    refine ⟨hf, fun t ht ↦ ?_⟩
    have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hsub : x t - p t = x₀ := by
      have h := (hc t ht').trans (hc a ha).symm
      simpa only [Pi.sub_apply, p, intervalIntegral.integral_same, sub_zero, hx.2.1] using h
    calc
      x t = (x t - p t) + p t := (sub_add_cancel _ _).symm
      _ = x₀ + p t := by rw [hsub]
  · rintro ⟨hf, heq⟩
    have hp : AbsolutelyContinuousOnInterval (fun t ↦ x₀ + p t) a b :=
      ac_const_add x₀ (ac_primitive hf ha)
    have he : EqOn (fun t ↦ x₀ + p t) x (Icc a b) := by
      intro t ht
      exact (heq t ht).symm
    refine ⟨hp.congr (uIcc_of_le hab ▸ he), ?_, ae_hasDerivAt_congr_Icc he ?_⟩
    · simpa using heq a ⟨le_rfl, hab⟩
    · filter_upwards [hf.ae_hasDerivAt_integral] with t ht hI
      exact (ht (by rwa [uIcc_of_le hab]) a ha).const_add x₀

/-- The exponential variation-of-constants formula, using the Bochner interval integral. -/
noncomputable def variationOfConstants (A : E →L[ℝ] E) (B : U →L[ℝ] E)
    (a : ℝ) (u : ℝ → U) (x₀ : E) (t : ℝ) : E :=
  (NormedSpace.exp ((t - a) • A)) x₀ +
    ∫ s in a..t, (NormedSpace.exp ((t - s) • A)) (B (u s))

private theorem exp_smul_add (A : E →L[ℝ] E) (r s : ℝ) :
    NormedSpace.exp ((r + s) • A) =
      NormedSpace.exp (r • A) * NormedSpace.exp (s • A) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left r).smul_right s)

private theorem hasDerivAt_propagator (A : E →L[ℝ] E) (a t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((s - a) • A))
      (A * NormedSpace.exp ((t - a) • A)) t :=
  HasDerivAt.comp_sub_const t a (hasDerivAt_exp_smul_const' A (t - a))

private theorem ac_propagator (A : E →L[ℝ] E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ NormedSpace.exp ((t - a) • A)) a b := by
  let P : ℝ → E →L[ℝ] E := fun t ↦ NormedSpace.exp ((t - a) • A)
  have hP : Continuous P := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_propagator A a t).continuousAt
  have hAP : Continuous (fun t ↦ A * P t) := continuous_const.mul hP
  have h := ac_const_add (P a) (ac_primitive (c := a) (hAP.intervalIntegrable a b) (by simp))
  apply h.congr
  intro t _
  have hFTC : (∫ s in a..t, A * P s) = P t - P a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_propagator A a s)
      (hAP.intervalIntegrable a t)
  change P a + (∫ s in a..t, A * P s) = P t
  rw [hFTC]
  abel

-- Evaluation is bilinear, with a Lipschitz estimate on bounded sets of operators and vectors.
omit [CompleteSpace E] in
private theorem ac_apply {L : ℝ → E →L[ℝ] E} {z : ℝ → E}
    (hL : AbsolutelyContinuousOnInterval L a b) (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ L t (z t)) a b := by
  obtain ⟨C, hC⟩ := hL.exists_bound
  obtain ⟨D, hD⟩ := hz.exists_bound
  let K := max (max C D) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hCK : C ≤ K := (le_max_left C D).trans (le_max_left _ _)
  have hDK : D ≤ K := (le_max_right C D).trans (le_max_left _ _)
  have hdist {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist (L s (z s)) (L t (z t)) ≤ K * dist (z s) (z t) + K * dist (L s) (L t) := by
    calc
      _ ≤ dist (L s (z s)) (L s (z t)) + dist (L s (z t)) (L t (z t)) :=
        dist_triangle _ _ _
      _ = ‖L s (z s - z t)‖ + ‖(L s - L t) (z t)‖ := by
        simp only [dist_eq_norm, map_sub, sub_apply]
      _ ≤ _ := add_le_add
        (((L s).le_opNorm _).trans (by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right ((hC _ hs).trans hCK) (norm_nonneg _)))
        (((L s - L t).le_opNorm _).trans (by
          rw [dist_eq_norm, mul_comm K]
          exact mul_le_mul_of_nonneg_left ((hD _ ht).trans hDK) (norm_nonneg _)))
  rw [absolutelyContinuousOnInterval_iff] at hL hz ⊢
  intro ε hε
  have hε' : 0 < ε / (2 * K) := div_pos hε (mul_pos zero_lt_two hK)
  obtain ⟨δL, hδL, h₁⟩ := hL _ hε'
  obtain ⟨δz, hδz, h₂⟩ := hz _ hε'
  refine ⟨min δL δz, lt_min hδL hδz, fun Q hQ hlen ↦ ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range Q.1,
        (K * dist (z (Q.2 i).1) (z (Q.2 i).2) + K * dist (L (Q.2 i).1) (L (Q.2 i).2)) :=
      Finset.sum_le_sum fun i hi ↦ hdist (hQ.1 i hi).1 (hQ.1 i hi).2
    _ = K * (∑ i ∈ Finset.range Q.1, dist (z (Q.2 i).1) (z (Q.2 i).2)) +
        K * (∑ i ∈ Finset.range Q.1, dist (L (Q.2 i).1) (L (Q.2 i).2)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ < K * (ε / (2 * K)) + K * (ε / (2 * K)) :=
      add_lt_add (mul_lt_mul_of_pos_left (h₂ Q hQ (hlen.trans_le (min_le_right _ _))) hK)
        (mul_lt_mul_of_pos_left (h₁ Q hQ (hlen.trans_le (min_le_left _ _))) hK)
    _ = ε := by field_simp [ne_of_gt hK]; ring

omit [CompleteSpace E] in
private theorem intervalIntegrable_apply {L : ℝ → E →L[ℝ] E} {z : ℝ → E}
    (hL : Continuous L) (hz : IntervalIntegrable z volume a b) :
    IntervalIntegrable (fun t ↦ L t (z t)) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hL.continuousOn
  have heval : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (hz.norm.const_mul C).mono_fun'
  · exact heval.comp_aestronglyMeasurable
      (hL.aestronglyMeasurable.prodMk hz.aestronglyMeasurable_restrict_uIoc)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact ((L t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC t (uIoc_subset_uIcc ht)) (norm_nonneg _))

/-- For a Bochner-integrable input on the interval, the exponential convolution is a
Carathéodory solution. No continuity or integrability of the input off the interval is needed. -/
theorem isSolution_variationOfConstants (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    IsSolution A B a b u x₀ (variationOfConstants A B a u x₀) := by
  let P : ℝ → E →L[ℝ] E := fun t ↦ NormedSpace.exp ((t - a) • A)
  let f : ℝ → E := fun s ↦ (NormedSpace.exp ((a - s) • A)) (B (u s))
  let z : ℝ → E := fun t ↦ x₀ + ∫ s in a..t, f s
  let w : ℝ → E := fun t ↦ P t (z t)
  have hf : IntervalIntegrable f volume a b :=
    intervalIntegrable_apply
      ((differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id))
      (intervalIntegrable_map B ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu))
  have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
  have hac : AbsolutelyContinuousOnInterval w a b :=
    ac_apply (ac_propagator A a b) (ac_const_add x₀ (ac_primitive hf ha))
  -- Pull the propagator at `t` through the Bochner integral to recover the convolution.
  have heq : EqOn w (variationOfConstants A B a u x₀) (Icc a b) := by
    intro t ht
    change P t (x₀ + ∫ s in a..t, f s) = P t x₀ +
      ∫ s in a..t, (NormedSpace.exp ((t - s) • A)) (B (u s))
    rw [map_add, ← (P t).intervalIntegral_comp_comm (subinterval hf hab ht)]
    apply congrArg (fun q : E ↦ P t x₀ + q)
    apply intervalIntegral.integral_congr
    intro s _
    change (NormedSpace.exp ((t - a) • A)) ((NormedSpace.exp ((a - s) • A)) (B (u s))) =
      (NormedSpace.exp ((t - s) • A)) (B (u s))
    rw [← mul_apply_eq_comp, ← exp_smul_add, show t - a + (a - s) = t - s by ring]
  have hderiv : ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt w (A (w t) + B (u t)) t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht hI
    have hd : HasDerivAt w ((A * P t) (z t) + P t (f t)) t :=
      (hasDerivAt_propagator A a t).clm_apply ((ht (by rwa [uIcc_of_le hab]) a ha).const_add x₀)
    have hc : P t (f t) = B (u t) := by
      change (NormedSpace.exp ((t - a) • A)) ((NormedSpace.exp ((a - t) • A)) (B (u t))) =
        B (u t)
      rw [← mul_apply_eq_comp, ← exp_smul_add, show t - a + (a - t) = 0 by ring,
        zero_smul, NormedSpace.exp_zero]; rfl
    rwa [mul_apply_eq_comp, hc] at hd
  refine ⟨hac.congr (uIcc_of_le hab ▸ heq), by simp [variationOfConstants], ?_⟩
  filter_upwards [ae_hasDerivAt_congr_Icc heq hderiv] with t ht hI
  simpa only [heq hI] using ht hI

omit [CompleteSpace E] in
/-- Replacing the input by an almost-everywhere equal representative leaves the solution
predicate unchanged. -/
theorem isSolution_congr_input (huv : u =ᵐ[volume.restrict (Icc a b)] v) :
    IsSolution A B a b u x₀ x ↔ IsSolution A B a b v x₀ x := by
  have h : ∀ᵐ t ∂volume, t ∈ Icc a b → u t = v t :=
    (ae_restrict_iff' measurableSet_Icc).mp huv
  constructor
  · intro hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    filter_upwards [hx.2.2, h] with t ht heq htI
    simpa only [heq htI] using ht htI
  · intro hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    filter_upwards [hx.2.2, h] with t ht heq htI
    simpa only [heq htI] using ht htI

omit [CompleteSpace E] in
/-- A difference of solutions solves the system with the difference of the initial states
and inputs. -/
theorem IsSolution.sub (hx : IsSolution A B a b u x₀ x) (hy : IsSolution A B a b v y₀ y) :
    IsSolution A B a b (fun t ↦ u t - v t) (x₀ - y₀) (fun t ↦ x t - y t) := by
  refine ⟨hx.1.sub hy.1, by simp only [hx.2.1, hy.2.1], ?_⟩
  filter_upwards [hx.2.2, hy.2.2] with t hxt hyt ht
  convert (hxt ht).sub (hyt ht) using 1
  simp only [map_sub]
  abel

private theorem gronwall_on_Icc {N : ℝ → ℝ} {D K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hN : IntervalIntegrable N volume a b) (hN₀ : ∀ t, 0 ≤ N t)
    (hineq : ∀ t ∈ Icc a b, N t ≤ D + K * ∫ s in a..t, N s) :
    ∀ t ∈ Icc a b, N t ≤ D * Real.exp (K * (t - a)) := by
  have hshift : IntegrableOn (fun r ↦ N (r + a)) (Icc 0 (b - a)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hab)).mp
      (by simpa only [sub_self] using hN.comp_add_right a)
  have h := le_mul_exp_of_le_add_integral (a := D) hK hshift (fun r _ ↦ hN₀ (r + a))
    (by
      intro r hr
      rw [intervalIntegral.integral_comp_add_right, zero_add]
      exact hineq (r + a) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  intro t ht
  have ht' : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  simpa only [sub_add_cancel] using h (t - a) ht'

/-- The uniform stability bound, pointwise at every time in `[a, b]`. The norms of the
state and input operators are their induced operator norms. -/
theorem IsSolution.norm_sub_le (hab : a ≤ b) (hu : IntegrableOn u (Icc a b))
    (hv : IntegrableOn v (Icc a b)) (hx : IsSolution A B a b u x₀ x)
    (hy : IsSolution A B a b v y₀ y) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - y t‖ ≤ Real.exp ((b - a) * ‖A‖) *
      (‖x₀ - y₀‖ + ‖B‖ * ∫ s in a..b, ‖u s - v s‖) := by
  let w : ℝ → E := fun s ↦ x s - y s
  let g : ℝ → U := fun s ↦ u s - v s
  let f : ℝ → E := fun s ↦ A (w s) + B (g s)
  let N : ℝ → ℝ := fun s ↦ ‖w s‖
  let M : ℝ → ℝ := fun s ↦ ‖g s‖
  let D : ℝ := ‖x₀ - y₀‖ + ‖B‖ * ∫ s in a..b, M s
  have hw : IsSolution A B a b g (x₀ - y₀) w := hx.sub hy
  have hg : IntegrableOn g (Icc a b) := hu.sub hv
  obtain ⟨hf, heq⟩ := (isSolution_iff_integral hab hg).mp hw
  have hf' : IntervalIntegrable f volume a b := hf
  have hN : IntervalIntegrable N volume a b := hw.1.continuousOn.norm.intervalIntegrable
  have hM : IntervalIntegrable M volume a b :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg).norm
  have hineq (r : ℝ) (hr : r ∈ Icc a b) : N r ≤ D + ‖A‖ * ∫ s in a..r, N s := by
    have hα := (subinterval hN hab hr).const_mul ‖A‖
    have hβ := (subinterval hM hab hr).const_mul ‖B‖
    have hMle : (∫ s in a..r, M s) ≤ ∫ s in a..b, M s :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) hM
    have hbound : (∫ s in a..r, ‖f s‖) ≤ ∫ s in a..r, ‖A‖ * N s + ‖B‖ * M s :=
      intervalIntegral.integral_mono_on hr.1 (subinterval hf' hab hr).norm (hα.add hβ)
        (fun s _ ↦ (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (B.le_opNorm _)))
    calc
      N r = ‖(x₀ - y₀) + ∫ s in a..r, f s‖ := congrArg norm (heq r hr)
      _ ≤ ‖x₀ - y₀‖ + ∫ s in a..r, ‖f s‖ :=
        (norm_add_le _ _).trans
          (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.1))
      _ ≤ ‖x₀ - y₀‖ + ∫ s in a..r, ‖A‖ * N s + ‖B‖ * M s := add_le_add le_rfl hbound
      _ = ‖x₀ - y₀‖ + (‖A‖ * (∫ s in a..r, N s) + ‖B‖ * (∫ s in a..r, M s)) := by
        simp only [intervalIntegral.integral_add hα hβ, intervalIntegral.integral_const_mul]
      _ ≤ D + ‖A‖ * ∫ s in a..r, N s := by
        unfold D
        linarith only [mul_le_mul_of_nonneg_left hMle (norm_nonneg B)]
  have hMint : 0 ≤ ∫ s in a..b, M s :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ norm_nonneg _
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMint)
  have hexp : Real.exp (‖A‖ * (t - a)) ≤ Real.exp ((b - a) * ‖A‖) := by
    rw [mul_comm (b - a) ‖A‖]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (norm_nonneg _))
  calc
    N t ≤ D * Real.exp (‖A‖ * (t - a)) :=
      gronwall_on_Icc hab (norm_nonneg _) hN (fun _ ↦ norm_nonneg _) hineq t ht
    _ ≤ D * Real.exp ((b - a) * ‖A‖) := mul_le_mul_of_nonneg_left hexp hD
    _ = Real.exp ((b - a) * ‖A‖) * D := mul_comm _ _

/-- The pointwise estimate also bounds the supremum of the distance between the two paths
on the entire closed interval. -/
theorem IsSolution.sSup_norm_sub_le (hab : a ≤ b) (hu : IntegrableOn u (Icc a b))
    (hv : IntegrableOn v (Icc a b)) (hx : IsSolution A B a b u x₀ x)
    (hy : IsSolution A B a b v y₀ y) :
    sSup ((fun t ↦ ‖x t - y t‖) '' Icc a b) ≤ Real.exp ((b - a) * ‖A‖) *
      (‖x₀ - y₀‖ + ‖B‖ * ∫ s in a..b, ‖u s - v s‖) := by
  refine csSup_le ⟨_, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact IsSolution.norm_sub_le hab hu hv hx hy ht

/-- Solutions with the same initial state and input coincide on the interval. -/
theorem IsSolution.eqOn (hab : a ≤ b) (hu : IntegrableOn u (Icc a b))
    (hx : IsSolution A B a b u x₀ x) (hy : IsSolution A B a b u x₀ y) :
    EqOn x y (Icc a b) := by
  intro t ht
  have h : ‖x t - y t‖ ≤ 0 := by
    simpa using IsSolution.norm_sub_le hab hu hu hx hy ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The bounded linear operator associated to a real matrix acting by matrix-vector
multiplication on finite coordinate spaces. -/
noncomputable def matrixOperator {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  ⟨Matrix.mulVecLin M, continuous_const.matrix_mulVec continuous_id⟩

/-- The matrix operator acts by matrix-vector multiplication. -/
@[simp] theorem matrixOperator_apply {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (z : n → ℝ) : matrixOperator M z = M.mulVec z := rfl

open scoped Matrix.Norms.Operator in
/-- The stability bound for real matrices, with the matrix norms induced by the coordinate
sup norms. The matrix solutions themselves use `matrixOperator` to act on the state and input. -/
theorem matrix_sSup_norm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u v : ℝ → m → ℝ} {x y : ℝ → n → ℝ}
    {x₀ y₀ : n → ℝ} (hab : a ≤ b) (hu : IntegrableOn u (Icc a b))
    (hv : IntegrableOn v (Icc a b))
    (hx : IsSolution (matrixOperator A) (matrixOperator B) a b u x₀ x)
    (hy : IsSolution (matrixOperator A) (matrixOperator B) a b v y₀ y) :
    sSup ((fun t ↦ ‖x t - y t‖) '' Icc a b) ≤ Real.exp ((b - a) * ‖A‖) *
      (‖x₀ - y₀‖ + ‖B‖ * ∫ s in a..b, ‖u s - v s‖) := by
  rw [Matrix.linfty_opNorm_eq_opNorm A, Matrix.linfty_opNorm_eq_opNorm B]
  simpa only [matrixOperator] using IsSolution.sSup_norm_sub_le hab hu hv hx hy

/-- **Product rule in integral form.** For real functions `f` and `g` interval integrable on
`[a, b]` and reals `x₀` and `y₀`, the functions `x t = x₀ + ∫_a^t f` and `y t = y₀ + ∫_a^t g`
satisfy `x b * y b = x₀ * y₀ + ∫_a^b (f s * y s + x s * g s) ds`. Neither `f` nor `g` need be
continuous.

Source: standard (integration by parts for absolutely continuous functions). -/
theorem add_integral_mul_add_integral {f g : ℝ → ℝ} (x₀ y₀ : ℝ)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (x₀ + ∫ s in a..b, f s) * (y₀ + ∫ s in a..b, g s) =
      x₀ * y₀ + ∫ s in a..b, (f s * (y₀ + ∫ r in a..s, g r) + (x₀ + ∫ r in a..s, f r) * g s) := by
  set x : ℝ → ℝ := fun t ↦ x₀ + ∫ r in a..t, f r with hx
  set y : ℝ → ℝ := fun t ↦ y₀ + ∫ r in a..t, g r with hy
  have hxac : AbsolutelyContinuousOnInterval x a b :=
    ac_const_add x₀ (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hyac : AbsolutelyContinuousOnInterval y a b :=
    ac_const_add y₀ (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have h := hxac.integral_deriv_mul_eq_sub hyac
  have hd : ∀ᵐ t, t ∈ uIoc a b → deriv x t * y t + x t * deriv y t = f t * y t + x t * g t := by
    filter_upwards [hf.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with t hft hgt ht
    rw [((hft (uIoc_subset_uIcc ht) a left_mem_uIcc).const_add x₀).deriv,
      ((hgt (uIoc_subset_uIcc ht) a left_mem_uIcc).const_add y₀).deriv]
  rw [intervalIntegral.integral_congr_ae hd] at h
  have hx0 : x a = x₀ := by simp [hx]
  have hy0 : y a = y₀ := by simp [hy]
  rw [hx0, hy0] at h
  change x b * y b = _
  linarith

section MatrixPropagation

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

private theorem matrixOperator_add (M N : Matrix ι ι ℝ) :
    matrixOperator (M + N) = matrixOperator M + matrixOperator N := by
  apply ContinuousLinearMap.ext
  intro z
  change matrixOperator (M + N) z = matrixOperator M z + matrixOperator N z
  simp only [matrixOperator_apply, Matrix.add_mulVec]

private theorem matrixOperator_smul (s : ℝ) (M : Matrix ι ι ℝ) :
    matrixOperator (s • M) = s • matrixOperator M := by
  apply ContinuousLinearMap.ext
  intro z
  change matrixOperator (s • M) z = s • matrixOperator M z
  simp only [matrixOperator_apply, Matrix.smul_mulVec]

variable [DecidableEq ι]

private noncomputable def matrixRingHom :
    Matrix ι ι ℝ →+* ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun := matrixOperator
  map_zero' := ContinuousLinearMap.ext fun z ↦ by
    change matrixOperator (0 : Matrix ι ι ℝ) z = 0
    simp only [matrixOperator_apply, Matrix.zero_mulVec]
  map_one' := ContinuousLinearMap.ext fun z ↦ by
    change matrixOperator (1 : Matrix ι ι ℝ) z = z
    simp only [matrixOperator_apply, Matrix.one_mulVec]
  map_add' := matrixOperator_add
  map_mul' M N := ContinuousLinearMap.ext fun z ↦ by
    change matrixOperator (M * N) z = matrixOperator M (matrixOperator N z)
    simp only [matrixOperator_apply, Matrix.mulVec_mulVec]

private theorem continuous_matrixRingHom :
    Continuous (matrixRingHom (ι := ι)) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    { toFun := matrixOperator
      map_add' := matrixOperator_add
      map_smul' := matrixOperator_smul }
  let F := L.mkContinuous 1 fun M ↦ by
    change ‖matrixOperator M‖ ≤ 1 * ‖M‖
    rw [one_mul]
    exact (Matrix.linfty_opNorm_eq_opNorm M).ge
  exact F.continuous

/-- Acting by the exponential of a scaled matrix is the exponential action of its linear
operator, when matrices carry the induced sup operator norm. -/
theorem exp_matrixOperator_apply (M : Matrix ι ι ℝ) (s : ℝ) (z : ι → ℝ) :
    (NormedSpace.exp (s • matrixOperator M)) z = (NormedSpace.exp (s • M)).mulVec z := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ ((ι → ℝ) →L[ℝ] (ι → ℝ)) := .restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (matrixRingHom (ι := ι)) continuous_matrixRingHom (s • M)
  change matrixOperator (NormedSpace.exp (s • M)) =
    NormedSpace.exp (matrixOperator (s • M)) at h
  rw [matrixOperator_smul] at h
  rw [← h, matrixOperator_apply]

/-- The exponential convolution for a finite-dimensional real system written directly with
matrix-vector multiplication and the matrix exponential. -/
theorem matrix_variationOfConstants {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (a : ℝ) (u : ℝ → κ → ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    variationOfConstants (matrixOperator A) (matrixOperator B) a u x₀ t =
      (NormedSpace.exp ((t - a) • A)).mulVec x₀ +
        ∫ s in a..t, (NormedSpace.exp ((t - s) • A)).mulVec (B.mulVec (u s)) := by
  simp only [variationOfConstants, exp_matrixOperator_apply, matrixOperator_apply]

end MatrixPropagation

end MathlibExt.Analysis.ODE.Caratheodory
