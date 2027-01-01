/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.FirstVariation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# From the tent identity to the equation of motion

Suppose a finite family `L` of continuous linear maps between finite-dimensional real
inner product spaces admits a `Shift`, and its potential has a nonnegative real `C¹`
representative on the open set where all separations are nonzero. For any initial
point and any velocity in this set there is a continuous trajectory with that asymptotic
velocity. At positive times it stays in the set and satisfies the equation of motion.
-/

noncomputable section

open MeasureTheory Real Set Filter Gradient Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {g : ℝ → F} {a c b : ℝ}

private def primitive (g : ℝ → F) (t : ℝ) := ∫ s in (1 : ℝ)..t, g s

private lemma primitive_deriv (hg : ContinuousOn g (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive g) (g t) t := by
  have hsub : uIcc 1 t ⊆ Ioi (0 : ℝ) := fun _ hs ↦ lt_of_lt_of_le (lt_min one_pos ht) hs.1
  exact intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter isOpen_Ioi _ ht) (hg.continuousAt (isOpen_Ioi.mem_nhds ht))

private lemma primitive_continuous (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (primitive g) (Ioi 0) := fun _ ht ↦
  (primitive_deriv hg ht).continuousAt.continuousWithinAt

private lemma integrate_piece (hg : ContinuousOn g (Ioi 0)) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (m : ℝ) (hf : ∀ t, HasDerivAt f m t) :
    (∫ t in a..b, f t • g t) = f b • primitive g b - f a • primitive g a -
      m • (primitive (primitive g) b - primitive (primitive g) a) := by
  have hs : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hab]
    exact fun _ ht ↦ ha.trans_le ht.1
  have hc := (primitive_continuous hg).mono hs
  have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u' := fun _ ↦ m) (v' := g) (continuous_iff_continuousAt.mpr
      (fun t ↦ (hf t).continuousAt)).continuousOn hc (fun t _ ↦ hf t)
    (fun _ ht ↦ primitive_deriv hg (hs (Ioo_subset_Icc_self ht)))
    intervalIntegrable_const (hg.mono hs).intervalIntegrable
  rw [he, intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ primitive_deriv (primitive_continuous hg) (hs ht)) hc.intervalIntegrable]

private lemma primitive_tent (hg : ContinuousOn g (Ioi 0))
    (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    let y := primitive (primitive g)
    (c - a)⁻¹ • (y c - y a) - (b - c)⁻¹ • (y b - y c) +
      (∫ t in a..b, tent a c b t • g t) = 0 := by
  intro y
  have hc := ha.trans hac
  have ht : ContinuousOn (fun t ↦ tent a c b t • g t) (Ioi 0) :=
    (continuous_tent a c b).continuousOn.smul hg
  have hl := integrate_piece hg ha hac.le (fun t ↦ (t - a) / (c - a)) (c - a)⁻¹ fun t ↦ by
    simpa using ((hasDerivAt_id' t).sub_const a).div_const (c - a)
  have hr := integrate_piece hg hc hcb.le (fun t ↦ (b - t) / (b - c)) (-(b - c)⁻¹) fun t ↦ by
    simpa [neg_div] using ((hasDerivAt_id' t).const_sub b).div_const (b - c)
  have h1 : (∫ t in a..c, tent a c b t • g t) = ∫ t in a..c, ((t - a) / (c - a)) • g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hac.le]
    exact fun t ht ↦ by simp only [tent_left hcb ht]
  have h2 : (∫ t in c..b, tent a c b t • g t) = ∫ t in c..b, ((b - t) / (b - c)) • g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcb.le]
    exact fun t ht ↦ by simp only [tent_right hac hcb ht]
  have hi {s t : ℝ} (hs : 0 < s) (hst : s < t) :=
    (ht.mono (show Icc s t ⊆ Ioi (0 : ℝ) from fun _ ht ↦ hs.trans_le ht.1))
      |>.intervalIntegrable_of_Icc (μ := volume) hst.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi ha hac) (hi hc hcb),
    h1, h2, hl, hr, div_self (sub_ne_zero.mpr hac.ne'), div_self (sub_ne_zero.mpr hcb.ne'),
    one_smul, sub_self, sub_self, zero_div, zero_div, zero_smul, zero_smul, neg_smul]
  unfold y
  abel

omit [FiniteDimensional ℝ F] in
private lemma slopes {y : ℝ → F} (hac : a < c) (hcb : c < b)
    (h : (c - a)⁻¹ • (y c - y a) - (b - c)⁻¹ • (y b - y c) = 0) :
    y c = y a + (c - a) • ((b - a)⁻¹ • (y b - y a)) := by
  let w := (c - a)⁻¹ • (y c - y a)
  have e : (c - a) • w = y c - y a := smul_inv_smul₀ (sub_ne_zero.mpr hac.ne') _
  have f : (b - c) • w = y b - y c := by
    unfold w
    rw [sub_eq_zero.mp h, smul_inv_smul₀ (sub_ne_zero.mpr hcb.ne')]
  have g : (b - a) • w = y b - y a := by
    rw [show b - a = b - c + (c - a) by ring, add_smul, e, f]
    abel
  rw [← g, inv_smul_smul₀ (sub_ne_zero.mpr (hac.trans hcb).ne'), e]
  abel

private lemma regular {y : ℝ → F} (hg : ContinuousOn g (Ioi 0))
    (h : ∀ a c b : ℝ, 0 < a → a < c → c < b →
      (c - a)⁻¹ • (y c - y a) - (b - c)⁻¹ • (y b - y c) +
        (∫ t in a..b, tent a c b t • g t) = 0) :
    ContDiffOn ℝ 2 y (Ioi 0) ∧ ∀ t > 0, iteratedDeriv 2 y t = g t := by
  let p := primitive (primitive g)
  let z (t : ℝ) := y t - p t
  have hlocal (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ y t ∧ HasDerivAt (deriv y) (g t) t := by
    let a := t / 2
    let b := t + 1
    have ha : 0 < a := by unfold a; positivity
    have hat : a < t := by unfold a; linarith
    have htb : t < b := by unfold b; linarith
    let w := (b - a)⁻¹ • (z b - z a)
    have he (s : ℝ) (hs : s ∈ Ioo a b) : y s = z a + (s - a) • w + p s := by
      have hz := slopes (y := z) hs.1 hs.2 (by
        have hp := primitive_tent hg ha hs.1 hs.2
        have hh := h a s b ha hs.1 hs.2
        unfold z p
        dsimp only at hp
        rw [sub_sub_sub_comm (y s), sub_sub_sub_comm (y b),
          smul_sub _ (y s - y a), smul_sub _ (y b - y s), sub_sub_sub_comm]
        exact sub_eq_zero.mpr (add_right_cancel (hh.trans hp.symm)))
      exact sub_eq_iff_eq_add.mp hz
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt y (w + primitive g s) s := by
      have hw : HasDerivAt (fun r ↦ z a + (r - a) • w) w s := by
        simpa using (((hasDerivAt_id' s).sub_const a).smul_const w).const_add (z a)
      apply (hw.add (primitive_deriv (primitive_continuous hg) (ha.trans hs.1)))
        |>.congr_of_eventuallyEq
      exact eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) he
    refine ⟨(hd t ⟨hat, htb⟩).differentiableAt, ?_⟩
    exact ((primitive_deriv hg ht).const_add w).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hat htb) fun s hs ↦ (hd s hs).deriv)
  have he (t : ℝ) (ht : 0 < t) : deriv (deriv y) t = g t := (hlocal t ht).2.deriv
  refine ⟨?_, fun t ht ↦ by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, he t ht]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hlocal t ht).1.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun t ht ↦ (hlocal t ht).2.differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hg.congr fun t ht ↦ he t ht)⟩

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : ι → F →L[ℝ] E}

/-- Suppose a finite family `L` of continuous linear maps between finite-dimensional real inner
product spaces admits a `Shift`. Let `Ω` be open and consist exactly of the points where all
`L i` are nonzero. Let `V` be a nonnegative real `C¹` representative of `potential L` there. For
any `x` and any `v ∈ Ω`, there is a continuous path `y` starting at `x` with
`y t - t • v = o(t)` at positive infinity. At positive times it stays in `Ω`, is `C²`, and has
acceleration `∇ V (y t)`. -/
public theorem exists_trajectory (P : Shift L) (x v : F) (hv : ∀ i, L i v ≠ 0)
    {Ω : Set F} (ho : IsOpen Ω) (hΩ : ∀ z, z ∈ Ω ↔ ∀ i, L i z ≠ 0)
    {V : F → ℝ} (hV : ContDiffOn ℝ 1 V Ω)
    (hp : ∀ z ∈ Ω, 0 ≤ V z ∧ ENNReal.ofReal (V z) = potential L z) :
    ∃ y : ℝ → F, y 0 = x ∧ Continuous y ∧ (fun t ↦ y t - t • v) =o[atTop] (fun t ↦ t) ∧
      (∀ t > 0, y t ∈ Ω) ∧ ContDiffOn ℝ 2 y (Ioi 0) ∧
      ∀ t > 0, iteratedDeriv 2 y t = ∇ V (y t) := by
  obtain ⟨u, R, h⟩ := exists_optimal L x v P hv
  have hy (t : ℝ) (ht : 0 < t) := (hΩ _).mpr (h.separated P ht)
  refine ⟨path x v u, path_zero _ _ _, continuous_path _ _ _, path_asymptotic _ _ _, hy, ?_⟩
  exact regular ((gradient_continuous hV ho).comp (continuous_path x v u).continuousOn hy)
    fun _ _ _ ha hac hcb ↦ h.tent_identity ho hV hp hy ha hac hcb

end HyperbolicMotions
