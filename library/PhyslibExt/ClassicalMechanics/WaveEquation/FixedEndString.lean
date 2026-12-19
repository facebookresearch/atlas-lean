/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.ClassicalMechanics.WaveEquation.Scalar
import PhyslibExt.Mechanics.ModalResponse
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal modes of a string with fixed ends

String modes, finite superpositions and reflection of smooth initial data.

## i. Overview

The spatial eigenvalue problem uses one-sided derivatives where the string is fixed.
Reflection also uses those derivatives, so no smooth ambient extension is assumed.

## ii. Key results

- `waveEquation_iff_string_interior` relates Physlib's equation to the scalar one for smooth
  slices away from the boundary.
- `WantedExt.Physics.fixedEndString_normalModes` classifies product solutions and constructs
  solutions from finite sine sums or by reflection of compatible initial data.

## iii. Table of contents

- A. Separation of variables
- B. Reflections and regularity at the joins
- C. Differentiating the separated and travelling waves
- D. Normal modes and initial data
- E. Comparison with Physlib

## iv. References

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§4.7, pp. 243–246; §§4.8.1–4.8.2, pp. 252–254)][lebl2026diffyqs].
- `PhyslibExt.Mechanics.ModalResponse` for the oscillating time coordinates.
- `PhyslibExt.ClassicalMechanics.WaveEquation.Scalar` for the one-dimensional transport.
-/

namespace WantedExt.Physics

open Set
open scoped ContDiff

/-! ## A. Separation of variables -/

-- Propagate the position from zero by holding the final point fixed and varying the base point.
private lemma oscillator_position {D : Set ℝ} (hD : Convex ℝ D) (h0 : 0 ∈ D)
    {f v : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hf : ContinuousOn f D) (hv : ContinuousOn v D)
    (df : ∀ y ∈ interior D, HasDerivAt f (v y) y)
    (dv : ∀ y ∈ interior D, HasDerivAt v (-(k ^ 2) * f y) y) {x : ℝ} (hx : x ∈ D) :
    f x = f 0 * Real.cos (k * x) + v 0 / k * Real.sin (k * x) := by
  let P (y : ℝ) := k * f y * Real.cos (k * (x - y)) + v y * Real.sin (k * (x - y))
  have hP : ContinuousOn P D := by unfold P; fun_prop
  have dP : ∀ y ∈ interior D, HasDerivWithinAt P 0 (interior D) y := by
    intro y hy
    have d := ((hasDerivAt_id' y).const_sub x).const_mul k
    exact ((((df y hy).const_mul k).mul d.cos).add ((dv y hy).mul d.sin) |>.congr_deriv
      (by ring)).hasDerivWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg hD hP (f' := fun _ => 0) dP
    (fun _ _ => le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos hD hP (f' := fun _ => 0) dP
    (fun _ _ => le_rfl)
  have e : P x = P 0 := (le_total x 0).elim
    (fun h => le_antisymm (hm hx h0 h) (ha hx h0 h))
    (fun h => le_antisymm (ha h0 hx h) (hm h0 hx h))
  simp [P] at e
  field_simp
  linarith

-- For a nonnegative separation constant, X X' increases from zero, so X² cannot fall to zero.
private lemma separation_negative {L μ x : ℝ} {X V : ℝ → ℝ} (hL : 0 < L)
    (hX : ContinuousOn X (Icc 0 L)) (hV : ContinuousOn V (Icc 0 L))
    (dX : ∀ y ∈ Ioo 0 L, HasDerivAt X (V y) y)
    (dV : ∀ y ∈ Ioo 0 L, HasDerivAt V (μ * X y) y)
    (h0 : X 0 = 0) (h1 : X L = 0) (hx : x ∈ Icc 0 L) (hne : X x ≠ 0) : μ < 0 := by
  by_contra! hμ
  have hm : MonotoneOn (fun y => X y * V y) (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (hX.mul hV)
      (f' := fun y => V y * V y + X y * (μ * X y))
    · rw [interior_Icc]
      exact fun y hy => ((dX y hy).mul (dV y hy)).hasDerivWithinAt
    · intro y _
      nlinarith [mul_nonneg hμ (sq_nonneg (X y))]
  have hs : MonotoneOn (fun y => X y * X y) (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (hX.mul hX)
      (f' := fun y => V y * X y + X y * V y)
    · rw [interior_Icc]
      exact fun y hy => ((dX y hy).mul (dX y hy)).hasDerivWithinAt
    · intro y hy
      have h := hm (left_mem_Icc.mpr hL.le) (interior_subset hy) (interior_subset hy).1
      simp only [h0, zero_mul] at h
      nlinarith
  have h := hs hx (right_mem_Icc.mpr hL.le) hx.2
  simp only [h1, zero_mul] at h
  nlinarith [sq_pos_of_ne_zero hne]

private lemma string_eigenmode {L μ x : ℝ} {X : ℝ → ℝ} (hL : 0 < L)
    (hX : ContDiffOn ℝ 2 X (Icc 0 L))
    (he : ∀ y ∈ Ioo 0 L, iteratedDerivWithin 2 X (Icc 0 L) y = μ * X y)
    (h0 : X 0 = 0) (h1 : X L = 0) (hx : x ∈ Icc 0 L) (hne : X x ≠ 0) :
    ∃ (n : ℕ+) (a : ℝ), a ≠ 0 ∧ EqOn X (fun y => a * Real.sin ((n : ℝ) * Real.pi * y / L))
      (Icc 0 L) ∧ μ = -(((n : ℝ) * Real.pi / L) ^ 2) := by
  let V := derivWithin X (Icc 0 L)
  have hV : ContDiffOn ℝ 1 V (Icc 0 L) := hX.derivWithin (uniqueDiffOn_Icc hL) (by norm_num)
  have dX : ∀ y ∈ Ioo 0 L, HasDerivAt X (V y) y := fun y hy =>
    ((hX.differentiableOn (by norm_num)) y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have dV : ∀ y ∈ Ioo 0 L, HasDerivAt V (μ * X y) y := by
    intro y hy
    rw [← he y hy, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hV.differentiableOn (by norm_num)) y (Ioo_subset_Icc_self hy)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hμ := separation_negative hL hX.continuousOn hV.continuousOn dX dV h0 h1 hx hne
  let k := Real.sqrt (-μ)
  have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hkμ : -(k ^ 2) = μ := by rw [show k ^ 2 = -μ from Real.sq_sqrt (by linarith), neg_neg]
  have sol : ∀ y ∈ Icc 0 L, X y = V 0 / k * Real.sin (k * y) := by
    intro y hy
    simpa only [h0, zero_mul, zero_add] using oscillator_position (convex_Icc ..)
      (left_mem_Icc.mpr hL.le) hk hX.continuousOn hV.continuousOn
      (by rw [interior_Icc]; exact dX) (by rw [interior_Icc, hkμ]; exact dV) hy
  have ha : V 0 / k ≠ 0 := fun h => hne (by rw [sol x hx, h, zero_mul])
  have hz := sol L (right_mem_Icc.mpr hL.le)
  rw [h1] at hz
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hz.symm).resolve_left ha)
  have hmp : 0 < (m : ℝ) := pos_of_mul_pos_left (hm.symm ▸ mul_pos hk hL) Real.pi_pos.le
  have hm' : 0 < m := by exact_mod_cast hmp
  let n : ℕ+ := ⟨m.toNat, by omega⟩
  have hn : (n : ℝ) = (m : ℝ) := by
    change (m.toNat : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hm'.le
  refine ⟨n, V 0 / k, ha, ?_, ?_⟩
  · intro y hy
    rw [sol y hy, hn, hm]
    congr 2
    field_simp
  · rw [hn, hm, mul_div_cancel_right₀ _ hL.ne', hkμ]

private lemma time_phase {T : ℝ → ℝ} {w t : ℝ} (hw : 0 < w) (hT : ContDiff ℝ 2 T)
    (he : ∀ s, iteratedDeriv 2 T s = -(w ^ 2) * T s) (ht : T t ≠ 0) :
    ∃ B φ : ℝ, B ≠ 0 ∧ ∀ s, T s = B * Real.cos (w * s + φ) := by
  have hV : ContDiff ℝ 1 (deriv T) := (contDiff_succ_iff_deriv (n := 1)).mp hT |>.2.2
  let z : ℂ := ⟨T 0, -(deriv T 0 / w)⟩
  have sol (s : ℝ) : T s = ‖z‖ * Real.cos (w * s + z.arg) := by
    have h := oscillator_position (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) hw
      hT.continuous.continuousOn hV.continuous.continuousOn
      (fun y _ => (hT.differentiable (by norm_num) y).hasDerivAt)
      (fun y _ => by
        rw [← he, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hV.differentiable (by norm_num) y).hasDerivAt) (mem_univ s)
    rw [h, Real.cos_add]
    linear_combination -Real.cos (w * s) * Complex.norm_mul_cos_arg z +
      Real.sin (w * s) * Complex.norm_mul_sin_arg z
  exact ⟨‖z‖, z.arg, fun h => ht (by rw [sol, h, zero_mul]), sol⟩

/-! ## B. Reflections and regularity at the joins -/

private lemma odd_extension {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f L = 0) :
    ∃ F, EqOn F f (Icc 0 L) ∧ Function.Odd F ∧ Function.Periodic F (2 * L) := by
  have hp : 0 < 2 * L := by positivity
  let H := (fun y => if y < L then f y else 0) ∘ toIcoMod hp 0
  have per : Function.Periodic H (2 * L) := (toIcoMod_periodic hp 0).comp _
  have val (y : ℝ) (hy : y ∈ Ico 0 (2 * L)) : H y = if y < L then f y else 0 := by
    unfold H
    rw [Function.comp_apply, (toIcoMod_eq_self hp).mpr (by simpa using hy)]
  refine ⟨fun x => H x - H (-x), ?_, fun x => by simp, fun x => ?_⟩
  · intro x hx
    obtain ⟨hx, hx'⟩ := hx
    rcases hx.eq_or_lt with rfl | hx
    · simp [h0]
    change H x - H (-x) = f x
    rw [val x ⟨hx.le, by linarith⟩, ← per (-x), val _ ⟨by linarith, by linarith⟩,
      ite_eq_right (by linarith : ¬ -x + 2 * L < L)]
    rcases hx'.eq_or_lt with rfl | h <;> simp_all
  · dsimp only
    rw [per, neg_add, per.neg]

-- Pull a point back into the string by a translation and, if needed, one reflection.
private lemma fold_point {L σ : ℝ} {F : ℝ → ℝ} (hL : 0 < L)
    (hs : ∀ y, F y = σ * F (-y)) (hp : Function.Periodic F (2 * L)) (x : ℝ) :
    ∃ (r : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ r ∧ r x ∈ Icc 0 L ∧ F = fun y => a * F (r y) := by
  have h := toIcoMod_mem_Ico (show 0 < 2 * L by positivity) (-L) x
  rw [← self_sub_toIcoDiv_zsmul] at h
  let m := toIcoDiv (show 0 < 2 * L by positivity) (-L) x
  let b := m • (2 * L)
  change -L ≤ x - b ∧ x - b < -L + 2 * L at h
  have e (y : ℝ) : F (y - b) = F y := by
    simpa [b] using ((hp.zsmul m) (y - b)).symm
  rcases le_total 0 (x - b) with h' | h'
  · exact ⟨fun y => y - b, 1, by fun_prop, ⟨h', by linarith⟩, by funext y; simp [e]⟩
  · exact ⟨fun y => -(y - b), σ, by fun_prop, ⟨by linarith, by linarith⟩,
      by funext y; rw [← hs, e]⟩

-- At each end the reflected half-interval completes a neighbourhood.
private lemma mirror_interval {L z : ℝ} (hL : 0 < L) (hz : z ∈ ({0, L} : Set ℝ)) :
    ∃ K : Set ℝ, MapsTo (fun y => 2 * z - y) K (Icc 0 L) ∧ Icc 0 L ∪ K ∈ nhds z := by
  rcases hz with rfl | hz
  · refine ⟨Icc (-L) 0, ?_, ?_⟩
    · rintro y ⟨hy, hy'⟩; constructor <;> linarith
    · rw [union_comm, Icc_union_Icc_eq_Icc (by linarith) hL.le]
      exact Icc_mem_nhds (by linarith) hL
  · rw [mem_singleton_iff] at hz
    subst z
    refine ⟨Icc L (2 * L), ?_, ?_⟩
    · rintro y ⟨hy, hy'⟩; constructor <;> linarith
    · rw [Icc_union_Icc_eq_Icc hL.le (by linarith)]
      exact Icc_mem_nhds hL (by linarith)

private lemma mirror_eq {L σ : ℝ} {F : ℝ → ℝ} (hs : ∀ y, F y = σ * F (-y))
    (hp : Function.Periodic F (2 * L)) {z : ℝ} (hz : z ∈ ({0, L} : Set ℝ)) (y : ℝ) :
    F y = σ * F (2 * z - y) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · simpa using hs y
  · rw [show 2 * z - y = -y + 2 * z by ring, hp, ← hs]

private lemma reflected_continuous {L σ : ℝ} {F : ℝ → ℝ} (hL : 0 < L)
    (hs : ∀ y, F y = σ * F (-y)) (hp : Function.Periodic F (2 * L))
    (hc : ContinuousOn F (Icc 0 L)) : Continuous F := by
  have localC (z : ℝ) (hz : z ∈ Icc 0 L) : ContinuousAt F z := by
    by_cases he : z ∈ ({0, L} : Set ℝ)
    · obtain ⟨K, hm, hn⟩ := mirror_interval hL he
      have hr : ContinuousWithinAt (fun y => 2 * z - y) K z := by fun_prop
      have hz' : ContinuousWithinAt F (Icc 0 L) (2 * z - z) := by
        rw [show 2 * z - z = z by ring]; exact hc z hz
      have hg := (continuousWithinAt_const (b := σ)).mul (hz'.comp hr hm)
      exact ((hc z hz).union (hg.congr (fun y _ => mirror_eq hs hp he y)
        (mirror_eq hs hp he z))).continuousAt hn
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact (hc z hz).continuousAt (Icc_mem_nhds (lt_of_le_of_ne hz.1 (Ne.symm he.1))
        (lt_of_le_of_ne hz.2 he.2))
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨r, a, hr, hx, e⟩ := fold_point hL hs hp x
  rw [e]
  exact continuousAt_const.mul ((localC _ hx).comp hr.continuous.continuousAt)

-- The join condition `hj` matches the reflected derivative with the original one-sided value.
private lemma reflected_C1 {L σ : ℝ} {F : ℝ → ℝ} (hL : 0 < L)
    (hs : ∀ y, F y = σ * F (-y)) (hp : Function.Periodic F (2 * L))
    (hc : ContDiffOn ℝ 1 F (Icc 0 L))
    (hj : ∀ z ∈ ({0, L} : Set ℝ), σ * (derivWithin F (Icc 0 L) z * -1) =
      derivWithin F (Icc 0 L) z) : ContDiff ℝ 1 F := by
  have localD (z : ℝ) (hz : z ∈ Icc 0 L) : DifferentiableAt ℝ F z := by
    have hd := (hc.differentiableOn one_ne_zero z hz).hasDerivWithinAt
    by_cases he : z ∈ ({0, L} : Set ℝ)
    · obtain ⟨K, hm, hn⟩ := mirror_interval hL he
      have hd' : HasDerivWithinAt F (derivWithin F (Icc 0 L) z) (Icc 0 L) (2 * z - z) := by
        rw [show 2 * z - z = z by ring]; exact hd
      have hr := ((hasDerivAt_id' z).const_sub (2 * z)).hasDerivWithinAt (s := K)
      have hg := ((hd'.comp z hr hm).const_mul σ).congr_deriv (hj z he)
      exact ((hd.union (hg.congr (fun y _ => mirror_eq hs hp he y)
        (mirror_eq hs hp he z))).hasDerivAt hn).differentiableAt
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact (hd.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne hz.1 (Ne.symm he.1))
        (lt_of_le_of_ne hz.2 he.2))).differentiableAt
  have hd : Differentiable ℝ F := by
    intro x
    obtain ⟨r, a, hr, hx, e⟩ := fold_point hL hs hp x
    rw [e]
    exact ((localD _ hx).comp x (hr.differentiable (by simp) x)).const_mul a
  refine contDiff_one_iff_deriv.mpr ⟨hd, reflected_continuous (σ := -σ) hL ?_ ?_ ?_⟩
  · intro y
    have e := congrArg (fun f : ℝ → ℝ => deriv f y) (funext hs)
    simpa only [deriv_const_mul_field, deriv_comp_neg, mul_neg, neg_mul] using e
  · intro y
    rw [← deriv_comp_add_const F (2 * L) y, show (fun t => F (t + 2 * L)) = F from funext hp]
  · exact (hc.derivWithin (uniqueDiffOn_Icc hL) (m := 0) (by simp)).continuousOn.congr
      (fun y hy => (hd y).derivWithin (uniqueDiffOn_Icc hL y hy) |>.symm)

private lemma contDiff_one_of_odd_periodic {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (ho : Function.Odd F) (hp : Function.Periodic F (2 * L))
    (hc : ContDiffOn ℝ 1 F (Icc 0 L)) : ContDiff ℝ 1 F :=
  reflected_C1 (σ := -1) hL (fun y => by simp [ho y]) hp hc (fun _ _ => by ring)

private lemma contDiff_two_of_odd_periodic {L : ℝ} (hL : 0 < L) {f F : ℝ → ℝ}
    (ho : Function.Odd F) (hp : Function.Periodic F (2 * L))
    (hc : ContDiffOn ℝ 2 f (Icc 0 L))
    (he : EqOn F f (Icc 0 L)) (h0 : iteratedDerivWithin 2 f (Icc 0 L) 0 = 0)
    (h1 : iteratedDerivWithin 2 f (Icc 0 L) L = 0) : ContDiff ℝ 2 F := by
  have hF := contDiff_one_of_odd_periodic hL ho hp
    ((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).congr
    (fun _ hx => he hx))
  have hd := hF.differentiable one_ne_zero
  have hV : EqOn (deriv F) (derivWithin f (Icc 0 L)) (Icc 0 L) := by
    intro y hy
    rw [← (hd y).derivWithin (uniqueDiffOn_Icc hL y hy), derivWithin_congr he (he hy)]
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hd, by simp, reflected_C1 (σ := 1) hL ?_ ?_
    ((hc.derivWithin (uniqueDiffOn_Icc hL) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
      (fun _ hx => hV hx)) ?_⟩
  · intro y
    have e := congrArg (fun g : ℝ → ℝ => deriv g y) (funext ho)
    simp only [deriv_comp_neg, deriv.fun_neg, neg_inj] at e
    simpa using e.symm
  · intro y
    rw [← deriv_comp_add_const F (2 * L) y, show (fun t => F (t + 2 * L)) = F from funext hp]
  · intro z hz
    have hz' : z ∈ Icc 0 L := by
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp [hL.le]
    rw [derivWithin_congr hV (hV hz')]
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at h0 h1
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> simp [h0, h1]

/-! ## C. Differentiating the separated and travelling waves -/

private lemma modal_space (p L x : ℝ) :
    iteratedDeriv 2 (fun y => Real.sin (p * y / L)) x =
      -((p / L) ^ 2) * Real.sin (p * x / L) := by
  simp_rw [show ∀ y, p * y / L = p / L * y by intro y; ring]
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_sin, Real.deriv_cos]
  ring

private lemma travelling_wave {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (c x t : ℝ) : iteratedDeriv 2 (fun s => A (x - c * s) + B (x + c * s)) t =
      c ^ 2 * iteratedDeriv 2 (fun y => A (y - c * t) + B (y + c * t)) x := by
  have da := iteratedDeriv_comp_const_mul (n := 2) (f := fun z => A (x - z))
    (by exact hA.comp (by fun_prop)) c
  have db := iteratedDeriv_comp_const_mul (n := 2) (f := fun z => B (x + z))
    (by exact hB.comp (by fun_prop)) c
  rw [iteratedDeriv_comp_const_sub] at da
  rw [iteratedDeriv_comp_const_add] at db
  rw [iteratedDeriv_fun_add (by exact (hA.comp (by fun_prop)).contDiffAt)
    (by exact (hB.comp (by fun_prop)).contDiffAt), da, db,
    iteratedDeriv_fun_add (by exact (hA.comp (by fun_prop)).contDiffAt)
      (by exact (hB.comp (by fun_prop)).contDiffAt),
    iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const]
  ring

/-! ## D. Normal modes and initial data -/

open PhyslibExt.Mechanics.ModalResponse

/-- **Normal modes of a string with fixed ends.** Let $c,L>0$ be the wave speed and length,
$e_n(x)=\sin(n\pi x/L)$, and $\omega_n=n\pi c/L$ for positive integers $n$.
The wave equation $u_{tt}=c^2u_{xx}$ is imposed at every interior spatial point for all real
$t$; spatial derivatives on the interval use derivatives within $[0,L]$. A fixed-end solution
vanishes at both endpoints at all times, with its initial displacement and time derivative
specified on $[0,L]$.

1. If $X\in C^2[0,L]$, $T\in C^2(\mathbb R)$, and $X(x)T(t)$ is a nonzero fixed-end
   wave field, then $X$ is a nonzero multiple of some $e_n$ and $T''=-\omega_n^2T$.
   Equivalently in amplitude and phase, $T(t)=B\cos(\omega_n t+\varphi)$ for some $B\ne 0$.
2. For $N\ge1$, initial data $f=\sum_{n=1}^N a_n e_n$ and $g=\sum_{n=1}^N b_n e_n$
   give the $C^\infty$ fixed-end solution
   $\sum_{n=1}^N(a_n\cos(\omega_n t)+(b_n/\omega_n)\sin(\omega_n t))e_n(x)$.
3. If $f\in C^2[0,L]$ and $g\in C^1[0,L]$, with $f,f'',g$ vanishing at $0,L$, both
   admit odd $2L$-periodic extensions. For every such pair $F,G$, $F$ is $C^2$ and $G$ is
   $C^1$. The field $(F(x-ct)+F(x+ct))/2+(2c)^{-1}\int_{x-ct}^{x+ct}G(s)\,ds$
   is a $C^2$ fixed-end solution with data $f,g$. Writing $J(z)=\int_0^z G(s)\,ds$, its
   two travelling profiles $A=F/2-J/(2c)$ and $B=F/2+J/(2c)$ satisfy
   $A(e+s)=-B(e-s)$ about either end $e\in\{0,L\}$.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11,
[§4.7, separation of variables and Theorem 4.7.1](https://www.jirka.org/diffyqs/html/we_section.html),
for the mode ODEs and coefficients, and
[§§4.8.1–4.8.2, Eq. (4.17)](https://www.jirka.org/diffyqs/html/dalemb_section.html#dalemb_form),
for the travelling-wave formula and fixed ends. The source does not prove the stated
closed-interval regularity and extension theorem, the amplitude-phase restatement, or the
profile identity at both endpoints in this all-real-time formulation. No infinite-series
or uniqueness result is asserted. -/
public theorem fixedEndString_normalModes (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    let I := Icc 0 L
    let strip := I ×ˢ (univ : Set ℝ)
    let e (n : ℕ+) (x : ℝ) := Real.sin ((n : ℝ) * Real.pi * x / L)
    let frequency (n : ℕ+) := (n : ℝ) * Real.pi * c / L
    let wave (u : ℝ → ℝ → ℝ) := ∀ x ∈ Ioo 0 L, ∀ t,
      iteratedDeriv 2 (u x) t = c ^ 2 * iteratedDerivWithin 2 (fun y => u y t) I x
    let ends (u : ℝ → ℝ → ℝ) := ∀ t, u 0 t = 0 ∧ u L t = 0
    let data (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) := ∀ x ∈ I,
      u x 0 = f x ∧ deriv (u x) 0 = g x
    let ext (f F : ℝ → ℝ) := EqOn F f I ∧ Function.Odd F ∧ Function.Periodic F (2 * L)
    (∀ (X T : ℝ → ℝ), ContDiffOn ℝ 2 X I → ContDiff ℝ 2 T →
      (∃ x ∈ I, ∃ t, X x * T t ≠ 0) →
      wave (fun x t => X x * T t) → ends (fun x t => X x * T t) →
      ∃ (n : ℕ+) (a : ℝ), a ≠ 0 ∧ EqOn X (fun x => a * e n x) I ∧
        (∀ t, iteratedDeriv 2 T t = -((frequency n) ^ 2) * T t) ∧
        ∃ B φ : ℝ, B ≠ 0 ∧ ∀ t, T t = B * Real.cos (frequency n * t + φ)) ∧
    (∀ (N : ℕ+) (a b : Fin (N : ℕ) → ℝ) (f g : ℝ → ℝ),
      EqOn f (fun x => ∑ i : Fin (N : ℕ), a i * e i.val.succPNat x) I →
      EqOn g (fun x => ∑ i : Fin (N : ℕ), b i * e i.val.succPNat x) I →
      let u (x t : ℝ) := ∑ i : Fin (N : ℕ),
        let ωn := frequency i.val.succPNat
        (a i * Real.cos (ωn * t) + b i / ωn * Real.sin (ωn * t)) * e i.val.succPNat x
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) strip ∧ wave u ∧ ends u ∧ data u f g) ∧
    ∀ (f g : ℝ → ℝ), ContDiffOn ℝ 2 f I → ContDiffOn ℝ 1 g I →
      f 0 = 0 → f L = 0 → iteratedDerivWithin 2 f I 0 = 0 →
      iteratedDerivWithin 2 f I L = 0 → g 0 = 0 → g L = 0 →
      (∃ F, ext f F) ∧ (∃ G, ext g G) ∧
      ∀ (F G : ℝ → ℝ), ext f F → ext g G →
        let u (x t : ℝ) := (F (x - c * t) + F (x + c * t)) / 2 +
          (1 / (2 * c)) * ∫ s in (x - c * t)..(x + c * t), G s
        let J (z : ℝ) := ∫ s in (0 : ℝ)..z, G s
        let A (z : ℝ) := F z / 2 - J z / (2 * c)
        let B (z : ℝ) := F z / 2 + J z / (2 * c)
        ContDiff ℝ 2 F ∧ ContDiff ℝ 1 G ∧
          ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) strip ∧ wave u ∧ ends u ∧ data u f g ∧
          (∀ x ∈ I, ∀ t, u x t = A (x - c * t) + B (x + c * t)) ∧
          ∀ z ∈ ({0, L} : Set ℝ), ∀ s, A (z + s) = -B (z - s) := by
  intro I strip e frequency wave ends data ext
  have freq_pos (n : ℕ+) : 0 < frequency n := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
    unfold frequency
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rintro X T hX hT ⟨x, hx, t, hxt⟩ hw hb
    have hxn := left_ne_zero_of_mul hxt
    have htn := right_ne_zero_of_mul hxt
    have h0 := (mul_eq_zero.mp (hb t).1).resolve_right htn
    have h1 := (mul_eq_zero.mp (hb t).2).resolve_right htn
    have hxi : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hx.1 (fun h => hxn (h ▸ h0)),
      lt_of_le_of_ne hx.2 (fun h => hxn (h.symm ▸ h1))⟩
    have prod (y : ℝ) (hy : y ∈ Ioo 0 L) (s : ℝ) :
        X y * iteratedDeriv 2 T s = c ^ 2 * (iteratedDerivWithin 2 X I y * T s) := by
      simpa only [iteratedDeriv_const_mul_field, iteratedDerivWithin_mul_const_field]
        using hw y hy s
    let μ := iteratedDeriv 2 T t / (c ^ 2 * T t)
    have he (y : ℝ) (hy : y ∈ Ioo 0 L) : iteratedDerivWithin 2 X I y = μ * X y := by
      unfold μ
      field_simp
      linarith [prod y hy t]
    obtain ⟨n, a, ha, hs, hμ⟩ := string_eigenmode hL hX he h0 h1 hx hxn
    have ht (s : ℝ) : iteratedDeriv 2 T s = -(frequency n ^ 2) * T s := by
      apply mul_left_cancel₀ hxn
      rw [prod x hxi s, he x hxi, hμ]
      unfold frequency
      ring
    exact ⟨n, a, ha, hs, ht, time_phase (freq_pos n) hT ht htn⟩
  · intro N a b f g hf hg u
    let n (i : Fin (N : ℕ)) := i.val.succPNat
    let v (i : Fin (N : ℕ)) (t : ℝ) := a i * Real.cos (frequency (n i) * t) +
      b i / frequency (n i) * Real.sin (frequency (n i) * t)
    have modal (i : Fin (N : ℕ)) :
        (∀ t, iteratedDeriv 2 (v i) t = -(frequency (n i) ^ 2) * v i t) ∧
        v i 0 = a i ∧ HasDerivAt (v i) (b i) 0 := by
      have hw := freq_pos (n i)
      have hv : modalCoordinate (frequency (n i) ^ 2) (a i) (b i) = v i := by
        funext t
        rw [modalCoordinate_of_pos (pow_pos hw 2), Real.sqrt_sq hw.le]
      have h := modalCoordinate_solves (sq_nonneg (frequency (n i))) (a i) (b i)
      rw [hv] at h
      refine ⟨fun t => ?_, h.2.2.1, ?_⟩
      · rw [iteratedDeriv_succ, iteratedDeriv_one]
        linarith [h.2.1 t]
      · rw [← h.2.2.2]
        exact (h.1.differentiable (by norm_num) 0).hasDerivAt
    have smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) := by
      apply ContDiff.sum
      intro i _
      unfold e
      fun_prop
    refine ⟨smooth.contDiffOn, ?_, ?_, ?_⟩
    · intro x hx t
      have sx : ContDiff ℝ 2 (fun y => u y t) := by
        exact (smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).comp
          (f := fun y => (y, t)) (by fun_prop)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) sx.contDiffAt
        (Ioo_subset_Icc_self hx)]
      change iteratedDeriv 2 (fun s => ∑ i, v i s * e (n i) x) t =
        c ^ 2 * iteratedDeriv 2 (fun y => ∑ i, v i t * e (n i) y) x
      rw [iteratedDeriv_fun_sum (f := fun i s => v i s * e (n i) x)
          (by intros; unfold v; fun_prop),
        iteratedDeriv_fun_sum (f := fun i y => v i t * e (n i) y)
          (by intros; unfold e; fun_prop), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
      rw [(modal i).1, modal_space]
      unfold frequency
      ring
    · intro t
      have endL (m : ℕ+) : e m L = 0 := by
        unfold e
        rw [mul_div_cancel_right₀ _ hL.ne']
        exact Real.sin_nat_mul_pi m.val
      constructor
      · simp [u, e]
      · simp [u, endL]
    · intro x hx
      constructor
      · rw [hf hx]
        change (∑ i, v i 0 * e (n i) x) = _
        exact Finset.sum_congr rfl fun i _ => congrArg (· * e (n i) x) (modal i).2.1
      · rw [hg hx]
        exact (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => v i s * e (n i) x)
          (A' := fun i => b i * e (n i) x) (x := 0) (fun i _ =>
            (modal i).2.2.mul_const _)).deriv
  · intro f g hf hg hf0 hfL hf''0 hf''L hg0 hgL
    refine ⟨odd_extension hL hf0 hfL, odd_extension hL hg0 hgL, ?_⟩
    rintro F G ⟨ef, of', pf⟩ ⟨eg, og, pg⟩ u J A B
    have hF := contDiff_two_of_odd_periodic hL of' pf hf ef hf''0 hf''L
    have hG := contDiff_one_of_odd_periodic hL og pg (hg.congr (fun _ hx => eg hx))
    have dJ (y : ℝ) : HasDerivAt J (G y) y :=
      intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable 0 y)
        hG.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuous.continuousAt
    have hJ : ContDiff ℝ 2 J := by
      refine (contDiff_succ_iff_deriv (n := 1)).mpr
        ⟨fun y => (dJ y).differentiableAt, by simp, ?_⟩
      rwa [show deriv J = G from funext fun y => (dJ y).deriv]
    have hA : ContDiff ℝ 2 A := (hF.div_const 2).sub (hJ.div_const (2 * c))
    have hB : ContDiff ℝ 2 B := (hF.div_const 2).add (hJ.div_const (2 * c))
    have splitU (x t : ℝ) : u x t = A (x - c * t) + B (x + c * t) := by
      have add := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hG.continuous.intervalIntegrable 0 (x - c * t))
        (hG.continuous.intervalIntegrable (x - c * t) (x + c * t))
      unfold u A B J
      rw [← add]
      ring
    have reflect (z : ℝ) (hz : z ∈ ({0, L} : Set ℝ)) (s : ℝ) : A (z + s) = -B (z - s) := by
      have oddEnd {H : ℝ → ℝ} (ho : Function.Odd H) (hp : Function.Periodic H (2 * L))
          (r : ℝ) : H (z + r) = -H (z - r) := by
        have h := mirror_eq (σ := -1) (fun y => by simp [ho y]) hp hz (z + r)
        rwa [show 2 * z - (z + r) = z - r by ring, neg_one_mul] at h
      have d (r : ℝ) : HasDerivAt (fun y => J (z + y) - J (z - y)) 0 r := by
        apply (((dJ (z + r)).comp r ((hasDerivAt_id' r).const_add z)).sub
          ((dJ (z - r)).comp r ((hasDerivAt_id' r).const_sub z))).congr_deriv
        rw [oddEnd og pg]; ring
      have hj := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
        (fun y => (d y).deriv) s 0
      simp at hj
      unfold A B
      rw [oddEnd of' pf, show J (z + s) = J (z - s) by linarith]
      ring
    refine ⟨hF, hG, ?_, ?_, ?_, ?_, fun x _ t => splitU x t, reflect⟩
    · simp_rw [splitU]
      exact ((hA.comp (f := fun p : ℝ × ℝ => p.1 - c * p.2) (by fun_prop)).add
        (hB.comp (f := fun p : ℝ × ℝ => p.1 + c * p.2) (by fun_prop))).contDiffOn
    · intro x hx t
      simp_rw [splitU]
      have h : ContDiff ℝ 2 (fun y => A (y - c * t) + B (y + c * t)) :=
        (hA.comp (f := fun y => y - c * t) (by fun_prop)).add
          (hB.comp (f := fun y => y + c * t) (by fun_prop))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) h.contDiffAt
        (Ioo_subset_Icc_self hx)]
      rw [show u x = fun s => A (x - c * s) + B (x + c * s) from funext (splitU x)]
      exact travelling_wave hA hB c x t
    · intro t
      have endU (z : ℝ) (hz : z ∈ ({0, L} : Set ℝ)) : u z t = 0 := by
        rw [splitU, show z - c * t = z + -(c * t) by ring, reflect z hz]
        simp
      exact ⟨endU 0 (by simp), endU L (by simp)⟩
    · intro x hx
      constructor
      · simp [u, ef hx]
      · have dF := (hF.differentiable (by norm_num) x).hasDerivAt
        have da : HasDerivAt A (deriv F x / 2 - G x / (2 * c)) x :=
          (dF.div_const 2).sub ((dJ x).div_const (2 * c))
        have db : HasDerivAt B (deriv F x / 2 + G x / (2 * c)) x :=
          (dF.div_const 2).add ((dJ x).div_const (2 * c))
        have d := (hasDerivAt_id' (0 : ℝ)).const_mul c
        rw [show u x = fun t => A (x - c * t) + B (x + c * t) from funext (splitU x)]
        apply HasDerivAt.deriv
        have da' : HasDerivAt A (deriv F x / 2 - G x / (2 * c)) (x - c * 0) := by simpa
        have db' : HasDerivAt B (deriv F x / 2 + G x / (2 * c)) (x + c * 0) := by simpa
        apply ((da'.comp 0 (d.const_sub x)).add (db'.comp 0 (d.const_add x))).congr_deriv
        rw [eg hx]
        field_simp
        ring

end WantedExt.Physics

/-! ## E. Comparison with Physlib -/

namespace PhyslibExt.ClassicalMechanics.WaveEquation.Scalar

open Set

/-- At a point strictly inside the string, Physlib's wave equation for the transported field
is equivalent to the scalar equation with its spatial derivative taken within `[0,L]`. Here
`u` takes position first; the spatial slice at the given time and the time slice at the given
position are both `C²` on the real line. No boundary values are required. -/
public lemma waveEquation_iff_string_interior {u : ℝ → ℝ → ℝ} {L c : ℝ} (t : Time) (x : Space 1)
    (hx : x 0 ∈ Ioo 0 L) (hs : ContDiff ℝ 2 (fun y => u y t.val))
    (ht : ContDiff ℝ 2 (u (x 0))) :
    ClassicalMechanics.WaveEquation (scalarWaveField (fun s y => u y s)) t x c ↔
      iteratedDeriv 2 (u (x 0)) t.val =
        c ^ 2 * iteratedDerivWithin 2 (fun y => u y t.val) (Icc 0 L) (x 0) := by
  have hspace := laplacianVec_scalarWaveField (φ := fun s y => u y s)
    (φx := fun s => deriv (fun y => u y s)) (φxx := fun s => deriv (deriv (fun y => u y s))) t x
    (fun y => (hs.differentiable (by norm_num) y).hasDerivAt)
    (hs.differentiable_deriv_two (x 0)).hasDerivAt
  have htime := deriv_deriv_scalarWaveField (φ := fun s y => u y s)
    (φt := fun s y => deriv (u y) s) (φtt := fun s y => deriv (deriv (u y)) s) t x
    (fun s => (ht.differentiable (by norm_num) s).hasDerivAt)
    (ht.differentiable_deriv_two t.val).hasDerivAt
  rw [ClassicalMechanics.WaveEquation, hspace, htime,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hx.1.trans hx.2)) hs.contDiffAt
      (Ioo_subset_Icc_self hx)]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  constructor
  · intro h
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at e
    linarith
  · intro h
    ext i
    simp [h]

end PhyslibExt.ClassicalMechanics.WaveEquation.Scalar
