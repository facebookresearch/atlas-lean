/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FiniteSquareWell.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Piecewise
import PhyslibExt.QuantumMechanics.FiniteSquareWell.Transfer

/-!
# Matching and parity of finite-square-well bound states

## i. Overview

Dividing the Schrödinger equation by its kinetic coefficient gives two constant-curvature
regions. The square-integrable exterior imposes one Robin condition at each interface.
Matching the interior wave separates the even and odd equations; a matching wave generates
the full complex solution space.
-/

open Real Set WantedExt.Physics MeasureTheory Filter Topology

namespace FiniteSquareWell

/-! ## 1. The square-well equation in its two regions -/

/-- The two-region Schrödinger equation in first-order form: `u` is square-integrable,
`u' = v` everywhere with `v` continuous, and `v' = b u` inside `(-a,a)` and `v' = d u`
outside `[-a,a]`. Neither differential equation is imposed on `v` at the interfaces.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private def LayerSolution (a b d : ℝ) (u v : ℝ → ℂ) : Prop :=
  MemLp u 2 volume ∧ Continuous v ∧ (∀ x, HasDerivAt u (v x) x) ∧
    (∀ x ∈ Ioo (-a) a, HasDerivAt v ((b : ℂ) * u x) x) ∧
    ∀ x : ℝ, a < |x| → HasDerivAt v ((d : ℂ) * u x) x

private theorem normalize {m ħ : ℝ} (hm : 0 < m) (hh : 0 < ħ) (V E : ℝ) (u u'' : ℂ) :
    (-(ħ ^ 2 / (2 * m)) : ℂ) * u'' + (V : ℂ) * u = (E : ℂ) * u ↔
      u'' = (((2 * m * (V - E) / ħ ^ 2 : ℝ) : ℂ) * u) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  constructor <;> intro h
  · field_simp [hh']
    field_simp [hm'] at h
    linear_combination -h
  · field_simp [hh'] at h
    field_simp [hm']
    linear_combination -h

/-- Dividing by the kinetic coefficient gives the constant curvature coefficients
`2m(-V₀-E)/ħ²` and `2m(0-E)/ħ²` in the well and in the exterior respectively.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem solution_iff_layers {m ħ a V₀ E : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (u : ℝ → ℂ) : IsFiniteSquareWellSolution m ħ a V₀ E u ↔
      ∃ v, LayerSolution a (2 * m * (-V₀ - E) / ħ ^ 2) (2 * m * (0 - E) / ħ ^ 2) u v := by
  constructor
  · rintro ⟨hL, hc, he⟩
    obtain ⟨hdu, hv⟩ := contDiff_one_iff_deriv.mp hc
    refine ⟨deriv u, hL, hv, fun x => (hdu x).hasDerivAt, ?_, ?_⟩
    · intro x hx
      obtain ⟨hvx, heq⟩ := he x hx.1.ne' hx.2.ne
      rw [finiteSquareWellPotential, ite_eq_left (abs_lt.mpr hx)] at heq
      rw [← (normalize hm hh _ _ _ _).mp heq]
      exact hvx.hasDerivAt
    · intro x hx
      have hn : x ≠ -a := by rintro rfl; simp [abs_of_nonneg ha.le] at hx
      have hp : x ≠ a := by rintro rfl; simp [abs_of_nonneg ha.le] at hx
      obtain ⟨hvx, heq⟩ := he x hn hp
      rw [finiteSquareWellPotential, ite_eq_right hx.not_gt] at heq
      rw [← (normalize hm hh _ _ _ _).mp heq]
      exact hvx.hasDerivAt
  · rintro ⟨v, hL, hv, hdu, hi, ho⟩
    have hvu : deriv u = v := funext fun x => (hdu x).deriv
    refine ⟨hL, contDiff_one_iff_deriv.mpr ⟨fun x => (hdu x).differentiableAt, hvu ▸ hv⟩, ?_⟩
    intro x hn hp
    rw [hvu]
    by_cases h : |x| < a
    · have hd := hi x (abs_lt.mp h)
      rw [finiteSquareWellPotential, ite_eq_left h]
      exact ⟨hd.differentiableAt, (normalize hm hh _ _ _ _).mpr hd.deriv⟩
    · have hne : |x| ≠ a := fun he => (abs_choice x).elim (fun h => hp (h ▸ he))
          (fun h => hn (by linarith [h, he]))
      have hd := ho x (lt_of_le_of_ne (le_of_not_gt h) hne.symm)
      rw [finiteSquareWellPotential, ite_eq_right h]
      exact ⟨hd.differentiableAt, (normalize hm hh _ _ _ _).mpr hd.deriv⟩

/-- Reflection preserves a layer solution, reversing the sign of its derivative.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem LayerSolution.reflect {a b d : ℝ} {u v : ℝ → ℂ} (h : LayerSolution a b d u v) :
    LayerSolution a b d (fun x => u (-x)) (fun x => -v (-x)) := by
  obtain ⟨hL, hv, hu, hi, ho⟩ := h
  refine ⟨hL.comp_measurePreserving (Measure.measurePreserving_neg volume),
    hv.comp continuous_neg |>.neg,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simpa [Function.comp_def] using (hu (-x)).scomp x (hasDerivAt_id x).neg
  · have hd := hi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Function.comp_def] using ((hd.scomp x (hasDerivAt_id x).neg).fun_neg)
  · have hd := ho (-x) (by simpa using hx)
    simpa [Function.comp_def] using ((hd.scomp x (hasDerivAt_id x).neg).fun_neg)

/-- Complex scalar multiples of a layer solution are solutions, including the zero multiple.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem LayerSolution.smul {a b d : ℝ} {u v : ℝ → ℂ} (h : LayerSolution a b d u v) (c : ℂ) :
    LayerSolution a b d (c • u) (c • v) := by
  obtain ⟨hL, hv, hu, hi, ho⟩ := h
  refine ⟨hL.const_smul c, hv.const_smul c, fun x => (hu x).const_mul c, ?_, ?_⟩
  · intro x hx
    change HasDerivAt (fun y => c * v y) ((b : ℂ) * (c * u x)) x
    simpa only [mul_left_comm c] using (hi x hx).const_mul c
  · intro x hx
    change HasDerivAt (fun y => c * v y) ((d : ℂ) * (c * u x)) x
    simpa only [mul_left_comm c] using (ho x hx).const_mul c

/-- The difference of two layer solutions at the same energy is another solution.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem LayerSolution.sub {a b d : ℝ} {u v f g : ℝ → ℂ}
    (h : LayerSolution a b d u v) (j : LayerSolution a b d f g) :
    LayerSolution a b d (u - f) (v - g) := by
  obtain ⟨hL, hv, hu, hi, ho⟩ := h
  obtain ⟨jL, jg, jf, ji, jo⟩ := j
  refine ⟨hL.sub jL, hv.sub jg, fun x => (hu x).sub (jf x), ?_, ?_⟩
  · intro x hx
    simpa only [Pi.sub_apply, mul_sub] using (hi x hx).sub (ji x hx)
  · intro x hx
    simpa only [Pi.sub_apply, mul_sub] using (ho x hx).sub (jo x hx)

/-! ## 2. Boundary data for the finite square well -/

private theorem propagate_zero {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {t x w : ℝ} {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y) (hdv : ∀ y ∈ s, HasDerivAt v ((w : ℂ) * u y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) (h₀ : u t = 0) (h₁ : v t = 0) :
    u x = 0 ∧ v x = 0 := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hsq : -(√(-w) : ℂ) ^ 2 = (w : ℂ) := by
      exact_mod_cast (show -(√(-w) ^ 2) = w by rw [sq_sqrt (by linarith)]; ring)
    have h := oscillatory_transfer hs hc (k := √(-w)) (sqrt_pos.mpr (neg_pos.mpr hw)).ne' hu hv hdu
      (by simpa only [hsq] using hdv) ht hx
    simpa [h₀, h₁] using h
  · have h := affine_transfer hs hc hu hv hdu (by simpa using hdv) ht hx
    simpa [h₀, h₁] using h
  · have hsq : (√w : ℂ) ^ 2 = (w : ℂ) := by exact_mod_cast sq_sqrt hw.le
    have h := exponential_transfer hs hc (k := √w) (sqrt_pos.mpr hw).ne' hu hv hdu
      (by simpa only [hsq] using hdv) ht hx
    simpa [h₀, h₁] using h

private theorem right_jet_zero {a b d : ℝ} {u v : ℝ → ℂ} (h : LayerSolution a b d u v)
    (hd : d ≤ 0) : u a = 0 ∧ v a = 0 := by
  obtain ⟨hp, hv, hu, _, ho⟩ := h
  have huc := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have he (x : ℝ) (hx : x ∈ Ioi a) := ho x (lt_of_lt_of_le hx (le_abs_self x))
  have ha : a ∈ closure (Ioi a) := by simp
  rcases hd.lt_or_eq with hd | rfl
  · let k := √(-d)
    have hk : 0 < k := sqrt_pos.mpr (neg_pos.mpr hd)
    have hs : -(k : ℂ) ^ 2 = (d : ℂ) := by
      exact_mod_cast (show -(k ^ 2) = d by dsimp [k]; rw [sq_sqrt (by linarith)]; ring)
    have hu' (x : ℝ) (hx : a ≤ x) := (oscillatory_transfer isOpen_Ioi isPreconnected_Ioi hk.ne'
      huc hv (fun y _ => hu y) (by simpa only [hs] using he) ha
      (by simpa using hx : x ∈ closure (Ioi a))).1
    have H := oscillatory_tail_vanishes (A := u a) (B := v a / k) hk hp (fun x hx => by
      rw [hu' x hx]; push_cast; ring)
    exact ⟨H.1, (div_eq_zero_iff.mp H.2).resolve_right (by exact_mod_cast hk.ne')⟩
  · apply affine_tail_vanishes (t := a) hp
    intro x hx
    exact (affine_transfer isOpen_Ioi isPreconnected_Ioi huc hv (fun y _ => hu y)
      (by simpa using he) ha (by simpa using hx : x ∈ closure (Ioi a))).1

/-- A solution with zero value and derivative at the right interface vanishes on the whole
line: the interior data determine both interfaces, which in turn determine each exterior.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the interface argument is derived here. -/
private theorem LayerSolution.zero_of_right_jet {a b d : ℝ} (ha : 0 < a) {u v : ℝ → ℂ}
    (h : LayerSolution a b d u v) (h₀ : u a = 0) (h₁ : v a = 0) : u = 0 := by
  obtain ⟨_, hv, hu, hi, ho⟩ := h
  have huc := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hab : -a < a := by linarith
  have core (x : ℝ) (hx : x ∈ Icc (-a) a) : u x = 0 ∧ v x = 0 :=
    propagate_zero isOpen_Ioo isPreconnected_Ioo huc hv (fun y _ => hu y) hi
      (by simp [closure_Ioo hab.ne, hab.le]) (by simpa [closure_Ioo hab.ne] using hx) h₀ h₁
  have hl := core (-a) ⟨le_rfl, hab.le⟩
  funext x
  rcases lt_or_ge x (-a) with hx | hx
  · have he (y : ℝ) (hy : y ∈ Iio (-a)) := ho y (by linarith [neg_le_abs y, hy.out])
    exact (propagate_zero isOpen_Iio isPreconnected_Iio huc hv (fun y _ => hu y) he
      (by simp) (by simpa using hx.le : x ∈ closure (Iio (-a))) hl.1 hl.2).1
  · rcases le_or_gt x a with hx' | hx'
    · exact (core x ⟨hx, hx'⟩).1
    · have he (y : ℝ) (hy : y ∈ Ioi a) := ho y (lt_of_lt_of_le hy (le_abs_self y))
      exact (propagate_zero isOpen_Ioi isPreconnected_Ioi huc hv (fun y _ => hu y) he
        (by simp) (by simpa using hx'.le : x ∈ closure (Ioi a)) h₀ h₁).1

/-- Nonpositive exterior curvature gives no nonzero square-integrable solution: the
exterior solutions are affine at zero and oscillatory at negative curvature.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the interface argument is derived here. -/
private theorem LayerSolution.zero_of_nonpos_exterior {a b d : ℝ} (ha : 0 < a) {u v : ℝ → ℂ}
    (h : LayerSolution a b d u v) (hd : d ≤ 0) : u = 0 :=
  h.zero_of_right_jet ha (right_jet_zero h hd).1 (right_jet_zero h hd).2

/-- The right exterior of a bound solution is determined by its interface value:
`v(a) = -r u(a)` and `u(x) = u(a) exp(-r(x-a))` for `a ≤ x`.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the interface argument is derived here. -/
private theorem LayerSolution.right_decay {a b r : ℝ} (hr : 0 < r) {u v : ℝ → ℂ}
    (h : LayerSolution a b (r ^ 2) u v) :
    v a = -(r : ℂ) * u a ∧ ∀ x ≥ a, u x = u a * exp (-r * (x - a)) := by
  obtain ⟨hp, hv, hu, _, ho⟩ := h
  have huc := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have he (y : ℝ) (hy : y ∈ Ioi a) := ho y (lt_of_lt_of_le hy (le_abs_self y))
  have hu' (x : ℝ) (hx : a ≤ x) := (exponential_transfer isOpen_Ioi isPreconnected_Ioi hr.ne'
    huc hv (fun y _ => hu y) (by simpa only [Complex.ofReal_pow] using he)
    (by simp : a ∈ closure (Ioi a)) (by simpa using hx : x ∈ closure (Ioi a))).1
  obtain ⟨hv', hdec⟩ := exponential_tail_decays (A := u a) (B := v a / r) hr hp (fun x hx => by
    rw [hu' x hx]; push_cast; ring)
  refine ⟨?_, hdec⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hr'] at hv'
  linear_combination hv'

/-! ## 3. Parity separation at the two interfaces -/

private theorem factor_zero {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) {u v : ℝ → ℂ}
    (h : LayerSolution a b (r ^ 2) u v) (hn : u ≠ 0) (C S T : ℝ)
    (hp : u a = u 0 * C + v 0 * S ∧ v a = u 0 * T + v 0 * C)
    (hm : u (-a) = u 0 * C - v 0 * S ∧ v (-a) = -(u 0 * T) + v 0 * C) :
    T + r * C = 0 ∨ C + r * S = 0 := by
  have hR := (h.right_decay hr).1
  have hL := (h.reflect.right_decay hr).1
  change -v (-a) = -(r : ℂ) * u (-a) at hL
  rw [hp.1, hp.2] at hR
  rw [hm.1, hm.2] at hL
  have hA : u 0 * ((T : ℂ) + r * C) = 0 := by linear_combination (hR + hL) / 2
  have hB : v 0 * ((C : ℂ) + r * S) = 0 := by linear_combination (hR - hL) / 2
  by_contra! hne
  have hA₀ := (mul_eq_zero.mp hA).resolve_right (by exact_mod_cast hne.1)
  have hB₀ := (mul_eq_zero.mp hB).resolve_right (by exact_mod_cast hne.2)
  apply hn (h.zero_of_right_jet ha ?_ ?_) <;> simp [hp.1, hp.2, hA₀, hB₀]

/-- A nonnegative interior curvature and positive exterior curvature allow only the
zero bound solution. This includes the affine solution at the bottom of the well.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the interface argument is derived here. -/
private theorem LayerSolution.zero_of_nonneg_interior {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {u v : ℝ → ℂ} (h : LayerSolution a b (r ^ 2) u v) (hb : 0 ≤ b) : u = 0 := by
  by_contra hn
  have huc := continuous_iff_continuousAt.mpr fun x => (h.2.2.1 x).continuousAt
  have hab : -a < a := by linarith
  have h0 : (0 : ℝ) ∈ closure (Ioo (-a) a) := by simp [closure_Ioo hab.ne, ha.le]
  have hplus : a ∈ closure (Ioo (-a) a) := by simp [closure_Ioo hab.ne, hab.le]
  have hminus : -a ∈ closure (Ioo (-a) a) := by simp [closure_Ioo hab.ne, hab.le]
  rcases hb.eq_or_lt with hzero | hb
  · subst b
    have core (x : ℝ) (hx : x ∈ closure (Ioo (-a) a)) := affine_transfer isOpen_Ioo
      isPreconnected_Ioo huc h.2.1 (fun y _ => h.2.2.1 y) (by simpa using h.2.2.2.1) h0 hx
    obtain he | ho := factor_zero ha hr h hn 1 a 0 (by simpa using core a hplus)
      (by simpa [sub_eq_add_neg] using core (-a) hminus)
    · linarith
    · nlinarith [mul_pos hr ha]
  · let k := √b
    have hk : 0 < k := sqrt_pos.mpr hb
    have hsq : (k : ℂ) ^ 2 = b := by exact_mod_cast sq_sqrt hb.le
    have core (x : ℝ) (hx : x ∈ closure (Ioo (-a) a)) :=
      exponential_transfer isOpen_Ioo isPreconnected_Ioo hk.ne' huc h.2.1
        (fun y _ => h.2.2.1 y) (by simpa only [hsq] using h.2.2.2.1) h0 hx
    obtain he | ho := factor_zero ha hr h hn (cosh (k * a)) (sinh (k * a) / k) (k * sinh (k * a))
      (by simpa only [sub_zero] using core a hplus)
      (by simpa [sub_eq_add_neg, mul_neg, neg_div] using core (-a) hminus)
    · have := add_pos (mul_pos hk (sinh_pos_iff.mpr (mul_pos hk ha)))
        (mul_pos hr (cosh_pos (k * a)))
      linarith
    · have := add_pos (cosh_pos (k * a))
        (mul_pos hr (div_pos (sinh_pos_iff.mpr (mul_pos hk ha)) hk))
      linarith

/-- In the oscillatory interior case, a nonzero bound solution requires either the
even matching determinant `-k sin(ka) + r cos(ka)` or the odd matching determinant
`cos(ka) + r sin(ka)/k` to vanish.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem LayerSolution.matching_necessary {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    {u v : ℝ → ℂ} (h : LayerSolution a (-(k ^ 2)) (r ^ 2) u v) (hn : u ≠ 0) :
    -k * sin (k * a) + r * cos (k * a) = 0 ∨ cos (k * a) + r * (sin (k * a) / k) = 0 := by
  have huc := continuous_iff_continuousAt.mpr fun x => (h.2.2.1 x).continuousAt
  have hab : -a < a := by linarith
  have h0 : (0 : ℝ) ∈ closure (Ioo (-a) a) := by simp [closure_Ioo hab.ne, ha.le]
  have core (x : ℝ) (hx : x ∈ closure (Ioo (-a) a)) :=
    oscillatory_transfer isOpen_Ioo isPreconnected_Ioo hk.ne' huc h.2.1
      (fun y _ => h.2.2.1 y) (by simpa only [Complex.ofReal_neg, Complex.ofReal_pow]
        using h.2.2.2.1) h0 hx
  apply factor_zero ha hr h hn (cos (k * a)) (sin (k * a) / k) (-k * sin (k * a))
  · simpa only [sub_zero] using core a (by simp [closure_Ioo hab.ne, hab.le])
  · simpa [sub_eq_add_neg, mul_neg, neg_div] using core (-a) (by simp [closure_Ioo hab.ne, hab.le])

/-! ## 4. Extension by decaying exterior waves -/

/-- Join `f` on `x ≤ t` to `g` on `x > t`, taking the interface value from `f`. -/
private noncomputable def joinAt (t : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ t then f x else g x

private theorem join_left {t x : ℝ} (hx : x < t) (f g : ℝ → ℝ) :
    joinAt t f g =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_lt_nhds hx] with y hy
  simp [joinAt, hy.le]

private theorem join_right {t x : ℝ} (hx : t < x) (f g : ℝ → ℝ) :
    joinAt t f g =ᶠ[𝓝 x] g := by
  filter_upwards [eventually_gt_nhds hx] with y hy
  simp [joinAt, hy.not_ge]

private theorem join_cont {t : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : f t = g t) : Continuous (joinAt t f g) := by
  change Continuous ((Iic t).piecewise f g)
  apply Continuous.piecewise _ hf hg
  simpa only [frontier_Iic, mem_singleton_iff, forall_eq] using hm

private theorem join_deriv {t : ℝ} {f g df dg : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hm : f t = g t) (hd : df t = dg t) (x : ℝ) :
    HasDerivAt (joinAt t f g) (joinAt t df dg x) x := by
  rcases lt_trichotomy x t with hx | rfl | hx
  · simpa [joinAt, hx.le] using (hf x).congr_of_eventuallyEq (join_left hx f g)
  · simp only [joinAt, le_refl, ↓reduceIte]
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · exact (hf x).hasDerivWithinAt.congr (fun y hy => by simp [joinAt, hy.out]) (by simp [joinAt])
    · rw [hd]
      refine (hg x).hasDerivWithinAt.congr (fun y hy => ?_) (by simpa [joinAt] using hm)
      rcases hy.eq_or_lt with rfl | hy
      · simpa [joinAt] using hm
      · simp [joinAt, hy.not_ge]
  · simpa [joinAt, hx.not_ge] using (hg x).congr_of_eventuallyEq (join_right hx f g)

/-- The left exterior wave continues the value `f (-a)` by the factor `exp (r * (x + a))`. -/
private noncomputable def leftWave (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (-a) * exp (r * (x + a))

/-- The right exterior wave continues the value `f a` by the factor `exp (-r * (x - a))`. -/
private noncomputable def rightWave (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f a * exp (-r * (x - a))

/-- Continue `f` from the well by its boundary values times the decaying exponential:
`f(-a) exp(r(x+a))` on the left and `f(a) exp(-r(x-a))` on the right. At positive
half-width the values agree at both interfaces.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private noncomputable def extend (a r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  joinAt (-a) (leftWave a r f) (joinAt a f (rightWave a r f))

private theorem extend_left {a r x : ℝ} (hx : x ≤ -a) (f : ℝ → ℝ) :
    extend a r f x = f (-a) * exp (r * (x + a)) := by simp [extend, joinAt, hx, leftWave]

private theorem extend_right {a r x : ℝ} (ha : 0 < a) (hx : a ≤ x) (f : ℝ → ℝ) :
    extend a r f x = f a * exp (-r * (x - a)) := by
  have hp : ¬x ≤ -a := by linarith
  rcases hx.eq_or_lt with rfl | hx <;> simp [extend, joinAt, rightWave, *]

private theorem extend_core {a r x : ℝ} (hx : x ∈ Icc (-a) a) (f : ℝ → ℝ) :
    extend a r f x = f x := by
  rcases hx.1.eq_or_lt with he | he
  · subst x; simp [extend, joinAt, leftWave]
  · simp [extend, joinAt, he.not_ge, hx.2]

/-- If `f(-x) = s f(x)`, extension by the two exponential tails obeys the same identity;
in particular both even and odd parity are preserved.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem extend_reflect {a r s : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (h : ∀ x, f (-x) = s * f x)
    (x : ℝ) : extend a r f (-x) = s * extend a r f x := by
  rcases lt_or_ge x (-a) with hx | hx
  · rw [extend_right ha (by linarith : a ≤ -x), extend_left hx.le]
    rw [show -r * (-x - a) = r * (x + a) by ring]
    rw [← mul_assoc, ← h, neg_neg]
  · rcases le_or_gt x a with hx' | hx'
    · rw [extend_core ⟨by linarith, by linarith⟩, extend_core ⟨hx, hx'⟩, h]
    · rw [extend_left (by linarith : -x ≤ -a), extend_right ha hx'.le, h a]
      rw [show r * (-x + a) = -r * (x - a) by ring, mul_assoc]

private theorem extend_memLp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ)
    (hc : Continuous (extend a r f)) : MemLp (fun x => (extend a r f x : ℂ)) 2 volume := by
  let Q := fun x => ‖(extend a r f x : ℂ)‖ ^ 2
  have hQ : Continuous Q := ((Complex.continuous_ofReal.comp hc).norm).pow 2
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable).mpr
  change Integrable Q
  have ht (C : ℝ) : IntegrableOn (fun x : ℝ => ‖(C : ℂ) * exp (-r * (x - a))‖ ^ 2) (Ioi a) :=
    ((memLp_right_decay a hr).const_mul (C : ℂ)).norm.integrable_sq
  have hR : IntegrableOn Q (Ioi a) := by
    apply (ht (f a)).congr_fun _ measurableSet_Ioi
    intro x hx
    simp only [Q, extend_right ha hx.le, Complex.ofReal_mul]
  have hL : IntegrableOn Q (Iio (-a)) := by
    have hm := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr (ht (f (-a)))
    have hs : Neg.neg ⁻¹' Ioi a = Iio (-a) := by ext x; simp
    rw [hs] at hm
    apply hm.congr_fun _ measurableSet_Iio
    intro x hx
    simp only [Q, Function.comp_apply, extend_left hx.le, Complex.ofReal_mul]
    rw [show -r * (-x - a) = r * (x + a) by ring]
  have hw := (hL.union (hQ.integrableOn_Icc (a := -a) (b := a))).union hR
  rwa [Iio_union_Icc_eq_Iic (show -a ≤ a by linarith), Iic_union_Ioi, integrableOn_univ] at hw

/-- Any smooth interior wave with the two Robin boundary conditions extends to an `L²`
solution of the full layer equation. Its second derivative is prescribed only off the interfaces.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem extend_solution {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (b * f x) x)
    (hL : g (-a) = r * f (-a)) (hR : g a = -r * f a) :
    ∃ v, LayerSolution a b (r ^ 2) (fun x => (extend a r f x : ℂ)) v := by
  let L := leftWave a r f
  let R := rightWave a r f
  let l := fun x => r * L x
  let p := fun x => -r * R x
  let v := joinAt (-a) l (joinAt a g p)
  have hLa : L (-a) = f (-a) := by simp [L, leftWave]
  have hRa : R a = f a := by simp [R, rightWave]
  have hab : -a < a := by linarith
  have dL (x : ℝ) : HasDerivAt L (l x) x := by
    convert ((((hasDerivAt_id x).add_const a).const_mul r).exp.const_mul (f (-a))) using 1
    · rfl
    · dsimp [l, L, leftWave]; ring
  have dR (x : ℝ) : HasDerivAt R (p x) x := by
    convert ((((hasDerivAt_id x).sub_const a).const_mul (-r)).exp.const_mul (f a)) using 1
    · rfl
    · dsimp [p, R, rightWave]; ring
  have dl (x : ℝ) : HasDerivAt l (r ^ 2 * L x) x := by
    convert (dL x).const_mul r using 1; dsimp [l]; ring
  have dp (x : ℝ) : HasDerivAt p (r ^ 2 * R x) x := by
    convert (dR x).const_mul (-r) using 1; dsimp [p]; ring
  have ej : ∀ x, HasDerivAt (extend a r f) (v x) x :=
    join_deriv (t := -a) dL (join_deriv hf dR hRa.symm (by simpa [p, hRa] using hR))
      (by simpa [joinAt, hab.le] using hLa)
      (by simpa [joinAt, hab.le, l, hLa] using hL.symm)
  have ec := continuous_iff_continuousAt.mpr fun x => (ej x).continuousAt
  have vc : Continuous v := by
    apply join_cont (continuous_iff_continuousAt.mpr fun x => (dl x).continuousAt)
      (join_cont (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
        (continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt) (by simpa [p, hRa] using hR))
    simpa [joinAt, hab.le, l, hLa] using hL.symm
  refine ⟨fun x => (v x : ℂ), extend_memLp ha hr f ec, Complex.continuous_ofReal.comp vc,
    fun x => (ej x).ofReal_comp, ?_, ?_⟩
  · intro x hx
    have hv : v =ᶠ[𝓝 x] g := (join_right hx.1 _ _).trans (join_left hx.2 _ _)
    have hd := ((hg x).congr_of_eventuallyEq hv).ofReal_comp
    simpa only [extend_core (Ioo_subset_Icc_self hx), Complex.ofReal_mul] using hd
  · intro x hx
    rcases lt_abs.mp hx with hp | hm
    · have hv : v =ᶠ[𝓝 x] p := (join_right (show -a < x by linarith) _ _).trans (join_right hp _ _)
      have hd := ((dp x).congr_of_eventuallyEq hv).ofReal_comp
      simpa only [R, rightWave, extend_right ha hp.le, Complex.ofReal_mul, Complex.ofReal_pow]
        using hd
    · have hm' : x < -a := by linarith
      have hv : v =ᶠ[𝓝 x] l := join_left hm' _ _
      have hd := ((dl x).congr_of_eventuallyEq hv).ofReal_comp
      simpa only [L, leftWave, extend_left hm'.le, Complex.ofReal_mul, Complex.ofReal_pow] using hd

/-- Extension returns the interior wave at the origin for positive half-width.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem extend_zero {a r : ℝ} (ha : 0 < a) (f : ℝ → ℝ) : extend a r f 0 = f 0 :=
  extend_core ⟨by linarith, ha.le⟩ f

/-- Extension preserves the value at the right interface.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem extend_at_interface {a r : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    extend a r f a = f a := extend_core ⟨by linarith, le_rfl⟩ f

/-! ## 5. Real parity generators of the finite well -/

private theorem scalar_multiple {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) {u v f g : ℝ → ℂ}
    (hu : LayerSolution a b (r ^ 2) u v) (hf : LayerSolution a b (r ^ 2) f g) (hn : f a ≠ 0) :
    ∃ c : ℂ, u = c • f := by
  let c := u a / f a
  have hd := hu.sub (hf.smul c)
  have hx : (u - c • f) a = 0 := by simp [c, Pi.smul_apply, smul_eq_mul, hn]
  have hy : (v - c • g) a = 0 := by rw [(hd.right_decay hr).1, hx, mul_zero]
  exact ⟨c, sub_eq_zero.mp (hd.zero_of_right_jet ha hx hy)⟩

private theorem cos_ne_of_match {k r : ℝ} (hk : 0 < k) {z : ℝ}
    (h : -k * sin z + r * cos z = 0) : cos z ≠ 0 := by
  intro hz
  have hs : sin z = 0 := by
    have he : -k * sin z = 0 := by simpa only [hz, mul_zero, add_zero] using h
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hk.ne')
  simpa [hz, hs] using sin_sq_add_cos_sq z

private theorem sin_ne_of_match {k r : ℝ} {z : ℝ} (h : cos z + r * (sin z / k) = 0) :
    sin z ≠ 0 := by
  intro hz
  have hc : cos z = 0 := by simpa [hz] using h
  simpa [hz, hc] using sin_sq_add_cos_sq z

private theorem darg (k x : ℝ) : HasDerivAt (fun y : ℝ => k * y) k x := by
  simpa using (hasDerivAt_id x).const_mul k

/-- A vanishing even determinant gives a real even wave with nonzero boundary value.
The wave is a generator: every complex solution is a scalar multiple of it and conversely.
The proof fixes the multiple by comparing values at the right interface.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38) (matching),
and §2.3.3 (nondegeneracy of bound states in one dimension),
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem even_generator {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    (h : -k * sin (k * a) + r * cos (k * a) = 0) :
    ∃ φ : ℝ → ℝ, Function.Even φ ∧ φ a ≠ 0 ∧
      ∀ u : ℝ → ℂ, (∃ v, LayerSolution a (-(k ^ 2)) (r ^ 2) u v) ↔
        ∃ c : ℂ, u = c • (fun x => (φ x : ℂ)) := by
  let f := fun x => cos (k * x)
  let g := fun x => -k * sin (k * x)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    simpa [f, g, mul_comm] using (darg k x).cos
  have hg (x : ℝ) : HasDerivAt g (-(k ^ 2) * f x) x := by
    convert ((darg k x).sin.const_mul (-k)) using 1
    dsimp [f]; ring
  obtain ⟨v, hv⟩ := extend_solution ha hr hf hg
    (by dsimp [f, g]; rw [mul_neg, sin_neg, cos_neg]; linarith)
    (by dsimp [f, g]; linarith)
  have hn : extend a r f a ≠ 0 := by rw [extend_at_interface ha]; exact cos_ne_of_match hk h
  refine ⟨extend a r f, fun x => ?_, hn, fun u => ?_⟩
  · simpa only [one_mul] using extend_reflect (r := r) (s := 1) ha (f := f)
      (fun y => by simp [f]) x
  · constructor
    · rintro ⟨v', hv'⟩
      exact scalar_multiple ha hr hv' hv (by exact_mod_cast hn)
    · rintro ⟨c, rfl⟩
      exact ⟨_, hv.smul c⟩

/-- A vanishing odd determinant gives a real odd wave with nonzero boundary value.
The wave is a generator: every complex solution is a scalar multiple of it and conversely.
The proof fixes the multiple by comparing values at the right interface.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38) (matching),
and §2.3.3 (nondegeneracy of bound states in one dimension),
https://davidtong.org/teaching/quantum-mechanics/. -/
private theorem odd_generator {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    (h : cos (k * a) + r * (sin (k * a) / k) = 0) :
    ∃ φ : ℝ → ℝ, Function.Odd φ ∧ φ a ≠ 0 ∧
      ∀ u : ℝ → ℂ, (∃ v, LayerSolution a (-(k ^ 2)) (r ^ 2) u v) ↔
        ∃ c : ℂ, u = c • (fun x => (φ x : ℂ)) := by
  let f := fun x => sin (k * x)
  let g := fun x => k * cos (k * x)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    simpa [f, g, mul_comm] using (darg k x).sin
  have hg (x : ℝ) : HasDerivAt g (-(k ^ 2) * f x) x := by
    convert ((darg k x).cos.const_mul k) using 1
    dsimp [f]; ring
  have he : k * cos (k * a) = -r * sin (k * a) := by
    field_simp [hk.ne'] at h
    linarith
  obtain ⟨v, hv⟩ := extend_solution ha hr hf hg
    (by dsimp [f, g]; rw [mul_neg, sin_neg, cos_neg]; linarith)
    (by dsimp [f, g]; exact he)
  have hn : extend a r f a ≠ 0 := by rw [extend_at_interface ha]; exact sin_ne_of_match h
  refine ⟨extend a r f, fun x => ?_, hn, fun u => ?_⟩
  · simpa only [neg_one_mul] using extend_reflect (r := r) (s := -1) ha (f := f)
      (fun y => by simp [f]) x
  · constructor
    · rintro ⟨v', hv'⟩
      exact scalar_multiple ha hr hv' hv (by exact_mod_cast hn)
    · rintro ⟨c, rfl⟩
      exact ⟨_, hv.smul c⟩

/-! ## 6. The physical bound-state criterion -/

/-- Every nonzero square-integrable square-well solution has energy strictly between the
well bottom and the exterior potential. Neither threshold is an eigenvalue.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the interface argument is derived here. -/
public theorem energy_mem_band {m ħ a V E : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (he : E ∈ finiteSquareWellEnergies m ħ a V) : E ∈ Ioo (-V) 0 := by
  obtain ⟨u, hn, hu⟩ := he
  obtain ⟨v, hv⟩ := (solution_iff_layers hm hh ha u).mp hu
  let d := 2 * m * (0 - E) / ħ ^ 2
  have hd : 0 < d := by
    by_contra! hd
    exact hn (hv.zero_of_nonpos_exterior ha hd)
  have hv' : LayerSolution a (2 * m * (-V - E) / ħ ^ 2) (√d ^ 2) u v := by
    simpa only [sq_sqrt hd.le] using hv
  constructor
  · by_contra! hle
    exact hn (hv'.zero_of_nonneg_interior ha (sqrt_pos.mpr hd)
      (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) (sq_nonneg _)))
  · by_contra! hle
    exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg _))

private theorem match_units (z : ℝ) {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ((cos z ≠ 0 ∧ (k * a) * tan z = a * r) ↔ -k * sin z + r * cos z = 0) ∧
    ((sin z ≠ 0 ∧ -(k * a) * cot z = a * r) ↔ cos z + r * (sin z / k) = 0) := by
  rw [show -(k * a) = a * -k by ring, mul_comm k a, mul_assoc, mul_assoc,
    mul_right_inj' ha.ne', mul_right_inj' ha.ne', tan_eq_sin_div_cos, cot_eq_cos_div_sin]
  constructor
  · constructor
    · rintro ⟨h, he⟩
      field_simp [h] at he
      linarith
    · intro he
      have hc : cos z ≠ 0 := by
        intro hc
        have h := (mul_eq_zero.mp (by simpa [hc] using he : -k * sin z = 0)).resolve_left
          (neg_ne_zero.mpr hk.ne')
        simpa [hc, h] using sin_sq_add_cos_sq z
      exact ⟨hc, by field_simp [hc]; linarith⟩
  · constructor
    · rintro ⟨h, he⟩
      field_simp [h] at he
      field_simp [hk.ne']
      linarith
    · intro he
      have hs : sin z ≠ 0 := by
        intro hs
        have hc : cos z = 0 := by simpa [hs] using he
        simpa [hs, hc] using sin_sq_add_cos_sq z
      refine ⟨hs, ?_⟩
      field_simp [hs]
      field_simp [hk.ne'] at he
      linarith

private theorem parity_exclusive {f : ℝ → ℂ} (hn : f ≠ 0) (he : Function.Even f)
    (ho : Function.Odd f) : False := by
  apply hn
  funext x
  change f x = 0
  linear_combination ((ho x) - (he x)) / 2

/-- For an energy in the open physical band, the two matching equations characterize the
even and odd bound states separately. Either condition gives a real parity generator
of the entire complex solution space, and at least one is necessary for a bound energy.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38) (matching),
and §2.3.3 (nondegeneracy of bound states in one dimension),
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem band_spectrum {m ħ a V E : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (hV : 0 < V) (he : E ∈ Ioo (-V) 0) :
    let z := finiteSquareWellPhase m ħ a V E
    let q := finiteSquareWellDepthPhase m ħ a V
    let P := cos z ≠ 0 ∧ z * tan z = √(q ^ 2 - z ^ 2)
    let Q := sin z ≠ 0 ∧ -z * cot z = √(q ^ 2 - z ^ 2)
    (E ∈ finiteSquareWellEnergies m ħ a V ↔ P ∨ Q) ∧
    (E ∈ finiteSquareWellEnergies m ħ a V → ∃ φ : ℝ → ℝ,
      IsFiniteSquareWellBoundState m ħ a V E (fun x => (φ x : ℂ)) ∧
      (Function.Even φ ∨ Function.Odd φ) ∧
      ∀ ψ : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V E ψ ↔ ∃ c : ℂ, ψ = c • (fun x => (φ x : ℂ))) ∧
    ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V E ψ ∧ Function.Even ψ) ↔ P) ∧
    ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V E ψ ∧ Function.Odd ψ) ↔ Q) := by
  intro z q P Q
  let k := √(2 * m * (E + V)) / ħ
  let r := √(2 * m * (0 - E)) / ħ
  have hs : 0 < E + V := by linarith [he.1]
  have ht : 0 < 0 - E := by linarith [he.2]
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hk₂ : k ^ 2 = 2 * m * (E + V) / ħ ^ 2 := by dsimp [k]; rw [div_pow, sq_sqrt (by positivity)]
  have hr₂ : r ^ 2 = 2 * m * (0 - E) / ħ ^ 2 := by dsimp [r]; rw [div_pow, sq_sqrt (by positivity)]
  have hb : -(k ^ 2) = 2 * m * (-V - E) / ħ ^ 2 := by rw [hk₂]; ring
  have layer (u : ℝ → ℂ) := solution_iff_layers (V₀ := V) (E := E) hm hh ha u
  simp only [← hb, ← hr₂] at layer
  have hz : z = k * a := by dsimp [z, k, finiteSquareWellPhase]; ring
  have hq : q ^ 2 = a ^ 2 * (2 * m * V) / ħ ^ 2 := by
    dsimp [q, finiteSquareWellDepthPhase]; rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  have hroot : √(q ^ 2 - z ^ 2) = a * r := by
    have H : q ^ 2 - z ^ 2 = (a * r) ^ 2 := by
      rw [hz, hq, mul_pow, mul_pow, hk₂, hr₂]; ring
    rw [H, sqrt_sq (mul_nonneg ha.le hr.le)]
  obtain ⟨hPe, hQo⟩ := match_units (k * a) (r := r) ha hk
  have hP : P ↔ -k * sin (k * a) + r * cos (k * a) = 0 := by
    dsimp only [P]
    rw [hroot, hz]
    exact hPe
  have hQ : Q ↔ cos (k * a) + r * (sin (k * a) / k) = 0 := by
    dsimp only [Q]
    rw [hroot, hz]
    exact hQo
  let G := fun φ : ℝ → ℝ => IsFiniteSquareWellBoundState m ħ a V E (fun x => (φ x : ℂ)) ∧
    ∀ u : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V E u ↔ ∃ c : ℂ, u = c • (fun x => (φ x : ℂ))
  have gen (φ : ℝ → ℝ) (hn : φ a ≠ 0) (hg : ∀ u : ℝ → ℂ,
      (∃ v, LayerSolution a (-(k ^ 2)) (r ^ 2) u v) ↔ ∃ c : ℂ, u = c • (fun x => (φ x : ℂ))) :
      G φ := by
    have span (u : ℝ → ℂ) := (layer u).trans (hg u)
    refine ⟨⟨fun h => hn (by simpa using congrFun h a),
      (span _).mpr ⟨1, (one_smul _ _).symm⟩⟩, span⟩
  have even (h : P) : ∃ φ, G φ ∧ Function.Even φ := by
    obtain ⟨φ, hp, hn, hg⟩ := even_generator ha hk hr (hP.mp h)
    exact ⟨φ, gen φ hn hg, hp⟩
  have odd (h : Q) : ∃ φ, G φ ∧ Function.Odd φ := by
    obtain ⟨φ, hp, hn, hg⟩ := odd_generator ha hk hr (hQ.mp h)
    exact ⟨φ, gen φ hn hg, hp⟩
  have necessary (h : E ∈ finiteSquareWellEnergies m ħ a V) : P ∨ Q := by
    obtain ⟨u, hn, hu⟩ := h
    obtain ⟨v, hv⟩ := (layer u).mp hu
    exact (hv.matching_necessary ha hk hr hn).imp hP.mpr hQ.mpr
  refine ⟨⟨necessary, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro (hp | hq')
    · obtain ⟨_, g, _⟩ := even hp; exact ⟨_, g.1⟩
    · obtain ⟨_, g, _⟩ := odd hq'; exact ⟨_, g.1⟩
  · intro he'
    rcases necessary he' with hp | hq'
    · obtain ⟨φ, g, h⟩ := even hp; exact ⟨φ, g.1, .inl h, g.2⟩
    · obtain ⟨φ, g, h⟩ := odd hq'; exact ⟨φ, g.1, .inr h, g.2⟩
  · rintro ⟨u, hu, hue⟩
    refine (necessary ⟨u, hu⟩).resolve_right fun hq' => ?_
    obtain ⟨φ, g, ho⟩ := odd hq'
    obtain ⟨c, hc⟩ := (g.2 u).mp hu.2
    apply parity_exclusive hu.1 hue
    intro x; simp [hc, Pi.smul_apply, ho x]
  · intro hp
    obtain ⟨φ, g, he'⟩ := even hp
    exact ⟨_, g.1, fun x => by simp [he' x]⟩
  · rintro ⟨u, hu, huo⟩
    refine (necessary ⟨u, hu⟩).resolve_left fun hp => ?_
    obtain ⟨φ, g, he'⟩ := even hp
    obtain ⟨c, hc⟩ := (g.2 u).mp hu.2
    apply parity_exclusive hu.1 _ huo
    intro x; simp [hc, Pi.smul_apply, he' x]
  · intro hq'
    obtain ⟨φ, g, ho⟩ := odd hq'
    exact ⟨_, g.1, fun x => by simp [ho x]⟩

end FiniteSquareWell
