/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Capture into spin–orbit resonance

The averaged rotation of a satellite near a spin–orbit resonance follows the damped pendulum
equation $\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$. The main result,
`goldreich_peale_spin_orbit_resonance_capture`, gives the limit for weak tidal torques of the
fraction of separatrix crossings that end in libration, shows that without damping almost none do,
and expands the coefficients $H(1, e)$ and $H(3/2, e)$ in the eccentricity.
-/

open Filter Set MeasureTheory Asymptotics Real
open scoped Topology

namespace WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

/-- **Hansen-type coefficient of a Keplerian orbit.** For an orbit of eccentricity $0 \le e < 1$
with semi-major axis $a$, radius $r$, true anomaly $f$ and mean anomaly $\mathcal{M}$,

$$
H(p, e) = \frac{1}{2\pi}\int_0^{2\pi}\left(\frac{a}{r}\right)^3
  \cos(2f - 2p\mathcal{M})\,d\mathcal{M}.
$$

The definition writes this integral over the eccentric anomaly $E$, with $a/r = 1/(1 - e\cos E)$,
$\mathcal{M} = E - e\sin E$, $d\mathcal{M} = (1 - e\cos E)\,dE$,
$\cos f = (\cos E - e)/(1 - e\cos E)$ and $\sin f = \sqrt{1 - e^2}\sin E/(1 - e\cos E)$. -/
@[expose] public noncomputable def spinOrbitH (p e : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ E in (0 : ℝ)..(2 * Real.pi),
    (1 / (1 - e * Real.cos E)) ^ 3 *
      ((((Real.cos E - e) / (1 - e * Real.cos E)) ^ 2 -
          (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)) ^ 2) *
          Real.cos (2 * p * (E - e * Real.sin E)) +
        2 * (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)) *
          ((Real.cos E - e) / (1 - e * Real.cos E)) *
          Real.sin (2 * p * (E - e * Real.sin E))) *
      (1 - e * Real.cos E)

/-- **Capture into libration.** For a resonance frequency $\omega_0$ and torque coefficients $a_0$
and $b$, the energy offset $\delta$ is captured if every solution $\gamma$, defined for all real
times, of the averaged equation
$\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$ with
$\gamma(0) = -\pi/2$ and $\dot\gamma(0) = \sqrt{2\delta}$ is bounded for $t \ge 0$. For
$\delta > 0$ such a solution starts with energy
$\dot\gamma^2/2 - \frac{\omega_0^2}{4}\cos 2\gamma$ exceeding the separatrix level
$\omega_0^2/4$ by $\delta$. -/
@[expose] public def IsCapturedAt (ω₀ a₀ b δ : ℝ) : Prop :=
  ∀ γ w : ℝ → ℝ, γ 0 = -(Real.pi / 2) → w 0 = Real.sqrt (2 * δ) →
    (∀ t, HasDerivAt γ (w t) t) →
    (∀ t, HasDerivAt w (-(ω₀ ^ 2 / 2) * Real.sin (2 * γ t) - a₀ - b * w t) t) →
    ∃ B, ∀ t ≥ 0, |γ t| ≤ B

/-- **Capture fraction.** The Lebesgue measure of the captured energy offsets
$\delta \in (0, \pi a_0 + 2b\omega_0]$, divided by $\pi a_0 + 2b\omega_0$. When this length is
positive, the fraction is the probability of capture for an offset uniformly distributed over the
interval, which models a crossing of the separatrix at a uniformly distributed phase. -/
@[expose] public noncomputable def captureFraction (ω₀ a₀ b : ℝ) : ℝ :=
  (volume {δ | δ ∈ Ioc 0 (Real.pi * a₀ + 2 * b * ω₀) ∧ IsCapturedAt ω₀ a₀ b δ}).toReal /
    (Real.pi * a₀ + 2 * b * ω₀)

/-! ### First exits -/

private lemma le_of_deriv_nonpos {F F' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hF : ∀ u, HasDerivAt F (F' u) u) (h : ∀ u ∈ Icc s t, F' u ≤ 0) : F t ≤ F s := by
  have hanti : AntitoneOn F (Icc s t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u _ => (hF u).continuousAt.continuousWithinAt)
      (fun u _ => (hF u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hF u).deriv]
        exact h u (interior_subset hu))
  exact hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

private lemma le_of_deriv_nonneg {F F' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hF : ∀ u, HasDerivAt F (F' u) u) (h : ∀ u ∈ Icc s t, 0 ≤ F' u) : F s ≤ F t := by
  have := le_of_deriv_nonpos (F := fun u => -F u) hst (fun u => (hF u).neg)
    fun u hu => neg_nonpos.2 (h u hu)
  exact neg_le_neg_iff.1 this

/-- Let `U` be an open set of times inside a closed set `V`. If `t₀ ∈ U` and some later time is not
in `U`, there is a first such time `T`; the times up to it lie in `V`. -/
private lemma exists_first_exit {U V : Set ℝ} (hU : IsOpen U) (hV : IsClosed V) (hUV : U ⊆ V)
    {t₀ : ℝ} (h₀ : t₀ ∈ U) (h : ∃ t, t₀ ≤ t ∧ t ∉ U) :
    ∃ T, t₀ < T ∧ T ∉ U ∧ (∀ s ∈ Ico t₀ T, s ∈ U) ∧ ∀ s ∈ Icc t₀ T, s ∈ V := by
  obtain ⟨t, ht₀, ht⟩ := h
  have hbd : BddBelow (Uᶜ ∩ Ici t₀) := ⟨t₀, fun x hx => hx.2⟩
  have hmem := (hU.isClosed_compl.inter isClosed_Ici).csInf_mem ⟨t, ht, ht₀⟩ hbd
  set T := sInf (Uᶜ ∩ Ici t₀)
  have hT : t₀ < T := lt_of_le_of_ne hmem.2 fun h' => hmem.1 (h' ▸ h₀)
  have hin : Ico t₀ T ⊆ U := fun s hs => by
    by_contra hsU
    exact absurd (csInf_le hbd ⟨hsU, hs.1⟩) (not_le.2 hs.2)
  refine ⟨T, hT, hmem.1, hin, ?_⟩
  rw [← closure_Ico hT.ne]
  exact fun s hs => closure_minimal (hin.trans hUV) hV hs

/-- Let `g' = v` with `g t₀ < α` and `0 < v t₀`. If `v > m > 0` holds as long as `g ≤ α` and
`v ≥ 0`, then `g` reaches `α`, with `v > m` until then. -/
private lemma exists_passage {g v : ℝ → ℝ} {t₀ m α : ℝ} (hg : ∀ t, HasDerivAt g (v t) t)
    (hv : Continuous v) (hm : 0 < m) (hα : g t₀ < α) (hv0 : 0 < v t₀)
    (H : ∀ t, t₀ ≤ t → (∀ s ∈ Icc t₀ t, 0 ≤ v s ∧ g s ≤ α) → m < v t) :
    ∃ T, t₀ ≤ T ∧ g T = α ∧ ∀ s ∈ Icc t₀ T, m < v s ∧ g s ≤ α := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hU : IsOpen ({t | 0 < v t} ∩ {t | g t < α}) :=
    (isOpen_lt continuous_const hv).inter (isOpen_lt hgc continuous_const)
  have hV : IsClosed ({t | 0 ≤ v t} ∩ {t | g t ≤ α}) :=
    (isClosed_le continuous_const hv).inter (isClosed_le hgc continuous_const)
  have hex : ∃ t, t₀ ≤ t ∧ t ∉ {t | 0 < v t} ∩ {t | g t < α} := by
    by_contra hno
    push Not at hno
    have hv' : ∀ t, t₀ ≤ t → m < v t := fun t ht =>
      H t ht fun s hs => ⟨(hno s hs.1).1.le, (hno s hs.1).2.le⟩
    have ht : t₀ ≤ t₀ + (α - g t₀) / m := by
      have : 0 ≤ (α - g t₀) / m := div_nonneg (by linarith) hm.le
      linarith
    have key := le_of_deriv_nonneg (F := fun s => g s - m * s) ht
      (fun u => (hg u).sub ((hasDerivAt_id u).const_mul m))
      fun u hu => by linarith [hv' u hu.1]
    have h2 : g (t₀ + (α - g t₀) / m) < α := (hno _ ht).2
    have h3 : m * (t₀ + (α - g t₀) / m) = m * t₀ + (α - g t₀) := by field_simp
    simp only [h3] at key
    linarith
  obtain ⟨T, hT, hTU, -, hTV⟩ := exists_first_exit hU hV
    (inter_subset_inter (fun t (h : 0 < v t) => h.le) fun t (h : g t < α) => h.le) ⟨hv0, hα⟩ hex
  have hm' : ∀ s ∈ Icc t₀ T, m < v s := fun s hs =>
    H s hs.1 fun u hu => hTV u ⟨hu.1, hu.2.trans hs.2⟩
  have hTT : T ∈ Icc t₀ T := right_mem_Icc.2 hT.le
  refine ⟨T, hT.le, le_antisymm (hTV T hTT).2 (not_lt.1 fun h => hTU ⟨hm.trans (hm' T hTT), h⟩),
    fun s hs => ⟨hm' s hs, (hTV s hs).2⟩⟩

/-! ### The equation with unit frequency -/

/-- `γ` solves `γ'' + sin (2 * γ) / 2 = -a - b * γ'` on the whole line, with `w = γ'`. -/
private structure IsSol (a b : ℝ) (γ w : ℝ → ℝ) : Prop where
  pos : ∀ t, HasDerivAt γ (w t) t
  vel : ∀ t, HasDerivAt w (-(sin (2 * γ t) / 2) - a - b * w t) t

/-- The energy `γ' ^ 2 / 2 - cos γ ^ 2 / 2 + a * γ`. -/
private noncomputable def energy (a : ℝ) (γ w : ℝ → ℝ) (t : ℝ) : ℝ :=
  w t ^ 2 / 2 - cos (γ t) ^ 2 / 2 + a * γ t

variable {a b c δ : ℝ} {γ w : ℝ → ℝ}

private lemma IsSol.continuous_pos (h : IsSol a b γ w) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h.pos t).continuousAt

private lemma IsSol.continuous_vel (h : IsSol a b γ w) : Continuous w :=
  continuous_iff_continuousAt.2 fun t => (h.vel t).continuousAt

private lemma IsSol.hasDerivAt_energy (h : IsSol a b γ w) (t : ℝ) :
    HasDerivAt (energy a γ w) (-b * w t ^ 2) t := by
  refine ((((h.vel t).pow 2).div_const 2).sub ((((h.pos t).cos).pow 2).div_const 2)
    |>.add ((h.pos t).const_mul a)).congr_deriv ?_
  rw [sin_two_mul]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The energy plus `b * Φ γ` does not increase while `Φ' (γ) * γ' ≤ γ' ^ 2`. -/
private lemma IsSol.energy_add_le (h : IsSol a b γ w) (hb : 0 ≤ b) {Φ φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (φ x) x) {s t : ℝ} (hst : s ≤ t)
    (hle : ∀ u ∈ Icc s t, φ (γ u) * w u ≤ w u ^ 2) :
    energy a γ w t + b * Φ (γ t) ≤ energy a γ w s + b * Φ (γ s) := by
  refine le_of_deriv_nonpos (F := fun u => energy a γ w u + b * Φ (γ u)) hst
    (fun u => (h.hasDerivAt_energy u).add (((hΦ (γ u)).comp u (h.pos u)).const_mul b))
    fun u hu => ?_
  have := mul_le_mul_of_nonneg_left (hle u hu) hb
  linarith

/-- The energy plus `b * Φ γ` does not decrease while `γ' ^ 2 ≤ Φ' (γ) * γ'`. -/
private lemma IsSol.le_energy_add (h : IsSol a b γ w) (hb : 0 ≤ b) {Φ φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (φ x) x) {s t : ℝ} (hst : s ≤ t)
    (hle : ∀ u ∈ Icc s t, w u ^ 2 ≤ φ (γ u) * w u) :
    energy a γ w s + b * Φ (γ s) ≤ energy a γ w t + b * Φ (γ t) := by
  refine le_of_deriv_nonneg (F := fun u => energy a γ w u + b * Φ (γ u)) hst
    (fun u => (h.hasDerivAt_energy u).add (((hΦ (γ u)).comp u (h.pos u)).const_mul b))
    fun u hu => ?_
  have := mul_le_mul_of_nonneg_left (hle u hu) hb
  linarith

private lemma IsSol.energy_anti (h : IsSol a b γ w) (hb : 0 ≤ b) {s t : ℝ} (hst : s ≤ t) :
    energy a γ w t ≤ energy a γ w s :=
  le_of_deriv_nonpos hst h.hasDerivAt_energy fun u _ => by nlinarith [sq_nonneg (w u)]

private lemma sq_vel (a : ℝ) (γ w : ℝ → ℝ) (t : ℝ) :
    w t ^ 2 = 2 * energy a γ w t + cos (γ t) ^ 2 - 2 * a * γ t := by
  unfold energy
  ring

private lemma energy_zero (hδ : 0 ≤ δ) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ)) :
    energy a γ w 0 = δ - a * π / 2 := by
  unfold energy
  rw [h0, hw, sq_sqrt (by linarith), cos_neg, cos_pi_div_two]
  ring

private lemma le_cos_of_mem {x : ℝ} (hx : x ∈ Icc (-(π / 2)) 0) :
    2 / π * (x + π / 2) ≤ cos x := by
  have := mul_le_sin (x := x + π / 2) (by linarith [hx.1]) (by linarith [hx.2])
  rwa [sin_add_pi_div_two] at this

private lemma neg_le_sq_sub {σ y : ℝ} (hσ : 0 ≤ σ) (hy : 2 / π * σ ≤ y) :
    -(c ^ 2 * π ^ 2 / 8) ≤ y ^ 2 / 2 - c * σ := by
  have h1 : (2 / π * σ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
  have h2 : (2 / π * σ - c * π / 2) ^ 2 =
      (2 / π * σ) ^ 2 - 2 * c * σ + c ^ 2 * π ^ 2 / 4 := by
    field_simp
    ring
  nlinarith [sq_nonneg (2 / π * σ - c * π / 2)]

/-- If `(a + 2 * b) ^ 2 * π ^ 2 / 8 < δ ≤ 3 / 2`, the solution with `γ 0 = -π / 2` and
`γ' 0 = √(2 * δ)` rises to `0`. -/
private lemma IsSol.reach_zero (h : IsSol a b γ w) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 3) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    (hbig : (a + 2 * b) ^ 2 * π ^ 2 / 8 < δ) :
    ∃ T, 0 ≤ T ∧ γ T = 0 ∧ ∀ s ∈ Icc 0 T, 0 < w s ∧ γ s ∈ Icc (-(π / 2)) 0 := by
  have hpi := pi_pos
  have hmono : ∀ t, (∀ s ∈ Icc 0 t, 0 ≤ w s ∧ γ s ≤ 0) → ∀ s ∈ Icc 0 t, -(π / 2) ≤ γ s :=
    fun t H s hs => by
      rw [← h0]
      exact le_of_deriv_nonneg hs.1 h.pos fun u hu => (H u ⟨hu.1, hu.2.trans hs.2⟩).1
  obtain ⟨T, hT0, hT, hTs⟩ := exists_passage (t₀ := 0) (α := 0)
    (m := √(δ - (a + 2 * b) ^ 2 * π ^ 2 / 8)) h.pos h.continuous_vel
    (sqrt_pos.2 (by linarith)) (by rw [h0]; linarith) (by rw [hw]; positivity)
    (fun t ht H => by
      have hlow := hmono t H
      have htt : t ∈ Icc 0 t := right_mem_Icc.2 ht
      have key := h.le_energy_add hb.le (Φ := fun x => 2 * x) (φ := fun _ => 2)
        (fun x => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) ht fun u hu => by
          have e1 := sq_vel a γ w u
          have e2 := h.energy_anti hb.le hu.1
          have e3 := mul_le_mul_of_nonneg_left (hlow u hu) ha.le
          rw [energy_zero hδ.le h0 hw] at e2
          have e4 := abs_le_of_sq_le_sq' (by nlinarith [cos_sq_le_one (γ u)] : w u ^ 2 ≤ 2 ^ 2)
            (by norm_num)
          nlinarith [(H u hu).1, e4.2]
      have hsq := sq_vel a γ w t
      have hhump := neg_le_sq_sub (c := a + 2 * b) (by linarith [hlow t htt])
        (le_cos_of_mem ⟨hlow t htt, (H t htt).2⟩)
      rw [energy_zero hδ.le h0 hw, h0] at key
      rw [← sqrt_sq (H t htt).1]
      exact sqrt_lt_sqrt (by linarith) (by nlinarith))
  have hpos : ∀ s ∈ Icc 0 T, 0 < w s := fun s hs => (sqrt_nonneg _).trans_lt (hTs s hs).1
  exact ⟨T, hT0, hT, fun s hs => ⟨hpos s hs,
    hmono T (fun u hu => ⟨(hpos u hu).le, (hTs u hu).2⟩) s hs, (hTs s hs).2⟩⟩

/-- If the solution with `γ 0 = -π / 2` and `γ' 0 = √(2 * δ)` reaches `π / 2` and stays between
these two angles until then, then `δ ≥ π * a + 2 * b`. -/
private lemma IsSol.le_of_eq_pi_div_two (h : IsSol a b γ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ)) {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ s ∈ Icc 0 T, γ s ∈ Icc (-(π / 2)) (π / 2)) (hγT : γ T = π / 2) :
    π * a + 2 * b ≤ δ := by
  have hT1 : a * (π / 2) ≤ energy a γ w T := by
    unfold energy
    rw [hγT, cos_pi_div_two]
    nlinarith [sq_nonneg (w T)]
  have key := h.energy_add_le hb hasDerivAt_sin hT fun u hu => by
    have e1 := sq_vel a γ w u
    have e2 := h.energy_anti hb hu.2
    have e3 := mul_le_mul_of_nonneg_left (hγ u hu).2 ha
    have hc := cos_nonneg_of_mem_Icc (hγ u hu)
    have e4 : cos (γ u) ≤ |w u| := (le_abs_self _).trans (sq_le_sq.1 (by linarith))
    rw [← sq_abs (w u), sq]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc).trans
      (mul_le_mul_of_nonneg_right e4 (abs_nonneg _))
  rw [hγT, h0, energy_zero hδ h0 hw, sin_neg, sin_pi_div_two] at key
  linarith

/-! ### Capture -/

/-- If `(a + 2 * b) ^ 2 * π ^ 2 / 8 < δ`, `δ < π * a + 2 * b` and
`δ < 4 * b - 2 * b * (κ * π + κ ^ 2)` with `κ = √(2 * π * a)`, the solution with `γ 0 = -π / 2` and
`γ' 0 = √(2 * δ)` stays between `-π / 2` and `π / 2`. -/
private lemma IsSol.capture (h : IsSol a b γ w) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 3) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    (hbig : (a + 2 * b) ^ 2 * π ^ 2 / 8 < δ) (hM : δ < π * a + 2 * b)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκa : κ ^ 2 = 2 * π * a)
    (h4 : δ < 4 * b - 2 * b * (κ * π + κ ^ 2)) : ∀ t, 0 ≤ t → |γ t| ≤ π / 2 := by
  have hpi := pi_pos
  obtain ⟨T₁, hT₁0, hT₁, hq⟩ := h.reach_zero ha hb hδ hδ1 h0 hw hbig
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht0, ht⟩ := hcon
  have htT₁ : T₁ ≤ t := by
    by_contra hlt
    have := (hq t ⟨ht0, (not_le.1 hlt).le⟩).2
    rw [abs_of_nonpos this.2] at ht
    linarith [this.1]
  -- the exit time `T` from the well
  obtain ⟨T, hT₁T, hTU, -, hTV⟩ := exists_first_exit (t₀ := T₁)
    (isOpen_Ioo.preimage h.continuous_pos) (isClosed_Icc.preimage h.continuous_pos)
    (preimage_mono (Ioo_subset_Icc_self (a := -(π / 2)) (b := π / 2)))
    (by rw [mem_preimage, hT₁]; constructor <;> linarith)
    ⟨t, htT₁, fun h' => absurd (abs_lt.2 h') (not_lt.2 ht.le)⟩
  have hin : ∀ s ∈ Icc 0 T, γ s ∈ Icc (-(π / 2)) (π / 2) := fun s hs => by
    rcases le_total s T₁ with h' | h'
    · have := (hq s ⟨hs.1, h'⟩).2
      exact ⟨this.1, by linarith [this.2]⟩
    · exact hTV s ⟨h', hs.2⟩
  have hT0 : 0 ≤ T := hT₁0.trans hT₁T.le
  have hTT := hin T (right_mem_Icc.2 hT0)
  rcases hTT.2.eq_or_lt with hγT | hγT
  · linarith [h.le_of_eq_pi_div_two ha.le hb.le hδ.le h0 hw hT0 hin hγT]
  -- the solution is back at `-π / 2`
  replace hγT : γ T = -(π / 2) := le_antisymm (not_lt.1 fun h' => hTU ⟨h', hγT⟩) hTT.1
  -- the first zero `S` of the velocity after `T₁`
  have hnot : ¬∀ s ∈ Icc T₁ T, 0 ≤ w s := fun h' => by
    have := le_of_deriv_nonneg hT₁T.le h.pos h'
    rw [hT₁, hγT] at this
    linarith
  obtain ⟨S, hT₁S, hSU, -, hSV⟩ := exists_first_exit (t₀ := T₁) (U := {t | 0 < w t})
    (V := {t | 0 ≤ w t}) (isOpen_lt continuous_const h.continuous_vel)
    (isClosed_le continuous_const h.continuous_vel) (fun t (ht : 0 < w t) => ht.le)
    (hq T₁ (right_mem_Icc.2 hT₁0)).1 (by
      by_contra hno
      push Not at hno
      exact hnot fun s hs => le_of_lt (hno s hs.1))
  have hST : S ≤ T := by
    by_contra h'
    exact hnot fun s hs => hSV s ⟨hs.1, hs.2.trans (not_le.1 h').le⟩
  have hwS : w S = 0 := le_antisymm (not_lt.1 hSU) (hSV S (right_mem_Icc.2 hT₁S.le))
  have hγS : 0 ≤ γ S := hT₁ ▸ le_of_deriv_nonneg hT₁S.le h.pos hSV
  have hS0 : 0 ≤ S := hT₁0.trans hT₁S.le
  have hSS := hin S ⟨hS0, hST⟩
  -- a lower bound for the speed on `[0, T]`
  have henT : -(a * (π / 2)) ≤ energy a γ w T := by
    unfold energy
    rw [hγT, cos_neg, cos_pi_div_two]
    nlinarith [sq_nonneg (w T)]
  have hspeed : ∀ s ∈ Icc 0 T, cos (γ s) ^ 2 - κ ^ 2 ≤ w s ^ 2 := fun s hs => by
    have e1 := sq_vel a γ w s
    have e2 := h.energy_anti hb.le hs.2
    have e3 := mul_le_mul_of_nonneg_left (hin s hs).2 ha.le
    rw [hκa]
    linarith
  have hφw : ∀ s ∈ Icc 0 T, |max (cos (γ s) - κ) 0 * w s| ≤ w s ^ 2 := fun s hs => by
    have hφ : max (cos (γ s) - κ) 0 ≤ |w s| := by
      refine max_le ?_ (abs_nonneg _)
      rcases le_total (cos (γ s)) κ with h' | h'
      · exact (sub_nonpos.2 h').trans (abs_nonneg _)
      · exact (le_abs_self _).trans (sq_le_sq.1 (by nlinarith [hspeed s hs]))
    rw [abs_mul, abs_of_nonneg (le_max_right _ _), ← sq_abs (w s), sq]
    exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
  -- the energy lost on the way up to `γ S` and on the way back
  have hcont : Continuous fun x => max (cos x - κ) 0 := by fun_prop
  have hΦ : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, max (cos y - κ) 0)
      (max (cos x - κ) 0) x := fun x => (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, max (cos y - κ) 0
  have k1 := h.energy_add_le hb.le hΦ hS0 fun s hs =>
    (le_abs_self _).trans (hφw s ⟨hs.1, hs.2.trans hST⟩)
  have k2 := h.energy_add_le hb.le (Φ := fun x => -Φ x) (φ := fun x => -max (cos x - κ) 0)
    (fun x => (hΦ x).neg) hST fun s hs => by
      rw [neg_mul]
      exact (neg_le_abs _).trans (hφw s ⟨hS0.trans hs.1, hs.2⟩)
  have k3 : Φ (-(π / 2)) - (sin (-(π / 2)) - κ * -(π / 2)) ≤ Φ (γ S) - (sin (γ S) - κ * γ S) :=
    le_of_deriv_nonneg (F := fun x => Φ x - (sin x - κ * x)) hSS.1
      (fun x => (hΦ x).sub ((hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul κ)))
      fun x _ => by linarith [le_max_left (cos x - κ) 0]
  have hsS : 1 - κ ^ 2 ≤ sin (γ S) := by
    have e1 := hspeed S ⟨hS0, hST⟩
    rw [hwS] at e1
    nlinarith [sin_sq_add_cos_sq (γ S), sin_le_one (γ S),
      sin_nonneg_of_nonneg_of_le_pi hγS (by linarith [hSS.2])]
  have k4 := mul_le_mul_of_nonneg_left hSS.2 hκ
  rw [h0, energy_zero hδ.le h0 hw] at k1
  rw [hγT] at k2
  rw [sin_neg, sin_pi_div_two] at k3
  have k6 := mul_le_mul_of_nonneg_left
    (by linarith : 2 - κ * π - κ ^ 2 ≤ Φ (γ S) - Φ (-(π / 2))) hb.le
  linarith

/-! ### Escape -/

/-- If `(a + 2 * b) ^ 2 * π ^ 2 / 8 < δ < π * a + 2 * b`, the solution with `γ 0 = -π / 2` and
`γ' 0 = √(2 * δ)` rises until some time `S`, before it reaches `π / 2`, and then falls to `0`. -/
private lemma IsSol.exists_turn (h : IsSol a b γ w) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 3) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    (hbig : (a + 2 * b) ^ 2 * π ^ 2 / 8 < δ) (hM : δ < π * a + 2 * b) :
    ∃ S T, 0 ≤ S ∧ S ≤ T ∧ γ T = 0 ∧ w T < 0 ∧ (∀ s ∈ Icc 0 S, 0 ≤ w s) ∧
      (∀ s ∈ Icc S T, w s ≤ 0) ∧ ∀ s ∈ Icc 0 T, γ s ∈ Icc (-(π / 2)) (π / 2) := by
  have hpi := pi_pos
  obtain ⟨T₁, hT₁0, hT₁, hq⟩ := h.reach_zero ha hb hδ hδ1 h0 hw hbig
  have hforce : ∀ s, γ s ∈ Icc 0 (π / 2) → -(sin (2 * γ s) / 2) - a ≤ -a := fun s hs => by
    linarith [sin_nonneg_of_nonneg_of_le_pi (x := 2 * γ s) (by linarith [hs.1])
      (by linarith [hs.2])]
  -- the velocity vanishes at a first time `S` after `T₁`, before `γ` reaches `π / 2`
  obtain ⟨S, hT₁S, hSU, hSU', hSV⟩ := exists_first_exit (t₀ := T₁)
    (U := {t | 0 < w t} ∩ {t | γ t < π / 2}) (V := {t | 0 ≤ w t} ∩ {t | γ t ≤ π / 2})
    ((isOpen_lt continuous_const h.continuous_vel).inter
      (isOpen_lt h.continuous_pos continuous_const))
    ((isClosed_le continuous_const h.continuous_vel).inter
      (isClosed_le h.continuous_pos continuous_const))
    (inter_subset_inter (fun t (h : 0 < w t) => h.le) fun t (h : γ t < π / 2) => h.le)
    ⟨(hq T₁ (right_mem_Icc.2 hT₁0)).1, show γ T₁ < π / 2 by linarith⟩ (by
      by_contra hno
      push Not at hno
      have hwT₁ : 0 < w T₁ := (hno T₁ le_rfl).1
      have hγ0 : ∀ s, T₁ ≤ s → γ s ∈ Icc 0 (π / 2) := fun s hs =>
        ⟨hT₁ ▸ le_of_deriv_nonneg hs h.pos fun u hu => le_of_lt (hno u hu.1).1,
          le_of_lt (hno s hs).2⟩
      have ht : T₁ ≤ T₁ + w T₁ / a := by linarith [div_nonneg hwT₁.le ha.le]
      have := le_of_deriv_nonpos (F := fun s => w s + a * s) ht
        (fun u => (h.vel u).add ((hasDerivAt_id u).const_mul a)) fun u hu => by
          have e1 := hforce u (hγ0 u hu.1)
          have e2 : 0 ≤ b * w u := mul_nonneg hb.le (le_of_lt (hno u hu.1).1)
          linarith
      have e3 : a * (T₁ + w T₁ / a) = a * T₁ + w T₁ := by field_simp
      simp only [e3] at this
      have e4 : 0 < w (T₁ + w T₁ / a) := (hno _ ht).1
      linarith)
  have hS0 : 0 ≤ S := hT₁0.trans hT₁S.le
  have hSS : S ∈ Icc T₁ S := right_mem_Icc.2 hT₁S.le
  have hwS : ∀ s ∈ Icc 0 S, 0 ≤ w s := fun s hs => by
    rcases le_total s T₁ with h' | h'
    · exact (hq s ⟨hs.1, h'⟩).1.le
    · exact (hSV s ⟨h', hs.2⟩).1
  have hγS : ∀ s ∈ Icc 0 S, γ s ∈ Icc (-(π / 2)) (π / 2) := fun s hs => by
    refine ⟨h0 ▸ le_of_deriv_nonneg hs.1 h.pos fun u hu => hwS u ⟨hu.1, hu.2.trans hs.2⟩, ?_⟩
    exact (le_of_deriv_nonneg hs.2 h.pos fun u hu => hwS u ⟨hs.1.trans hu.1, hu.2⟩).trans
      (hSV S hSS).2
  have hγSlt : γ S < π / 2 := lt_of_le_of_ne (hSV S hSS).2 fun h' => by
    linarith [h.le_of_eq_pi_div_two ha.le hb.le hδ.le h0 hw hS0 hγS h']
  have hwS' : w S = 0 :=
    le_antisymm (not_lt.1 fun h' => hSU ⟨h', hγSlt⟩) (hSV S hSS).1
  have hγSpos : 0 < γ S := by
    have hmono : StrictMonoOn γ (Icc T₁ S) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_pos.continuousOn fun u hu => by
        rw [interior_Icc] at hu
        rw [(h.pos u).deriv]
        exact (hSU' u ⟨hu.1.le, hu.2⟩).1
    exact hT₁ ▸ hmono (left_mem_Icc.2 hT₁S.le) hSS hT₁S
  -- then `γ` decreases until it reaches `0`
  obtain ⟨T, hST, hTU, -, hTV⟩ := exists_first_exit (t₀ := S)
    (isOpen_Ioo.preimage h.continuous_pos) (isClosed_Icc.preimage h.continuous_pos)
    (preimage_mono (Ioo_subset_Icc_self (a := 0) (b := π / 2))) ⟨hγSpos, hγSlt⟩ (by
      by_contra hno
      push Not at hno
      set t₁ := S + (b * γ S + 1) / a
      have ht₁ : S ≤ t₁ := by
        have : 0 ≤ (b * γ S + 1) / a := by positivity
        linarith
      have hat₁ : a * t₁ = a * S + (b * γ S + 1) := by
        simp only [t₁]
        field_simp
      have hw1 : ∀ t, t₁ ≤ t → w t ≤ -1 := fun t ht => by
        have e1 := le_of_deriv_nonpos (F := fun s => w s + b * γ s + a * s) (ht₁.trans ht)
          (fun u => ((h.vel u).add ((h.pos u).const_mul b)).add ((hasDerivAt_id u).const_mul a))
          fun u hu => by linarith [hforce u (Ioo_subset_Icc_self (hno u hu.1))]
        simp only [hwS'] at e1
        have e2 := mul_pos hb (hno t (ht₁.trans ht)).1
        have e3 := mul_le_mul_of_nonneg_left ht ha.le
        linarith
      have ht₂ : t₁ ≤ t₁ + π / 2 := by linarith
      have := le_of_deriv_nonpos (F := fun s => γ s + s) ht₂
        (fun u => (h.pos u).add (hasDerivAt_id u)) fun u hu => by linarith [hw1 u hu.1]
      have e4 := (hno _ (ht₁.trans ht₂)).1
      have e5 := (hno _ ht₁).2
      linarith)
  have hTT : T ∈ Icc S T := right_mem_Icc.2 hST.le
  have hneg : ∀ s ∈ Ioc S T, w s < 0 := fun s hs => by
    have hanti : StrictAntiOn (fun t => rexp (b * t) * w t) (Icc S T) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (by have := h.continuous_vel; fun_prop) fun u hu => by
        have hd : HasDerivAt (fun t => rexp (b * t) * w t)
            (rexp (b * u) * (-(sin (2 * γ u) / 2) - a)) u :=
          ((((hasDerivAt_id u).const_mul b).exp).mul (h.vel u)).congr_deriv (by
            simp only [id_eq, mul_one]
            ring)
        rw [hd.deriv]
        exact mul_neg_of_pos_of_neg (exp_pos _)
          (by linarith [hforce u (hTV u (interior_subset hu))])
    have := hanti (left_mem_Icc.2 hST.le) ⟨hs.1.le, hs.2⟩ hs.1
    simp only [hwS', mul_zero] at this
    exact neg_of_mul_neg_right this (exp_pos _).le
  have hneg' : ∀ s ∈ Icc S T, w s ≤ 0 := fun s hs => by
    rcases hs.1.eq_or_lt with h' | h'
    · rw [← h', hwS']
    · exact (hneg s ⟨h', hs.2⟩).le
  have hγT : γ T < π / 2 := (le_of_deriv_nonpos hST.le h.pos hneg').trans_lt hγSlt
  refine ⟨S, T, hS0, hST.le, le_antisymm (not_lt.1 fun h' => hTU ⟨h', hγT⟩) (hTV T hTT).1,
    hneg T ⟨hST, le_rfl⟩, hwS, hneg', fun s hs => ?_⟩
  rcases le_total s S with h' | h'
  · exact hγS s ⟨hs.1, h'⟩
  · have := hTV s ⟨h', hs.2⟩
    exact ⟨by linarith [this.1], this.2⟩

/-- If moreover `δ` exceeds `4 * b + 2 * b * π * √(2 * δ) + a ^ 2 * π ^ 2 / 8` by more than `c`, the
solution comes back to `-π / 2` with velocity at most `-√(2 * c)`. -/
private lemma IsSol.exists_return (h : IsSol a b γ w) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 3) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    (hbig : (a + 2 * b) ^ 2 * π ^ 2 / 8 < δ) (hM : δ < π * a + 2 * b) (hc0 : 0 < c)
    (hc : c < δ - 4 * b - 2 * b * π * √(2 * δ) - a ^ 2 * π ^ 2 / 8) :
    ∃ T, 0 ≤ T ∧ γ T = -(π / 2) ∧ √(2 * c) ≤ -w T := by
  have hpi := pi_pos
  obtain ⟨S, T₂, hS0, hST₂, hγT₂, hwT₂, hwS, hwT, hin⟩ :=
    h.exists_turn ha hb hδ hδ1 h0 hw hbig hM
  have hen0 := energy_zero (a := a) hδ.le h0 hw
  set κ := √(2 * δ)
  have hκ : 0 ≤ κ := sqrt_nonneg _
  have hκ2 : κ ^ 2 = 2 * δ := sq_sqrt (by linarith)
  obtain ⟨T, hT0, hT, hTs⟩ := exists_passage (g := fun t => -γ t) (v := fun t => -w t) (t₀ := T₂)
    (α := π / 2) (m := √(2 * c)) (fun t => (h.pos t).neg) h.continuous_vel.neg
    (sqrt_pos.2 (by linarith)) (by simp only [hγT₂]; linarith) (by linarith)
    (fun t ht H => by
      have hwt : ∀ s ∈ Icc S t, w s ≤ 0 := fun s hs => by
        rcases le_total s T₂ with h' | h'
        · exact hwT s ⟨hs.1, h'⟩
        · linarith [(H s ⟨h', hs.2⟩).1]
      have hγt0 : ∀ s ∈ Icc T₂ t, γ s ≤ 0 := fun s hs =>
        hγT₂ ▸ le_of_deriv_nonpos hs.1 h.pos fun u hu =>
          hwt u ⟨hST₂.trans hu.1, hu.2.trans hs.2⟩
      have ht0 : 0 ≤ t := (hS0.trans hST₂).trans ht
      have hSt : S ≤ t := hST₂.trans ht
      have hin' : ∀ s ∈ Icc 0 t, γ s ∈ Icc (-(π / 2)) (π / 2) := fun s hs => by
        rcases le_total s T₂ with h' | h'
        · exact hin s ⟨hs.1, h'⟩
        · exact ⟨by linarith [(H s ⟨h', hs.2⟩).2], by linarith [hγt0 s ⟨h', hs.2⟩]⟩
      have hspeed : ∀ s ∈ Icc 0 t, |w s| ≤ cos (γ s) + κ := fun s hs => by
        have e1 := sq_vel a γ w s
        have e2 := h.energy_anti hb.le hs.1
        have e3 := mul_le_mul_of_nonneg_left (hin' s hs).1 ha.le
        have hc := cos_nonneg_of_mem_Icc (hin' s hs)
        exact abs_le_of_sq_le_sq (by nlinarith [mul_nonneg hc hκ]) (by linarith)
      have hd : ∀ x, HasDerivAt (fun x => sin x + κ * x) (cos x + κ) x := fun x =>
        ((hasDerivAt_sin x).add ((hasDerivAt_id x).const_mul κ)).congr_deriv (by simp)
      have k1 := h.le_energy_add hb.le hd hS0 fun s hs => by
        have e1 := hspeed s ⟨hs.1, hs.2.trans hSt⟩
        rw [abs_of_nonneg (hwS s hs)] at e1
        nlinarith [hwS s hs]
      have k2 := h.le_energy_add hb.le (fun x => (hd x).neg) hSt fun s hs => by
        have e1 := hspeed s ⟨hS0.trans hs.1, hs.2⟩
        rw [abs_of_nonpos (hwt s hs)] at e1
        nlinarith [hwt s hs]
      have hS1 := hin' S ⟨hS0, hSt⟩
      have ht1 := hin' t (right_mem_Icc.2 ht0)
      have k3 := mul_le_mul_of_nonneg_left
        (add_le_add (sin_le_one (γ S)) (mul_le_mul_of_nonneg_left hS1.2 hκ)) hb.le
      have k4 := mul_le_mul_of_nonneg_left
        (add_le_add (neg_one_le_sin (γ t)) (mul_le_mul_of_nonneg_left ht1.1 hκ)) hb.le
      simp only [Pi.neg_apply] at k2
      rw [h0, hen0, sin_neg, sin_pi_div_two] at k1
      have e1 := sq_vel a γ w t
      have hhump := neg_le_sq_sub (c := a) (by linarith [ht1.1])
        (le_cos_of_mem ⟨ht1.1, hγt0 t (right_mem_Icc.2 ht)⟩)
      rw [← sqrt_sq (H t (right_mem_Icc.2 ht)).1, neg_sq]
      exact sqrt_lt_sqrt (by linarith) (by linarith))
  exact ⟨T, (hS0.trans hST₂).trans hT0, by linarith, (hTs T (right_mem_Icc.2 hT0)).1.le⟩

private lemma le_barrier {σ : ℝ} (hb : 0 ≤ b) (hσ : σ ∈ Icc 0 π) :
    2 * c - b ^ 2 ≤ sin σ ^ 2 + 2 * (c + 2 * b / π * σ - b * (1 - cos σ)) := by
  have hpi := pi_pos
  have e0 : 2 * b / π * σ = b * (2 / π * σ) := by ring
  rw [e0]
  rcases le_total σ (π / 2) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (one_sub_mul_le_cos hσ.1 h) hb, sq_nonneg (sin σ),
      sq_nonneg b]
  · have e1 := mul_le_sin (x := π - σ) (by linarith [hσ.2]) (by linarith)
    have e2 : 2 / π * (π - σ) = 2 - 2 / π * σ := by field_simp
    have e3 : 0 ≤ 2 / π * (π - σ) := mul_nonneg (by positivity) (by linarith [hσ.2])
    rw [sin_pi_sub, e2] at e1
    rw [e2] at e3
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos σ) hb, pow_le_pow_left₀ e3 e1 2,
      sq_nonneg (2 - 2 / π * σ - b)]

/-- If `b ^ 2 / 2 < c` and `2 * b / π + b * √(2 * c + 4 * b) < a`, a solution that passes
`-π / 2 - k * π` with velocity at most `-√(2 * c)` passes `-π / 2 - (k + 1) * π` in the same way. -/
private lemma IsSol.exists_descent (h : IsSol a b γ w) (hb : 0 < b) (hcb : b ^ 2 / 2 < c)
    (hr : 2 * b / π + b * √(2 * c + 4 * b) < a) {t₀ : ℝ} (k : ℕ)
    (hγ : γ t₀ = -(π / 2) - k * π) (hw : √(2 * c) ≤ -w t₀) :
    ∃ T, t₀ ≤ T ∧ γ T = -(π / 2) - (k + 1 : ℕ) * π ∧ √(2 * c) ≤ -w T := by
  have hpi := pi_pos
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hκ : 0 ≤ √(2 * c + 4 * b) := sqrt_nonneg _
  have hκ2 : √(2 * c + 4 * b) ^ 2 = 2 * c + 4 * b := sq_sqrt (by linarith)
  set κ := √(2 * c + 4 * b)
  have hw0 : 0 < -w t₀ := (sqrt_pos.2 (by linarith)).trans_le hw
  -- the angle `σ` travelled since `t₀`, the energy `B` without its torque term, and the barrier `f`
  set σ : ℝ → ℝ := fun t => -γ t - π / 2 - k * π with hσ
  have hσd : ∀ t, HasDerivAt σ (-w t) t := fun t => ((h.pos t).neg.sub_const _).sub_const _
  have hσ0 : σ t₀ = 0 := by
    simp only [hσ, hγ]
    ring
  have hsin : ∀ t, cos (γ t) ^ 2 = sin (σ t) ^ 2 := fun t => by
    simp only [hσ, sin_sub_nat_mul_pi, sin_sub_pi_div_two, cos_neg]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul, neg_sq]
  set f : ℝ → ℝ := fun t => c + 2 * b / π * σ t - b * (1 - cos (σ t)) with hf
  set B : ℝ → ℝ := fun t => w t ^ 2 / 2 - cos (γ t) ^ 2 / 2 with hB
  have hfd : ∀ t, HasDerivAt f ((2 * b / π - b * sin (σ t)) * -w t) t := fun t =>
    ((((hσd t).const_mul (2 * b / π)).const_add c).sub
      (((hσd t).cos.const_sub 1).const_mul b)).congr_deriv (by ring)
  have hBd : ∀ t, HasDerivAt B (-a * w t - b * w t ^ 2) t := fun t => by
    have e1 : B = fun t => energy a γ w t - a * γ t := by
      funext t
      simp only [hB, energy]
      ring
    rw [e1]
    exact ((h.hasDerivAt_energy t).sub ((h.pos t).const_mul a)).congr_deriv (by ring)
  have hw2 : ∀ t, (-w t) ^ 2 = sin (σ t) ^ 2 + 2 * B t := fun t => by
    simp only [hB, hsin]
    ring
  -- the energy stays above the barrier
  have key : ∀ t, t₀ ≤ t → (∀ s ∈ Icc t₀ t, 0 ≤ -w s ∧ -γ s ≤ π / 2 + (k + 1 : ℕ) * π) →
      σ t ∈ Icc 0 π ∧ f t ≤ B t := fun t ht H => by
    have hσin : ∀ s ∈ Icc t₀ t, σ s ∈ Icc 0 π := fun s hs => by
      refine ⟨hσ0 ▸ le_of_deriv_nonneg hs.1 hσd fun u hu => (H u ⟨hu.1, hu.2.trans hs.2⟩).1, ?_⟩
      have := (H s hs).2
      push_cast at this
      simp only [hσ]
      linarith
    refine ⟨hσin t (right_mem_Icc.2 ht), image_le_of_deriv_right_lt_deriv_boundary'
      (fun s _ => (hfd s).continuousAt.continuousWithinAt)
      (fun s _ => (hfd s).hasDerivWithinAt) ?_
      (fun s _ => (hBd s).continuousAt.continuousWithinAt)
      (fun s _ => (hBd s).hasDerivWithinAt) (fun s hs hfB => ?_) (right_mem_Icc.2 ht)⟩
    · have := pow_le_pow_left₀ (sqrt_nonneg _) hw 2
      rw [sq_sqrt (by linarith), hw2, hσ0] at this
      simp only [hf, hσ0, sin_zero, cos_zero] at this ⊢
      linarith
    · have h1 := hσin s ⟨hs.1, hs.2.le⟩
      have hsn := sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2
      have hbar := le_barrier (c := c) hb.le h1
      have hws := hw2 s
      rw [← hfB] at hws
      have hypos : 0 < -w s := by
        refine lt_of_le_of_ne (H s ⟨hs.1, hs.2.le⟩).1 fun h' => ?_
        rw [← h'] at hws
        simp only [hf] at hws
        linarith
      have hfle : f s ≤ c + 2 * b := by
        have e1 := mul_le_mul_of_nonneg_left (cos_le_one (σ s)) hb.le
        have e2 : 2 * b / π * σ s ≤ 2 * b / π * π :=
          mul_le_mul_of_nonneg_left h1.2 (by positivity)
        have e3 : 2 * b / π * π = 2 * b := by field_simp
        simp only [hf]
        linarith
      have hyle : -w s ≤ sin (σ s) + κ :=
        le_of_sq_le_sq (by nlinarith [mul_nonneg hsn hκ]) (by linarith)
      have hfin : 2 * b / π - b * sin (σ s) < a - b * -w s := by
        linarith [mul_le_mul_of_nonneg_left hyle hb.le]
      linarith [mul_lt_mul_of_pos_right hfin hypos]
  obtain ⟨T, hT0, hT, hTs⟩ := exists_passage (g := fun t => -γ t) (v := fun t => -w t) (t₀ := t₀)
    (α := π / 2 + (k + 1 : ℕ) * π) (m := √(c - b ^ 2 / 2))
    (fun t => (h.pos t).neg) h.continuous_vel.neg (sqrt_pos.2 (by linarith))
    (by simp only [hγ]; push_cast; linarith) hw0 (fun t ht H => by
      obtain ⟨h1, h2⟩ := key t ht H
      rw [← sqrt_sq (H t (right_mem_Icc.2 ht)).1]
      exact sqrt_lt_sqrt (by linarith) (by linarith [le_barrier (c := c) hb.le h1, hw2 t]))
  have hwT : ∀ s ∈ Icc t₀ T, 0 ≤ -w s := fun s hs => (sqrt_nonneg _).trans (hTs s hs).1.le
  have hγT : γ T = -(π / 2) - (k + 1 : ℕ) * π := by linarith
  refine ⟨T, hT0, hγT, ?_⟩
  have h2 := (key T hT0 fun s hs => ⟨hwT s hs, (hTs s hs).2⟩).2
  have hσT : σ T = π := by
    simp only [hσ, hγT]
    push_cast
    ring
  have e3 : 2 * b / π * π = 2 * b := by field_simp
  simp only [hf, hσT, cos_pi, e3] at h2
  rw [← sqrt_sq (hwT T (right_mem_Icc.2 hT0)), hw2, hσT, sin_pi]
  exact sqrt_le_sqrt (by linarith)

/-- Under the conditions of `IsSol.exists_return` and `IsSol.exists_descent`, the solution with
`γ 0 = -π / 2` and `γ' 0 = √(2 * δ)` is unbounded for positive times. -/
private lemma IsSol.escape (h : IsSol a b γ w) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 3) (h0 : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    (hbig : (a + 2 * b) ^ 2 * π ^ 2 / 8 < δ) (hM : δ < π * a + 2 * b) (hcb : b ^ 2 / 2 < c)
    (hc : c < δ - 4 * b - 2 * b * π * √(2 * δ) - a ^ 2 * π ^ 2 / 8)
    (hr : 2 * b / π + b * √(2 * c + 4 * b) < a) (M : ℝ) : ∃ t, 0 ≤ t ∧ M < |γ t| := by
  have hpi := pi_pos
  have hc0 : 0 < c := by nlinarith [sq_nonneg b]
  have key : ∀ k : ℕ, ∃ t, 0 ≤ t ∧ γ t = -(π / 2) - k * π ∧ √(2 * c) ≤ -w t := fun k => by
    induction k with
    | zero =>
      obtain ⟨T, h1, h2, h3⟩ := h.exists_return ha hb hδ hδ1 h0 hw hbig hM hc0 hc
      exact ⟨T, h1, by simp [h2], h3⟩
    | succ k ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      obtain ⟨T, h4, h5, h6⟩ := h.exists_descent hb hcb hr k h2 h3
      exact ⟨T, h1.trans h4, h5, h6⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M / π)
  obtain ⟨t, h1, h2, -⟩ := key k
  rw [div_lt_iff₀ hpi] at hk
  exact ⟨t, h1, by linarith [neg_le_abs (γ t)]⟩

/-! ### Existence, uniqueness and scaling -/

private lemma existsUnique_curve (a b t₀ : ℝ) (p₀ : ℝ × ℝ) :
    ∃! p : ℝ → ℝ × ℝ, p t₀ = p₀ ∧
      ∀ t, HasDerivAt p ((p t).2, -(sin (2 * (p t).1) / 2) - a - b * (p t).2) t := by
  refine MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ p => (p.2, -(sin (2 * p.1) / 2) - a - b * p.2)) t₀ p₀ (1 + ‖b‖₊)
    (by unfold Function.uncurry; fun_prop) fun _ => LipschitzWith.of_dist_le_mul fun p q => ?_
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h3 : |sin (2 * p.1) - sin (2 * q.1)| ≤ 2 * |p.1 - q.1| := by
    have := lipschitzWith_sin.dist_le_mul (2 * p.1) (2 * q.1)
    rwa [dist_eq, dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_two] at this
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
  have h5 : -(sin (2 * p.1) / 2) - a - b * p.2 - (-(sin (2 * q.1) / 2) - a - b * q.2) =
      -((sin (2 * p.1) - sin (2 * q.1)) / 2) + -(b * (p.2 - q.2)) := by ring
  push_cast
  rw [norm_eq_abs, Prod.dist_eq (x := (p.2, _))]
  refine max_le ?_ ?_
  · rw [dist_eq]
    linarith [mul_nonneg (abs_nonneg b) (dist_nonneg (x := p) (y := q))]
  · rw [dist_eq, h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_div, abs_two, abs_mul]
    linarith

private lemma exists_isSol (a b x v : ℝ) :
    ∃ γ w : ℝ → ℝ, IsSol a b γ w ∧ γ 0 = x ∧ w 0 = v := by
  obtain ⟨p, ⟨hp0, hp⟩, -⟩ := existsUnique_curve a b 0 (x, v)
  exact ⟨fun t => (p t).1, fun t => (p t).2, ⟨fun t => (hp t).fst, fun t => (hp t).snd⟩,
    by simp [hp0], by simp [hp0]⟩

private lemma IsSol.eq_of_eq {γ' w' : ℝ → ℝ} (h : IsSol a b γ w) (h' : IsSol a b γ' w')
    {t₀ : ℝ} (h1 : γ t₀ = γ' t₀) (h2 : w t₀ = w' t₀) (t : ℝ) : γ t = γ' t ∧ w t = w' t := by
  have := (existsUnique_curve a b t₀ (γ' t₀, w' t₀)).unique
    (y₁ := fun t => (γ t, w t)) (y₂ := fun t => (γ' t, w' t))
    ⟨by simp only [h1, h2], fun t => (h.pos t).prodMk (h.vel t)⟩
    ⟨rfl, fun t => (h'.pos t).prodMk (h'.vel t)⟩
  exact Prod.ext_iff.1 (congrFun this t)

private lemma IsCapturedAt.of_scale {ω₀ a₀ l : ℝ} (hl : 0 < l)
    (h : IsCapturedAt (l * ω₀) (l ^ 2 * a₀) (l * b) (l ^ 2 * δ)) : IsCapturedAt ω₀ a₀ b δ := by
  intro γ w h0 hw hγ hw'
  have hlin : ∀ t : ℝ, HasDerivAt (fun t => l * t) l t := fun t => by
    simpa using (hasDerivAt_id t).const_mul l
  obtain ⟨B, hB⟩ := h (fun t => γ (l * t)) (fun t => l * w (l * t)) (by simpa using h0)
    (by
      rw [mul_zero, hw, show 2 * (l ^ 2 * δ) = l ^ 2 * (2 * δ) by ring, sqrt_mul (sq_nonneg l),
        sqrt_sq hl.le])
    (fun t => ((hγ (l * t)).comp t (hlin t)).congr_deriv (by ring))
    (fun t => (((hw' (l * t)).comp t (hlin t)).const_mul l).congr_deriv (by ring))
  refine ⟨B, fun t ht => ?_⟩
  have := hB (t / l) (by positivity)
  rwa [mul_div_cancel₀ t hl.ne'] at this

private lemma isCapturedAt_iff {ω₀ a₀ : ℝ} (hω : 0 < ω₀) :
    IsCapturedAt ω₀ a₀ b δ ↔ IsCapturedAt 1 (a₀ / ω₀ ^ 2) (b / ω₀) (δ / ω₀ ^ 2) := by
  constructor
  · refine fun h => IsCapturedAt.of_scale hω ?_
    rwa [mul_one, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ hω.ne',
      mul_div_cancel₀ _ (by positivity)]
  · refine fun h => IsCapturedAt.of_scale (inv_pos.2 hω) ?_
    rwa [inv_mul_cancel₀ hω.ne', inv_pow, inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div]

private lemma isCapturedAt_one_iff : IsCapturedAt 1 a b δ ↔ ∀ γ w : ℝ → ℝ, IsSol a b γ w →
    γ 0 = -(π / 2) → w 0 = √(2 * δ) → ∃ B, ∀ t ≥ 0, |γ t| ≤ B := by
  have e : ∀ x y : ℝ, -(1 ^ 2 / 2) * sin (2 * x) - a - b * y = -(sin (2 * x) / 2) - a - b * y :=
    fun x y => by ring
  simp only [IsCapturedAt, e]
  exact ⟨fun h γ w hs h0 hw => h γ w h0 hw hs.pos hs.vel,
    fun h γ w h0 hw h1 h2 => h γ w ⟨h1, h2⟩ h0 hw⟩

/-! ### The undamped equation -/

/-- If a differentiable function converges at infinity, its derivative tends to `0` along some
sequence of times. -/
private lemma exists_seq_deriv_tendsto_zero {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Tendsto f atTop (𝓝 c)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun n => f' (u n)) atTop (𝓝 0) := by
  have : ∀ n : ℕ, ∃ x ∈ Ioo (n : ℝ) (n + 1), f' x = f (n + 1) - f n := fun n => by
    obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one (n : ℝ))
      (fun x _ => (hf x).continuousAt.continuousWithinAt) fun x _ => hf x
    exact ⟨x, hx, by simp [hx']⟩
  choose u hu hu' using this
  refine ⟨u, tendsto_atTop_mono (fun n => (hu n).1.le) tendsto_natCast_atTop_atTop, ?_⟩
  simp only [hu']
  simpa using (hc.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub
    (hc.comp tendsto_natCast_atTop_atTop)

private lemma IsSol.energy_const (h : IsSol a 0 γ w) (t : ℝ) :
    energy a γ w t = energy a γ w 0 :=
  is_const_of_deriv_eq_zero (fun t => (h.hasDerivAt_energy t).differentiableAt)
    (fun t => by simp [(h.hasDerivAt_energy t).deriv]) t 0

/-- The limit of a convergent undamped solution is an equilibrium with the same energy. -/
private lemma IsSol.equilibrium_of_tendsto (h : IsSol a 0 γ w) {x : ℝ}
    (hx : Tendsto γ atTop (𝓝 x)) :
    sin (2 * x) = -2 * a ∧ energy a γ w 0 = a * x - cos x ^ 2 / 2 := by
  have hlim : Tendsto (fun t => w t ^ 2) atTop
      (𝓝 (2 * energy a γ w 0 + cos x ^ 2 - 2 * a * x)) := by
    have hc : Continuous fun y => 2 * energy a γ w 0 + cos y ^ 2 - 2 * a * y := by fun_prop
    refine ((hc.tendsto x).comp hx).congr fun t => ?_
    rw [sq_vel a γ w t, h.energy_const t, Function.comp_apply]
  obtain ⟨u, hu, hu'⟩ := exists_seq_deriv_tendsto_zero h.pos hx
  have h0 : 2 * energy a γ w 0 + cos x ^ 2 - 2 * a * x = 0 :=
    tendsto_nhds_unique (hlim.comp hu) (by simpa [Function.comp_def] using hu'.pow 2)
  have hw : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Function.comp_def, sqrt_sq_eq_abs, h0] using
      (continuous_sqrt.tendsto _).comp hlim
  obtain ⟨u', hu1, hu2⟩ := exists_seq_deriv_tendsto_zero h.vel hw
  have hc : Continuous fun y => -(sin (2 * y) / 2) - a := by fun_prop
  have h1 := tendsto_nhds_unique (((hc.tendsto x).comp hx).comp hu1)
    (by simpa [Function.comp_def] using hu2)
  exact ⟨by linarith, by linarith⟩

private lemma IsSol.reverse (h : IsSol a 0 γ w) (S : ℝ) :
    IsSol a 0 (fun t => γ (S - t)) (fun t => -w (S - t)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => S - t) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub S
  exact ⟨fun t => ((h.pos (S - t)).comp t (hd t)).congr_deriv (by ring),
    fun t => ((h.vel (S - t)).comp t (hd t)).neg.congr_deriv (by ring)⟩

/-- Without damping, a captured offset is the height above `-a * π / 2` of an equilibrium. -/
private lemma exists_equilibrium_of_isCapturedAt (ha : 0 < a) (hδ : 0 < δ)
    (h : IsCapturedAt 1 a 0 δ) :
    ∃ x, sin (2 * x) = -2 * a ∧ δ = a * x - cos x ^ 2 / 2 + a * π / 2 := by
  have hpi := pi_pos
  rw [isCapturedAt_one_iff] at h
  obtain ⟨γ, w, hs, h0, hw⟩ := exists_isSol a 0 (-(π / 2)) (√(2 * δ))
  obtain ⟨B, hB⟩ := h γ w hs h0 hw
  have hen0 := energy_zero (a := a) hδ.le h0 hw
  by_cases hz : ∃ t, 0 ≤ t ∧ w t ≤ 0
  · -- the velocity vanishes at some time `S`: the motion is symmetric about `S` and escapes
    exfalso
    obtain ⟨t, ht0, ht⟩ := hz
    obtain ⟨S, hS, hwS⟩ : ∃ S ∈ Icc 0 t, w S = 0 :=
      intermediate_value_Icc' ht0 hs.continuous_vel.continuousOn ⟨ht, by rw [hw]; positivity⟩
    have hrev := (hs.reverse (2 * S)).eq_of_eq hs (t₀ := S)
      (by simp only [two_mul, add_sub_cancel_right])
      (by simp only [two_mul, add_sub_cancel_right, hwS, neg_zero])
    have hγ2 : γ (2 * S) = -(π / 2) := by
      have := (hrev 0).1
      rwa [sub_zero, h0] at this
    have hw2 : -w (2 * S) = √(2 * δ) := by
      have := (hrev 0).2
      rwa [sub_zero, hw] at this
    obtain ⟨T, hT0, hT, -⟩ := exists_passage (g := fun t => -γ t) (v := fun t => -w t)
      (t₀ := 2 * S) (α := |B| + π) (m := √δ) (fun t => (hs.pos t).neg) hs.continuous_vel.neg
      (sqrt_pos.2 hδ) (by simp only [hγ2]; linarith [abs_nonneg B])
      (by rw [hw2]; positivity) (fun t ht H => by
        have h1 : γ t ≤ -(π / 2) :=
          hγ2 ▸ le_of_deriv_nonpos ht hs.pos fun u hu => by linarith [(H u hu).1]
        have h2 := sq_vel a γ w t
        rw [hs.energy_const, hen0] at h2
        rw [← sqrt_sq (H t (right_mem_Icc.2 ht)).1, neg_sq]
        exact sqrt_lt_sqrt hδ.le (by
          nlinarith [sq_nonneg (cos (γ t)), mul_le_mul_of_nonneg_left h1 ha.le]))
    linarith [hB T (by linarith [hS.1]), neg_le_abs (γ T), le_abs_self B]
  · -- the velocity never vanishes: the motion converges to an equilibrium
    push Not at hz
    have hmono : Monotone fun t => γ (max t 0) := fun s t hst =>
      le_of_deriv_nonneg (max_le_max_right 0 hst) hs.pos fun u hu =>
        (hz u ((le_max_right _ _).trans hu.1)).le
    have hbdd : BddAbove (range fun t => γ (max t 0)) := ⟨B, by
      rintro _ ⟨t, rfl⟩
      exact (le_abs_self _).trans (hB _ (le_max_right _ _))⟩
    obtain ⟨h1, h2⟩ := hs.equilibrium_of_tendsto <|
      (tendsto_atTop_ciSup hmono hbdd).congr' <| by
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [max_eq_left ht]
    exact ⟨_, h1, by linarith⟩

private lemma countable_sin_eq (c : ℝ) : {x : ℝ | sin (2 * x) = c}.Countable := by
  by_cases hc : c ∈ Icc (-1 : ℝ) 1
  · refine ((countable_range fun k : ℤ => (2 * k * π + arcsin c) / 2).union
      (countable_range fun k : ℤ => ((2 * k + 1) * π - arcsin c) / 2)).mono fun x hx => ?_
    rw [mem_ofPred_eq, ← sin_arcsin hc.1 hc.2, eq_comm, sin_eq_sin_iff] at hx
    obtain ⟨k, hk | hk⟩ := hx
    · exact Or.inl ⟨k, by simp only; linarith⟩
    · exact Or.inr ⟨k, by simp only; linarith⟩
  · rw [eq_empty_of_forall_notMem (s := {x : ℝ | sin (2 * x) = c}) fun x hx =>
      hc ((show sin (2 * x) = c from hx) ▸ sin_mem_Icc _)]
    exact countable_empty

/-- Without damping, almost no energy offset is captured. -/
private lemma volume_isCapturedAt_undamped {ω₀ a₀ : ℝ} (hω : 0 < ω₀) (ha : 0 < a₀) :
    volume {δ | δ ∈ Ioc 0 (π * a₀) ∧ IsCapturedAt ω₀ a₀ 0 δ} = 0 := by
  refine (((countable_sin_eq (-2 * (a₀ / ω₀ ^ 2))).image fun x =>
    ω₀ ^ 2 * (a₀ / ω₀ ^ 2 * x - cos x ^ 2 / 2 + a₀ / ω₀ ^ 2 * π / 2)).mono ?_).measure_zero _
  rintro δ ⟨hδ, hcap⟩
  rw [isCapturedAt_iff hω, zero_div] at hcap
  obtain ⟨x, h1, h2⟩ := exists_equilibrium_of_isCapturedAt (div_pos ha (by positivity))
    (div_pos hδ.1 (by positivity)) hcap
  refine ⟨x, h1, ?_⟩
  simp only [← h2]
  field_simp

/-! ### The weak-torque limit -/

private lemma eventually_lt_of_continuous {G : ℝ → ℝ} (hG : Continuous G) {c : ℝ} (h : G 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), G ε < c :=
  ((hG.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const h

/-- For `a = ε` and `b = ε / r` with `ε` small, all offsets between `η * (π * a + 2 * b)` and
`(1 - η) * min (4 * b) (π * a + 2 * b)` are captured. -/
private lemma eventually_isCapturedAt {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ, η * (ε * (π + 2 / r)) ≤ δ → δ ≤ (1 - η) * (ε * (4 / r)) →
      δ ≤ (1 - η) * (ε * (π + 2 / r)) → IsCapturedAt 1 ε (ε / r) δ := by
  have hpi := pi_pos
  have hm : 0 < π + 2 / r := by positivity
  filter_upwards [self_mem_nhdsWithin,
    eventually_lt_of_continuous (G := fun ε => ε * (π + 2 / r)) (c := 3 / 2) (by fun_prop)
      (by norm_num),
    eventually_lt_of_continuous (G := fun ε => ε * ((1 + 2 / r) ^ 2 * π ^ 2 / 8))
      (c := η * (π + 2 / r)) (by fun_prop) (by rw [zero_mul]; positivity),
    eventually_lt_of_continuous (G := fun ε => √(2 * π * ε) * π + 2 * π * ε) (c := 2 * η)
      (by fun_prop) (by simpa using hη)] with ε hε h1 h2 h3 δ d1 d2 d3
  have hε : 0 < ε := hε
  have hεm : 0 < ε * (π + 2 / r) := mul_pos hε hm
  have hδ : 0 < δ := (mul_pos hη hεm).trans_le d1
  have hb : 0 < ε / r := div_pos hε hr
  have hηε := mul_pos hη hεm
  have hM : ε * (2 / r) = 2 * (ε / r) := by ring
  refine isCapturedAt_one_iff.2 fun γ w hs h0 hw => ⟨π / 2, hs.capture (κ := √(2 * π * ε))
    hε hb hδ (by linarith) h0 hw (lt_of_lt_of_le ?_ d1) (by linarith) (sqrt_nonneg _)
    (sq_sqrt (by positivity)) ?_⟩
  · have e1 : (ε + 2 * (ε / r)) ^ 2 * π ^ 2 / 8 =
        ε * (ε * ((1 + 2 / r) ^ 2 * π ^ 2 / 8)) := by ring
    linarith [mul_lt_mul_of_pos_left h2 hε]
  · have e1 : (1 - η) * (ε * (4 / r)) = 4 * (ε / r) - 4 * (ε / r * η) := by ring
    rw [sq_sqrt (by positivity)]
    linarith [mul_lt_mul_of_pos_left h3 hb]

/-- For `a = ε` and `b = ε / r` with `r > 2 / π` and `ε` small, no offset between
`(1 + η) * (4 * b)` and `(1 - η) * (π * a + 2 * b)` is captured. -/
private lemma eventually_not_isCapturedAt {r η : ℝ} (hr : 2 / π < r) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ, (1 + η) * (ε * (4 / r)) ≤ δ →
      δ ≤ (1 - η) * (ε * (π + 2 / r)) → ¬IsCapturedAt 1 ε (ε / r) δ := by
  have hpi := pi_pos
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hm : 0 < π + 2 / r := by positivity
  filter_upwards [self_mem_nhdsWithin,
    eventually_lt_of_continuous (G := fun ε => ε * (π + 2 / r)) (c := 3 / 2) (by fun_prop)
      (by norm_num),
    eventually_lt_of_continuous (G := fun ε => ε * ((1 + 2 / r) ^ 2 * π ^ 2 / 8)) (c := 4 / r)
      (by fun_prop) (by rw [zero_mul]; positivity),
    eventually_lt_of_continuous (G := fun ε => ε / r / 2) (c := 2 * η) (by fun_prop)
      (by simpa using hη),
    eventually_lt_of_continuous
      (G := fun ε => 2 * π / r * √(2 * (ε * (π + 2 / r))) + ε * (π ^ 2 / 8)) (c := 2 * η / r)
      (by fun_prop) (by simp only [zero_mul, mul_zero, sqrt_zero, add_zero]; positivity),
    eventually_lt_of_continuous
      (G := fun ε => 2 / π + √(2 * (2 * η * (ε / r)) + 4 * (ε / r))) (c := r)
      (by fun_prop) (by simpa using hr)] with ε hε h1 h2 h3 h4 h5 δ d1 d2 hcap
  have hε : 0 < ε := hε
  have hb : 0 < ε / r := div_pos hε hr0
  have hηε := mul_pos hη (mul_pos hε hm)
  have hM : ε * (2 / r) = 2 * (ε / r) := by ring
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) d1
  have e0 : (1 + η) * (ε * (4 / r)) = 4 * (ε / r) + 2 * (2 * η * (ε / r)) := by ring
  rw [e0] at d1
  obtain ⟨γ, w, hs, h0, hw⟩ := exists_isSol ε (ε / r) (-(π / 2)) (√(2 * δ))
  obtain ⟨B, hB⟩ := isCapturedAt_one_iff.1 hcap γ w hs h0 hw
  have c1 : (ε + 2 * (ε / r)) ^ 2 * π ^ 2 / 8 < δ := by
    have e1 : (ε + 2 * (ε / r)) ^ 2 * π ^ 2 / 8 =
        ε * (ε * ((1 + 2 / r) ^ 2 * π ^ 2 / 8)) := by ring
    have e2 : ε * (4 / r) = 4 * (ε / r) := by ring
    linarith [mul_lt_mul_of_pos_left h2 hε, mul_pos hη hb]
  have c2 : (ε / r) ^ 2 / 2 < 2 * η * (ε / r) := by
    linarith [mul_lt_mul_of_pos_left h3 hb]
  have c3 : 2 * η * (ε / r) < δ - 4 * (ε / r) - 2 * (ε / r) * π * √(2 * δ) -
      ε ^ 2 * π ^ 2 / 8 := by
    have e1 : √(2 * δ) ≤ √(2 * (ε * (π + 2 / r))) := sqrt_le_sqrt (by linarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * (ε / r) * π)
    have e3 := mul_lt_mul_of_pos_left h4 hε
    have e4 : ε * (2 * π / r * √(2 * (ε * (π + 2 / r))) + ε * (π ^ 2 / 8)) =
        2 * (ε / r) * π * √(2 * (ε * (π + 2 / r))) + ε ^ 2 * π ^ 2 / 8 := by ring
    have e5 : ε * (2 * η / r) = 2 * η * (ε / r) := by ring
    rw [e4, e5] at e3
    linarith
  have c4 : 2 * (ε / r) / π + ε / r * √(2 * (2 * η * (ε / r)) + 4 * (ε / r)) < ε := by
    have e1 : ε / r * r = ε := by field_simp
    have e2 : 2 * (ε / r) / π = ε / r * (2 / π) := by ring
    linarith [mul_lt_mul_of_pos_left h5 hb]
  obtain ⟨t, ht0, ht⟩ :=
    hs.escape hε hb hδ (by linarith) h0 hw c1 (by linarith) c2 c3 c4 B
  exact absurd (hB t ht0) (not_le.2 ht)

/-- The weak-torque limit of the capture fraction at a fixed ratio `r = a₀ / (b * ω₀)`. -/
private lemma tendsto_captureFraction {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    Tendsto (fun ε => captureFraction ω₀ (ε * ω₀ ^ 2) (ε * ω₀ / r)) (𝓝[>] 0)
      (𝓝 (if π * r ≤ 2 then 1 else 2 / (1 + π * r / 2))) := by
  have hpi := pi_pos
  have hm : 0 < π + 2 / r := by positivity
  set L : ℝ := if π * r ≤ 2 then 1 else 2 / (1 + π * r / 2) with hL
  have hquot : 2 / (1 + π * r / 2) * (π + 2 / r) = 4 / r := by
    field_simp
    ring
  have hL1 : L ≤ 1 := by
    rw [hL]
    split_ifs with h
    · exact le_rfl
    · rw [div_le_one (by positivity)]
      linarith
  have hL4 : L * (π + 2 / r) ≤ 4 / r := by
    rw [hL]
    split_ifs with h
    · have e1 : 4 / r = 2 / r + 2 / r := by ring
      linarith [(le_div_iff₀ hr).2 h]
    · exact hquot.le
  rw [Metric.tendsto_nhds]
  intro e he
  set η := min (e / 4) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hnot : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬π * r ≤ 2 → ∀ δ, (1 + η) * (ε * (4 / r)) ≤ δ →
      δ ≤ (1 - η) * (ε * (π + 2 / r)) → ¬IsCapturedAt 1 ε (ε / r) δ := by
    by_cases h : π * r ≤ 2
    · exact Eventually.of_forall fun ε h' => absurd h h'
    · filter_upwards [eventually_not_isCapturedAt (r := r) (η := η)
        (by rw [div_lt_iff₀ hpi]; linarith) hη] with ε hε _ using hε
  filter_upwards [self_mem_nhdsWithin, eventually_isCapturedAt hr hη, hnot] with ε hε h1 h2
  have hε : 0 < ε := hε
  have hω2 : 0 < ω₀ ^ 2 := by positivity
  set M := ω₀ ^ 2 * (ε * (π + 2 / r)) with hMdef
  have hM : 0 < M := by positivity
  have hMeq : π * (ε * ω₀ ^ 2) + 2 * (ε * ω₀ / r) * ω₀ = M := by
    rw [hMdef]
    ring
  have hiff : ∀ δ, IsCapturedAt ω₀ (ε * ω₀ ^ 2) (ε * ω₀ / r) δ ↔
      IsCapturedAt 1 ε (ε / r) (δ / ω₀ ^ 2) := fun δ => by
    rw [isCapturedAt_iff hω, mul_div_cancel_right₀ _ hω2.ne',
      show ε * ω₀ / r / ω₀ = ε / r by field_simp]
  have hdiv : ∀ δ x : ℝ, δ / ω₀ ^ 2 ≤ x ↔ δ ≤ ω₀ ^ 2 * x := fun δ x => div_le_iff₀' hω2
  have hdiv' : ∀ δ x : ℝ, x ≤ δ / ω₀ ^ 2 ↔ ω₀ ^ 2 * x ≤ δ := fun δ x => le_div_iff₀' hω2
  unfold captureFraction
  rw [hMeq]
  set S := {δ | δ ∈ Ioc 0 M ∧ IsCapturedAt ω₀ (ε * ω₀ ^ 2) (ε * ω₀ / r) δ}
  change dist (volume.real S / M) L < e
  have hSM : S ⊆ Ioc 0 M := fun δ hδ => hδ.1
  have hLM : L * M ≤ ω₀ ^ 2 * (ε * (4 / r)) := by
    rw [hMdef]
    linarith [mul_le_mul_of_nonneg_left hL4 (by positivity : 0 ≤ ω₀ ^ 2 * ε)]
  have hLMM : L * M ≤ M := mul_le_of_le_one_left hM.le hL1
  have hηLM := mul_le_mul_of_nonneg_left hLMM hη.le
  have hηM := mul_le_mul_of_nonneg_right (min_le_left (e / 4) (1 / 2)) hM.le
  have heM : 0 < e * M := mul_pos he hM
  have hlow : (1 - η) * (L * M) - η * M ≤ volume.real S := by
    have hsub : Icc (η * M) ((1 - η) * (L * M)) ⊆ S := fun δ hδ => by
      have e1 := mul_le_mul_of_nonneg_left hLMM (by linarith : 0 ≤ 1 - η)
      have e2 := mul_le_mul_of_nonneg_left hLM (by linarith : 0 ≤ 1 - η)
      have hηM0 := mul_pos hη hM
      refine ⟨⟨hηM0.trans_le hδ.1, by linarith [hδ.2]⟩, (hiff δ).2 (h1 _ ?_ ?_ ?_)⟩
      · rw [hdiv']
        linarith [hδ.1]
      · rw [hdiv]
        linarith [hδ.2]
      · rw [hdiv]
        linarith [hδ.2]
    refine (le_max_left _ 0).trans ?_
    rw [← volume_real_Icc]
    exact measureReal_mono hsub ((measure_mono hSM).trans_lt measure_Ioc_lt_top).ne
  have hup : volume.real S ≤ L * M + 2 * η * M := by
    by_cases h : π * r ≤ 2
    · refine (measureReal_mono hSM measure_Ioc_lt_top.ne).trans ?_
      rw [volume_real_Ioc, sub_zero, max_eq_left hM.le, hL, ite_eq_left h]
      linarith [mul_pos hη hM]
    · have hLM' : L * M = ω₀ ^ 2 * (ε * (4 / r)) := by
        rw [hL, ite_eq_right h, hMdef, ← hquot]
        ring
      have hsub : S ⊆ Ioc 0 ((1 + η) * (L * M)) ∪ Icc ((1 - η) * M) M := fun δ hδ => by
        by_contra hno
        rw [mem_union, not_or] at hno
        refine h2 h (δ / ω₀ ^ 2) ?_ ?_ ((hiff δ).1 hδ.2)
        · rw [hdiv', mul_left_comm, ← hLM']
          exact (not_le.1 fun h' => hno.1 ⟨hδ.1.1, h'⟩).le
        · rw [hdiv]
          linarith [not_le.1 fun h' => hno.2 ⟨h', hδ.1.2⟩]
      refine ((measureReal_mono hsub (measure_union_lt_top measure_Ioc_lt_top
        measure_Icc_lt_top).ne).trans (measureReal_union_le _ _)).trans ?_
      have hL0 : 0 ≤ L * M := by
        rw [hLM']
        positivity
      rw [volume_real_Ioc, volume_real_Icc, sub_zero, max_eq_left (by positivity),
        max_eq_left (by linarith [mul_pos hη hM])]
      linarith
  rw [dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hM]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hM]
    linarith

/-! ### Expansions of the coefficients -/

/-- The eccentric anomalies `E ∈ [0, 2 * π]` and eccentricities `x ∈ [0, 1 / 3]`. -/
private noncomputable def box : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (1 / 3)

private lemma isBigO_mul {f g : ℝ × ℝ → ℝ} {n : ℕ} (hf : f =O[𝓟 box] fun q => q.2 ^ n)
    (hg : ContinuousOn g box) : (fun q => f q * g q) =O[𝓟 box] fun q => q.2 ^ n := by
  simpa using hf.mul
    (hg.isBigO_principal (isCompact_Icc.prod isCompact_Icc) (c := (1 : ℝ)) (by simp))

private lemma isBigO_of_eq {f g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContinuousOn g box)
    (h : ∀ q ∈ box, f q = q.2 ^ n * g q) : f =O[𝓟 box] fun q => q.2 ^ n :=
  (isBigO_mul (isBigO_refl _ _) hg).congr'
    (eventually_principal.2 fun q hq => (h q hq).symm) EventuallyEq.rfl

/-- The cubic Taylor polynomial of `(1 - y)⁻¹ ^ 4`. -/
private noncomputable def binomPoly (y : ℝ) : ℝ := 1 + 4 * y + 10 * y ^ 2 + 20 * y ^ 3

/-- The integrand of `spinOrbitH p x` at `E`, for `q = (E, x)`, times `(1 - x * cos E) ^ 4`. -/
private noncomputable def hansenNum (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  ((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) *
      (cos (2 * p * q.1) * cos (2 * p * (q.2 * sin q.1)) +
        sin (2 * p * q.1) * sin (2 * p * (q.2 * sin q.1))) +
    2 * √(1 - q.2 ^ 2) * (sin q.1 * (cos q.1 - q.2)) *
      (sin (2 * p * q.1) * cos (2 * p * (q.2 * sin q.1)) -
        cos (2 * p * q.1) * sin (2 * p * (q.2 * sin q.1)))

/-- The integrand of `spinOrbitH p x` at `E`, for `q = (E, x)`. -/
private noncomputable def hansen (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - q.2 * cos q.1)⁻¹ ^ 4 * hansenNum p q

/-- The integrand `hansen p` with each factor replaced by a Taylor polynomial in `x`. -/
private noncomputable def hansenPoly (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  binomPoly (q.2 * cos q.1) *
    (((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) *
        (cos (2 * p * q.1) * (1 - (2 * p * (q.2 * sin q.1)) ^ 2 / 2) +
          sin (2 * p * q.1) *
            (2 * p * (q.2 * sin q.1) - (2 * p * (q.2 * sin q.1)) ^ 3 / 6)) +
      2 * (1 - q.2 ^ 2 / 2) * (sin q.1 * (cos q.1 - q.2)) *
        (sin (2 * p * q.1) * (1 - (2 * p * (q.2 * sin q.1)) ^ 2 / 2) -
          cos (2 * p * q.1) *
            (2 * p * (q.2 * sin q.1) - (2 * p * (q.2 * sin q.1)) ^ 3 / 6)))

private lemma denom_pos {q : ℝ × ℝ} (hq : q ∈ box) : 0 < 1 - q.2 * cos q.1 := by
  nlinarith [cos_le_one q.1, hq.2.1, hq.2.2]

private lemma continuousOn_denom_inv :
    ContinuousOn (fun q : ℝ × ℝ => (1 - q.2 * cos q.1)⁻¹) box := by
  have h : Continuous fun q : ℝ × ℝ => 1 - q.2 * cos q.1 := by fun_prop
  exact h.continuousOn.inv₀ fun _ hq => (denom_pos hq).ne'

private lemma continuous_hansenNum (p : ℝ) : Continuous (hansenNum p) := by
  unfold hansenNum
  fun_prop

private lemma continuousOn_hansen (p : ℝ) : ContinuousOn (hansen p) box :=
  (continuousOn_denom_inv.pow 4).mul (continuous_hansenNum p).continuousOn

private lemma spinOrbitH_eq (p : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3)) :
    spinOrbitH p x = 1 / (2 * π) * ∫ E in (0 : ℝ)..(2 * π), hansen p (E, x) := by
  unfold spinOrbitH
  congr 1
  refine intervalIntegral.integral_congr fun E hE => ?_
  rw [uIcc_of_le (by positivity)] at hE
  have hu : 1 - x * cos E ≠ 0 := (denom_pos (q := (E, x)) ⟨hE, hx⟩).ne'
  have hR : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by nlinarith [hx.1, hx.2])
  have e : 2 * p * (E - x * sin E) = 2 * p * E - 2 * p * (x * sin E) := by ring
  simp only [hansen, hansenNum]
  rw [e, cos_sub, sin_sub]
  generalize √(1 - x ^ 2) = R at hR ⊢
  rw [← hR]
  field_simp

private lemma isBigO_denom : (fun q : ℝ × ℝ =>
    (1 - q.2 * cos q.1)⁻¹ ^ 4 - binomPoly (q.2 * cos q.1)) =O[𝓟 box] fun q => q.2 ^ 4 := by
  have h : Continuous fun q : ℝ × ℝ => cos q.1 ^ 4 * (35 - 84 * (q.2 * cos q.1) +
    70 * (q.2 * cos q.1) ^ 2 - 20 * (q.2 * cos q.1) ^ 3) := by fun_prop
  refine isBigO_of_eq (h.continuousOn.mul (continuousOn_denom_inv.pow 4)) fun q hq => ?_
  have hu := (denom_pos hq).ne'
  simp only [Pi.mul_apply, Pi.pow_apply, binomPoly]
  field_simp
  ring

private lemma abs_arg_le {p : ℝ} (hp0 : 0 ≤ p) (hp : 2 * p ≤ 3) {q : ℝ × ℝ} (hq : q ∈ box) :
    |2 * p * (q.2 * sin q.1)| ≤ 3 * q.2 := by
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * p), abs_mul, abs_of_nonneg hq.2.1]
  exact mul_le_mul hp (mul_le_of_le_one_right hq.2.1 (abs_sin_le_one _))
    (mul_nonneg hq.2.1 (abs_nonneg _)) (by norm_num)

private lemma isBigO_cos {p : ℝ} (hp0 : 0 ≤ p) (hp : 2 * p ≤ 3) :
    (fun q : ℝ × ℝ => cos (2 * p * (q.2 * sin q.1)) -
      (1 - (2 * p * (q.2 * sin q.1)) ^ 2 / 2)) =O[𝓟 box] fun q => q.2 ^ 4 := by
  refine isBigO_principal.2 ⟨3 ^ 4 * (5 / 96), fun q hq => ?_⟩
  have hz := abs_arg_le hp0 hp hq
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  rw [mul_pow] at h1
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (pow_nonneg hq.2.1 4)]
  exact (cos_bound (hz.trans (by linarith [hq.2.2]))).trans (by linarith)

private lemma isBigO_sin {p : ℝ} (hp0 : 0 ≤ p) (hp : 2 * p ≤ 3) :
    (fun q : ℝ × ℝ => sin (2 * p * (q.2 * sin q.1)) -
      (2 * p * (q.2 * sin q.1) - (2 * p * (q.2 * sin q.1)) ^ 3 / 6)) =O[𝓟 box]
      fun q => q.2 ^ 4 := by
  refine isBigO_principal.2 ⟨3 ^ 4 / 100, fun q hq => ?_⟩
  have hz := abs_arg_le hp0 hp hq
  have hz1 := hz.trans (by linarith [hq.2.2] : 3 * q.2 ≤ 1)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  have h2 := pow_le_pow_of_le_one (abs_nonneg _) hz1 (by norm_num : 4 ≤ 5)
  rw [mul_pow] at h1
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (pow_nonneg hq.2.1 4)]
  exact (sin_bound hz1).trans (by linarith)

private lemma isBigO_sqrt :
    (fun q : ℝ × ℝ => √(1 - q.2 ^ 2) - (1 - q.2 ^ 2 / 2)) =O[𝓟 box] fun q => q.2 ^ 4 := by
  have hpos : ∀ q ∈ box, 0 < 1 - q.2 ^ 2 / 2 + √(1 - q.2 ^ 2) := fun q hq => by
    nlinarith [hq.2.1, hq.2.2, sqrt_nonneg (1 - q.2 ^ 2)]
  have hc : Continuous fun q : ℝ × ℝ => 1 - q.2 ^ 2 / 2 + √(1 - q.2 ^ 2) := by fun_prop
  refine isBigO_of_eq ((hc.continuousOn.inv₀ fun q hq => (hpos q hq).ne').const_smul
    (-1 / 4 : ℝ)) fun q hq => ?_
  have h1 : (√(1 - q.2 ^ 2) - (1 - q.2 ^ 2 / 2)) * (1 - q.2 ^ 2 / 2 + √(1 - q.2 ^ 2)) =
      -(q.2 ^ 4 / 4) := by
    linear_combination sq_sqrt (by nlinarith [hq.2.1, hq.2.2] : 0 ≤ 1 - q.2 ^ 2)
  rw [eq_div_of_mul_eq (hpos q hq).ne' h1]
  simp only [Pi.smul_apply, Pi.inv_apply, smul_eq_mul]
  ring

private lemma isBigO_hansen {p : ℝ} (hp0 : 0 ≤ p) (hp : 2 * p ≤ 3) :
    (fun q => hansen p q - hansenPoly p q) =O[𝓟 box] fun q => q.2 ^ 4 := by
  have t1 := isBigO_mul isBigO_denom (continuous_hansenNum p).continuousOn
  have t2 := isBigO_mul (isBigO_cos hp0 hp) (g := fun q => binomPoly (q.2 * cos q.1) *
    (((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) * cos (2 * p * q.1) +
      2 * (1 - q.2 ^ 2 / 2) * (sin q.1 * (cos q.1 - q.2)) * sin (2 * p * q.1)))
    (Continuous.continuousOn (by unfold binomPoly; fun_prop))
  have t3 := isBigO_mul (isBigO_sin hp0 hp) (g := fun q => binomPoly (q.2 * cos q.1) *
    (((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) * sin (2 * p * q.1) -
      2 * (1 - q.2 ^ 2 / 2) * (sin q.1 * (cos q.1 - q.2)) * cos (2 * p * q.1)))
    (Continuous.continuousOn (by unfold binomPoly; fun_prop))
  have t4 := isBigO_mul isBigO_sqrt (g := fun q => binomPoly (q.2 * cos q.1) *
    (2 * (sin q.1 * (cos q.1 - q.2)) * (sin (2 * p * q.1) * cos (2 * p * (q.2 * sin q.1)) -
      cos (2 * p * q.1) * sin (2 * p * (q.2 * sin q.1)))))
    (Continuous.continuousOn (by unfold binomPoly; fun_prop))
  refine (((t1.add t2).add t3).add t4).congr_left fun q => ?_
  simp only [hansen, hansenNum, hansenPoly]
  ring

/-- If `hansenPoly p` is `Q + O(x ^ n)` and `Q` has mean `I x` over `E`, then
`spinOrbitH p x = I x + O(x ^ n)`. -/
private lemma exists_abs_spinOrbitH_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp : 2 * p ≤ 3) {n : ℕ}
    (hn : n ≤ 4) {Q P : ℝ × ℝ → ℝ} (hQ : Continuous Q) (hP : Continuous P)
    (hQP : ∀ q, hansenPoly p q = Q q + q.2 ^ n * P q) {I : ℝ → ℝ}
    (hI : ∀ x, ∫ E in (0 : ℝ)..(2 * π), Q (E, x) = 2 * π * I x) :
    ∃ K, ∀ x ∈ Icc (0 : ℝ) (1 / 3), |spinOrbitH p x - I x| ≤ K * x ^ n := by
  have hpi := pi_pos
  have h4 : (fun q : ℝ × ℝ => q.2 ^ 4) =O[𝓟 box] fun q => q.2 ^ n :=
    isBigO_of_eq (g := fun q => q.2 ^ (4 - n)) (by fun_prop) fun q _ => by
      rw [← pow_add, Nat.add_sub_cancel' hn]
  obtain ⟨K, hK⟩ := isBigO_principal.1 <| ((isBigO_hansen hp0 hp).trans h4).add <|
    isBigO_of_eq (n := n) (f := fun q => hansenPoly p q - Q q) hP.continuousOn fun q _ => by
      rw [hQP q]
      ring
  refine ⟨K, fun x hx => ?_⟩
  have hcont : ContinuousOn (fun E => hansen p (E, x)) (uIcc 0 (2 * π)) := by
    rw [uIcc_of_le (by positivity)]
    exact (continuousOn_hansen p).comp (by fun_prop) fun E hE => ⟨hE, hx⟩
  have hcQ : Continuous fun E => Q (E, x) := by fun_prop
  have e1 : spinOrbitH p x - I x = 1 / (2 * π) *
      ∫ E in (0 : ℝ)..(2 * π), (hansen p (E, x) - Q (E, x)) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable (hcQ.intervalIntegrable _ _),
      hI, spinOrbitH_eq p hx]
    field_simp
  have e2 : ‖∫ E in (0 : ℝ)..(2 * π), (hansen p (E, x) - Q (E, x))‖ ≤
      K * x ^ n * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun E hE => ?_
    rw [uIoc_of_le (by positivity)] at hE
    have := hK (E, x) ⟨Ioc_subset_Icc_self hE, hx⟩
    simp only [sub_add_sub_cancel] at this
    rwa [norm_eq_abs (x ^ n), abs_of_nonneg (pow_nonneg hx.1 n)] at this
  rw [sub_zero, abs_of_pos (by positivity)] at e2
  rw [e1, abs_mul, abs_of_pos (by positivity), ← norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- `H(1, x) = 1 - 5 / 2 * x ^ 2 + O(x ^ 4)`. -/
private lemma exists_abs_spinOrbitH_one_sub_le :
    ∃ K, ∀ x ∈ Icc (0 : ℝ) (1 / 3), |spinOrbitH 1 x - (1 - 5 / 2 * x ^ 2)| ≤ K * x ^ 4 := by
  refine exists_abs_spinOrbitH_sub_le (by norm_num) (by norm_num) le_rfl
    (Q := fun q => 1 + 2 * cos q.1 * q.2 + (11 * cos q.1 ^ 2 - 8) * q.2 ^ 2 +
      (24 * cos q.1 ^ 3 - 20 * cos q.1) * q.2 ^ 3)
    (P := fun q => 44 / 3 * cos q.1 ^ 4 - 160 / 3 * cos q.1 ^ 2 + 26 / 3 +
      (308 / 3 * cos q.1 ^ 5 - 328 / 3 * cos q.1 ^ 3 + 80 / 3 * cos q.1) * q.2 +
      (-(428 / 3) * cos q.1 ^ 6 + 84 * cos q.1 ^ 4 + 60 * cos q.1 ^ 2 - 4 / 3) * q.2 ^ 2 +
      (184 * cos q.1 ^ 7 - 880 / 3 * cos q.1 ^ 5 + 344 / 3 * cos q.1 ^ 3 - 16 / 3 * cos q.1) *
        q.2 ^ 3 +
      (-(400 / 3) * cos q.1 ^ 8 + 760 / 3 * cos q.1 ^ 6 - 320 / 3 * cos q.1 ^ 4 -
        40 / 3 * cos q.1 ^ 2) * q.2 ^ 4 +
      (160 / 3 * cos q.1 ^ 9 - 400 / 3 * cos q.1 ^ 7 + 320 / 3 * cos q.1 ^ 5 -
        80 / 3 * cos q.1 ^ 3) * q.2 ^ 5)
    (by fun_prop) (by fun_prop) (fun q => ?_) fun x => ?_
  · have h1 : hansenPoly 1 q = binomPoly (q.2 * cos q.1) *
        (((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) *
            ((2 * cos q.1 ^ 2 - 1) * (1 - 2 * q.2 ^ 2 * sin q.1 ^ 2) +
              4 * cos q.1 * q.2 * sin q.1 ^ 2 * (1 - 2 / 3 * q.2 ^ 2 * sin q.1 ^ 2)) +
          2 * (1 - q.2 ^ 2 / 2) * (cos q.1 - q.2) * sin q.1 ^ 2 *
            (2 * cos q.1 * (1 - 2 * q.2 ^ 2 * sin q.1 ^ 2) -
              (2 * cos q.1 ^ 2 - 1) * (2 * q.2) * (1 - 2 / 3 * q.2 ^ 2 * sin q.1 ^ 2))) := by
      simp only [hansenPoly, mul_one, cos_two_mul, sin_two_mul]
      ring
    rw [h1, sin_sq, binomPoly]
    ring
  · have hd : ∀ E, HasDerivAt (fun E => E + 2 * sin E * x +
        (11 / 2 * (cos E * sin E) - 5 / 2 * E) * x ^ 2 +
        (8 * (cos E ^ 2 * sin E) - 4 * sin E) * x ^ 3)
        (1 + 2 * cos E * x + (11 * cos E ^ 2 - 8) * x ^ 2 +
          (24 * cos E ^ 3 - 20 * cos E) * x ^ 3) E := fun E => by
      have hs := hasDerivAt_sin E
      have hc := hasDerivAt_cos E
      refine ((((hasDerivAt_id E).add ((hs.const_mul 2).mul_const x)).add
        ((((hc.mul hs).const_mul (11 / 2)).sub ((hasDerivAt_id E).const_mul (5 / 2))).mul_const
          (x ^ 2))).add
        ((((hc.pow 2).mul hs).const_mul 8).sub (hs.const_mul 4) |>.mul_const
          (x ^ 3))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      linear_combination (-(11 / 2) * x ^ 2 - 16 * cos E * x ^ 3) * sin_sq_add_cos_sq E
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ => hd E)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sin_two_pi, cos_two_pi, sin_zero, cos_zero]
    ring

/-- `H(3 / 2, x) = 7 / 2 * x + O(x ^ 3)`. -/
private lemma exists_abs_spinOrbitH_three_halves_sub_le :
    ∃ K, ∀ x ∈ Icc (0 : ℝ) (1 / 3), |spinOrbitH (3 / 2) x - 7 / 2 * x| ≤ K * x ^ 3 := by
  refine exists_abs_spinOrbitH_sub_le (by norm_num) (by norm_num) (by norm_num)
    (Q := fun q => cos q.1 + (5 - 3 * cos q.1 ^ 2) * q.2 +
      (9 / 2 * cos q.1 ^ 3 - 3 / 2 * cos q.1) * q.2 ^ 2)
    (P := fun q => -(9 / 2) * cos q.1 ^ 4 + 29 * cos q.1 ^ 2 - 41 / 2 +
      (-36 * cos q.1 ^ 5 + 77 / 2 * cos q.1 ^ 3 - 65 / 2 * cos q.1) * q.2 +
      (188 * cos q.1 ^ 6 - 205 / 2 * cos q.1 ^ 4 - 79 * cos q.1 ^ 2 + 27 / 2) * q.2 ^ 2 +
      (-482 * cos q.1 ^ 7 + 1199 / 2 * cos q.1 ^ 5 - 158 * cos q.1 ^ 3 + 81 / 2 * cos q.1) *
        q.2 ^ 3 +
      (762 * cos q.1 ^ 8 - 1293 * cos q.1 ^ 6 + 450 * cos q.1 ^ 4 + 81 * cos q.1 ^ 2) *
        q.2 ^ 4 +
      (-720 * cos q.1 ^ 9 + 1575 * cos q.1 ^ 7 - 990 * cos q.1 ^ 5 + 135 * cos q.1 ^ 3) *
        q.2 ^ 5 +
      (360 * cos q.1 ^ 10 - 990 * cos q.1 ^ 8 + 900 * cos q.1 ^ 6 - 270 * cos q.1 ^ 4) *
        q.2 ^ 6)
    (by fun_prop) (by fun_prop) (fun q => ?_) fun x => ?_
  · have h1 : hansenPoly (3 / 2) q = binomPoly (q.2 * cos q.1) *
        (((cos q.1 - q.2) ^ 2 - (1 - q.2 ^ 2) * sin q.1 ^ 2) *
            ((4 * cos q.1 ^ 3 - 3 * cos q.1) * (1 - 9 / 2 * q.2 ^ 2 * sin q.1 ^ 2) +
              (4 * cos q.1 ^ 2 - 1) * (3 * q.2) * sin q.1 ^ 2 *
                (1 - 3 / 2 * q.2 ^ 2 * sin q.1 ^ 2)) +
          2 * (1 - q.2 ^ 2 / 2) * (cos q.1 - q.2) * sin q.1 ^ 2 *
            ((4 * cos q.1 ^ 2 - 1) * (1 - 9 / 2 * q.2 ^ 2 * sin q.1 ^ 2) -
              (4 * cos q.1 ^ 3 - 3 * cos q.1) * (3 * q.2) *
                (1 - 3 / 2 * q.2 ^ 2 * sin q.1 ^ 2))) := by
      have h2 : sin (3 * q.1) = (4 * cos q.1 ^ 2 - 1) * sin q.1 := by
        rw [sin_three_mul]
        linear_combination -4 * sin q.1 * sin_sq_add_cos_sq q.1
      simp only [hansenPoly, show 2 * (3 / 2 : ℝ) = 3 by norm_num, cos_three_mul, h2]
      ring
    rw [h1, sin_sq, binomPoly]
    ring
  · have hd : ∀ E, HasDerivAt (fun E => sin E + (7 / 2 * E - 3 / 2 * (cos E * sin E)) * x +
        (3 / 2 * (cos E ^ 2 * sin E) + 3 / 2 * sin E) * x ^ 2)
        (cos E + (5 - 3 * cos E ^ 2) * x + (9 / 2 * cos E ^ 3 - 3 / 2 * cos E) * x ^ 2) E :=
      fun E => by
      have hs := hasDerivAt_sin E
      have hc := hasDerivAt_cos E
      refine ((hs.add ((((hasDerivAt_id E).const_mul (7 / 2)).sub
        ((hc.mul hs).const_mul (3 / 2))).mul_const x)).add
        ((((hc.pow 2).mul hs).const_mul (3 / 2)).add (hs.const_mul (3 / 2)) |>.mul_const
          (x ^ 2))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      linear_combination (3 / 2 * x - 3 * cos E * x ^ 2) * sin_sq_add_cos_sq E
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ => hd E)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sin_two_pi, cos_two_pi, sin_zero, cos_zero]
    ring

/-! ### The capture theorem -/

/-- **Goldreich–Peale spin–orbit resonance capture probability theorem.**
For a satellite with $0 < A < B < C$, mean motion $n > 0$, eccentricity $0 \le e < 1$, resonance
$\dot\theta \approx pn$ with $2p$ a positive integer and $H(p, e) > 0$, where
$H(p, e) = \frac{1}{2\pi}\int_0^{2\pi}(a/r)^3\cos(2f - 2p\mathcal{M})\,d\mathcal{M}$, set
$\omega_0^2 = 3\frac{B - A}{C}n^2H(p, e)$; then $H(1, e) = 1 - \frac{5}{2}e^2 + O(e^4)$ and
$H(3/2, e) = \frac{7}{2}e + O(e^3)$. For the averaged equation
$\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$, call an energy offset
$\delta > 0$ captured if the solution with $\gamma(0) = -\pi/2$ and $\dot\gamma(0) = \sqrt{2\delta}$
stays bounded for $t \ge 0$, and let the capture probability be the fraction of captured
$\delta \in (0, \pi a_0 + 2b\omega_0]$. In the limit $a_0/\omega_0^2 \to 0$, $b/\omega_0 \to 0$ with
$a_0/(b\omega_0) = r > 0$ fixed, the capture probability tends to $1$ if $\pi a_0 \le 2b\omega_0$
and to $2/(1 + \pi a_0/(2b\omega_0))$ otherwise; with $b = 0$ and $a_0 > 0$ the captured
$\delta \in (0, \pi a_0]$ have measure zero.

Sources:
- P. Goldreich and S. J. Peale, Spin-orbit coupling in the solar system, *The Astronomical
  Journal* 71 (1966), pp. 425-438, [DOI:10.1086/109947](https://doi.org/10.1086/109947), credited
  for the capture probability, as presented in C. D. Murray and S. F. Dermott, *Solar System
  Dynamics*, Cambridge University Press (1999), Chapter 5 (Spin-Orbit Coupling), Section 5.5
  (Capture into resonance), pp. 189-224,
  [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read;
  unverified). -/
public theorem goldreich_peale_spin_orbit_resonance_capture
    (A B C n p e : ℝ) (hAB : A < B) (hBC : B < C) (hA : 0 < A) (hn : 0 < n)
    (hp : ∃ k : ℕ, 0 < k ∧ 2 * p = k) (he : 0 ≤ e ∧ e < 1) (hH : 0 < spinOrbitH p e) :
    (∃ K δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo 0 δ,
      |spinOrbitH 1 x - (1 - 5 / 2 * x ^ 2)| ≤ K * x ^ 4 ∧
      |spinOrbitH (3 / 2) x - 7 / 2 * x| ≤ K * x ^ 3) ∧
    (∀ r : ℝ, 0 < r →
      Tendsto (fun ε => captureFraction (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e))
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) ^ 2)
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) / r))
        (nhdsWithin 0 (Ioi 0))
        (nhds (if Real.pi * r ≤ 2 then 1 else 2 / (1 + Real.pi * r / 2)))) ∧
    (∀ a₀ : ℝ, 0 < a₀ →
      volume {δ | δ ∈ Ioc 0 (Real.pi * a₀) ∧
        IsCapturedAt (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e)) a₀ 0 δ} = 0) := by
  -- the conclusion uses `hp` and `he` only through `H(p, e) > 0`
  have _ := hp
  have _ := he
  have hC : 0 < C := hA.trans (hAB.trans hBC)
  have hBA : 0 < (B - A) / C := div_pos (sub_pos.2 hAB) hC
  have hω : 0 < √(3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) := sqrt_pos.2 (by positivity)
  refine ⟨?_, fun r hr => tendsto_captureFraction hω hr,
    fun a₀ ha => volume_isCapturedAt_undamped hω ha⟩
  obtain ⟨K₁, h₁⟩ := exists_abs_spinOrbitH_one_sub_le
  obtain ⟨K₂, h₂⟩ := exists_abs_spinOrbitH_three_halves_sub_le
  refine ⟨max K₁ K₂, 1 / 3, by norm_num, fun x hx => ⟨?_, ?_⟩⟩
  · exact (h₁ x (Ioo_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx.1.le 4))
  · exact (h₂ x (Ioo_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hx.1.le 3))

end WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted
