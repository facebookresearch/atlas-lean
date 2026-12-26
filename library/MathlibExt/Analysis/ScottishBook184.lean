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
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Finiteness
@[expose] public section

namespace MathlibExt.Analysis.ScottishBook184Wanted

/-- **Subharmonic functions on the plane.** A function
$\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is subharmonic if it is upper semicontinuous
and, for every point $(a, b)$ of the plane and every radius $r > 0$,

$$
\varphi(a, b) \le \frac{1}{2\pi} \int_0^{2\pi} \varphi(a + r\cos\theta, b + r\sin\theta)\, d\theta.
$$

The integral is taken to be $0$ when the integrand is not integrable over $[0, 2\pi]$, so for
such a circle the condition only says $\varphi(a, b) \le 0$. -/
def IsSubharmonic (φ : ℝ × ℝ → ℝ) : Prop :=
  UpperSemicontinuous φ ∧ ∀ (p : ℝ × ℝ) (r : ℝ), 0 < r →
    φ p ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      φ (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ)

/-- **Existence of the pure second partial derivatives.** A function
$\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has second partial derivatives if at every
point of the plane the partial derivatives $\varphi_x$ and $\varphi_y$ exist, and the partial
derivatives $\varphi_{xx} = (\varphi_x)_x$ and $\varphi_{yy} = (\varphi_y)_y$ also exist. -/
def HasSecondPartialDerivatives (φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ,
    DifferentiableAt ℝ (fun s => φ (s, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun t => deriv (fun s => φ (s, p.2)) t) p.1 ∧
    DifferentiableAt ℝ (fun s => φ (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun t => deriv (fun s => φ (p.1, s)) t) p.2

open Filter Set Metric MeasureTheory Real Complex
open scoped Topology ENNReal

-- The one-variable second derivative test gives a quadratic majorant along each axis.
private theorem eventually_le_quadratic {f : ℝ → ℝ} {a c : ℝ} (hf : Differentiable ℝ f)
    (hdf : DifferentiableAt ℝ (deriv f) a) (hc : deriv (deriv f) a < 2 * c) :
    ∀ᶠ x in 𝓝 a, f x ≤ f a + deriv f a * (x - a) + c * (x - a) ^ 2 := by
  let g (x : ℝ) := f x - deriv f a * (x - a) - c * (x - a) ^ 2
  have hg (x : ℝ) : HasDerivAt g (deriv f x - deriv f a - c * (2 * (x - a))) x := by
    simpa [g, id_eq, Pi.sub_def, Pi.mul_def] using
      ((hf x).hasDerivAt.sub (((hasDerivAt_id x).sub_const a).const_mul (deriv f a))).sub
        ((((hasDerivAt_id x).sub_const a).pow 2).const_mul c)
  have hdg : deriv g = fun x => deriv f x - deriv f a - c * (2 * (x - a)) :=
    funext fun x => (hg x).deriv
  have hdd : deriv (deriv g) a = deriv (deriv f) a - 2 * c := by
    rw [hdg]
    simpa [Pi.sub_def, id_eq, mul_comm c] using ((hdf.hasDerivAt.sub_const (deriv f a)).sub
      ((((hasDerivAt_id a).sub_const a).const_mul 2).const_mul c)).deriv
  have hmax := isLocalMax_of_deriv_deriv_neg (f := g) (x₀ := a) (by rw [hdd]; linarith)
    (by simp [hdg]) (hg a).continuousAt
  filter_upwards [hmax] with x hx
  change g x ≤ g a at hx
  simp only [g, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hx
  linarith

-- Polar integration on good disks. The circle averages below retain their totalized meaning.
private lemma polarJac_integrable {f : ℂ → ℝ} (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
      _root_.polarCoord.target := by
  refine ⟨?_, ?_⟩
  · apply Measurable.aestronglyMeasurable
    apply measurable_fst.mul (hm.comp ?_)
    change Measurable (fun (p : ℝ × ℝ) => (Complex.polarCoord.symm p))
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    (∫⁻ p in _root_.polarCoord.target, ‖p.1 * f (Complex.polarCoord.symm p)‖ₑ) =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ := by
      apply setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet
      intro p hp
      have h : 0 ≤ p.1 := (show 0 < p.1 from hp.1).le
      dsimp only
      rw [eNorm_mul, Real.eNorm_eq_ofReal h]; rfl
    _ = ∫⁻ z, ‖f z‖ₑ := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
    _ < ⊤ := hi.hasFiniteIntegral

private lemma integral_angular (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ))) =
      (2 * π) * Real.circleAverage f 0 r := by
  have hper : Function.Periodic (fun θ => f (circleMap 0 r θ)) (2 * π) :=
    (periodic_circleMap 0 r).comp f
  have he := hper.intervalIntegral_add_eq (-π) 0
  have hπ := Real.pi_pos
  have harg (t : ℝ) : Complex.polarCoord.symm (r, t) = circleMap 0 r t := by
    simp [circleMap, Complex.exp_mul_I, Complex.polarCoord_symm_apply]
  simp_rw [harg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -π ≤ π)]
  simp only [zero_add, show -π + 2 * π = π by ring] at he
  rw [Real.circleAverage_def]
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]
  exact he

private lemma polar_average_integral {f : ℂ → ℝ} (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun r => r * (2 * π) * Real.circleAverage f 0 r) (Ioi 0) ∧
    ∫ z, f z = ∫ r in Ioi 0, r * (2 * π) * Real.circleAverage f 0 r := by
  have hj := polarJac_integrable hm hi
  rw [_root_.polarCoord_target] at hj
  have he (r : ℝ) : (∫ θ in Ioo (-π) π, r * f (Complex.polarCoord.symm (r, θ))) =
      r * (2 * π) * Real.circleAverage f 0 r := by rw [integral_const_mul, integral_angular]; ring
  constructor
  · simp_rw [← he]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hj
    exact hj.integral_prod_left
  · rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
    simp only [smul_eq_mul]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hj]
    simp_rw [he]

-- Cut both functions off at the boundary. On each concentric circle the cutoffs either agree
-- with their originals or are both zero. Fubini applies to the integrable *area* functions;
-- this comparison does not add or subtract integrals on possibly nonintegrable circles.
private lemma polar_ball_compare {f g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfi : IntegrableOn f (ball c R)) (hgi : IntegrableOn g (ball c R))
    (h : ∀ r, 0 < r → r < R → Real.circleAverage f c r ≤ Real.circleAverage g c r) :
    ∫ z in ball c R, f z ≤ ∫ z in ball c R, g z := by
  classical
  let cut (u : ℂ → ℝ) (z : ℂ) := (ball c R).indicator u (c + z)
  have H (u : ℂ → ℝ) (hm : Measurable u) (hi : IntegrableOn u (ball c R)) :
      IntegrableOn (fun r => r * (2 * π) * Real.circleAverage (cut u) 0 r) (Ioi 0) ∧
      ∫ z, cut u z = ∫ r in Ioi 0, r * (2 * π) * Real.circleAverage (cut u) 0 r := by
    apply polar_average_integral
    · exact (hm.indicator measurableSet_ball).comp (measurable_const.add measurable_id)
    · apply ((measurePreserving_add_left volume c).integrable_comp
        (hm.indicator measurableSet_ball).aestronglyMeasurable).2
      exact (integrable_indicator_iff measurableSet_ball).2 hi
  have hc (u : ℂ → ℝ) (r : ℝ) (hr : 0 < r) :
      Real.circleAverage (cut u) 0 r = if r < R then Real.circleAverage u c r else 0 := by
    have eq (z : ℂ) (hz : z ∈ sphere 0 |r|) : dist (c + z) c = r := by
      simpa [Metric.mem_sphere, abs_of_pos hr, dist_eq_norm] using hz
    by_cases hrR : r < R
    · simp only [ite_eq_left hrR]
      calc
        Real.circleAverage (cut u) 0 r = Real.circleAverage (fun z => u (z + c)) 0 r := by
          apply Real.circleAverage_congr_sphere
          intro z hz
          change (ball c R).indicator u (c + z) = u (z + c)
          rw [indicator_of_mem (show c + z ∈ ball c R from (eq z hz).trans_lt hrR), add_comm c z]
        _ = _ := Real.circleAverage_map_add_const
    · simp only [ite_eq_right hrR]
      calc
        Real.circleAverage (cut u) 0 r = Real.circleAverage (fun _ => (0 : ℝ)) 0 r := by
          apply Real.circleAverage_congr_sphere
          intro z hz
          exact indicator_of_notMem (show c + z ∉ ball c R by simpa [mem_ball, eq z hz] using hrR) _
        _ = _ := Real.circleAverage_const ..
  have Hf := H f hf hfi
  have Hg := H g hg hgi
  change _ ∧ (∫ z, cut f z) = _ at Hf
  change _ ∧ (∫ z, cut g z) = _ at Hg
  have hfg : (∫ z, cut f z) ≤ ∫ z, cut g z := by
    rw [Hf.2, Hg.2]
    apply integral_mono_ae Hf.1 Hg.1
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    change r * (2 * π) * Real.circleAverage (cut f) 0 r ≤
      r * (2 * π) * Real.circleAverage (cut g) 0 r
    rw [hc f r hr, hc g r hr]
    split_ifs with hrR
    · exact mul_le_mul_of_nonneg_left (h r hr hrR) (by have : 0 < r := hr; positivity)
    · exact le_rfl
  simpa only [cut, integral_add_left_eq_self, integral_indicator measurableSet_ball] using hfg

-- On a Baire patch of any closed set, the coordinate unit segments have a common lower bound.
private theorem baire_axis_patch
    (u : ℂ → ℝ) (S : Set ℂ)
    (husc : UpperSemicontinuous u)
    (hh : ∀ s : ℂ, Continuous (fun t : ℝ => u (s + (t : ℂ))))
    (hv : ∀ s : ℂ, Continuous (fun t : ℝ => u (s + (t : ℂ) * Complex.I)))
    (hclosed : IsClosed S) (hne : S.Nonempty) :
    ∃ p ∈ S, ∃ R : ℝ, 0 < R ∧ ∃ n : ℕ,
      ∀ s ∈ S, dist s p < R → ∀ t : ℝ, |t| ≤ 1 →
        -(n : ℝ) ≤ u (s + (t : ℂ)) ∧
        -(n : ℝ) ≤ u (s + (t : ℂ) * Complex.I) := by
  classical
  let : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let : CompleteSpace S := hclosed.completeSpace_coe
  let T := {t : ℝ // |t| ≤ 1}
  let A (n : ℕ) : Set ℂ := {w | -(n : ℝ) ≤ u w}
  have hA (n : ℕ) : IsClosed (A n) := by
    have ho : IsOpen {w : ℂ | u w < -(n : ℝ)} := by
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      exact husc w _ hw
    have he : A n = {w : ℂ | u w < -(n : ℝ)}ᶜ := by
      ext w
      change (-(n : ℝ) ≤ u w) ↔ ¬ u w < -(n : ℝ)
      exact not_lt.symm
    rw [he]
    exact ho.isClosed_compl
  let C (n : ℕ) : Set S :=
    ⋂ t : T,
      ((fun s : S => (s : ℂ) + ((t : ℝ) : ℂ)) ⁻¹' A n) ∩
      ((fun s : S => (s : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ⁻¹' A n)
  have hC (n : ℕ) : IsClosed (C n) := by
    apply isClosed_iInter
    intro t
    exact ((hA n).preimage (continuous_subtype_val.add continuous_const)).inter
      ((hA n).preimage (continuous_subtype_val.add continuous_const))
  have seg (f : ℝ → ℝ) (hf : Continuous f) :
      ∃ b : ℝ, ∀ t : ℝ, |t| ≤ 1 → b ≤ f t := by
    have hc : IsCompact (f '' Set.Icc (-1 : ℝ) 1) := isCompact_Icc.image hf
    obtain ⟨b, hb⟩ := hc.bddBelow
    refine ⟨b, fun t ht => ?_⟩
    exact hb ⟨t, abs_le.mp ht, rfl⟩
  have hcover : (⋃ n, C n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    obtain ⟨b, hb⟩ := seg _ (hh (s : ℂ))
    obtain ⟨c, hc⟩ := seg _ (hv (s : ℂ))
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-b) (-c))
    have hnb : -(n : ℝ) ≤ b := by
      linarith only [le_trans (le_max_left (-b) (-c)) hn]
    have hnc : -(n : ℝ) ≤ c := by
      linarith only [le_trans (le_max_right (-b) (-c)) hn]
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iInter.mpr (fun t => ?_)⟩
    exact ⟨hnb.trans (hb t.val t.property), hnc.trans (hc t.val t.property)⟩
  have hi : ∃ n, (interior (C n)).Nonempty := by
    apply nonempty_interior_of_iUnion_of_closed <;> assumption
  obtain ⟨n, p, hp⟩ := hi
  obtain ⟨R, hR, hball⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  refine ⟨(p : ℂ), p.property, R, hR, n, ?_⟩
  intro s hs hsp t ht
  have hsub : (⟨s, hs⟩ : S) ∈ Metric.ball p R := hsp
  have hm : (⟨s, hs⟩ : S) ∈ C n := interior_subset (hball hsub)
  exact Set.mem_iInter.mp hm (⟨t, ht⟩ : T)

private theorem axis_projection (s z : ℂ) :
    ∃ t : ℝ, |t| ≤ dist z s ∧
      (dist (s + (t : ℂ)) z ≤ 3 * dist z s / 4 ∨
       dist (s + (t : ℂ) * Complex.I) z ≤ 3 * dist z s / 4) := by
  let w := z - s
  have hsum : |w.re| ^ 2 + |w.im| ^ 2 = dist z s ^ 2 := by
    rw [dist_eq_norm]
    change |w.re| ^ 2 + |w.im| ^ 2 = ‖w‖ ^ 2
    rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  have bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y)
      (he : x ^ 2 + y ^ 2 = dist z s ^ 2) :
      y ≤ dist z s ∧ x ≤ 3 * dist z s / 4 := by
    constructor
    · apply (sq_le_sq₀ hy dist_nonneg).mp
      nlinarith only [he, sq_nonneg x]
    · apply (sq_le_sq₀ hx (show 0 ≤ 3 * dist z s / 4 by positivity)).mp
      have h₂ := (sq_le_sq₀ hx hy).mpr hxy
      nlinarith only [he, h₂, sq_nonneg (dist z s)]
  rcases le_total |w.im| |w.re| with h | h
  · obtain ⟨hlen, hsmall⟩ := bounds (abs_nonneg _) (abs_nonneg _) h
      (by simpa only [add_comm] using hsum)
    have hd : z - (s + (w.re : ℂ)) = (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    refine ⟨w.re, hlen, Or.inl ?_⟩
    calc
      dist (s + (w.re : ℂ)) z = dist z (s + (w.re : ℂ)) := dist_comm _ _
      _ = |w.im| := by rw [dist_eq_norm, hd, norm_mul]; simp [Real.norm_eq_abs]
      _ ≤ 3 * dist z s / 4 := hsmall
  · obtain ⟨hlen, hsmall⟩ := bounds (abs_nonneg _) (abs_nonneg _) h hsum
    have hd : z - (s + (w.im : ℂ) * Complex.I) = (w.re : ℂ) := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    refine ⟨w.im, hlen, Or.inr ?_⟩
    calc
      dist (s + (w.im : ℂ) * Complex.I) z =
          dist z (s + (w.im : ℂ) * Complex.I) := dist_comm _ _
      _ = |w.re| := by rw [dist_eq_norm, hd]; simp [Real.norm_eq_abs]
      _ ≤ 3 * dist z s / 4 := hsmall

-- A disk-chain estimate: a value at distance at most 3d/4 controls the mass on the d/4 disk.
private lemma propagate_mass_le {v : ℂ → ℝ} {S : Set ℂ} {w : ℂ} {r : ℝ}
    (hS : S ⊆ ball w r) (hi : IntegrableOn v (ball w r))
    (hn : ∀ x ∈ ball w r, 0 ≤ v x)
    (hm : (∫ x in ball w r, v x) ≤ volume.real (ball w r) * v w) :
    (∫ x in S, v x) ≤ volume.real (ball w r) * v w := by
  have hn' : 0 ≤ᵐ[volume.restrict (ball w r)] v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    exact hn x hx
  have hS' : S ≤ᵐ[volume] ball w r :=
    Eventually.of_forall fun _ hx => hS hx
  exact (setIntegral_mono_set hi hn' hS').trans hm

private lemma propagate_const_mass_le {v : ℂ → ℝ} {a : ℂ} {s L : ℝ}
    (hi : IntegrableOn v (ball a s)) (hL : ∀ x ∈ ball a s, L ≤ v x) :
    volume.real (ball a s) * L ≤ ∫ x in ball a s, v x := by
  have : IsFiniteMeasure (volume.restrict (ball a s)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hc : IntegrableOn (fun _ : ℂ => L) (ball a s) := integrable_const L
  have hle : (fun _ : ℂ => L) ≤ᵐ[volume.restrict (ball a s)] v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    exact hL x hx
  calc
    volume.real (ball a s) * L = ∫ _x in ball a s, L := by
      simp [smul_eq_mul]
    _ ≤ ∫ x in ball a s, v x := integral_mono_ae hc hi hle

private lemma supermean_propagate {v : ℂ → ℝ} {z q : ℂ} {d : ℝ} (hd : 0 < d)
    (hv : ∀ x ∈ ball z d, 0 ≤ v x)
    (hi : ∀ w r, 0 < r → closedBall w r ⊆ ball z d → IntegrableOn v (ball w r))
    (hm : ∀ w r, 0 < r → closedBall w r ⊆ ball z d →
      (∫ x in ball w r, v x) ≤ volume.real (ball w r) * v w)
    (hq : dist q z ≤ 3 * d / 4) :
    (∫ x in ball z (d / 4), v x) / volume.real (ball z (d / 4)) ≤ (4 * 16 ^ 12 : ℝ) * v q := by
  have area (c : ℂ) (r : ℝ) (hr : 0 < r) : volume.real (ball c r) = Real.pi * r ^ 2 := by
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr.le, mul_comm]
  let A : ℝ := (∫ x in ball z (d / 4), v x) / volume.real (ball z (d / 4))
  let p (j : ℕ) : ℂ := z + ((j : ℝ) / 12) • (q - z)
  have closedInside {w : ℂ} {r : ℝ} (h : dist w z + r < d) :
      closedBall w r ⊆ ball z d := by
    intro x hx
    have hx' := mem_closedBall.mp hx
    exact mem_ball.mpr (by linarith [dist_triangle x w z])
  have mass {S : Set ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
      (hwr : dist w z + r < d) (hs : S ⊆ ball w r) :
      (∫ x in S, v x) ≤ volume.real (ball w r) * v w := by
    have hcl := closedInside hwr
    exact propagate_mass_le hs (hi w r hr hcl)
      (fun x hx => hv x (hcl (ball_subset_closedBall hx))) (hm w r hr hcl)
  have radial (j : ℕ) (hj : j ≤ 12) : dist (p j) z ≤ 3 * d / 4 := by
    have hj' : (j : ℝ) ≤ 12 := by exact_mod_cast hj
    calc
      dist (p j) z = ((j : ℝ) / 12) * dist q z := by
        simp [p, dist_eq_norm]
      _ ≤ 1 * dist q z :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ ≤ _ := by simpa using hq
  have stepDist (j : ℕ) : dist (p j) (p (j + 1)) ≤ d / 16 := by
    have ht : (j : ℝ) / 12 - ((j + 1 : ℕ) : ℝ) / 12 = -(1 / 12 : ℝ) := by
      push_cast
      ring
    calc
      dist (p j) (p (j + 1)) = (1 / 12 : ℝ) * dist q z := by
        simp only [p, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
          norm_smul, Real.norm_eq_abs, ht]
        norm_num
      _ ≤ _ := by linarith [hq]
  -- On the little disks along the segment zq, each supermean estimate loses at most
  -- the fixed ratio of the areas. There are only twelve steps, independently of d.
  have chain : ∀ j : ℕ, j ≤ 12 → ∀ w ∈ ball (p j) (d / 32),
      A / (4 * (16 : ℝ) ^ j) ≤ v w := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      have hwz : dist w z < d / 32 := by simpa [p] using mem_ball.mp hw
      have hs : ball z (d / 4) ⊆ ball w (d / 2) := by
        intro x hx
        apply mem_ball.mpr
        linarith [mem_ball.mp hx, dist_triangle x z w, dist_comm z w]
      have h := mass (w := w) (r := d / 2) (by positivity) (by linarith) hs
      have ha : 0 < volume.real (ball z (d / 4)) := by
        rw [area z _ (by positivity)]; positivity
      have hratio :
          volume.real (ball w (d / 2)) = 4 * volume.real (ball z (d / 4)) := by
        rw [area w _ (by positivity), area z _ (by positivity)]; ring
      have hA : A ≤ 4 * v w := by
        apply (div_le_iff₀ ha).2
        rw [hratio] at h
        calc
          _ ≤ _ := h
          _ = _ := by ring
      simp only [pow_zero, mul_one]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith)
    | succ j ih =>
      intro hj w hw
      have hw' := mem_ball.mp hw
      have hwr : dist w z + d / 8 < d := by
        linarith [dist_triangle w (p (j + 1)) z, radial (j + 1) hj]
      have hs : ball (p j) (d / 32) ⊆ ball w (d / 8) := by
        intro x hx
        apply mem_ball.mpr
        linarith [mem_ball.mp hx, stepDist j, dist_comm (p (j + 1)) w,
          dist_triangle x (p j) (p (j + 1)), dist_triangle x (p (j + 1)) w]
      let L : ℝ := A / (4 * (16 : ℝ) ^ j)
      have hsmall : IntegrableOn v (ball (p j) (d / 32)) :=
        (hi w (d / 8) (by positivity) (closedInside hwr)).mono_set hs
      have hlow := propagate_const_mass_le (L := L) hsmall (ih (by omega))
      have hhigh := mass (w := w) (r := d / 8) (by positivity) hwr hs
      have ha : 0 < volume.real (ball (p j) (d / 32)) := by
        rw [area (p j) _ (by positivity)]; positivity
      have hratio :
          volume.real (ball w (d / 8)) = 16 * volume.real (ball (p j) (d / 32)) := by
        rw [area w _ (by positivity), area (p j) _ (by positivity)]; ring
      have hL : L ≤ 16 * v w := by
        apply (mul_le_mul_iff_of_pos_left ha).mp
        calc
          _ ≤ _ := hlow.trans hhigh
          _ = _ := by rw [hratio]; ring
      have hA := (div_le_iff₀ (by positivity : 0 < 4 * (16 : ℝ) ^ j)).mp hL
      apply (div_le_iff₀ (by positivity : 0 < 4 * (16 : ℝ) ^ (j + 1))).2
      calc
        A ≤ _ := hA
        _ = _ := by rw [pow_succ]; ring
  have hp12 : p 12 = q := by norm_num [p]
  have hmem : q ∈ ball (p 12) (d / 32) := by
    rw [hp12, mem_ball, dist_self]; positivity
  have hend := (div_le_iff₀ (by norm_num : 0 < 4 * (16 : ℝ) ^ 12)).mp
    (chain 12 (by decide) q hmem)
  simpa [A, mul_comm] using hend

-- Sum the mass estimates over a disjoint family of disks with fivefold enlargements.
private theorem integrableOn_ball_of_vitali_mass
    {S : Set ℂ} {p : ℂ} {a M K : ℝ} {u : ℂ → ℝ}
    (hS : IsClosed S) (hp : p ∈ S) (ha : 0 < a)
    (hu : Measurable u)
    (hM : ∀ x ∈ ball p (4 * a), u x ≤ M)
    (hlocal : ∀ z ∈ ball p a \ S,
      let B := ball z (Metric.infDist z S / 4)
      IntegrableOn (fun x => M - u x) B volume ∧
        (∫ x in B, (M - u x) ∂volume) ≤ K * (volume B).toReal)
    (hbound : ∀ x ∈ S ∩ ball p a, M - u x ≤ K) :
    IntegrableOn u (ball p a) volume := by
  classical
  let D : Set ℂ := ball p a
  let T : Set ℂ := D \ S
  let A : Set ℂ := S ∩ D
  let r : ℂ → ℝ := fun z => Metric.infDist z S / 20
  let b : ℂ → Set ℂ := fun z => ball z (r z)
  let B : ℂ → Set ℂ := fun z => ball z (5 * r z)
  let v : ℂ → ℝ := fun x => M - u x
  let F : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (v x)
  let c : ℝ≥0∞ := ENNReal.ofReal K
  have hpD : p ∈ D := mem_ball_self ha
  have hK : 0 ≤ K :=
    (sub_nonneg.mpr (hM p (mem_ball_self (by linarith)))).trans
      (hbound p ⟨hp, hpD⟩)
  have hB (z : ℂ) : B z = ball z (Metric.infDist z S / 4) := by
    dsimp [B, r]
    congr 1
    ring
  have hdlt (z : ℂ) (hz : z ∈ T) : Metric.infDist z S < a := by
    have hzp : dist z p < a := hz.1
    exact (Metric.infDist_le_dist_of_mem hp).trans_lt hzp
  have hrpos (z : ℂ) (hz : z ∈ T) : 0 < r z := by
    have hne : S.Nonempty := ⟨p, hp⟩
    have hn : z ∉ S := hz.2
    have hd := (hS.notMem_iff_infDist_pos hne).mp hn
    exact div_pos hd (by norm_num)
  have hrle (z : ℂ) (hz : z ∈ T) : r z ≤ a := by
    dsimp [r]
    linarith [hdlt z hz]
  have hbig (z : ℂ) (hz : z ∈ T) : B z ⊆ ball p (2 * a) := by
    intro x hx
    rw [hB] at hx
    have hxz : dist x z < Metric.infDist z S / 4 := hx
    have hzp : dist z p < a := hz.1
    change dist x p < 2 * a
    linarith [dist_triangle x z p, hdlt z hz]
  have hsmall (z : ℂ) (hz : z ∈ T) : b z ⊆ ball p (2 * a) := by
    apply Set.Subset.trans _ (hbig z hz)
    exact ball_subset_ball (by linarith [hrpos z hz] : r z ≤ 5 * r z)
  have hvD (x : ℂ) (hx : x ∈ D) : 0 ≤ v x :=
    sub_nonneg.mpr (hM x (ball_subset_ball (by linarith : a ≤ 4 * a) hx))
  have hvB (z : ℂ) (hz : z ∈ T) (x : ℂ) (hx : x ∈ B z) : 0 ≤ v x :=
    sub_nonneg.mpr (hM x
      (ball_subset_ball (by linarith : 2 * a ≤ 4 * a) (hbig z hz hx)))
  -- The small disks are disjoint, and the fivefold enlargements cover the complement of S.
  obtain ⟨t, ht, hdj, hraw⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      T (fun z : ℂ => z) r a hrle 5 (by norm_num)
  change t.PairwiseDisjoint b at hdj
  have hcover : T ⊆ ⋃ i : t, B i.val := by
    intro z hz
    have hself : z ∈ b z := mem_ball_self (hrpos z hz)
    obtain ⟨j, hj, hsub⟩ := hraw z hz
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hsub hself⟩
  have : Countable t := (hdj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun z hz => nonempty_ball.mpr (hrpos z (ht hz)))).to_subtype
  have hpair : Pairwise (fun i j : t => Disjoint (b i.val) (b j.val)) := by
    intro i j hij
    exact hdj i.property j.property (fun e => hij (Subtype.ext e))
  have hpack : (∑' i : t, volume (b i.val)) ≤ volume (ball p (2 * a)) := by
    rw [← measure_iUnion hpair (fun _ => measurableSet_ball)]
    exact measure_mono (Set.iUnion_subset fun i => hsmall i.val (ht i.property))
  -- Each enlarged disk costs exactly 25 times the area of its disjoint small disk.
  have hscale (z : ℂ) (hz : z ∈ t) : volume (B z) = 25 * volume (b z) := by
    dsimp only [B, b]
    rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
      mul_pow]
    norm_num
    ring
  have hmass (z : ℂ) (hz : z ∈ t) :
      (∫⁻ x in B z, F x ∂volume) ≤ (c * 25) * volume (b z) := by
    have hzT := ht hz
    obtain ⟨hi, hm⟩ :
        IntegrableOn v (B z) volume ∧
          (∫ x in B z, v x ∂volume) ≤ K * (volume (B z)).toReal := by
      simpa only [hB, v] using hlocal z hzT
    have hmeas : MeasurableSet (B z) := measurableSet_ball
    have hnn : 0 ≤ᵐ[volume.restrict (B z)] v := by
      filter_upwards [ae_restrict_mem (μ := volume) hmeas] with x hx
      exact hvB z hzT x hx
    have hfin : volume (B z) ≠ ⊤ := by
      dsimp [B]
      exact measure_ball_ne_top
    calc
      (∫⁻ x in B z, F x ∂volume)
          = ENNReal.ofReal (∫ x in B z, v x ∂volume) :=
              (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
      _ ≤ ENNReal.ofReal (K * (volume (B z)).toReal) :=
            ENNReal.ofReal_le_ofReal hm
      _ = c * volume (B z) := by
            rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hfin]
      _ = (c * 25) * volume (b z) := by rw [hscale z hz, mul_assoc]
  have hTmass : (∫⁻ x in T, F x ∂volume) ≤
      (c * 25) * volume (ball p (2 * a)) := by
    calc
      (∫⁻ x in T, F x ∂volume)
          ≤ ∫⁻ x in ⋃ i : t, B i.val, F x ∂volume := lintegral_mono_set hcover
      _ ≤ ∑' i : t, ∫⁻ x in B i.val, F x ∂volume := by apply lintegral_iUnion_le
      _ ≤ ∑' i : t, (c * 25) * volume (b i.val) :=
            tsum_le_tsum fun i => hmass i.val i.property
      _ = (c * 25) * ∑' i : t, volume (b i.val) := by rw [ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right hpack _
  have hAmeas : MeasurableSet A := hS.measurableSet.inter measurableSet_ball
  have hAmass : (∫⁻ x in A, F x ∂volume) ≤ c * volume D := by
    calc
      (∫⁻ x in A, F x ∂volume) ≤ ∫⁻ _ in A, c ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hAmeas] with x hx
        exact ENNReal.ofReal_le_ofReal (hbound x hx)
      _ = c * volume A := by simp
      _ ≤ c * volume D := mul_le_mul_right (measure_mono Set.inter_subset_right) _
  have hfinite : (∫⁻ x in D, F x ∂volume) < ⊤ := by
    have huD : D = A ∪ T := by
      ext x
      change (x ∈ D) ↔ (x ∈ S ∧ x ∈ D) ∨ (x ∈ D ∧ x ∉ S)
      tauto
    calc
      (∫⁻ x in D, F x ∂volume) = ∫⁻ x in A ∪ T, F x ∂volume := by rw [huD]
      _ ≤ (∫⁻ x in A, F x ∂volume) + ∫⁻ x in T, F x ∂volume := by
            apply lintegral_union_le
      _ ≤ c * volume D + (c * 25) * volume (ball p (2 * a)) :=
            add_le_add hAmass hTmass
      _ < ⊤ := by
            dsimp [c, D]
            finiteness
  have hvi : IntegrableOn v D volume := by
    refine ⟨(measurable_const.sub hu).aestronglyMeasurable, ?_⟩
    change (∫⁻ x in D, ‖v x‖ₑ ∂volume) < ⊤
    calc
      (∫⁻ x in D, ‖v x‖ₑ ∂volume) = ∫⁻ x in D, F x ∂volume := by
        apply lintegral_congr_ae
        have hmD : MeasurableSet D := measurableSet_ball
        filter_upwards [ae_restrict_mem (μ := volume) hmD] with x hx
        change ‖v x‖ₑ = ENNReal.ofReal (v x)
        exact Real.eNorm_eq_ofReal (hvD x hx)
      _ < ⊤ := hfinite
  have hci : IntegrableOn (fun _ : ℂ => M) D volume := integrableOn_const measure_ball_ne_top
  simpa [v, Pi.sub_def] using hci.sub hvi

-- Remove the apparent singular set of the area integral.
-- A local mass estimate on a good disk propagates from a point on one of the
-- controlled coordinate segments. The covering lemma then removes a patch of the bad set.
private lemma locallyIntegrable_of_separate {u : ℂ → ℝ}
    (hu : UpperSemicontinuous u)
    (hh : ∀ s : ℂ, Continuous fun t : ℝ => u (s + t))
    (hv : ∀ s : ℂ, Continuous fun t : ℝ => u (s + t * I))
    (hm : ∀ z r, 0 < r → u z ≤ Real.circleAverage u z r) : LocallyIntegrable u := by
  classical
  let S := {z : ℂ | ¬ IntegrableAtFilter u (𝓝 z) volume}
  have hgood : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have hi : IntegrableAtFilter u (𝓝 z) volume := not_not.mp hz
    obtain ⟨t, ht, hit⟩ := hi
    filter_upwards [eventually_mem_nhds_iff.mpr ht] with w hw
    exact not_not.mpr ⟨t, hw, hit⟩
  have hS : IsClosed S := isOpen_compl_iff.mp hgood
  have hloc : LocallyIntegrableOn u Sᶜ := fun z hz =>
    (show IntegrableAtFilter u (𝓝 z) volume from not_not.mp hz).filter_mono nhdsWithin_le_nhds
  intro z₀
  by_contra hn
  have hne : S.Nonempty := ⟨z₀, hn⟩
  obtain ⟨p, hp, R, hR, n, hseg⟩ := baire_axis_patch u S hu hh hv hS hne
  let a := min (R / 3) (1 / 8)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haR : a ≤ R / 3 := min_le_left ..
  have ha1 : a ≤ 1 / 8 := min_le_right ..
  have hpc : p ∈ closedBall p (4 * a) := mem_closedBall_self (by positivity)
  obtain ⟨b, _, hb⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨p, hpc⟩
    (isCompact_closedBall p (4 * a)) (hu.upperSemicontinuousOn _)
  let M := u b
  have hM (x : ℂ) (hx : x ∈ ball p (4 * a)) : u x ≤ M := hb (ball_subset_closedBall hx)
  let C : ℝ := 4 * 16 ^ 12
  have hC : 1 ≤ C := by norm_num [C]
  have hvp := (hseg p hp (by simpa) 0 (by norm_num)).1
  have hsum : 0 ≤ M + n := by
    have hm0 : -(n : ℝ) ≤ u p := by simpa using hvp
    linarith [hM p (mem_ball_self (by positivity))]
  apply hp
  refine ⟨ball p a, ball_mem_nhds p ha, integrableOn_ball_of_vitali_mass (K := C * (M + n))
    hS hp ha hu.measurable hM ?_ ?_⟩
  · intro z hz
    let d := infDist z S
    have hd : 0 < d := (hS.notMem_iff_infDist_pos hne).mp hz.2
    have hzp : dist z p < a := hz.1
    have hda : d < a := (infDist_le_dist_of_mem hp).trans_lt hzp
    obtain ⟨s, hs, he⟩ := hS.exists_infDist_eq_dist hne z
    have hds : dist z s = d := he.symm
    have hsp : dist s p < R := by linarith [dist_triangle s z p, dist_comm s z]
    obtain ⟨t, ht, hq⟩ := axis_projection s z
    obtain ⟨hl, hv'⟩ := hseg s hs hsp t (by linarith)
    have hex : ∃ q, dist q z ≤ 3 * d / 4 ∧ -(n : ℝ) ≤ u q := by
      rw [hds] at hq
      exact hq.elim (fun h => ⟨_, h, hl⟩) (fun h => ⟨_, h, hv'⟩)
    obtain ⟨q, hq, huq⟩ := hex
    have hdis (w : ℂ) (hw : w ∈ ball z d) : w ∈ Sᶜ := by
      intro hs'
      have hzw := infDist_le_dist_of_mem (x := z) hs'
      have := mem_ball.mp hw
      rw [dist_comm] at this
      exact this.not_ge hzw
    have hdom (w : ℂ) (hw : w ∈ ball z d) : w ∈ ball p (4 * a) := by
      exact mem_ball.mpr (by linarith [mem_ball.mp hw, dist_triangle w z p])
    have hfi (w : ℂ) (r : ℝ) (h : closedBall w r ⊆ ball z d) : IntegrableOn u (ball w r) :=
      (hloc.integrableOn_compact_subset (h.trans hdis) (isCompact_closedBall w r)).mono_set
        ball_subset_closedBall
    have hci (w : ℂ) (r : ℝ) : IntegrableOn (fun _ : ℂ => M) (ball w r) :=
      integrableOn_const measure_ball_ne_top
    have hvi (w : ℂ) (r : ℝ) (h : closedBall w r ⊆ ball z d) :
        IntegrableOn (fun x => M - u x) (ball w r) := (hci w r).sub (hfi w r h)
    have hsub (w : ℂ) (r : ℝ) (h : closedBall w r ⊆ ball z d) :
        (∫ x in ball w r, M - u x) ≤ volume.real (ball w r) * (M - u w) := by
      have hμ : IntegrableOn (fun _ : ℂ => u w) (ball w r) := integrableOn_const measure_ball_ne_top
      have hu' := polar_ball_compare measurable_const hu.measurable hμ (hfi w r h)
        (fun s hs _ => (Real.circleAverage_const (u w) w s).le.trans (hm w s hs))
      rw [integral_sub (hci w r) (hfi w r h)]
      simp only [setIntegral_const, smul_eq_mul] at hu' ⊢
      linarith
    have hmass := supermean_propagate hd (fun w hw => sub_nonneg.mpr (hM w (hdom w hw)))
      (fun w r _ => hvi w r) (fun w r _ => hsub w r) hq
    have hpos : 0 < volume.real (ball z (d / 4)) :=
      ENNReal.toReal_pos (measure_ball_pos volume z (by positivity)).ne' measure_ball_ne_top
    refine ⟨hvi z _ (fun x hx => mem_ball.mpr (by linarith [mem_closedBall.mp hx])), ?_⟩
    have h := (div_le_iff₀ hpos).mp hmass
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hpos.le
    change C * (M - u q) ≤ C * (M + n)
    gcongr; linarith
  · intro x hx
    have hax := (hseg x hx.1 (by linarith [mem_ball.mp hx.2]) 0 (by norm_num)).1
    have hax' : -(n : ℝ) ≤ u x := by simpa using hax
    calc
      M - u x ≤ M + n := by linarith
      _ ≤ C * (M + n) := le_mul_of_one_le_left hsum hC

-- The area submean inequality gives harmonic comparison even without joint continuity.
private theorem comparison_area_max
    {K : Set ℂ} (hK : IsCompact K) {w : ℂ → ℝ}
    (hw : UpperSemicontinuous w)
    (hi : ∀ c : ℂ, ∀ r : ℝ, 0 < r → IntegrableOn w (ball c r) volume)
    (hm : ∀ c : ℂ, ∀ r : ℝ, 0 < r →
      volume.real (ball c r) * w c ≤ ∫ z in ball c r, w z)
    (hbd : ∀ z ∈ frontier K, w z ≤ 0) :
    ∀ z ∈ K, w z ≤ 0 := by
  classical
  intro z hz
  by_contra! hpos
  obtain ⟨p, hp, hpmax⟩ : ∃ p ∈ K, IsMaxOn w K p :=
    UpperSemicontinuousOn.exists_isMaxOn ⟨z, hz⟩ hK (hw.upperSemicontinuousOn K)
  have htop (x : ℂ) (hx : x ∈ K) : w x ≤ w p := hpmax hx
  -- Among all maximizers take a rightmost one. An interior maximizer forces equality a.e.
  -- on a small disk, which includes positive area strictly farther to the right.
  let A : Set ℂ := K ∩ {x | w p ≤ w x}
  have hlevel : IsClosed {x : ℂ | w p ≤ w x} := by
    change IsClosed (w ⁻¹' Ici (w p))
    simpa only [← preimage_compl, compl_Iio] using (hw.isOpen_preimage (w p)).isClosed_compl
  have hA : IsCompact A := hK.inter_right hlevel
  have hpA : p ∈ A := ⟨hp, le_refl (w p)⟩
  obtain ⟨c, hc, hcmax⟩ : ∃ c ∈ A, IsMaxOn Complex.re A c :=
    hA.exists_isMaxOn ⟨p, hpA⟩ Complex.continuous_re.continuousOn
  have hright (x : ℂ) (hx : x ∈ A) : x.re ≤ c.re := hcmax hx
  have hcK : c ∈ K := hc.1
  have hpc : w p ≤ w c := hc.2
  have hcpos : 0 < w c := hpos.trans_le ((htop z hz).trans hpc)
  have hcint : c ∈ interior K := by
    by_contra hn
    exact (not_lt_of_ge (hbd c ⟨subset_closure hcK, hn⟩)) hcpos
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp isOpen_interior c hcint
  let B := ball c r
  have hBK : B ⊆ K := hrsub.trans interior_subset
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfin : volume B < ⊤ := by
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall c r).measure_lt_top
  let : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa using hfin⟩
  have hle : ∀ᵐ x ∂volume.restrict B, w x ≤ w c := by
    filter_upwards [ae_restrict_mem (μ := volume) hBmeas] with x hx
    exact (htop x (hBK hx)).trans hpc
  have hiw : Integrable w (volume.restrict B) := hi c r hr
  have hic : Integrable (fun _ : ℂ => w c) (volume.restrict B) :=
    integrable_const _
  have heqi : (∫ x in B, w x) = ∫ _ in B, w c := by
    apply le_antisymm
    · exact integral_mono_ae hiw hic hle
    · simpa only [B, setIntegral_const, smul_eq_mul] using hm c r hr
  have heq : ∀ᵐ x ∂volume.restrict B, w x = w c := (integral_eq_iff_of_ae_le hiw hic hle).mp heqi
  -- Transfer the restricted a.e. statement before using positivity of volume.
  have heq' : ∀ᵐ x ∂volume, x ∈ B → w x = w c :=
    (ae_restrict_iff' hBmeas).mp heq
  let O : Set ℂ := B ∩ {x : ℂ | c.re < x.re}
  have hopen : IsOpen O :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hne : O.Nonempty := by
    refine ⟨c + ((r / 2 : ℝ) : ℂ), ?_, ?_⟩
    · change dist (c + ((r / 2 : ℝ) : ℂ)) c < r
      simpa [dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr] using (half_lt_self hr)
    · change c.re < (c + ((r / 2 : ℝ) : ℂ)).re
      simpa using (half_pos hr)
  have hnull : ∀ᵐ x ∂volume, x ∉ O := by
    filter_upwards [heq'] with x hx
    intro hxO
    have hxB : x ∈ B := hxO.1
    have hxA : x ∈ A := ⟨hBK hxB, hpc.trans (hx hxB).symm.le⟩
    exact (not_lt_of_ge (hright x hxA)) hxO.2
  have hzero : volume O = 0 := by
    simpa using (ae_iff.mp hnull)
  exact (ne_of_gt (hopen.measure_pos volume hne)) hzero

-- Bilinear barriers on quadrants. Shrinking the square by one half improves the xy coefficient.
private def Rim (r x y : ℝ) : Prop :=
  (|x| ≤ r ∧ |y| ≤ r) ∧ (|x| = r ∨ |y| = r)

private def Edge (v : ℝ × ℝ → ℝ) (a r B : ℝ) : Prop :=
  ∀ x y : ℝ, Rim r x y →
    v (x, y) ≤ -a * (x ^ 2 + y ^ 2) + B * |x * y|

private def SquareRectComparison (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ l u s t d b c e : ℝ, l < u → s < t →
    (∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc s t,
      (x = l ∨ x = u ∨ y = s ∨ y = t) →
        v (x, y) ≤ d + b * x + c * y + e * x * y) →
    ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc s t,
      v (x, y) ≤ d + b * x + c * y + e * x * y

private theorem squareChooseSide {p r : ℝ} (hr : 0 < r) (hp : |p| ≤ r / 2) :
    ∃ l u k : ℝ, l < u ∧ p ∈ Set.Icc l u ∧
      ∀ x ∈ Set.Icc l u, |x| ≤ r ∧ k * x = |x| ∧
        ((x = l ∨ x = u) → (x = 0 ∨ |x| = r)) := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  by_cases h : p < 0
  · refine ⟨-r, 0, -1, by linarith, ⟨by linarith, h.le⟩, ?_⟩
    intro x hx
    obtain ⟨hxl, hxu⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonpos hxu]
      linarith
    · rw [abs_of_nonpos hxu]; ring
    · rintro (he | he)
      · right
        rw [abs_of_nonpos hxu]
        linarith
      · exact Or.inl he
  · refine ⟨0, r, 1, hr, ⟨le_of_not_gt h, by linarith⟩, ?_⟩
    intro x hx
    obtain ⟨hxl, hxu⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · simpa only [abs_of_nonneg hxl] using hxu
    · simp [abs_of_nonneg hxl]
    · rintro (he | he)
      · exact Or.inl he
      · exact Or.inr (by simpa only [abs_of_nonneg hxl] using he)

private theorem squareCoordGap {r p x : ℝ} (hr : 0 < r)
    (hp : |p| ≤ r / 2) (hx : |x| = r) :
    r ^ 2 / 4 ≤ (x - p) ^ 2 := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  by_cases h : x < 0
  · rw [abs_of_neg h] at hx
    have h₁ : 0 ≤ (p - x) - r / 2 := by linarith
    have h₂ : 0 ≤ (p - x) + r / 2 := by linarith
    nlinarith only [mul_nonneg h₁ h₂]
  · rw [abs_of_nonneg (le_of_not_gt h)] at hx
    have h₁ : 0 ≤ (x - p) - r / 2 := by linarith
    have h₂ : 0 ≤ (x - p) + r / 2 := by linarith
    nlinarith only [mul_nonneg h₁ h₂]

-- At a point of the half-square, add a squared-distance term centered at that point. It
-- vanishes there, pays for the coefficient improvement on the far edges, and exactly cancels
-- the pure squares of the old majorant. The resulting polynomial is bilinear on the quadrant.
private theorem squareStepInside {v : ℝ × ℝ → ℝ} {a r B : ℝ}
    (hc : SquareRectComparison v) (hr : 0 < r) (ha : 0 ≤ a)
    (hxaxis : ∀ x : ℝ, |x| ≤ r → v (x, 0) ≤ -a * x ^ 2)
    (hyaxis : ∀ y : ℝ, |y| ≤ r → v (0, y) ≤ -a * y ^ 2)
    (hE : Edge v a r B)
    (p q : ℝ) (hp : |p| ≤ r / 2) (hq : |q| ≤ r / 2) :
    v (p, q) ≤ -a * (p ^ 2 + q ^ 2) + (B - a / 4) * |p * q| := by
  obtain ⟨l, u, k, hlu, hpI, hX⟩ := squareChooseSide hr hp
  obtain ⟨s, t, j, hst, hqI, hY⟩ := squareChooseSide hr hq
  let d : ℝ := a * (p ^ 2 + q ^ 2)
  let b : ℝ := -2 * a * p
  let c : ℝ := -2 * a * q
  let e : ℝ := (B - a / 4) * k * j
  have poly (x y : ℝ) (hxi : x ∈ Set.Icc l u) (hyi : y ∈ Set.Icc s t) :
      d + b * x + c * y + e * x * y =
        -a * (x ^ 2 + y ^ 2) + (B - a / 4) * |x * y| + a * ((x - p) ^ 2 + (y - q) ^ 2) := by
    have hk : k * x = |x| := (hX x hxi).2.1
    have hj : j * y = |y| := (hY y hyi).2.1
    dsimp only [d, b, c, e]
    rw [abs_mul, ← hk, ← hj]
    ring
  have boundary : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc s t,
      (x = l ∨ x = u ∨ y = s ∨ y = t) →
        v (x, y) ≤ d + b * x + c * y + e * x * y := by
    intro x hxi y hyi hwall
    rw [poly x y hxi hyi]
    obtain ⟨hxr, _, hxe⟩ := hX x hxi
    obtain ⟨hyr, _, hye⟩ := hY y hyi
    have hcases : (x = 0 ∨ y = 0) ∨ (|x| = r ∨ |y| = r) := by
      rcases hwall with h | h | h | h
      · rcases hxe (Or.inl h) with h₀ | hᵣ
        · exact Or.inl (Or.inl h₀)
        · exact Or.inr (Or.inl hᵣ)
      · rcases hxe (Or.inr h) with h₀ | hᵣ
        · exact Or.inl (Or.inl h₀)
        · exact Or.inr (Or.inl hᵣ)
      · rcases hye (Or.inl h) with h₀ | hᵣ
        · exact Or.inl (Or.inr h₀)
        · exact Or.inr (Or.inr hᵣ)
      · rcases hye (Or.inr h) with h₀ | hᵣ
        · exact Or.inl (Or.inr h₀)
        · exact Or.inr (Or.inr hᵣ)
    have hcorr : 0 ≤ a * ((x - p) ^ 2 + (y - q) ^ 2) :=
      mul_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rcases hcases with (hx₀ | hy₀) | houter
    · subst x
      have hbase : v (0, y) ≤ -a * ((0 : ℝ) ^ 2 + y ^ 2) + (B - a / 4) * |(0 : ℝ) * y| := by
        simpa using hyaxis y hyr
      exact hbase.trans (le_add_of_nonneg_right hcorr)
    · subst y
      have hbase : v (x, 0) ≤ -a * (x ^ 2 + (0 : ℝ) ^ 2) + (B - a / 4) * |x * (0 : ℝ)| := by
        simpa using hxaxis x hxr
      exact hbase.trans (le_add_of_nonneg_right hcorr)
    · have hedge := hE x y ⟨⟨hxr, hyr⟩, houter⟩
      have hxy : |x * y| ≤ r * r := by
        rw [abs_mul]
        exact mul_le_mul hxr hyr (abs_nonneg y) hr.le
      have hgap : |x * y| / 4 ≤ (x - p) ^ 2 + (y - q) ^ 2 := by
        rcases houter with hx | hy
        · nlinarith only [hxy, squareCoordGap hr hp hx, sq_nonneg (y - q)]
        · nlinarith only [hxy, squareCoordGap hr hq hy, sq_nonneg (x - p)]
      calc
        v (x, y) ≤ -a * (x ^ 2 + y ^ 2) + B * |x * y| := hedge
        _ = (-a * (x ^ 2 + y ^ 2) + (B - a / 4) * |x * y|) + a * (|x * y| / 4) := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hgap ha) _
  have hpoint := hc l u s t d b c e hlu hst boundary p hpI q hqI
  rw [poly p q hpI hqI] at hpoint
  simpa using hpoint

private theorem squareStep {v : ℝ × ℝ → ℝ} {a r B : ℝ}
    (hc : SquareRectComparison v) (hr : 0 < r) (ha : 0 ≤ a)
    (hxaxis : ∀ x : ℝ, |x| ≤ r → v (x, 0) ≤ -a * x ^ 2)
    (hyaxis : ∀ y : ℝ, |y| ≤ r → v (0, y) ≤ -a * y ^ 2)
    (hE : Edge v a r B) :
    Edge v a (r / 2) (B - a / 4) := by
  intro p q hpq
  exact squareStepInside hc hr ha hxaxis hyaxis hE p q hpq.1.1 hpq.1.2

private theorem finiteInit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g w : X → ℝ} (hf : UpperSemicontinuous f)
    (hg : Continuous g) (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x)
    (hz : ∀ x, w x = 0 → f x < g x) :
    ∃ N : ℕ, ∀ x, f x < g x + (N : ℝ) * w x := by
  classical
  let U : ℕ → Set X := fun n => {x | f x < g x + (n : ℝ) * w x}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change f x < g x + (n : ℝ) * w x at hx
    obtain ⟨b, hfb, hbg⟩ := exists_between hx
    have hg' : Continuous (fun z => g z + (n : ℝ) * w z) :=
      hg.add (continuous_const.mul hw)
    have h₁ : ∀ᶠ z in 𝓝 x, f z < b := hf x b hfb
    have h₂ : ∀ᶠ z in 𝓝 x, b < g z + (n : ℝ) * w z :=
      (isOpen_lt continuous_const hg').mem_nhds hbg
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact hz₁.trans hz₂
  have hm : Monotone U := by
    intro i j hij x hx
    change f x < g x + (i : ℝ) * w x at hx
    change f x < g x + (j : ℝ) * w x
    exact hx.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hw0 x)) _)
  have hc : (Set.univ : Set X) ⊆ ⋃ n, U n := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_cases h : w x = 0
    · exact ⟨0, by simpa [U, h] using hz x h⟩
    · have hp : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm h)
      obtain ⟨n, hn⟩ := exists_nat_gt ((f x - g x) / w x)
      refine ⟨n, ?_⟩
      change f x < g x + (n : ℝ) * w x
      linarith [(div_lt_iff₀ hp).mp hn]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s.sup id, ?_⟩
  intro x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hns, hnx⟩ := Set.mem_iUnion.mp hn
  exact hm (Finset.le_sup (f := id) hns) hnx

-- The initial coefficient is finite; iteration eventually makes it nonpositive.
private theorem square_barrier_false {v : ℝ × ℝ → ℝ} {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hu : UpperSemicontinuous v) (hc : SquareRectComparison v) (h0 : v (0, 0) = 0)
    (hx : ∀ x, |x| ≤ R → v (x, 0) ≤ -(2 * a) * x ^ 2)
    (hy : ∀ y, |y| ≤ R → v (0, y) ≤ -(2 * a) * y ^ 2) : False := by
  classical
  let K := {p : ℝ × ℝ | Rim R p.1 p.2}
  have hK : IsCompact K := by
    apply (isCompact_Icc (a := (-R, -R)) (b := (R, R))).of_isClosed_subset
    · exact ((isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)).inter
        ((isClosed_eq continuous_fst.abs continuous_const).union
        (isClosed_eq continuous_snd.abs continuous_const))
    · intro p hp
      exact ⟨⟨(abs_le.mp hp.1.1).1, (abs_le.mp hp.1.2).1⟩,
        ⟨(abs_le.mp hp.1.1).2, (abs_le.mp hp.1.2).2⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (p : K) := -a * (p.val.1 ^ 2 + p.val.2 ^ 2)
  let w (p : K) := |p.val.1 * p.val.2|
  have hz (p : K) (hp : w p = 0) : v p.val < g p := by
    obtain ⟨⟨x, y⟩, hm⟩ := p
    change |x * y| = 0 at hp
    obtain h | h := mul_eq_zero.mp (abs_eq_zero.mp hp)
    · subst x
      have hrim := hm.2
      have hyr : |y| = R := hrim.resolve_left (by simp [hR.ne])
      have hny : y ≠ 0 := fun h' => by simp [h', hR.ne] at hyr
      have he := hy y hm.1.2
      change v (0, y) < -a * (0 ^ 2 + y ^ 2)
      nlinarith [mul_pos ha (sq_pos_of_ne_zero hny)]
    · subst y
      have hxr : |x| = R := hm.2.resolve_right (by simp [hR.ne])
      have hnx : x ≠ 0 := fun h' => by simp [h', hR.ne] at hxr
      have he := hx x hm.1.1
      change v (x, 0) < -a * (x ^ 2 + 0 ^ 2)
      nlinarith [mul_pos ha (sq_pos_of_ne_zero hnx)]
  obtain ⟨A, hA⟩ := finiteInit (f := fun p : K => v p.val) (g := g) (w := w)
    (fun p b hb => continuous_subtype_val.continuousAt (hu p.val b hb)) (by dsimp [g]; fun_prop)
    (by dsimp [w]; fun_prop) (fun _ => abs_nonneg _) hz
  have hinit : Edge v a R A := fun x y hm => (hA ⟨(x, y), hm⟩).le
  have hiter : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      Edge v a r ((A : ℝ) - (n : ℝ) * (a / 4)) := by
    intro n
    induction n with
    | zero => exact ⟨R, hR, le_rfl, by simpa using hinit⟩
    | succ n ih =>
      obtain ⟨r, hr, hrR, he⟩ := ih
      refine ⟨r / 2, by positivity, by linarith, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact squareStep hc hr ha.le
        (fun x hx' => (hx x (hx'.trans hrR)).trans (by nlinarith [mul_nonneg ha.le (sq_nonneg x)]))
        (fun y hy' => (hy y (hy'.trans hrR)).trans (by nlinarith [mul_nonneg ha.le (sq_nonneg y)]))
        he
  obtain ⟨n, hn⟩ := exists_nat_gt ((A : ℝ) / (a / 4))
  have hcoef : A - (n : ℝ) * (a / 4) ≤ 0 := sub_nonpos.mpr ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨r, hr, _, he⟩ := hiter n
  have hcomparison := hc (-r) r (-r) r (-a * r ^ 2) 0 0 0 (by linarith) (by linarith)
  have H (x y : ℝ) (hxr : |x| ≤ r) (hyr : |y| ≤ r) (hout : |x| = r ∨ |y| = r) :
      v (x, y) ≤ -a * r ^ 2 := by
    have h := he x y ⟨⟨hxr, hyr⟩, hout⟩
    have hq : r ^ 2 ≤ x ^ 2 + y ^ 2 := by
      rcases hout with hh | hh <;> rw [← hh, sq_abs] <;> linarith [sq_nonneg x, sq_nonneg y]
    linarith [mul_le_mul_of_nonneg_left hq ha.le,
      mul_nonpos_of_nonpos_of_nonneg hcoef (abs_nonneg (x * y))]
  have hw : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r,
      x = -r ∨ x = r ∨ y = -r ∨ y = r → v (x, y) ≤ -a * r ^ 2 + 0 * x + 0 * y + 0 * x * y := by
    intro x hxr y hyr hwall
    simp only [zero_mul, add_zero]
    apply H _ _ (abs_le.mpr hxr) (abs_le.mpr hyr)
    rcases hwall with h | h | h | h <;> simp [h, abs_of_pos hr]
  have hzI : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hend := hcomparison hw 0 hzI 0 hzI
  rw [h0] at hend
  nlinarith [mul_pos ha (sq_pos_of_pos hr)]

-- Subtracting a harmonic quadratic preserves the rectangle comparison needed for the barriers.
private theorem quadratic_comparison {u : ℂ → ℝ} (hu : UpperSemicontinuous u)
    (hi : LocallyIntegrable u) (hm : ∀ z r, 0 < r → u z ≤ Real.circleAverage u z r)
    (k m n A : ℝ) : SquareRectComparison (fun p => u ⟨p.1, p.2⟩ -
      (k + m * p.1 + n * p.2 + A * (p.1 ^ 2 - p.2 ^ 2))) := by
  intro l r s t d b c e _ _ hbd x hx y hy
  let F (z : ℂ) : ℂ := (k + d : ℝ) + ((m + b : ℝ) - (n + c : ℝ) * I) * z +
    ((A : ℂ) - (e / 2 : ℝ) * I) * z ^ 2
  let H (z : ℂ) := (F z).re
  have he (z : ℂ) : H z = (k + m * z.re + n * z.im + A * (z.re ^ 2 - z.im ^ 2)) +
      (d + b * z.re + c * z.im + e * z.re * z.im) := by
    simp [H, F, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hcont : Continuous H := by dsimp [H, F]; fun_prop
  have hmH (w : ℂ) (ρ : ℝ) : Real.circleAverage H w ρ = H w := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    intro z _
    apply AnalyticAt.harmonicAt_re (f := F)
    dsimp [F]; fun_prop
  let W (z : ℂ) := u z - H z
  have hW : UpperSemicontinuous W := by
    simpa only [W, sub_eq_add_neg, Pi.neg_apply] using hu.add hcont.neg.upperSemicontinuous
  have huB (w : ℂ) (ρ : ℝ) : IntegrableOn u (ball w ρ) :=
    (hi.integrableOn_isCompact (isCompact_closedBall w ρ)).mono_set ball_subset_closedBall
  have hHB (w : ℂ) (ρ : ℝ) : IntegrableOn H (ball w ρ) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall w ρ)).mono_set
      ball_subset_closedBall
  have hWi (w : ℂ) (ρ : ℝ) (_ : 0 < ρ) : IntegrableOn W (ball w ρ) := (huB w ρ).sub (hHB w ρ)
  have hWm (w : ℂ) (ρ : ℝ) (_ : 0 < ρ) :
      volume.real (ball w ρ) * W w ≤ ∫ z in ball w ρ, W z := by
    have hμ (v : ℝ) : IntegrableOn (fun _ : ℂ => v) (ball w ρ) :=
      integrableOn_const measure_ball_ne_top
    have h₁ := polar_ball_compare measurable_const hu.measurable (hμ (u w)) (huB w ρ)
      (fun r hr _ => (Real.circleAverage_const (u w) w r).le.trans (hm w r hr))
    have h₂ := polar_ball_compare hcont.measurable measurable_const (hHB w ρ) (hμ (H w))
      (fun r _ _ => by rw [hmH, Real.circleAverage_const])
    simp only [setIntegral_const, smul_eq_mul] at h₁ h₂
    dsimp only [W]
    rw [integral_sub (huB w ρ) (hHB w ρ), mul_sub]
    exact sub_le_sub h₁ h₂
  let K := {z : ℂ | z.re ∈ Icc l r ∧ z.im ∈ Icc s t}
  have hK : IsCompact K := by
    exact (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).mpr
      (isCompact_Icc.prod (isCompact_Icc (a := s) (b := t)))
  have hfront (z : ℂ) (hz : z ∈ frontier K) : W z ≤ 0 := by
    have hzK : z ∈ K := hK.isClosed.closure_eq ▸ hz.1
    have hzbd : z.re = l ∨ z.re = r ∨ z.im = s ∨ z.im = t := by
      by_contra! hn
      have ho : IsOpen {v : ℂ | v.re ∈ Ioo l r ∧ v.im ∈ Ioo s t} :=
        (isOpen_Ioo.preimage Complex.continuous_re).inter
          (isOpen_Ioo.preimage Complex.continuous_im)
      have hz' : z ∈ {v : ℂ | v.re ∈ Ioo l r ∧ v.im ∈ Ioo s t} :=
        ⟨⟨lt_of_le_of_ne hzK.1.1 hn.1.symm, lt_of_le_of_ne hzK.1.2 hn.2.1⟩,
         ⟨lt_of_le_of_ne hzK.2.1 hn.2.2.1.symm, lt_of_le_of_ne hzK.2.2 hn.2.2.2⟩⟩
      exact hz.2 (mem_interior_iff_mem_nhds.mpr <| mem_of_superset (ho.mem_nhds hz')
        (fun v hv => ⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩))
    have hb := hbd z.re hzK.1 z.im hzK.2 hzbd
    change u z - _ ≤ _ at hb
    dsimp only [W]
    rw [he]; linarith
  have hend := comparison_area_max hK hW hWi hWm hfront ⟨x, y⟩ (show _ ∈ K from ⟨hx, hy⟩)
  dsimp only [W] at hend
  rw [he] at hend
  dsimp at hend ⊢
  linarith

/--
**Subharmonic functions with second partial derivatives have nonnegative Laplacian.** Let
$\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be subharmonic, and suppose that its
partial derivatives $\varphi_x$, $\varphi_{xx}$, $\varphi_y$ and $\varphi_{yy}$ exist at every
point of the plane. Then $\varphi_{xx}(p) + \varphi_{yy}(p) \ge 0$ for every point $p$ of the
plane.

Eremenko states that this answers Problem 184 of the Scottish Book, posed by S. Saks. A. Eremenko's paper (arXiv
version 1, read 10 December 2026) reproduces the entry and proves the inequality at a point for
subharmonic functions in the usual sense whose first partial derivatives exist on the two
coordinate lines through the point and whose pure second partial derivatives exist at it. The
case of a circle on which $\varphi$ is not integrable, whose average is taken to be $0$ in the definition of subharmonic used here, is
derived here.

Source: A. Eremenko, A problem of Stanislaw Saks, Mat. Stud. 52 (2019), no. 2, 173–175,
https://arxiv.org/abs/1911.09530.

Source: S. Saks, Problem 184, in R. D. Mauldin (ed.), The Scottish Book, 2nd ed., Birkhäuser,
2015 (not read; unverified).
-/
theorem saks184_subharmonic_laplacian_nonneg :
    ∀ φ : ℝ × ℝ → ℝ, IsSubharmonic φ → HasSecondPartialDerivatives φ →
      ∀ p : ℝ × ℝ, 0 ≤ deriv (fun t => deriv (fun s => φ (s, p.2)) t) p.1 +
        deriv (fun t => deriv (fun s => φ (p.1, s)) t) p.2 := by
  intro φ hφ hder p
  let u (z : ℂ) := φ (p.1 + z.re, p.2 + z.im)
  have hu : UpperSemicontinuous u := by
    intro z b hb
    exact (show Continuous (fun z : ℂ => (p.1 + z.re, p.2 + z.im)) by fun_prop).continuousAt
      (hφ.1 _ b hb)
  have hm (z : ℂ) (r : ℝ) (hr : 0 < r) : u z ≤ Real.circleAverage u z r := by
    have hθ (θ : ℝ) : u (circleMap z r θ) =
        φ ((p.1 + z.re) + r * Real.cos θ, (p.2 + z.im) + r * Real.sin θ) := by
      simp [u, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.mul_re, Complex.mul_im, add_assoc]
    simpa only [Real.circleAverage_def, hθ, one_div, smul_eq_mul] using
      hφ.2 (p.1 + z.re, p.2 + z.im) r hr
  have hX (y : ℝ) : Differentiable ℝ (fun x => φ (x, y)) := fun x => (hder (x, y)).1
  have hY (x : ℝ) : Differentiable ℝ (fun y => φ (x, y)) := fun y => (hder (x, y)).2.2.1
  have hh (s : ℂ) : Continuous fun t : ℝ => u (s + t) := by
    simpa [u, Function.comp_def, add_assoc] using (hX (p.2 + s.im)).continuous.comp
      (show Continuous (fun t : ℝ => (p.1 + s.re) + t) by fun_prop)
  have hv (s : ℂ) : Continuous fun t : ℝ => u (s + t * I) := by
    simpa [u, Function.comp_def, Complex.mul_re, Complex.mul_im, add_assoc] using
      (hY (p.1 + s.re)).continuous.comp
        (show Continuous (fun t : ℝ => (p.2 + s.im) + t) by fun_prop)
  have hlocal := locallyIntegrable_of_separate hu hh hv hm
  let X (t : ℝ) := φ (t, p.2)
  let Y (t : ℝ) := φ (p.1, t)
  let D := deriv (deriv X) p.1
  let E := deriv (deriv Y) p.2
  change 0 ≤ D + E
  by_contra! hneg
  -- Remove the tangent linear terms and balance the two axis curvatures with A(x² - y²).
  -- A negative trace would leave strictly negative quadratic upper bounds on both axes.
  let A := (D - E) / 4
  let a := -(D + E) / 16
  have ha : 0 < a := by dsimp only [a]; linarith
  have hDx : deriv (deriv X) p.1 < 2 * (A - 2 * a) := by change D < _; dsimp only [A, a]; linarith
  have hEy : deriv (deriv Y) p.2 < 2 * (-A - 2 * a) := by change E < _; dsimp only [A, a]; linarith
  obtain ⟨Rx, hRx, hbx⟩ := Metric.mem_nhds_iff.mp <|
    eventually_le_quadratic (f := X) (hX _) (hder p).2.1 hDx
  obtain ⟨Ry, hRy, hby⟩ := Metric.mem_nhds_iff.mp <|
    eventually_le_quadratic (f := Y) (hY _) (hder p).2.2.2 hEy
  let R := min Rx Ry / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hrx : R < Rx := (half_lt_self (lt_min hRx hRy)).trans_le (min_le_left ..)
  have hry : R < Ry := (half_lt_self (lt_min hRx hRy)).trans_le (min_le_right ..)
  let m := deriv X p.1
  let n := deriv Y p.2
  let v (z : ℝ × ℝ) := u ⟨z.1, z.2⟩ - (φ p + m * z.1 + n * z.2 + A * (z.1 ^ 2 - z.2 ^ 2))
  have hUS : UpperSemicontinuous (fun z : ℝ × ℝ => u ⟨z.1, z.2⟩) := fun z b hb =>
    (show Continuous (fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) from
      Complex.equivRealProdCLM.symm.continuous).continuousAt (hu _ b hb)
  have hUSv : UpperSemicontinuous v := by
    apply hUS.add (g := fun z => -(φ p + m * z.1 + n * z.2 + A * (z.1 ^ 2 - z.2 ^ 2)))
      (show Continuous _ by fun_prop).upperSemicontinuous
  apply square_barrier_false (v := v) hR ha hUSv (quadratic_comparison hu hlocal hm (φ p) m n A)
    (by simp [v, u])
  · intro x hx
    have hm' : p.1 + x ∈ ball p.1 Rx := by simpa [mem_ball, Real.dist_eq] using hx.trans_lt hrx
    have hb := hbx hm'
    change X (p.1 + x) ≤ X p.1 + m * (p.1 + x - p.1) + (A - 2 * a) * (p.1 + x - p.1) ^ 2 at hb
    simp [X, v, u] at hb ⊢
    linarith
  · intro y hy
    have hm' : p.2 + y ∈ ball p.2 Ry := by simpa [mem_ball, Real.dist_eq] using hy.trans_lt hry
    have hb := hby hm'
    change Y (p.2 + y) ≤ Y p.2 + n * (p.2 + y - p.2) + (-A - 2 * a) * (p.2 + y - p.2) ^ 2 at hb
    simp [Y, v, u] at hb ⊢
    linarith

end MathlibExt.Analysis.ScottishBook184Wanted
