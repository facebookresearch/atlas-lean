/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.CrossProduct

import all MathlibExt.Physics.ProbabilityCurrentContinuity
import MathlibExt.Analysis.Calculus.ContinuousPartialsContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Madelung hydrodynamic form of the Schrödinger equation

Removing the unit phase from the Schrödinger equation separates its real and imaginary parts.
The real part gives the Hamilton–Jacobi equation; the imaginary part gives mass conservation
after multiplication by the positive amplitude. Differentiating the real equation gives the
force law, using symmetry of the spacetime Hessian of the phase.

## References

* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics, Vol. III*
  (§§21-1, 21-2, 21-5 and 21-8, Eqs. 21.3, 21.17, 21.19 and 21.31–21.38)][feynman2010lecturesIII]
-/

namespace WantedExt.Physics

open ProbabilityCurrentContinuity
open scoped BigOperators Topology

private noncomputable def phase (h s : ℝ) : ℂ := Complex.exp (Complex.I * ↑(s / h))

-- Coefficients of the first and second derivatives after removing the unit phase.
private noncomputable def slope (h r dr ds : ℝ) : ℂ :=
  ↑dr + Complex.I * ↑(r * (ds / h))

private noncomputable def curvature (h r dr ds u w du dw : ℝ) : ℂ :=
  ↑(du - r * (ds / h) * (w / h)) + Complex.I * ↑(dr * (w / h) + u * (ds / h) + r * (dw / h))

private theorem phase_deriv {s : ℝ → ℝ} {ds x : ℝ} (h : ℝ) (hs : HasDerivAt s ds x) :
    HasDerivAt (fun t => phase h (s t)) (phase h (s x) * (Complex.I * ↑(ds / h))) x :=
  ((hs.div_const h).ofReal_comp.const_mul Complex.I).cexp

private theorem polar_deriv {r s : ℝ → ℝ} {dr ds x : ℝ} (h : ℝ)
    (hr : HasDerivAt r dr x) (hs : HasDerivAt s ds x) :
    HasDerivAt (fun t => (r t : ℂ) * phase h (s t))
      (slope h (r x) dr ds * phase h (s x)) x := by
  convert hr.ofReal_comp.mul (phase_deriv h hs) using 1
  simp only [slope, Complex.ofReal_mul]
  ring

private theorem polar_second_deriv {r s u w : ℝ → ℝ} {dr ds du dw x : ℝ} (h : ℝ)
    (hr : HasDerivAt r dr x) (hs : HasDerivAt s ds x)
    (hu : HasDerivAt u du x) (hw : HasDerivAt w dw x) :
    HasDerivAt (fun t => slope h (r t) (u t) (w t) * phase h (s t))
      (curvature h (r x) dr ds (u x) (w x) du dw * phase h (s x)) x := by
  have hc := hu.ofReal_comp.add (((hr.mul (hw.div_const h)).ofReal_comp).const_mul Complex.I)
  convert hc.mul (phase_deriv h hs) using 1 <;> try rfl
  simp only [curvature, Pi.add_apply, Pi.mul_apply, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  linear_combination -(r x : ℂ) * (↑(ds / h) : ℂ) * ↑(w x / h) * phase h (s x) * Complex.I_sq

-- One coordinate of the expanded kinetic operator, with the same phase factored out.
private theorem kinetic_axis (h q r dr ds ddr dds a da : ℝ) (hh : h ≠ 0) (z : ℂ) :
    -(h : ℂ) ^ 2 * (curvature h r dr ds dr ds ddr dds * z) +
      Complex.I * ↑(h * q) * ((da : ℂ) * (↑r * z) + ↑a * (slope h r dr ds * z)) +
      Complex.I * ↑(h * q) * (↑a * (slope h r dr ds * z)) +
      ↑(q ^ 2 * a ^ 2) * ((r : ℂ) * z) =
    (↑(r * (ds - q * a) ^ 2 - h ^ 2 * ddr) -
      Complex.I * ↑(h * (2 * dr * (ds - q * a) + r * (dds - q * da)))) * z := by
  apply Complex.ext <;>
    simp [curvature, slope, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, pow_two] <;> field_simp [hh] <;> ring

private theorem polar_current (h m q r dr ds a s : ℝ) (hh : h ≠ 0) :
    (starRingEnd ℂ ((r : ℂ) * phase h s) *
      (-Complex.I * ↑h * (slope h r dr ds * phase h s) - ↑(q * a) * (↑r * phase h s))).re / m =
      r ^ 2 * ((ds - q * a) / m) := by
  have hu : starRingEnd ℂ (phase h s) * phase h s = 1 := by
    rw [Complex.conj_mul', phase, Complex.norm_exp_I_mul_ofReal]
    norm_num
  rw [map_mul, Complex.conj_ofReal, show (r : ℂ) * starRingEnd ℂ (phase h s) * _ =
    (r * (-Complex.I * ↑h * slope h r dr ds - ↑(q * a) * r)) *
      (starRingEnd ℂ (phase h s) * phase h s) by ring, hu, mul_one]
  suffices r * (h * (r * (ds / h)) - q * a * r) / m = r ^ 2 * ((ds - q * a) / m) by
    simpa [slope, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im] using this
  rw [div_eq_mul_inv, div_eq_mul_inv]
  field_simp [hh]

-- Once the phase is cancelled, the two residuals differ from the fluid residuals
-- only by nonzero real factors. No differentiability is involved at this step.
private theorem polar_equation (m h q r rt st φ : ℝ) (hm : m ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0)
    (a da dr ds ddr dds : Fin 3 → ℝ) (z : ℂ) (hz : z ≠ 0) :
    let v := fun j => (ds j - q * a j) / m
    let energy := fun j => r * (ds j - q * a j) ^ 2 - h ^ 2 * ddr j
    let transport := fun j => 2 * dr j * (ds j - q * a j) + r * (dds j - q * da j)
    (Complex.I * ↑h * (slope h r rt st * z) =
      (∑ j, ((energy j : ℂ) - Complex.I * ↑(h * transport j)) * z) / ↑(2 * m) +
        ↑(q * φ) * ((r : ℂ) * z)) ↔
    2 * r * rt + (∑ j, (2 * r * dr j * v j + r ^ 2 * ((dds j - q * da j) / m))) = 0 ∧
      st + m / 2 * (∑ j, v j ^ 2) + q * φ - h ^ 2 / (2 * m) * ((∑ j, ddr j) / r) = 0 := by
  intro v energy transport
  rw [← Finset.sum_mul]
  have hden : ((2 * m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hm
  rw [← sub_eq_zero, div_eq_mul_inv, show _ - _ =
    ((Complex.I * ↑h * slope h r rt st - ↑(q * φ) * r) * ↑(2 * m) -
      ∑ j, ((energy j : ℂ) - Complex.I * ↑(h * transport j))) * z / ↑(2 * m) by
        field_simp [hden]
        ring, div_eq_zero_iff, or_iff_left hden,
    mul_eq_zero, or_iff_left hz, Complex.ext_iff]
  simp only [Fin.sum_univ_three, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, slope, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, one_mul, zero_sub]
  dsimp only [v, energy, transport]
  constructor
  · rintro ⟨hre, him⟩
    constructor
    · field_simp [hm, hh] at him ⊢
      apply mul_left_cancel₀ hh
      linear_combination r * him
    · field_simp [hm, hr, hh] at hre ⊢
      linear_combination -hre
  · rintro ⟨hc, hj⟩
    constructor
    · field_simp [hm, hr, hh] at hj ⊢
      linear_combination -hj
    · field_simp [hm, hh] at hc ⊢
      apply mul_left_cancel₀ hr
      linear_combination h * hc

local notation "Spacetime" => ℝ × (Fin 3 → ℝ)

private noncomputable def axisPath (p : Spacetime) (j : Fin 3) (t : ℝ) : Spacetime :=
  (p.1, p.2 + t • Pi.single j 1)

private theorem axis_zero (p : Spacetime) (j : Fin 3) : axisPath p j 0 = p := by
  simp [axisPath]

private noncomputable def wave (h : ℝ) (R S : Spacetime → ℝ) (p : Spacetime) : ℂ :=
  ↑(R p) * phase h (S p)

private noncomputable def velocity (m q : ℝ) (A : Spacetime → Fin 3 → ℝ)
    (S : Spacetime → ℝ) (p : Spacetime) (j : Fin 3) : ℝ :=
  (spatialPartial S j p - q * A p j) / m

private theorem wave_axis (h : ℝ) {R S : Spacetime → ℝ} {p : Spacetime} {j : Fin 3}
    (hr : HasDerivAt (R ∘ axisPath p j) (spatialPartial R j p) 0)
    (hs : HasDerivAt (S ∘ axisPath p j) (spatialPartial S j p) 0) :
    HasDerivAt (wave h R S ∘ axisPath p j)
      (slope h (R p) (spatialPartial R j p) (spatialPartial S j p) * phase h (S p)) 0 := by
  simpa only [Function.comp_def, wave, axis_zero] using polar_deriv h hr hs

private theorem wave_mixed (h : ℝ) {R S : Spacetime → ℝ} {p : Spacetime} {j k : Fin 3}
    (hr : HasDerivAt (R ∘ axisPath p j) (spatialPartial R j p) 0)
    (hs : HasDerivAt (S ∘ axisPath p j) (spatialPartial S j p) 0)
    (hrr : HasDerivAt (spatialPartial R k ∘ axisPath p j)
      (spatialPartial (spatialPartial R k) j p) 0)
    (hss : HasDerivAt (spatialPartial S k ∘ axisPath p j)
      (spatialPartial (spatialPartial S k) j p) 0)
    (hfirst : ∀ᶠ t in 𝓝 0, let x := axisPath p j t
      spatialPartial (wave h R S) k x =
        slope h (R x) (spatialPartial R k x) (spatialPartial S k x) * phase h (S x)) :
    HasDerivAt (spatialPartial (wave h R S) k ∘ axisPath p j)
      (curvature h (R p) (spatialPartial R j p) (spatialPartial S j p)
        (spatialPartial R k p) (spatialPartial S k p)
        (spatialPartial (spatialPartial R k) j p) (spatialPartial (spatialPartial S k) j p) *
        phase h (S p)) 0 := by
  have hd := polar_second_deriv h hr hs hrr hss
  simpa only [Function.comp_apply, axis_zero] using
    (hd.congr_of_eventuallyEq (f₁ := spatialPartial (wave h R S) k ∘ axisPath p j) hfirst)

-- Expand the kinetic operator axis by axis before separating the complex equation.
private theorem kinetic_sum (h q : ℝ) (A : Spacetime → Fin 3 → ℝ) (ψ : Spacetime → ℂ)
    (p : Spacetime) : kineticOperator h q A ψ p = ∑ j,
      (-(h : ℂ) ^ 2 * spatialPartial (spatialPartial ψ j) j p +
        Complex.I * ↑(h * q) * spatialPartial (fun r => (A r j : ℂ) * ψ r) j p +
        Complex.I * ↑(h * q) * (↑(A p j) * spatialPartial ψ j p) + ↑(q ^ 2 * A p j ^ 2) * ψ p) := by
  simp only [kineticOperator, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib]

private abbrev AxisDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Spacetime → F) (j : Fin 3) (p : Spacetime) :=
  HasDerivAt (f ∘ axisPath p j) (spatialPartial f j p) 0

-- Classical fields have one continuous time partial and two continuous spatial partials.
private structure ClassicalField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set Spacetime) (f : Spacetime → F) : Prop where
  time : ∀ p ∈ W, HasDerivAt (fun t => f (t, p.2)) (timePartial f p) p.1
  timeCont : ContinuousOn (timePartial f) W
  space : ∀ i p, p ∈ W → AxisDeriv f i p
  spaceCont : ∀ i, ContinuousOn (spatialPartial f i) W
  second : ∀ i j p, p ∈ W → AxisDeriv (spatialPartial f j) i p
  secondCont : ∀ i j, ContinuousOn (spatialPartial (spatialPartial f j) i) W

-- Regard time as coordinate zero to apply the continuous-partials criterion in four dimensions.
private theorem field_continuousOn {W : Set Spacetime} (hW : IsOpen W) {f : Spacetime → ℝ}
    (hf : ClassicalField W f) : ContinuousOn f W := by
  let split := fun x : Fin 4 → ℝ => (x 0, fun j : Fin 3 => x j.succ)
  let join : Spacetime → Fin 4 → ℝ := fun p => Fin.cons p.1 p.2
  have hc : Continuous split := (continuous_apply 0).prodMk (continuous_pi fun j =>
    continuous_apply j.succ)
  have hc' : Continuous join := Continuous.finCons (A := fun _ : Fin 4 => ℝ)
    continuous_fst continuous_snd
  let g : Fin 4 → (Fin 4 → ℝ) → ℝ := Fin.cons (timePartial f ∘ split)
    (fun j => spatialPartial f j ∘ split)
  have hd : ContinuousOn (f ∘ split) (split ⁻¹' W) := by
    intro x hx
    have hn := (hW.preimage hc).mem_nhds hx
    apply ContinuousAt.continuousWithinAt
    apply (MetaMathlibExt.hasFDerivAt_of_hasLineDerivAt_single (g := g) ?_ ?_).continuousAt
    · filter_upwards [hn] with y hy i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hpath (t : ℝ) : split (y + t • Pi.single 0 1) = (y 0 + t, (split y).2) := by
          ext k <;> simp [split]
        simpa only [HasLineDerivAt, Function.comp_apply, hpath, g, Fin.cons_zero] using
          (HasDerivAt.comp_const_add (f := fun u => f (u, (split y).2)) (y 0) 0
            (by simpa only [add_zero] using hf.time (split y) hy))
      · have hpath (t : ℝ) : split (y + t • Pi.single j.succ 1) = axisPath (split y) j t := by
          ext k <;> simp [split, axisPath, Pi.single_apply]
        simpa only [AxisDeriv, HasLineDerivAt, Function.comp_def, hpath, g, Fin.cons_succ] using
          hf.space j (split y) hy
    · refine Fin.cases ?_ (fun j => ?_)
      · exact ((hf.timeCont).continuousAt (hW.mem_nhds hx)).comp hc.continuousAt
      · exact ((hf.spaceCont j).continuousAt (hW.mem_nhds hx)).comp hc.continuousAt
  have hsj (p : Spacetime) : split (join p) = p := by ext j <;> simp [split, join]
  have hmaps : Set.MapsTo join W (split ⁻¹' W) := fun p hp => by
    simpa only [Set.mem_preimage, hsj] using hp
  exact (hd.comp hc'.continuousOn hmaps).congr (fun p _ => by simp only [Function.comp_apply, hsj])

private theorem axis_mem {W : Set Spacetime} (hW : IsOpen W) {p : Spacetime} (hp : p ∈ W)
    (j : Fin 3) : ∀ᶠ t in 𝓝 0, axisPath p j t ∈ W := by
  have h : Continuous (axisPath p j) := by unfold axisPath; fun_prop
  exact (h.continuousAt).preimage_mem_nhds (hW.mem_nhds (by simpa only [axis_zero] using hp))

private theorem classical_wave {W : Set Spacetime} (hW : IsOpen W) (h : ℝ)
    {R S : Spacetime → ℝ} (hR : ClassicalField W R) (hS : ClassicalField W S) :
    ClassicalField W (wave h R S) := by
  have cr := field_continuousOn hW hR
  have cs := field_continuousOn hW hS
  let z := fun p => phase h (S p)
  have cz : ContinuousOn z W := by dsimp [z, phase]; fun_prop
  let dt := fun p => slope h (R p) (timePartial R p) (timePartial S p) * z p
  let dx := fun j p => slope h (R p) (spatialPartial R j p) (spatialPartial S j p) * z p
  let dxx := fun j k p => curvature h (R p) (spatialPartial R j p) (spatialPartial S j p)
    (spatialPartial R k p) (spatialPartial S k p)
    (spatialPartial (spatialPartial R k) j p) (spatialPartial (spatialPartial S k) j p) * z p
  have ht p (hp : p ∈ W) : HasDerivAt (fun t => wave h R S (t, p.2)) (dt p) p.1 :=
    polar_deriv h (hR.time p hp) (hS.time p hp)
  have hx j p (hp : p ∈ W) : HasDerivAt (wave h R S ∘ axisPath p j) (dx j p) 0 :=
    wave_axis h (hR.space j p hp) (hS.space j p hp)
  have hxx j k p (hp : p ∈ W) :
      HasDerivAt (spatialPartial (wave h R S) k ∘ axisPath p j) (dxx j k p) 0 := by
    apply wave_mixed h (hR.space j p hp) (hS.space j p hp) (hR.second j k p hp) (hS.second j k p hp)
    filter_upwards [axis_mem hW hp j] with t ht using (hx k _ ht).deriv
  refine ⟨fun p hp => (ht p hp).differentiableAt.hasDerivAt, ?_,
    fun j p hp => (hx j p hp).differentiableAt.hasDerivAt, ?_,
    fun j k p hp => (hxx j k p hp).differentiableAt.hasDerivAt, ?_⟩
  · apply ContinuousOn.congr (f := dt) _ (fun p hp => (ht p hp).deriv)
    have := hR.timeCont
    have := hS.timeCont
    dsimp only [dt, slope]
    fun_prop
  · intro j
    apply ContinuousOn.congr (f := dx j) _ (fun p hp => (hx j p hp).deriv)
    have := hR.spaceCont j
    have := hS.spaceCont j
    dsimp only [dx, slope]
    fun_prop
  · intro j k
    apply ContinuousOn.congr (f := dxx j k) _ (fun p hp => (hxx j k p hp).deriv)
    have := hR.spaceCont j
    have := hS.spaceCont j
    have := hR.spaceCont k
    have := hS.spaceCont k
    have := hR.secondCont j k
    have := hS.secondCont j k
    dsimp only [dxx, curvature]
    fun_prop

private theorem fluid_equations_at {W : Set Spacetime} (hW : IsOpen W)
    {m h q : ℝ} (hm : m ≠ 0) (hh : h ≠ 0) (A : Spacetime → Fin 3 → ℝ)
    (R S : Spacetime → ℝ) (p : Spacetime) (hp : p ∈ W) (hr : R p ≠ 0) (φ : ℝ)
    (hA : ∀ j, AxisDeriv A j p)
    (hr₁ : ∀ j x, x ∈ W → AxisDeriv R j x) (hs₁ : ∀ j x, x ∈ W → AxisDeriv S j x)
    (hr₂ : ∀ j, AxisDeriv (spatialPartial R j) j p)
    (hs₂ : ∀ j, AxisDeriv (spatialPartial S j) j p)
    (hrt : HasDerivAt (fun t => R (t, p.2)) (timePartial R p) p.1)
    (hst : HasDerivAt (fun t => S (t, p.2)) (timePartial S p) p.1) :
    let ψ := wave h R S
    let v := velocity m q A S
    (Complex.I * ↑h * timePartial ψ p = kineticOperator h q A ψ p / ↑(2 * m) + ↑(q * φ) * ψ p) ↔
      timePartial (fun r => R r ^ 2) p + (∑ j, spatialPartial (fun r => R r ^ 2 * v r j) j p) = 0 ∧
      timePartial S p + m / 2 * (∑ j, v p j ^ 2) + q * φ -
        h ^ 2 / (2 * m) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0 := by
  intro ψ v
  let z := phase h (S p)
  have hψt : timePartial ψ p = slope h (R p) (timePartial R p) (timePartial S p) * z :=
    (polar_deriv h hrt hst).deriv
  have hρt : timePartial (fun r => R r ^ 2) p = 2 * R p * timePartial R p := by
    change deriv ((fun t => R (t, p.2)) ^ 2) p.1 = _
    simpa using (hrt.pow 2).deriv
  let a := A p
  let da := fun j => spatialPartial A j p j
  let dr := fun j => spatialPartial R j p
  let ds := fun j => spatialPartial S j p
  let ddr := fun j => spatialPartial (spatialPartial R j) j p
  let dds := fun j => spatialPartial (spatialPartial S j) j p
  have hψ j := wave_axis h (hr₁ j p hp) (hs₁ j p hp)
  have hψ₁ j : spatialPartial ψ j p = slope h (R p) (dr j) (ds j) * z := (hψ j).deriv
  have hψ₂ j : spatialPartial (spatialPartial ψ j) j p =
      curvature h (R p) (dr j) (ds j) (dr j) (ds j) (ddr j) (dds j) * z := by
    apply (wave_mixed h (hr₁ j p hp) (hs₁ j p hp) (hr₂ j) (hs₂ j) ?_).deriv
    filter_upwards [axis_mem hW hp j] with t ht
    exact (wave_axis h (hr₁ j _ ht) (hs₁ j _ ht)).deriv
  have ha j := (hasDerivAt_pi.mp (hA j)) j
  have hAψ j : spatialPartial (fun x => (A x j : ℂ) * ψ x) j p =
      (da j : ℂ) * ψ p + ↑(a j) * (slope h (R p) (dr j) (ds j) * z) := by
    have hd := ((ha j).ofReal_comp.mul (hψ j)).deriv
    change deriv ((fun t => (A (axisPath p j t) j : ℂ)) * (wave h R S ∘ axisPath p j)) 0 = _
    simpa only [Function.comp_apply, axis_zero, ψ, z, dr, ds, da, a] using hd
  have hflux j : spatialPartial (fun r => R r ^ 2 * v r j) j p =
      2 * R p * dr j * v p j + R p ^ 2 * ((dds j - q * da j) / m) := by
    have hd := (((hr₁ j p hp).pow 2).mul (((hs₂ j).sub ((ha j).const_mul q)).div_const m)).deriv
    change deriv (((R ∘ axisPath p j) ^ 2) * (fun t => v (axisPath p j t) j)) 0 = _
    simpa [Function.comp_def, axis_zero, v, velocity, dr, dds, da] using hd
  rw [hψt, hρt, kinetic_sum]
  simp_rw [hflux, hAψ, hψ₂, hψ₁]
  simp_rw [show ψ p = ↑(R p) * z from rfl]
  simp only [a]
  simp_rw [fun j => kinetic_axis h q (R p) (dr j) (ds j) (ddr j) (dds j) (A p j) (da j) hh z]
  exact polar_equation m h q (R p) (timePartial R p) (timePartial S p) φ hm hh hr
    a da dr ds ddr dds z (Complex.exp_ne_zero _)

private noncomputable def spaceDir (i : Fin 3) : Spacetime := (0, Pi.single i 1)

private def timeDir : Spacetime := (1, 0)

private theorem along_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} {p : Spacetime} {L : Spacetime →L[ℝ] F} (hf : HasFDerivAt f L p)
    (i : Fin 3) : HasDerivAt (f ∘ axisPath p i) (L (spaceDir i)) 0 := by
  apply hf.comp_hasDerivAt_of_eq 0 _ (axis_zero p i).symm
  unfold axisPath spaceDir
  simpa using (hasDerivAt_const (0 : ℝ) p.1).prodMk
    (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add p.2)

private theorem along_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} {p : Spacetime} {L : Spacetime →L[ℝ] F} (hf : HasFDerivAt f L p) :
    HasDerivAt (fun t => f (t, p.2)) (L timeDir) p.1 :=
  hf.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl

-- Evaluate the Hessian on a fixed direction to differentiate a first partial.
private theorem eval_hessian {S g : Spacetime → ℝ} {p d : Spacetime}
    (hS : ContDiffAt ℝ 2 S p) (hg : g =ᶠ[𝓝 p] fun x => fderiv ℝ S x d) :
    HasFDerivAt g ((ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ S) p)) p := by
  have hd := (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp p
    hd.hasFDerivAt).congr_of_eventuallyEq hg

-- The antisymmetric part of the Jacobian of the vector potential is its curl.
private theorem cross_curl (v : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    crossProduct v (fun k => if k = 0 then da 1 2 - da 2 1
      else if k = 1 then da 2 0 - da 0 2 else da 0 1 - da 1 0) i =
      ∑ j, v j * (da i j - da j i) := by
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

-- This implication works for any potential Q: on the open set the Hamilton–Jacobi
-- equation itself identifies Q with a differentiable function.
private theorem euler_of_hamilton_jacobi {W : Set Spacetime} (hW : IsOpen W)
    {m q : ℝ} (hm : m ≠ 0) {S φ Q : Spacetime → ℝ} {A : Spacetime → Fin 3 → ℝ}
    (hS : ContDiffOn ℝ 2 S W) (hφ : DifferentiableOn ℝ φ W) (hA : DifferentiableOn ℝ A W) :
    let v := velocity m q A S
    (∀ p ∈ W, timePartial S p + m / 2 * (∑ j, v p j ^ 2) + q * φ p - Q p = 0) →
    ∀ p ∈ W, ∀ i, m * (timePartial (fun r => v r i) p +
      ∑ j, v p j * spatialPartial (fun r => v r i) j p) =
      q * ((-spatialPartial φ i p - timePartial (fun r => A r i) p) +
        crossProduct (v p) (fun k => if k = 0 then spatialPartial (fun r => A r 2) 1 p -
          spatialPartial (fun r => A r 1) 2 p else if k = 1 then
          spatialPartial (fun r => A r 0) 2 p -
          spatialPartial (fun r => A r 2) 0 p else spatialPartial (fun r => A r 1) 0 p -
          spatialPartial (fun r => A r 0) 1 p) i) + spatialPartial Q i p := by
  intro v hj p hp i
  have hn := hW.mem_nhds hp
  have hs := hS.contDiffAt hn
  let H := fderiv ℝ (fderiv ℝ S) p
  have hsym (d e : Spacetime) : H d e = H e d := hs.isSymmSndFDerivAt (by simp) d e
  have hsDiff x (hx : x ∈ W) := (hS.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)
  have hgrad j := eval_hessian (g := spatialPartial S j) (d := spaceDir j) hs (by
    filter_upwards [hn] with x hx
    exact (along_space (hsDiff x hx).hasFDerivAt j).deriv)
  have htime := eval_hessian (g := timePartial S) (d := timeDir) hs (by
    filter_upwards [hn] with x hx
    exact (along_time (hsDiff x hx).hasFDerivAt).deriv)
  let DA := fderiv ℝ A p
  have ha j := (hasFDerivAt_apply (𝕜 := ℝ) j (A p)).comp p (hA.differentiableAt hn).hasFDerivAt
  have hvSpace j k : HasDerivAt (fun t => v (axisPath p j t) k)
      ((H (spaceDir j) (spaceDir k) - q * DA (spaceDir j) k) / m) 0 :=
    ((along_space (hgrad k) j).sub ((along_space (ha k) j).const_mul q)).div_const m
  have hvTime : timePartial (fun r => v r i) p =
      (H timeDir (spaceDir i) - q * DA timeDir i) / m :=
    (((along_time (hgrad i)).sub ((along_time (ha i)).const_mul q)).div_const m).deriv
  have hsq : HasDerivAt (fun t => ∑ j, v (axisPath p i t) j ^ 2)
      (∑ j, 2 * v p j * ((H (spaceDir i) (spaceDir j) - q * DA (spaceDir i) j) / m)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    change HasDerivAt ((fun t => v (axisPath p i t) j) ^ 2) _ 0
    simpa only [axis_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hvSpace i j).pow 2
  have hφ' := along_space (hφ.differentiableAt hn).hasFDerivAt i
  have hQ := ((along_space htime i).add (hsq.const_mul (m / 2))).add (hφ'.const_mul q)
  have hQ' : spatialPartial Q i p = H (spaceDir i) timeDir +
      m / 2 * (∑ j, 2 * v p j * ((H (spaceDir i) (spaceDir j) - q * DA (spaceDir i) j) / m)) +
      q * fderiv ℝ φ p (spaceDir i) := by
    apply (hQ.congr_of_eventuallyEq (f₁ := Q ∘ axisPath p i) ?_).deriv
    filter_upwards [axis_mem hW hp i] with t ht
    exact (sub_eq_zero.mp (hj _ ht)).symm
  have haSpace j k : spatialPartial (fun r => A r k) j p = DA (spaceDir j) k :=
    (along_space (ha k) j).deriv
  have haTime : timePartial (fun r => A r i) p = DA timeDir i := (along_time (ha i)).deriv
  have hv j : spatialPartial (fun r => v r i) j p =
      (H (spaceDir j) (spaceDir i) - q * DA (spaceDir j) i) / m := (hvSpace j i).deriv
  rw [cross_curl (v p) (fun j k => spatialPartial (fun r => A r k) j p), hQ', hvTime, haTime,
    show spatialPartial φ i p = _ from hφ'.deriv, hsym timeDir (spaceDir i)]
  simp only [hv, haSpace, fun j => hsym (spaceDir j) (spaceDir i), Fin.sum_univ_three]
  field_simp [hm]
  ring

set_option linter.unusedVariables false in
/-- **Madelung hydrodynamic form of the Schrödinger equation.**
Let `U ⊆ ℝ³` be open and `I ⊆ ℝ` an open interval, let `m > 0`, `ℏ > 0` and `q` be real,
let `φ : I × U → ℝ` be continuous and `A : I × U → ℝ³` continuous with continuous first
partial derivatives in the space variables, let `R : I × U → (0, ∞)` and `S : I × U → ℝ` each
have continuous partial derivatives of first order in `t` and up to second order in the space
variables, and put `ψ = R * exp (i * S / ℏ)`, `D = -i * ℏ * ∇ - q * A` and
`v = m⁻¹ * (∇S - q * A)`. Then `ψ` solves the Schrödinger equation
`i * ℏ * ∂tψ = (2 * m)⁻¹ * D·(D ψ) + q * φ * ψ` on `I × U` if and only if, on `I × U`,
`∂t(R²) + ∇·(R² * v) = 0` and `∂tS + (m/2) * |v|² + q * φ - (ℏ²/2m) * (ΔR/R) = 0`.
In that case the probability current `J = m⁻¹ * Re (conj ψ * D ψ)` of `ψ` is `J = R² * v`,
so the first equation is the
continuity equation for `ρ = R²`. Moreover, when `R` is three times, `S` twice, and `φ`
and `A` once continuously differentiable in all variables, the Hamilton–Jacobi equation
implies the Euler-type equation `m * (∂t + v·∇)v = q * (E + v×B) + ∇((ℏ²/2m) * ΔR/R)`
with `E = -∇φ - ∂tA` and `B = ∇×A`, where `ΔR/R = Δ√ρ/√ρ` since `ρ = R²`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, Section 21-8, with Sections 21-1, 21-2 and 21-5: the source
writes the wave function through its density and phase and derives the hydrodynamic
equations of motion with the quantum-mechanical term. This statement assumes in addition
the continuity and differentiability hypotheses on `φ`, `A`, `R` and `S` stated above,
which the source leaves implicit. -/
public theorem madelung_hydrodynamic_form
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin 3 → ℝ) → ℝ) (A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (R S : ℝ × (Fin 3 → ℝ) → ℝ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hR : ∀ p ∈ I ×ˢ U, 0 < R p)
    (hRTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => R (t, p.2)) (timePartial R p) p.1)
    (hRTimeCont : ContinuousOn (timePartial R) (I ×ˢ U))
    (hRSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => R (p.1, x)) (spatialPartial R j p) p.2 (Pi.single j 1))
    (hRSpaceCont : ∀ j, ContinuousOn (spatialPartial R j) (I ×ˢ U))
    (hRSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial R k (p.1, x))
        (spatialPartial (spatialPartial R k) j p) p.2 (Pi.single j 1))
    (hRSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial R k) j) (I ×ˢ U))
    (hSTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => S (t, p.2)) (timePartial S p) p.1)
    (hSTimeCont : ContinuousOn (timePartial S) (I ×ˢ U))
    (hSSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => S (p.1, x)) (spatialPartial S j p) p.2 (Pi.single j 1))
    (hSSpaceCont : ∀ j, ContinuousOn (spatialPartial S j) (I ×ˢ U))
    (hSSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial S k (p.1, x))
        (spatialPartial (spatialPartial S k) j p) p.2 (Pi.single j 1))
    (hSSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial S k) j) (I ×ˢ U)) :
    let ψ : ℝ × (Fin 3 → ℝ) → ℂ :=
      fun p => (R p : ℂ) * Complex.exp (Complex.I * ((S p / ℏ : ℝ) : ℂ))
    let v : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun p j => (spatialPartial S j p - q * A p j) / m
    let E : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun p i => -spatialPartial φ i p - timePartial (fun r => A r i) p
    let B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p i =>
      if i = 0 then spatialPartial (fun r => A r 2) 1 p - spatialPartial (fun r => A r 1) 2 p
      else if i = 1 then spatialPartial (fun r => A r 0) 2 p - spatialPartial (fun r => A r 2) 0 p
      else spatialPartial (fun r => A r 1) 0 p - spatialPartial (fun r => A r 0) 1 p
    let Q : ℝ × (Fin 3 → ℝ) → ℝ :=
      fun r => ℏ ^ 2 / (2 * m) * ((∑ j, spatialPartial (spatialPartial R j) j r) / R r)
    ((∀ p ∈ I ×ˢ U, Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U, timePartial (fun r => (R r) ^ 2) p +
        (∑ j, spatialPartial (fun r => (R r) ^ 2 * v r j) j p) = 0) ∧
      (∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0)) ∧
    (((∀ p ∈ I ×ˢ U, timePartial (fun r => (R r) ^ 2) p +
        (∑ j, spatialPartial (fun r => (R r) ^ 2 * v r j) j p) = 0) ∧
      (∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0)) →
      ∀ p ∈ I ×ˢ U, ∀ j, current m ℏ q A ψ p j = (R p) ^ 2 * v p j) ∧
    (ContDiffOn ℝ 3 R (I ×ˢ U) → ContDiffOn ℝ 2 S (I ×ˢ U) →
      ContDiffOn ℝ 1 φ (I ×ˢ U) → ContDiffOn ℝ 1 A (I ×ˢ U) →
      ((∀ p ∈ I ×ˢ U, timePartial S p + (m / 2) * (∑ j, (v p j) ^ 2) + q * φ p -
        (ℏ ^ 2 / (2 * m)) * ((∑ j, spatialPartial (spatialPartial R j) j p) / R p) = 0) →
        ∀ p ∈ I ×ˢ U, ∀ i, m * (timePartial (fun r => v r i) p +
          ∑ j, v p j * spatialPartial (fun r => v r i) j p) =
          q * (E p i + (crossProduct (v p) (B p)) i) + spatialPartial Q i p)) := by
  -- The proof needs neither that `I` is an interval nor the continuity of `φ`, `A` and `∂A`.
  intro ψ v E B Q
  have hW := hI.prod hU
  have hpoint p hp := fluid_equations_at (q := q) hW hm.ne' hℏ.ne' A R S p hp (hR p hp).ne' (φ p)
    (fun j => hASpace j p hp) hRSpace hSSpace (fun j => hRSpaceSpace j j p hp)
    (fun j => hSSpaceSpace j j p hp) (hRTime p hp) (hSTime p hp)
  have hJ p (hp : p ∈ I ×ˢ U) j : current m ℏ q A ψ p j = R p ^ 2 * v p j := by
    have hd := (wave_axis ℏ (hr := hRSpace j p hp) (hs := hSSpace j p hp)).deriv
    change spatialPartial ψ j p = _ at hd
    unfold current
    rw [hd]
    exact polar_current ℏ m q (R p) (spatialPartial R j p) (spatialPartial S j p) (A p j)
      (S p) hℏ.ne'
  refine ⟨⟨?_, fun ⟨hc, hj⟩ p hp => (hpoint p hp).mpr ⟨hc p hp, hj p hp⟩⟩, fun _ => hJ, ?_⟩
  · intro h
    refine ⟨?_, fun p hp => ((hpoint p hp).mp (h p hp)).2⟩
    -- Apply probability conservation to the polar wave, then identify density and flux.
    have hw : ClassicalField (I ×ˢ U) ψ := classical_wave hW ℏ
      ⟨hRTime, hRTimeCont, hRSpace, hRSpaceCont, hRSpaceSpace, hRSpaceSpaceCont⟩
      ⟨hSTime, hSTimeCont, hSSpace, hSSpaceCont, hSSpaceSpace, hSSpaceSpaceCont⟩
    have hc := probability_current_continuity U I m ℏ q hm hℏ φ A ψ hASpace hw.time hw.space
      hw.second h
    have hρ : density ψ = fun p => R p ^ 2 := by
      funext p
      change Complex.normSq (↑(R p) * phase ℏ (S p)) = _
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, phase,
        Complex.norm_exp_I_mul_ofReal]
      ring
    intro p hp
    have hflux j : spatialPartial (fun r => current m ℏ q A ψ r j) j p =
        spatialPartial (fun r => R r ^ 2 * v r j) j p := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [axis_mem hW hp j] with t ht using hJ _ ht j
    simpa only [hρ, hflux] using hc p hp
  · intro _ hs hφ' ha
    exact euler_of_hamilton_jacobi (Q := Q) hW hm.ne' hs (hφ'.differentiableOn one_ne_zero)
      (ha.differentiableOn one_ne_zero)

end WantedExt.Physics
