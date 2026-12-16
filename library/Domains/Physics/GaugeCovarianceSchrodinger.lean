/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation

import all MathlibExt.Physics.ProbabilityCurrentContinuity
import MathlibExt.Analysis.Calculus.MixedPartialRectangle
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Gauge covariance of the Schrödinger equation

The spatial product rule cancels the gradient of the gauge function against the change in
vector potential, and the time product rule cancels its time derivative against the change in
scalar potential. Symmetry of mixed spatial partials suffices for invariance of the curl;
only electric-field invariance uses joint twice continuous differentiability.

## References

* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*
  (Vol. III, §§21-1–21-3, Eqs. (21.3), (21.7), (21.12)–(21.15))][feynman2010lecturesIII] gives the
  equation of motion, density, current and momentum conventions used here.
-/

namespace WantedExt.Physics

open ProbabilityCurrentContinuity Filter
open scoped Topology

variable {d : ℕ}
local notation "Point" => ℝ × (Fin d → ℝ)

private def axis (p : Point) (j : Fin d) (s : ℝ) : Point := (p.1, p.2 + s • Pi.single j 1)

private lemma axis_zero (p : Point) (j : Fin d) : axis p j 0 = p := by simp [axis]

private lemma axis_deriv (p : Point) (j : Fin d) :
    HasDerivAt (axis p j) (0, Pi.single j 1) 0 := by
  exact (hasDerivAt_const 0 p.1).prodMk
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ)) |>.const_add p.2 |>.congr_deriv
      (one_smul ..))

private lemma strict_cast {f : ℝ → ℝ} {u x : ℝ} (hf : HasStrictDerivAt f u x) :
    HasStrictDerivAt (fun t => (f t : ℂ)) (u : ℂ) x :=
  Complex.ofRealCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf

private lemma phase_deriv {f : ℝ → ℝ} {u x : ℝ} (hf : HasStrictDerivAt f u x) (q ℏ : ℝ) :
    HasStrictDerivAt (fun t => Complex.exp (Complex.I * ((q * f t / ℏ : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((q * f x / ℏ : ℝ) : ℂ)) *
        (Complex.I * ((q / ℏ : ℝ) : ℂ)) * (u : ℂ)) x := by
  apply ((strict_cast (hf.const_mul q |>.div_const ℏ)).const_mul Complex.I).cexp.congr_deriv
  push_cast
  ring

-- The contribution of one coordinate to the square of the kinetic momentum.
private def squareTerm (a q A dA v dv ddv : ℂ) : ℂ :=
  a ^ 2 * ddv - a * q * (dA * v + 2 * A * dv) + q ^ 2 * A ^ 2 * v

private lemma kinetic_eq_sum {A : Point → Fin d → ℝ} {ψ : Point → ℂ} {p : Point} (ℏ q : ℝ)
    (hA : ∀ j, HasDerivAt (fun s => A (axis p j s)) (spatialPartial A j p) 0)
    (hψ : ∀ j, HasDerivAt (fun s => ψ (axis p j s)) (spatialPartial ψ j p) 0) :
    kineticOperator ℏ q A ψ p = ∑ j, squareTerm (-Complex.I * ℏ) q (A p j)
      (spatialPartial A j p j) (ψ p) (spatialPartial ψ j p)
      (spatialPartial (spatialPartial ψ j) j p) := by
  have hprod (j : Fin d) : spatialPartial (fun r => (A r j : ℂ) * ψ r) j p =
      (spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p := by
    have h := ((hasDerivAt_pi.mp (hA j) j).ofReal_comp.mul (hψ j)).deriv
    simpa only [spatialPartial, lineDeriv, axis, Pi.mul_def, Function.comp_apply, zero_smul,
      add_zero, Prod.mk.eta] using h
  unfold kineticOperator
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hprod, squareTerm, mul_pow, neg_sq, Complex.I_sq]
  ring

-- Translate the line derivative at zero to a derivative at a parameter of a plane slice.
private lemma deriv_on_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {c : ℝ → Point} {x : ℝ} {v : E} {j : Fin d}
    (h : HasDerivAt (fun s => F (axis (c x) j s)) v 0)
    (hc : ∀ s, axis (c x) j (s - x) = c s) : HasDerivAt (fun s => F (c s)) v x := by
  have ht := HasDerivAt.comp_sub_const (f := fun s => F (axis (c x) j s)) x x
    (by simpa using h : HasDerivAt _ v (x - x))
  simpa only [hc] using ht

-- Continuous coordinate derivatives give strict derivatives on the corresponding slices.
private lemma strict_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {S : Set Point} (hS : IsOpen S) {p : Point} (hp : p ∈ S) (j : Fin d)
    (hf : ∀ y ∈ S, HasDerivAt (fun s => f (axis y j s)) (spatialPartial f j y) 0)
    (hc : ContinuousOn (spatialPartial f j) S) :
    HasStrictDerivAt (fun s => f (axis p j s)) (spatialPartial f j p) 0 := by
  have h0 : axis p j 0 ∈ S := by rwa [axis_zero]
  have ha := (axis_deriv p j).continuousAt
  have h := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (f' := fun s => spatialPartial f j (axis p j s))
    (f := fun s => f (axis p j s)) (x := 0) (by
      filter_upwards [ha (hS.mem_nhds h0)] with t ht
      apply deriv_on_slice (hf _ ht)
      intro s
      dsimp [axis]
      rw [sub_smul]
      congr 1
      abel) ((hc.continuousAt (hS.mem_nhds h0)).comp ha)
  simpa only [axis_zero] using h

-- The time interval need not be open at its endpoints: only differentiate in its interior.
private lemma strict_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.OrdConnected) {t : ℝ} (ht : t ∈ interior I) {f df : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivWithinAt f (df s) I s) (hc : ContinuousOn df I) :
    HasStrictDerivAt f (df t) t := by
  have hu := uniqueDiffOn_convex (convex_iff_ordConnected.mpr hI) ⟨t, ht⟩
  have hC := (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun s hs => (hf s hs).differentiableWithinAt,
      hc.congr fun s hs => (hf s hs).derivWithin (hu s hs)⟩
  have hn := mem_interior_iff_mem_nhds.mp ht
  exact (hC.contDiffAt hn).hasStrictDerivAt ((hf t (interior_subset ht)).hasDerivAt hn) one_ne_zero

private lemma strict_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {U : Set (Fin d → ℝ)} (hI : IsOpen I) (hInterval : I.OrdConnected)
    {p : Point} (hp : p ∈ I ×ˢ U) {f : Point → E}
    (hf : ∀ y ∈ I ×ˢ U, HasDerivAt (fun t => f (t, y.2)) (timePartial f y) y.1)
    (hc : ContinuousOn (timePartial f) (I ×ˢ U)) :
    HasStrictDerivAt (fun t => f (t, p.2)) (timePartial f p) p.1 := by
  exact strict_time (df := fun t => timePartial f (t, p.2)) hInterval
    (hI.interior_eq.symm ▸ hp.1) (fun s hs => (hf (s, p.2) ⟨hs, hp.2⟩).hasDerivWithinAt)
    (hc.comp (Continuous.prodMk_left _).continuousOn fun _ hs => ⟨hs, hp.2⟩)

private lemma spatial_comm {χ : Point → ℝ} {S : Set Point} (hS : IsOpen S)
    (hχ : ∀ i p, p ∈ S → HasDerivAt (fun s => χ (axis p i s)) (spatialPartial χ i p) 0)
    (hc : ∀ i, ContinuousOn (spatialPartial χ i) S)
    (hχχ : ∀ j i p, p ∈ S → HasDerivAt (fun s => spatialPartial χ i (axis p j s))
      (spatialPartial (spatialPartial χ i) j p) 0)
    (hcc : ∀ j i, ContinuousOn (spatialPartial (spatialPartial χ i) j) S)
    {p : Point} (hp : p ∈ S) (i j : Fin d) :
    spatialPartial (spatialPartial χ i) j p = spatialPartial (spatialPartial χ j) i p := by
  let c (z : ℝ × ℝ) : Point := (p.1, p.2 + z.1 • Pi.single i 1 + z.2 • Pi.single j 1)
  have hc' : Continuous c := by dsimp [c]; fun_prop
  have hx (z : ℝ × ℝ) (s : ℝ) : axis (c z) i (s - z.1) = c (s, z.2) := by
    dsimp [c, axis]; rw [sub_smul]; congr 1; abel
  have hy (z : ℝ × ℝ) (s : ℝ) : axis (c z) j (s - z.2) = c (z.1, s) := by
    dsimp [c, axis]; rw [sub_smul]; congr 1; abel
  have comm := Real.mixedPartial_comm_of_continuousOn (f := χ ∘ c) (hS.preimage hc')
    (fun z hz => deriv_on_slice (hχ i (c z) hz) (hx z))
    (fun z hz => deriv_on_slice (hχ j (c z) hz) (hy z))
    (fun z hz => deriv_on_slice (hχχ j i (c z) hz) (hy z))
    (fun z hz => deriv_on_slice (hχχ i j (c z) hz) (hx z))
    ((hc i).comp hc'.continuousOn (Set.mapsTo_preimage ..))
    ((hc j).comp hc'.continuousOn (Set.mapsTo_preimage ..))
    ((hcc j i).comp hc'.continuousOn (Set.mapsTo_preimage ..))
    ((hcc i j).comp hc'.continuousOn (Set.mapsTo_preimage ..))
  have h0 : c (0, 0) = p := by simp [c]
  simpa only [Function.comp_apply, h0] using comm (show c (0, 0) ∈ S by rwa [h0])

private lemma time_line (p : Point) :
    HasDerivAt (fun t => (t, p.2)) ((1, 0) : Point) p.1 :=
  (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)

-- On a spacetime curve, differentiate a first partial by evaluating the Hessian.
private lemma deriv_partial_along {χ f : Point → ℝ} {S : Set Point} (hS : IsOpen S)
    (hχ : ContDiffOn ℝ 2 χ S) (v : Point) (hf : ∀ y ∈ S, f y = fderiv ℝ χ y v)
    {c : ℝ → Point} {x : ℝ} {w : Point} (hc : HasDerivAt c w x) (hx : c x ∈ S) :
    HasDerivAt (fun s => f (c s)) (fderiv ℝ (fderiv ℝ χ) (c x) w v) x := by
  have hd := ((hχ.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero
  have h := hd.hasFDerivAt.comp_hasDerivAt x hc
  apply ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x h).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (hS.mem_nhds hx)] with s hs using hf (c s) hs

private lemma spacetime_mixed {χ : Point → ℝ} {S : Set Point} (hS : IsOpen S)
    (hχ : ContDiffOn ℝ 2 χ S) {p : Point} (hp : p ∈ S) :
    ∃ u : Fin d → ℝ, (∀ j, HasDerivAt (fun s => timePartial χ (axis p j s)) (u j) 0) ∧
      HasDerivAt (fun t j => spatialPartial χ j (t, p.2)) u p.1 := by
  let et : Point := (1, 0)
  let e (j : Fin d) : Point := (0, Pi.single j 1)
  have hd (y : Point) (hy : y ∈ S) :=
    ((hχ.contDiffAt (hS.mem_nhds hy)).differentiableAt (by decide)).hasFDerivAt
  have ht (y : Point) (hy : y ∈ S) : timePartial χ y = fderiv ℝ χ y et :=
    ((hd y hy).comp_hasDerivAt y.1 (time_line y)).deriv
  have hs (j : Fin d) (y : Point) (hy : y ∈ S) : spatialPartial χ j y = fderiv ℝ χ y (e j) := by
    have h : HasFDerivAt χ (fderiv ℝ χ y) (axis y j 0) := by simpa only [axis_zero] using hd y hy
    exact (h.comp_hasDerivAt 0 (axis_deriv y j)).deriv
  refine ⟨fun j => fderiv ℝ (fderiv ℝ χ) p et (e j), ?_, hasDerivAt_pi.mpr fun j => ?_⟩
  · intro j
    have h := deriv_partial_along hS hχ et ht (axis_deriv p j) (by simpa only [axis_zero] using hp)
    rw [axis_zero, (hχ.contDiffAt (hS.mem_nhds hp)).isSymmSndFDerivAt (by simp) _ et] at h
    exact h
  · exact deriv_partial_along hS hχ (e j) (hs j) (time_line p) hp

-- First and second coordinate derivatives of a wavefunction multiplied by a phase.
private def firstJet (b g w v dv : ℂ) : ℂ := g * b * w * v + g * dv

private def secondJet (b g w dw v dv ddv : ℂ) : ℂ :=
  g * ((b * w) ^ 2 * v + b * dw * v + 2 * b * w * dv + ddv)

private lemma firstJet_deriv {g w v dv : ℝ → ℂ} {b dw ddv : ℂ} {x : ℝ}
    (hg : HasStrictDerivAt g (g x * b * w x) x) (hw : HasStrictDerivAt w dw x)
    (hv : HasStrictDerivAt v (dv x) x) (hdv : HasStrictDerivAt dv ddv x) :
    HasStrictDerivAt (fun t => firstJet b (g t) (w t) (v t) (dv t))
      (secondJet b (g x) (w x) dw (v x) (dv x) ddv) x := by
  apply (((hg.mul_const b |>.mul hw).mul hv).add (hg.mul hdv)).congr_deriv
  simp only [secondJet, Pi.mul_apply]
  ring

private lemma squareTerm_gauge (a b q A dA g w dw v dv ddv : ℂ) (hab : a * b = q) :
    squareTerm a q (A + w) (dA + dw) (g * v) (firstJet b g w v dv)
      (secondJet b g w dw v dv ddv) = g * squareTerm a q A dA v dv ddv := by
  subst q
  unfold squareTerm firstJet secondJet
  ring

-- The grouped hypotheses inside the statement are kept word for word from the wanted statement; the
-- linter reports their names as unused.
set_option linter.unusedVariables false in
/-- **Gauge covariance of the Schrödinger equation.**
Let `d : ℕ`, `I` be an open time interval, `U ⊆ ℝᵈ` open, `m, ℏ > 0`, and `q ∈ ℝ`. The real
potentials `φ, A` are continuous with continuous first spatial partials of `A`. The fields
`ψ : ℝ × ℝᵈ → ℂ` and `χ : ℝ × ℝᵈ → ℝ` have continuous first time, first spatial and
second spatial partials on `I × U`; existence of these derivatives is required explicitly.
All derivatives are at fixed time or fixed position, using ambient extensions of the fields.
For `g = exp (i q χ / ℏ)`, `A' = A + ∇χ`, `φ' = φ - ∂ₜχ`, `ψ' = g ψ`, `D = -iℏ∇ - qA` and
`D' = -iℏ∇ - qA'`, on `I × U`: the kinetic momentum is covariant, `D'ψ' = g Dψ`; `ψ` solves
the Schrödinger equation `iℏ ∂ₜψ = (2m)⁻¹ D·Dψ + qφψ`, with
`D·Dψ = -ℏ²Δψ + iℏq ∇·(Aψ) + iℏq A·∇ψ + q²|A|²ψ`, if and only if `ψ'` solves it with `A'`
and `φ'`; and the density `|ψ|²` and the current `m⁻¹ Re(ψ̄ Dψ)` are unchanged. The
transformed potentials retain the stated regularity. When
`d = 3`, they have the same magnetic field `∇ × A`, with three-dimensional coordinate
indices transported to `Fin d`. If `φ` also has continuous first spatial partials, `A` has
a continuous time derivative, and `χ` is jointly `C²` on `I × U`, the electric field
`-∇φ - ∂ₜA` is unchanged in every dimension.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, online edition, California Institute of Technology,
Sections 21-1 to 21-3, https://www.feynmanlectures.caltech.edu/III_21.html, for the
Schrödinger equation of a charged particle in the potentials `φ, A` (Eq. (21.3)), the
probability density and current (Eqs. (21.7), (21.12)) and the two kinds of momentum,
`-iℏ∇` and `-iℏ∇ - qA` (Eqs. (21.13)–(21.15)). The source does not state the gauge
transformation or the conclusions above. -/
public theorem gauge_covariance_schrodinger {d : ℕ}
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (A : ℝ × (Fin d → ℝ) → Fin d → ℝ)
    (ψ : ℝ × (Fin d → ℝ) → ℂ) (χ : ℝ × (Fin d → ℝ) → ℝ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hψTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : ContinuousOn (timePartial ψ) (I ×ˢ U))
    (hψSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, ContinuousOn (spatialPartial ψ j) (I ×ˢ U))
    (hψSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial ψ k) j) (I ×ˢ U))
    (hχTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => χ (t, p.2)) (timePartial χ p) p.1)
    (hχTimeCont : ContinuousOn (timePartial χ) (I ×ˢ U))
    (hχSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => χ (p.1, x)) (spatialPartial χ j p) p.2 (Pi.single j 1))
    (hχSpaceCont : ∀ j, ContinuousOn (spatialPartial χ j) (I ×ˢ U))
    (hχSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial χ k (p.1, x))
        (spatialPartial (spatialPartial χ k) j p) p.2 (Pi.single j 1))
    (hχSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial χ k) j) (I ×ˢ U)) :
    let g : ℝ × (Fin d → ℝ) → ℂ :=
      fun p => Complex.exp (Complex.I * ((q * χ p / ℏ : ℝ) : ℂ))
    let A' : ℝ × (Fin d → ℝ) → Fin d → ℝ :=
      fun p j => A p j + spatialPartial χ j p
    let φ' : ℝ × (Fin d → ℝ) → ℝ := fun p => φ p - timePartial χ p
    let ψ' : ℝ × (Fin d → ℝ) → ℂ := fun p => g p * ψ p
    let curl : (d = 3) → (ℝ × (Fin d → ℝ) → Fin d → ℝ) →
        ℝ × (Fin d → ℝ) → Fin 3 → ℝ :=
      fun hd V p =>
        let e : Fin 3 → Fin d := Fin.cast hd.symm
        ![spatialPartial (fun r => V r (e 2)) (e 1) p -
            spatialPartial (fun r => V r (e 1)) (e 2) p,
          spatialPartial (fun r => V r (e 0)) (e 2) p -
            spatialPartial (fun r => V r (e 2)) (e 0) p,
          spatialPartial (fun r => V r (e 1)) (e 0) p -
            spatialPartial (fun r => V r (e 0)) (e 1) p]
    (∀ p ∈ I ×ˢ U, ∀ j,
      -Complex.I * (ℏ : ℂ) * spatialPartial ψ' j p - ((q * A' p j : ℝ) : ℂ) * ψ' p =
        g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
          ((q * A p j : ℝ) : ℂ) * ψ p)) ∧
    ((∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U,
        Complex.I * (ℏ : ℂ) * timePartial ψ' p =
          kineticOperator ℏ q A' ψ' p / ((2 * m : ℝ) : ℂ) +
            ((q * φ' p : ℝ) : ℂ) * ψ' p)) ∧
    (∀ p ∈ I ×ˢ U,
      density ψ' p = density ψ p ∧ ∀ j, current m ℏ q A' ψ' p j = current m ℏ q A ψ p j) ∧
    (ContinuousOn φ' (I ×ˢ U) ∧ ContinuousOn A' (I ×ˢ U) ∧
      (∀ j p, p ∈ I ×ˢ U → HasLineDerivAt ℝ (fun x => A' (p.1, x))
        (spatialPartial A' j p) p.2 (Pi.single j 1)) ∧
      (∀ j, ContinuousOn (spatialPartial A' j) (I ×ˢ U))) ∧
    (∀ hd : d = 3, ∀ p ∈ I ×ˢ U, curl hd A' p = curl hd A p) ∧
    (∀ (hφSpace : ∀ j p, p ∈ I ×ˢ U →
        HasLineDerivAt ℝ (fun x => φ (p.1, x)) (spatialPartial φ j p) p.2 (Pi.single j 1))
      (hφSpaceCont : ∀ j, ContinuousOn (spatialPartial φ j) (I ×ˢ U))
      (hATime : ∀ p ∈ I ×ˢ U,
        HasDerivAt (fun t => A (t, p.2)) (timePartial A p) p.1)
      (hATimeCont : ContinuousOn (timePartial A) (I ×ˢ U))
      (hχC2 : ContDiffOn ℝ 2 χ (I ×ˢ U)),
      ∀ p ∈ I ×ˢ U, ∀ j,
        -spatialPartial φ' j p - (timePartial A' p) j =
          -spatialPartial φ j p - (timePartial A p) j) := by
  intro g A' φ' ψ' curl
  let S := I ×ˢ U
  have hS : IsOpen S := hI.prod hU
  let a : ℂ := -Complex.I * ℏ
  let b : ℂ := Complex.I * ((q / ℏ : ℝ) : ℂ)
  have hab : a * b = (q : ℂ) := by
    dsimp [a, b]
    push_cast
    have hn : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ.ne'
    field_simp
    linear_combination -(q : ℂ) * Complex.I_sq
  have hg (p) (hp : p ∈ S) (j) : HasStrictDerivAt (fun s => g (axis p j s))
      (g p * b * spatialPartial χ j p) 0 := by
    have h := strict_axis hS hp j (hχSpace j) (hχSpaceCont j)
    simpa only [axis_zero, g, b] using phase_deriv h q ℏ
  have hdψ (p) (hp : p ∈ S) (j) : HasStrictDerivAt (fun s => ψ' (axis p j s))
      (firstJet b (g p) (spatialPartial χ j p : ℝ) (ψ p) (spatialPartial ψ j p)) 0 := by
    have h := strict_axis hS hp j (hψSpace j) (hψSpaceCont j)
    simpa only [axis_zero, firstJet, Pi.mul_def] using (hg p hp j).mul h
  have hfirst (p) (hp : p ∈ S) (j) : spatialPartial ψ' j p =
      firstJet b (g p) (spatialPartial χ j p : ℝ) (ψ p) (spatialPartial ψ j p) :=
    (hdψ p hp j).hasDerivAt.deriv
  have hdA (p) (hp : p ∈ S) (j) : HasDerivAt (fun s => A' (axis p j s))
      (fun k => spatialPartial A j p k + spatialPartial (spatialPartial χ k) j p) 0 :=
    hasDerivAt_pi.mpr fun k => ((hasDerivAt_pi.mp (hASpace j p hp)) k).add (hχSpaceSpace j k p hp)
  have hA' (p) (hp : p ∈ S) (j) : spatialPartial A' j p =
      fun k => spatialPartial A j p k + spatialPartial (spatialPartial χ k) j p :=
    (hdA p hp j).deriv
  have hsecond (p) (hp : p ∈ S) (j) : spatialPartial (spatialPartial ψ' j) j p =
      secondJet b (g p) (spatialPartial χ j p : ℝ) (spatialPartial (spatialPartial χ j) j p : ℝ)
        (ψ p) (spatialPartial ψ j p) (spatialPartial (spatialPartial ψ j) j p) := by
    have hnear : ∀ᶠ s in 𝓝 0, axis p j s ∈ S :=
      (axis_deriv p j).continuousAt (hS.mem_nhds (by rwa [axis_zero]))
    have h := firstJet_deriv (g := fun s => g (axis p j s))
      (w := fun s => ((spatialPartial χ j (axis p j s) : ℝ) : ℂ)) (v := fun s => ψ (axis p j s))
      (dv := fun s => spatialPartial ψ j (axis p j s)) (b := b) (x := 0)
      (by simpa only [axis_zero] using hg p hp j)
      (strict_cast (strict_axis hS hp j (fun y hy => hχSpaceSpace j j y hy)
        (hχSpaceSpaceCont j j)))
      (by rw [axis_zero]; exact strict_axis hS hp j (hψSpace j) (hψSpaceCont j))
      (strict_axis hS hp j (fun y hy => hψSpaceSpace j j y hy) (hψSpaceSpaceCont j j))
    have he := h.congr_of_eventuallyEq (f₁ := fun s => spatialPartial ψ' j (axis p j s))
      (hnear.mono fun s hs => (hfirst _ hs j).symm)
    change deriv (fun s => spatialPartial ψ' j (axis p j s)) 0 = _
    simpa only [axis_zero] using he.hasDerivAt.deriv
  have hkin (p) (hp : p ∈ S) : kineticOperator ℏ q A' ψ' p = g p * kineticOperator ℏ q A ψ p := by
    rw [kinetic_eq_sum ℏ q (fun j => hA' p hp j ▸ hdA p hp j)
        (fun j => hfirst p hp j ▸ (hdψ p hp j).hasDerivAt),
      kinetic_eq_sum ℏ q (fun j => hASpace j p hp) (fun j => hψSpace j p hp), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA' p hp, hfirst p hp, hsecond p hp]
    simp only [A', ψ', Complex.ofReal_add]
    exact squareTerm_gauge _ _ _ _ _ _ _ _ _ _ _ hab
  have hmom (p) (hp : p ∈ S) (j) :
      a * spatialPartial ψ' j p - ((q * A' p j : ℝ) : ℂ) * ψ' p =
        g p * (a * spatialPartial ψ j p - ((q * A p j : ℝ) : ℂ) * ψ p) := by
    rw [hfirst p hp]
    simp only [firstJet, A', ψ', Complex.ofReal_mul, Complex.ofReal_add, ← hab]
    ring
  have hnorm (p) : ‖g p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  refine ⟨hmom, ?_, ?_, ?_, ?_, ?_⟩
  · have hden : ((2 * m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hm.ne'
    have eqn (t k v : ℂ) : (t = k / ((2 * m : ℝ) : ℂ) + v) ↔
        (t - v) * ((2 * m : ℝ) : ℂ) - k = 0 := by
      rw [sub_eq_zero, ← eq_div_iff hden, sub_eq_iff_eq_add]
    apply forall_congr' fun p => forall_congr' fun hp => ?_
    rw [eqn, eqn]
    have ht := (phase_deriv (strict_time_slice hI hInterval hp hχTime hχTimeCont) q ℏ).mul
      (strict_time_slice hI hInterval hp hψTime hψTimeCont)
    have htime : timePartial ψ' p = firstJet b (g p) (timePartial χ p : ℝ) (ψ p)
        (timePartial ψ p) := ht.hasDerivAt.deriv
    have hres : (Complex.I * ℏ * timePartial ψ' p - ((q * φ' p : ℝ) : ℂ) * ψ' p) *
        ((2 * m : ℝ) : ℂ) - kineticOperator ℏ q A' ψ' p =
        g p * ((Complex.I * ℏ * timePartial ψ p - ((q * φ p : ℝ) : ℂ) * ψ p) *
          ((2 * m : ℝ) : ℂ) - kineticOperator ℏ q A ψ p) := by
      rw [htime, hkin p hp]
      simp only [firstJet, φ', ψ', Complex.ofReal_mul, Complex.ofReal_sub, ← hab, a]
      ring
    rw [hres, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  · intro p hp
    refine ⟨?_, fun j => ?_⟩
    · simp [density, ψ', Complex.normSq_eq_norm_sq, hnorm]
    · have hunit : starRingEnd ℂ (g p) * g p = 1 := by rw [Complex.conj_mul', hnorm]; simp
      unfold current
      rw [hmom p hp, show ψ' p = g p * ψ p from rfl, map_mul, mul_mul_mul_comm, hunit, one_mul]
  · refine ⟨hφ.sub hχTimeCont, continuousOn_pi.mpr fun k =>
        ((continuous_apply k).comp_continuousOn hA).add (hχSpaceCont k),
      fun j p hp => hA' p hp j ▸ hdA p hp j, fun j => ?_⟩
    apply ContinuousOn.congr _ (fun p hp => hA' p hp j)
    exact continuousOn_pi.mpr fun k => ((continuous_apply k).comp_continuousOn (hASpaceCont j)).add
      (hχSpaceSpaceCont j k)
  · intro hd p hp
    have hcomp (i j : Fin d) : spatialPartial (fun r => A' r j) i p =
        spatialPartial (fun r => A r j) i p + spatialPartial (spatialPartial χ j) i p :=
      ((hasDerivAt_pi.mp (hASpace i p hp) j).add (hχSpaceSpace i j p hp)).deriv.trans
        (congrArg (· + _) (hasDerivAt_pi.mp (hASpace i p hp) j).deriv.symm)
    have hcurl (i j : Fin d) : spatialPartial (fun r => A' r j) i p -
        spatialPartial (fun r => A' r i) j p = spatialPartial (fun r => A r j) i p -
          spatialPartial (fun r => A r i) j p := by
      rw [hcomp, hcomp, spatial_comm hS hχSpace hχSpaceCont hχSpaceSpace hχSpaceSpaceCont hp i j]
      abel
    simp only [curl, hcurl]
  · intro hφSpace hφSpaceCont hATime hATimeCont hχC2 p hp j
    obtain ⟨u, hspace, htime⟩ := spacetime_mixed hS hχC2 hp
    have hφ' : spatialPartial φ' j p = spatialPartial φ j p - u j :=
      ((strict_axis hS hp j (hφSpace j) (hφSpaceCont j)).hasDerivAt.sub (hspace j)).deriv
    have ht : timePartial A' p = timePartial A p + u :=
      ((strict_time_slice hI hInterval hp hATime hATimeCont).hasDerivAt.add htime).deriv
    rw [hφ', ht, Pi.add_apply]
    abel

end WantedExt.Physics
