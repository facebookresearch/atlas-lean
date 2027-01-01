/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Process.HittingTime
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The horizontal mode of chemotactic search in a shear flow

Functions on the square torus are represented by periodic lifts, with `x` horizontal and `y`
vertical. The stationary chemical equation has unit diffusivity and unit decay. Integrating it
along the shear eliminates both horizontal derivative terms, for *every* amplitude. This is an
identity for the attractant, not an exact closure of the nonlinear drift for a general field.
-/

@[expose] public section

namespace ShearFlowSearch

open MeasureTheory Set

noncomputable section

/-- The horizontal mean at height `y` is the interval average of `f(x,y)` from `0` to `L`.
For `L > 0` it is the integral divided by `L`; for `L = 0` the average is zero.
Sources: Gong, He and Kiselev, *Random search in fluid flow aided by chemotaxis*,
arXiv:2107.02913v2, (4.9). -/
def horizontalMean (L : ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := ⨍ x in 0..L, f (x, y)

/-- The horizontal fluctuation of `f` at `(x,y)` is `f(x,y) − ⟨f⟩(y)`, using period `L`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (4.9). -/
def fluctuation (L : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z - horizontalMean L f z.2

/-- The horizontal derivative of a field is its Fréchet derivative applied to `(1,0)`;
Mathlib takes this derivative to be zero at points of nondifferentiability.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, horizontal derivative in (4.7). -/
def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1, 0)

/-- The vertical derivative of a field is its Fréchet derivative applied to `(0,1)`;
Mathlib takes this derivative to be zero at points of nondifferentiability.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, vertical derivative in (4.10). -/
def dy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0, 1)

/-- The chemical field `c` satisfies `−(cₓₓ+cᵧᵧ)+A u(y)cₓ=n−c` at every point of the lift.
Periodicity and regularity are separate conditions, not part of this equation.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b), (4.7). -/
def ChemicalEquation (A : ℝ) (u : ℝ → ℝ) (n c : ℝ × ℝ → ℝ) : Prop :=
  ∀ z, -(dx (dx c) z + dy (dy c) z) + A * u z.2 * dx c z = n z - c z

private theorem mean_eq (L : ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ) :
    horizontalMean L f y = (∫ x in 0..L, f (x, y)) / L := by
  simp only [horizontalMean, interval_average_eq_div, sub_zero]

/-- For `L > 0`, the fluctuation of any horizontal slice at `y` has zero integral over the
period. No integrability hypothesis is needed: for a nonintegrable slice the Bochner integral
and the corresponding mean are zero by convention.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (4.9). -/
theorem integral_fluctuation {L y : ℝ} {f : ℝ × ℝ → ℝ} (hL : 0 < L) :
    (∫ x in 0..L, fluctuation L f (x, y)) = 0 := by
  rw [intervalIntegral.integral_of_le hL.le]
  simpa only [fluctuation, horizontalMean, uIoc_of_le hL.le] using
    (setAverage_sub_setAverage (μ := volume) (s := Ioc 0 L) (by simp) (fun x => f (x, y)))

/-- For `L > 0` and a continuous horizontal slice at `y`, its squared integral density splits:
`∫ f² dx = ∫ (f−⟨f⟩)² dx + L ⟨f⟩²`. All integrals are over `[0,L]` at that height.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (4.9). -/
theorem slice_energy_split {L y : ℝ} {f : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hf : Continuous (fun x => f (x, y))) :
    (∫ x in 0..L, f (x, y) ^ 2) =
      (∫ x in 0..L, fluctuation L f (x, y) ^ 2) + L * horizontalMean L f y ^ 2 := by
  let m := horizontalMean L f y
  let g := fun x => fluctuation L f (x, y)
  have hg : Continuous g := by
    change Continuous (fun x : ℝ => f (x, y) - m)
    exact hf.sub (continuous_const (y := m))
  have hcg : Continuous (fun x => (2 * m) * g x) := continuous_const.mul hg
  have hzero : (∫ x in 0..L, g x) = 0 := integral_fluctuation hL
  calc
    _ = ∫ x in 0..L, (g x ^ 2 + (2 * m) * g x) + m ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [g, m, fluctuation]
      ring
    _ = _ := by
      have hsum := intervalIntegral.integral_add (a := 0) (b := L)
        (f := fun x => g x ^ 2 + (2 * m) * g x) (g := fun _ => m ^ 2)
        (((hg.pow 2).add hcg).intervalIntegrable 0 L) (intervalIntegrable_const (μ := volume))
      rw [hsum, intervalIntegral.integral_add (f := fun x => g x ^ 2)
        (g := fun x => (2 * m) * g x) ((hg.pow 2).intervalIntegrable 0 L)
        (hcg.intervalIntegrable 0 L), intervalIntegral.integral_const_mul, hzero,
        intervalIntegral.integral_const]
      simp [g, m]

private theorem sliceX {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x := by
  simpa [dx, Function.comp_def] using (hf (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem sliceY {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y := by
  simpa [dy, Function.comp_def] using (hf (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem mean_deriv {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    deriv (horizontalMean L f) = horizontalMean L (dy f) := by
  have hd : Continuous (dy f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  funext y
  have hi := intervalIntegral.hasDerivWithinAt_integral_on_rectangle (a := 0) (b := L)
    (c := y - 1) (d := y + 1) (f := fun x z => f (x, z)) (p := fun x z => dy f (x, z))
    hL.le hf.continuous.continuousOn hd.continuousOn
    (fun x _ z _ => (sliceY (hf.differentiable (by norm_num)) x z).hasDerivWithinAt)
    (y := y) (by constructor <;> linarith)
  have h := (hi.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))).div_const L
  simpa only [funext (mean_eq L f), mean_eq] using h.deriv

private theorem periodic_deriv {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  rw [← deriv_comp_add_const, show (fun t => f (t + L)) = f from funext hf]

private theorem x_integral_zero {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (y : ℝ)
    (hp : Function.Periodic (fun x => f (x, y)) L) : (∫ x in 0..L, dx f (x, y)) = 0 := by
  have hc : Continuous (dx f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => sliceX (hf.differentiable (by norm_num)) x y)
    ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)]
  simpa using sub_eq_zero.mpr (show f (0 + L, y) = f (0, y) from hp 0)

/-- On a horizontal period `L > 0`, let `c` be jointly `C²`, periodic in `x`, and satisfy
`−Δc + A u(y)cₓ = n−c` everywhere. Then `−⟨c⟩″ + ⟨c⟩ = ⟨n⟩` at every height, for any
amplitude `A` and profile `u`. No vertical boundary condition is needed for this projection.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (4.7), (4.9), and §7 before (7.5). -/
theorem projected_chemical_equation {L A : ℝ} {u : ℝ → ℝ} {n c : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hc : ContDiff ℝ 2 c) (hp : ∀ y, Function.Periodic (fun x => c (x, y)) L)
    (he : ChemicalEquation A u n c) (y : ℝ) :
    -deriv (deriv (horizontalMean L c)) y + horizontalMean L c y = horizontalMean L n y := by
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ c) := hc.fderiv_right (by norm_num)
  have hx : ContDiff ℝ 1 (dx c) := hDf.clm_apply contDiff_const
  have hy : ContDiff ℝ 1 (dy c) := hDf.clm_apply contDiff_const
  have hpx : Function.Periodic (fun x => dx c (x, y)) L := by
    have hs : (fun x => dx c (x, y)) = deriv (fun x => c (x, y)) :=
      funext fun x => (sliceX (hc1.differentiable (by norm_num)) x y).deriv.symm
    rw [hs]
    exact periodic_deriv (hp y)
  have hv (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) :
      Continuous (fun x : ℝ => fderiv ℝ f (x, y) v) :=
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  have hxx := hv (dx c) hx (1, 0)
  have hyy := hv (dy c) hy (0, 1)
  have hcx := hv c hc1 (1, 0)
  have hcs : Continuous (fun x : ℝ => c (x, y)) :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  have ha : Continuous (fun x => (A * u y) * dx c (x, y)) := continuous_const.mul hcx
  have hn : (fun x => n (x, y)) = fun x =>
      (c (x, y) - dy (dy c) (x, y)) - dx (dx c) (x, y) + (A * u y) * dx c (x, y) := by
    funext x
    linarith [he (x, y)]
  rw [mean_deriv hL hc1, mean_deriv hL hy]
  simp only [mean_eq]
  rw [hn, intervalIntegral.integral_add
    (f := fun x => c (x, y) - dy (dy c) (x, y) - dx (dx c) (x, y))
    (g := fun x => (A * u y) * dx c (x, y)) (((hcs.sub hyy).sub hxx).intervalIntegrable 0 L)
    (ha.intervalIntegrable 0 L), intervalIntegral.integral_sub
    (f := fun x => c (x, y) - dy (dy c) (x, y)) (g := fun x => dx (dx c) (x, y))
    ((hcs.sub hyy).intervalIntegrable 0 L) (hxx.intervalIntegrable 0 L),
    intervalIntegral.integral_sub (f := fun x => c (x, y)) (g := fun x => dy (dy c) (x, y))
    (hcs.intervalIntegrable 0 L) (hyy.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, x_integral_zero hx y hpx, x_integral_zero hc1 y (hp y)]
  ring

/-- If a `C²`, `L`-periodic mean profile `m` solves `−m″+m=q`, its mass over the period
is that of `q`, and `∫ (m′)² + ∫ m² = ∫ mq`. These are identities for the projected stationary
chemical equation, not a free-energy law for an evolving population.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, §7 before (7.5). -/
theorem projected_mass_energy {L : ℝ} {m q : ℝ → ℝ} (hm : ContDiff ℝ 2 m)
    (hp : Function.Periodic m L) (he : ∀ y, -deriv (deriv m) y + m y = q y) :
    (∫ y in 0..L, m y) = (∫ y in 0..L, q y) ∧
    (∫ y in 0..L, (deriv m y) ^ 2) + (∫ y in 0..L, m y ^ 2) = ∫ y in 0..L, m y * q y := by
  have hm' : ContDiff ℝ 1 (deriv m) := hm.deriv'
  have hm'' : Continuous (deriv (deriv m)) := hm'.continuous_deriv (by norm_num)
  have hmL : m L = m 0 := by simpa using hp 0
  have hdL : deriv m L = deriv m 0 := by simpa using periodic_deriv hp 0
  have hq : q = fun y => m y - deriv (deriv m) y := by funext y; linarith [he y]
  have hzero := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := L)
    (fun y _ => hm'.differentiable (by norm_num) y) (hm''.intervalIntegrable 0 L)
  rw [hdL, sub_self] at hzero
  constructor
  · rw [hq, intervalIntegral.integral_sub (hm.continuous.intervalIntegrable 0 L)
      (hm''.intervalIntegrable 0 L), hzero, sub_zero]
  · have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (fun y _ => (hm.differentiable (by norm_num) y).hasDerivAt)
      (fun y _ => (hm'.differentiable (by norm_num) y).hasDerivAt)
      (hm'.continuous.intervalIntegrable 0 L) (hm''.intervalIntegrable 0 L)
    rw [hmL, hdL, sub_self, zero_sub] at hibp
    simp_rw [hq, mul_sub, ← sq]
    rw [intervalIntegral.integral_sub (f := fun y => m y ^ 2)
      (g := fun y => m y * deriv (deriv m) y) ((hm.continuous.pow 2).intervalIntegrable 0 L)
      ((hm.continuous.mul hm'').intervalIntegrable 0 L), hibp]
    simp only [← sq]
    ring

private theorem vertical_partials {m : ℝ → ℝ} (hm : Differentiable ℝ m) :
    dx (fun z => m z.2) = (fun _ => 0) ∧ dy (fun z => m z.2) = (fun z => deriv m z.2) := by
  have hf : Differentiable ℝ (fun z : ℝ × ℝ => m z.2) := hm.comp differentiable_snd
  constructor
  · funext z
    simpa using (sliceX hf z.1 z.2).deriv.symm
  · funext z
    exact (sliceY hf z.1 z.2).deriv.symm

/-- If the chemical `m` is `C²` and both it and the source `q` depend only on height, then for
any amplitude `A` and shear `u`, their lifts solve the planar chemical equation if and only if
`−m″+m=q` on the line. No period or boundary condition is needed for this equivalence.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (4.7), §7 before (7.5). -/
theorem vertical_chemical_equation_iff (A : ℝ) (u : ℝ → ℝ) {m : ℝ → ℝ} (q : ℝ → ℝ)
    (hm : ContDiff ℝ 2 m) : ChemicalEquation A u (fun z => q z.2) (fun z => m z.2) ↔
    ∀ y, -deriv (deriv m) y + m y = q y := by
  have h₁ := vertical_partials (hm.differentiable (by norm_num))
  have hm' : ContDiff ℝ 1 (deriv m) := hm.deriv'
  have h₂ := vertical_partials (hm'.differentiable (by norm_num))
  have hzero : dx (fun _ => 0) = fun _ => 0 := by funext z; simp [dx]
  simp only [ChemicalEquation, h₁.1, h₁.2, h₂.2, hzero, zero_add, mul_zero, add_zero]
  constructor
  · intro h y
    linarith [h (0, y)]
  · intro h z
    linarith [h z.2]

/-- Given sensitivity `χ`, limiter `φ` and gradient components `g`, the two-dimensional drift is
`φ(χr)g/r`, with Euclidean length `r=√(gₓ²+gᵧ²)` and zero velocity for zero gradient.
In Euclidean coordinates this is the radial map `g ↦ (Ψ(‖g‖)/‖g‖) • g` with `Ψ(s)=φ(χs)`,
as in the flux-limited chemotaxis model. The explicit length is not the max norm on `ℝ × ℝ`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b). -/
def chemotacticVelocity (φ : ℝ → ℝ) (χ : ℝ) (g : ℝ × ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (g.1 ^ 2 + g.2 ^ 2)
  (φ (χ * r) * g.1 / r, φ (χ * r) * g.2 / r)

/-- For any planar Euclidean gradient `g` and radial speed profile `Ψ`, the flux-limited
velocity is zero at `g=0` and `(Ψ(‖g‖)/‖g‖) • g` elsewhere. No regularity of `Ψ` is required.
Sources: An, Kiselev and Yao, *Reaction enhancement by flux-limited chemotaxis*,
arXiv:2508.13704, §1.2; Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b). -/
def chemotaxisVelocity (Ψ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ‖g‖ = 0 then 0 else (Ψ ‖g‖ / ‖g‖) • g

/-- For every planar Euclidean gradient `g`, every real sensitivity `χ` and every limiter `φ`,
the shear-search velocity evaluated at `(g₀,g₁)` is the coordinate pair of the flux-limited
velocity with radial profile `Ψ(r)=φ(χr)`. Both are zero when `g=0`, even if `φ(0)≠0`.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b), and An, Kiselev
and Yao, *Reaction enhancement by flux-limited chemotaxis*, arXiv:2508.13704, §1.2. -/
theorem chemotacticVelocity_eq_fluxLimited_coordinates (φ : ℝ → ℝ) (χ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    let v := chemotaxisVelocity (fun r => φ (χ * r)) g
    chemotacticVelocity φ χ (g 0, g 1) = (v 0, v 1) := by
  have hr : Real.sqrt ((g 0) ^ 2 + (g 1) ^ 2) = ‖g‖ := by
    have hs := EuclideanSpace.real_norm_sq_eq g
    rw [Fin.sum_univ_two] at hs
    rw [← hs, Real.sqrt_sq (norm_nonneg g)]
  by_cases hz : ‖g‖ = 0
  · simp [chemotacticVelocity, chemotaxisVelocity, hr, hz]
  · simp only [chemotacticVelocity, chemotaxisVelocity, hr, ite_eq_right hz, PiLp.smul_apply,
      smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring

/-- For vertical chemical derivative `d`, the one-dimensional velocity is `φ(χ|d|) d/|d|`,
with value zero when `d = 0` by the zero-denominator convention.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (4.12), (7.4). -/
def verticalVelocity (φ : ℝ → ℝ) (χ d : ℝ) : ℝ := φ (χ * |d|) * d / |d|

/-- At any vertical gradient `(0,d)`, the planar chemotactic drift has no horizontal component
and its vertical component is exactly the effective one-dimensional drift, including at `d=0`.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b), (4.12). -/
theorem velocity_vertical (φ : ℝ → ℝ) (χ d : ℝ) :
    chemotacticVelocity φ χ (0, d) = (0, verticalVelocity φ χ d) := by
  simp [chemotacticVelocity, verticalVelocity, Real.sqrt_sq_eq_abs]

open scoped ENNReal NNReal

/-- The field `f` is periodic of period `L` separately in each coordinate of its planar lift.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, torus in (4.7). -/
def DoublyPeriodic (L : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ y, Function.Periodic (fun x => f (x, y)) L) ∧
  (∀ x, Function.Periodic (fun y => f (x, y)) L)

private theorem mean_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (L : ℝ) :
    ContDiff ℝ 2 (horizontalMean L f) := by
  rw [funext (mean_eq L f)]
  have hs : ContDiff ℝ 2 (fun z : ℝ × ℝ => f (z.2, z.1)) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  exact (hs.parametric_intervalIntegral (μ := volume) (a := 0) (b := L)).div_const L

private theorem periodic_resolvent_unique {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (pf : Function.Periodic f L)
    (pg : Function.Periodic g L) (he : ∀ s, -deriv (deriv f) s + f s = -deriv (deriv g) s + g s) :
    f = g := by
  funext y
  let k := fun s : ℝ => f (s + y) - g (s + y)
  have hsub {v w : ℝ → ℝ} (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
      deriv (fun s => v (s + y) - w (s + y)) = fun s => deriv v (s + y) - deriv w (s + y) := by
    funext s
    exact (((hv (s + y)).hasDerivAt.comp s ((hasDerivAt_id s).add_const y)).sub
      ((hw (s + y)).hasDerivAt.comp s ((hasDerivAt_id s).add_const y))).deriv.trans (by simp)
  have hk : ContDiff ℝ 2 k := (hf.comp (contDiff_id.add contDiff_const)).sub
    (hg.comp (contDiff_id.add contDiff_const))
  have pk : Function.Periodic k L := by
    intro s
    simp only [k, add_right_comm s L y, pf (s + y), pg (s + y)]
  have hk' : deriv k = fun s => deriv f (s + y) - deriv g (s + y) :=
    hsub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have e := (projected_mass_energy (m := k) (q := fun _ => 0) hk pk (fun s => by
    rw [hk', hsub (hf'.differentiable (by norm_num)) (hg'.differentiable (by norm_num))]
    dsimp [k]
    linarith [he (s + y)])).2
  simp only [mul_zero, intervalIntegral.integral_zero] at e
  by_contra hne
  have hk₀ : k 0 ≠ 0 := by simpa [k] using sub_ne_zero.mpr hne
  have hpos := intervalIntegral.integral_pos hL (hk.continuous.pow 2).continuousOn
    (fun x _ => sq_nonneg (k x)) ⟨0, ⟨le_rfl, hL.le⟩, sq_pos_of_ne_zero hk₀⟩
  change 0 < ∫ s in 0..L, k s ^ 2 at hpos
  linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) hL.le
    (fun s => sq_nonneg (deriv k s))]

/-- Two classical `C²` chemical fields on the same square torus of period `L>0`, with the same
source `n`, have identical horizontal means even if their amplitudes and shear profiles differ.
The periodic one-dimensional equation has a unique solution by its energy identity.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (4.7), §7 before (7.5). -/
theorem mean_independent_of_shear {L A B : ℝ} {u v : ℝ → ℝ} {n c d : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hc : ContDiff ℝ 2 c) (hd : ContDiff ℝ 2 d) (pc : DoublyPeriodic L c)
    (pd : DoublyPeriodic L d) (ec : ChemicalEquation A u n c) (ed : ChemicalEquation B v n d) :
    horizontalMean L c = horizontalMean L d := by
  have per {f : ℝ × ℝ → ℝ} (p : DoublyPeriodic L f) : Function.Periodic (horizontalMean L f) L := by
    intro y
    simp only [mean_eq]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => p.2 x y
  apply periodic_resolvent_unique hL (mean_smooth hc L) (mean_smooth hd L) (per pc) (per pd)
  intro y
  exact (projected_chemical_equation hL hc pc.1 ec y).trans
    (projected_chemical_equation hL hd pd.1 ed y).symm

/-- The supremum of the absolute value of a scalar field over its lift; this agrees with the
sup norm for a continuous periodic field, since its range is bounded.
Sources: Gong, He and Kiselev, *Random search in fluid flow aided by chemotaxis*,
arXiv:2107.02913v2, (4.10). -/
def fieldSup (f : ℝ × ℝ → ℝ) : ℝ := ⨆ z, |f z|

/-- A shear satisfies the target-level condition if its lift is `C²` and `L`-periodic, and
some `d > 0` bounds `|u′|` from below throughout `|y−L/2| ≤ 2δ`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 1, (4.5). -/
def TargetShear (L δ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ Function.Periodic u L ∧
    ∃ d > 0, ∀ y, |y - L / 2| ≤ 2 * δ → d ≤ |deriv u y|

/-- In a fundamental period `[0,L)` the shear has finitely many critical points, and at every
critical point its second derivative is nonzero. The definition is used for `C²` periodic `u`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 2. -/
def NondegenerateShear (L : ℝ) (u : ℝ → ℝ) : Prop :=
  {y ∈ Ico 0 L | deriv u y = 0}.Finite ∧ ∀ y, deriv u y = 0 → deriv (deriv u) y ≠ 0

/-- The lift of the target strip consists of all integer translates by `L` of the closed
interval `[L/2−δ,L/2+δ]`. The model takes `L>0` and `0<δ<L/2`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (4.4), (4.13). -/
def targetStrip (L δ : ℝ) : Set ℝ := {y | ∃ k : ℤ, |y - (L / 2 + k * L)| ≤ δ}

/-- The target disk on the square torus lifts to the union of open Euclidean disks of radius
`δ` about `(L/2+kL,L/2+jL)` for integers `k,j`. The model takes `L>0` and `0<δ<L/2`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (2.1), (4.3), (4.11). -/
def targetDisk (L δ : ℝ) : Set (ℝ × ℝ) := {z | ∃ k j : ℤ,
  Real.sqrt ((z.1 - (L / 2 + k * L)) ^ 2 + (z.2 - (L / 2 + j * L)) ^ 2) < δ}

/-- Under law `P`, the expected first entrance time of `X` into `s` is the nonnegative integral
of its hitting time from time zero. A path never entering `s` has hitting time `∞`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (4.3)–(4.4), (4.11)–(4.13). -/
def expectedEntrance {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → E) (s : Set E) : ℝ≥0∞ := ∫⁻ ω, hittingAfter X s 0 ω ∂P

/-- For an additive-noise search with initial point `z₀`, diffusivity `ν`, noise path `B`, and
drift `b`, each `X(t)` is almost-everywhere measurable under `P`. Almost every path is continuous
and satisfies `X(t)=z₀+√(2ν)(B(t)−B(0))+∫₀ᵗ b(X(s))ds` at every nonnegative time. Brownian
laws and positivity of diffusivity are imposed separately; the paths are lifts before reduction
modulo the periods.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, (1.1a), (4.2), (5.2), (7.1), (7.3). -/
def DrivenSearch {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure Ω) (ν : ℝ) (z₀ : E) (B : ℝ≥0 → Ω → E) (b : E → E)
    (X : ℝ≥0 → Ω → E) : Prop :=
  (∀ t, AEMeasurable (X t) P) ∧ ∀ᵐ ω ∂P, Continuous (X · ω) ∧ ∀ t : ℝ≥0,
    X t ω = z₀ + Real.sqrt (2 * ν) • (B t ω - B 0 ω) + ∫ s in 0..(t : ℝ), b (X s.toNNReal ω)

/-- If `X` satisfies the additive-noise search equation driven by the increments of `B` from `z₀`,
then `X(0)=z₀` almost surely under `P`, regardless of the initial value of the noise path.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (1.1a), (4.2). -/
theorem DrivenSearch.initial {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {P : Measure Ω} {ν : ℝ} {z₀ : E}
    {B X : ℝ≥0 → Ω → E} {b : E → E} (h : DrivenSearch P ν z₀ B b X) :
    X 0 =ᵐ[P] fun _ => z₀ := by
  filter_upwards [h.2] with ω hω
  simpa using hω.2 0

end

end ShearFlowSearch
