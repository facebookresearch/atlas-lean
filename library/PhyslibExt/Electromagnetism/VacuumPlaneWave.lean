/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Electromagnetism.MaxwellHomogeneousLinearMedium
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
import Physlib.SpaceAndTime.Space.Origin

/-!
# Vacuum plane waves

Transverse field relations and energy transport for travelling profiles in vacuum.

## i. Overview

The chain rule reduces divergence and curl to an inner product and a cross product
with the propagation direction. Integrating the profile equations leaves two constants;
only their vanishing needs decay. The harmonic case uses the same differential operators
and the first two moments of a cosine over one period.

## ii. Key results

- `WantedExt.Physics.vacuumPlaneWave` gives the field relations and energy transport.

## iii. Table of contents

- A. Vector identities and differentiation of travelling profiles
- B. Period integrals and Maxwell equations
- C. Plane-wave fields and energy transport

## iv. References

- ATLAS, *Transversality, field magnitudes and energy flux of a vacuum plane wave*,
  statement and expansion. See `WantedExt.Physics.vacuumPlaneWave` for the source details.
-/

open Filter Set Matrix
open scoped Topology

namespace WantedExt.Physics

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves (fieldEnergyDensity)

namespace VacuumPlaneWave

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Vector identities and differentiation of travelling profiles -/

/-- Left cross multiplication as a continuous linear map on Euclidean space. -/
private noncomputable def cross (s : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (EuclideanSpace.cross s)

private lemma triple (u v w : V) :
    cross u (cross v w) = inner ℝ w u • v - inner ℝ u v • w := by
  exact congrArg (WithLp.toLp 2) (cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp)

private lemma norm_cross {s E : V} (hs : ‖s‖ = 1) (hE : inner ℝ s E = 0) :
    ‖cross s E‖ = ‖E‖ := by
  change ‖EuclideanSpace.cross s E‖ = ‖E‖
  rw [EuclideanSpace.norm_cross, hs, one_mul,
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two s E).mp hE,
    Real.sin_pi_div_two, mul_one]

private lemma phase_linear (s : V) :
    ∃ L : Space 3 →L[ℝ] ℝ, ∀ x, L x = ∑ i, s i * x i := by
  refine ⟨innerSL ℝ (Space.vectorToSpace s), fun x => ?_⟩
  simp only [innerSL_apply_apply, Space.inner_apply, Space.vectorToSpace_apply]

private lemma spatial (s : V) (r : ℝ) (x : Space 3) {f : ℝ → V} {v : V}
    (hf : HasDerivAt f v ((∑ i, s i * x i) - r)) :
    Space.div (fun y => f ((∑ i, s i * y i) - r)) x = inner ℝ s v ∧
    Space.curl (fun y => f ((∑ i, s i * y i) - r)) x = cross s v := by
  obtain ⟨L, hL⟩ := phase_linear s
  have hφ : HasFDerivAt (fun y : Space 3 => (∑ i, s i * y i) - r) L x := by
    simp_rw [← hL]
    exact (hasFDerivAt_sub_const_iff r).mpr L.hasFDerivAt
  have h (i j : Fin 3) :
      Space.deriv i (fun y => f ((∑ l, s l * y l) - r) j) x = s i * v j := by
    have hd := ((EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt _ hf).comp_hasFDerivAt x hφ
    unfold Space.deriv
    rw [show fderiv ℝ (fun y : Space 3 => f ((∑ l, s l * y l) - r) j) x =
        v j • L from hd.fderiv]
    simp [hL, Space.basis_apply, mul_comm]
  constructor
  · simp only [Space.div, h, PiLp.inner_apply, Real.inner_apply]
  · ext i
    fin_cases i <;> simp only [Space.curl, PiLp.toLp_apply, h] <;> rfl

private lemma temporal (a c t : ℝ) {f : ℝ → V} {v : V} (hf : HasDerivAt f v (a - c * t)) :
    deriv (fun τ => f (a - c * τ)) t = (-c) • v := by
  have hd : HasDerivAt (fun τ => a - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub a
  exact (hf.scomp t hd).deriv

/-! ## B. Period integrals and Maxwell equations -/

private lemma moments (k c a δ t₀ : ℝ) (hk : 0 < k) (hc : 0 < c) :
    let T := 2 * Real.pi / (k * c)
    let f := fun t => Real.cos (k * (a - c * t) + δ)
    Function.Periodic f T ∧ (∫ t in t₀..t₀ + T, f t) = 0 ∧
      (∫ t in t₀..t₀ + T, f t ^ 2) = T / 2 := by
  intro T f
  have ha (t : ℝ) : k * (a - c * t) + δ = -(k * c) * t + (k * a + δ) := by ring
  have hT (t : ℝ) : -(k * c) * (t + T) + (k * a + δ) =
      -(k * c) * t + (k * a + δ) - 2 * Real.pi := by
    dsimp [T]
    field_simp
    ring
  have hn : -(k * c) ≠ 0 := neg_ne_zero.mpr (by positivity)
  dsimp only [f]
  simp_rw [ha]
  refine ⟨fun t => by simp only [hT, Real.cos_sub_two_pi], ?_, ?_⟩
  · rw [intervalIntegral.integral_comp_mul_add Real.cos hn, hT, integral_cos]
    simp [Real.sin_sub_two_pi]
  · rw [intervalIntegral.integral_comp_mul_add (fun z => Real.cos z ^ 2) hn, hT,
      integral_cos_sq, Real.cos_sub_two_pi, Real.sin_sub_two_pi, smul_eq_mul]
    dsimp [T]
    ring

open MaxwellHomogeneousLinearMedium (solvesMaxwell)

-- Every real phase occurs at the spatial origin. Divergence and Faraday's law there
-- determine the two derivatives that must vanish, without any condition at infinity.
private lemma profile_constants {ε μ c : ℝ} (hc : 0 < c) (s : V) {e b : ℝ → V}
    (he : ContDiff ℝ 1 e) (hb : ContDiff ℝ 1 b)
    (hm : solvesMaxwell univ univ ε μ 0
      (fun p => e ((∑ i, s i * p.1 i) - c * p.2))
      (fun p => (1 / μ) • b ((∑ i, s i * p.1 i) - c * p.2))) :
    ∃ (a : ℝ) (Bc : V), (∀ ξ, inner ℝ s (e ξ) = a) ∧
      (∀ ξ, b ξ - (1 / c) • cross s (e ξ) = Bc) := by
  obtain ⟨-, hμ, -, -, -, -, -, -, hm⟩ := hm
  have de := fun ξ => (he.differentiable one_ne_zero ξ).hasDerivAt
  have db := fun ξ => (hb.differentiable one_ne_zero ξ).hasDerivAt
  have hd (ξ : ℝ) : inner ℝ s (deriv e ξ) = 0 ∧ cross s (deriv e ξ) = c • deriv b ξ := by
    let t := -ξ / c
    have hξ : (∑ i, s i * (0 : Space 3) i) - c * t = ξ := by
      simp [t]
      field_simp
    obtain ⟨hdiv, -, hcurl, -⟩ := hm 0 (mem_univ _) t (mem_univ _)
    obtain ⟨hd, hr⟩ := spatial s (c * t) 0 (de _)
    have ht := temporal (∑ i, s i * (0 : Space 3) i) c t ((db _).const_smul (1 / μ))
    have h := hr.symm.trans (hcurl.trans (congrArg (fun z : V => (-μ) • z) ht))
    rw [hd, hξ] at hdiv
    dsimp only at h
    rw [hξ, smul_smul, smul_smul, show -μ * -c * (1 / μ) = c by field_simp] at h
    exact ⟨hdiv, h⟩
  have da (ξ : ℝ) : HasDerivAt (fun y => inner ℝ s (e y)) 0 ξ := by
    rw [← (hd ξ).1]
    exact (innerSL ℝ s).hasFDerivAt.comp_hasDerivAt ξ (de ξ)
  have dB (ξ : ℝ) : HasDerivAt (fun y => b y - (1 / c) • cross s (e y)) 0 ξ := by
    have h := (db ξ).sub (((cross s).hasFDerivAt.comp_hasDerivAt ξ (de ξ)).const_smul (1 / c))
    rw [(hd ξ).2, smul_smul, show 1 / c * c = 1 by field_simp, one_smul] at h
    simpa using! h
  refine ⟨_, _, fun ξ => is_const_of_deriv_eq_zero (fun y => (da y).differentiableAt)
    (fun y => (da y).deriv) ξ 0, fun ξ => is_const_of_deriv_eq_zero
      (fun y => (dB y).differentiableAt) (fun y => (dB y).deriv) ξ 0⟩

private lemma harmonic_solves {ε μ c : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (hc : 0 < c)
    (hc₂ : 1 / μ = ε * c ^ 2) {s : V} (hs : ‖s‖ = 1) (k δ : ℝ) {E₀ : V}
    (hE : inner ℝ s E₀ = 0) :
    let E := fun p : Space 3 × ℝ => Real.cos (k * ((∑ i, s i * p.1 i) - c * p.2) + δ) • E₀
    solvesMaxwell univ univ ε μ 0 E (fun p => (1 / μ) • (1 / c) • cross s (E p)) := by
  intro E
  let e := fun ξ => Real.cos (k * ξ + δ) • E₀
  have he : ContDiff ℝ 1 e := by unfold e; fun_prop
  have hreg : ContDiff ℝ 1 E := by
    obtain ⟨L, hL⟩ := phase_linear s
    unfold E
    simp_rw [← hL]
    fun_prop
  refine ⟨hε, hμ, le_rfl, isOpen_univ, isOpen_univ, ordConnected_univ, hreg.contDiffOn,
    ContDiff.contDiffOn (by fun_prop), ?_⟩
  intro x _ t _
  let ξ := (∑ i, s i * x i) - c * t
  let v := deriv e ξ
  have de : HasDerivAt e v ξ := (he.differentiable one_ne_zero ξ).hasDerivAt
  have hv : inner ℝ s v = 0 := by
    have h := (innerSL ℝ s).hasFDerivAt.comp_hasDerivAt ξ de
    have hzero : (fun z => inner ℝ s (e z)) = fun _ => (0 : ℝ) := by
      funext z
      simp [e, real_inner_smul_right, hE]
    exact h.unique (show HasDerivAt (fun z => inner ℝ s (e z)) 0 ξ by
      rw [hzero]; exact hasDerivAt_const _ _)
  have dH := (((cross s).hasFDerivAt.comp_hasDerivAt ξ de).const_smul (1 / c)).const_smul (1 / μ)
  obtain ⟨dE, rE⟩ := spatial s (c * t) x de
  obtain ⟨dB, rB⟩ := spatial s (c * t) x dH
  have tE := temporal (∑ i, s i * x i) c t de
  have tH := temporal (∑ i, s i * x i) c t dH
  refine ⟨dE.trans hv, dB.trans ?_, rE.trans ?_, rB.trans ?_⟩
  · rw [real_inner_smul_right, real_inner_smul_right,
      show inner ℝ s (cross s v) = 0 from Space.inner_self_cross s v, mul_zero, mul_zero]
  · refine Eq.trans ?_ (congrArg (fun z : V => (-μ) • z) tH.symm)
    rw [smul_smul, smul_smul, smul_smul,
      show -μ * -c * (1 / μ) * (1 / c) = 1 by field_simp, one_smul]
  · rw [tE, zero_smul, zero_add, map_smul, map_smul, triple, real_inner_comm s v, hv,
      zero_smul, real_inner_self_eq_norm_sq, hs, one_pow, one_smul, zero_sub, smul_neg,
      smul_neg, smul_smul, smul_smul, ← neg_smul, hc₂]
    congr 1
    field_simp

end VacuumPlaneWave

open VacuumPlaneWave

/-! ## C. Plane-wave fields and energy transport -/

/-- **Transversality, field magnitudes and energy flux of a vacuum plane wave.**
Let `ε₀, μ₀ > 0`, `c = 1/√(ε₀μ₀)` and `s ∈ ℝ³` a unit vector. For field values `E, B ∈ ℝ³`,
write the energy density `u = (ε₀/2)|E|² + (1/(2μ₀))|B|²` and the Poynting vector
`S = (1/μ₀) E × B`. Fields `E, B : ℝ³ × ℝ → ℝ³` solve the source-free vacuum Maxwell equations
`∇·E = ∇·B = 0`, `∇×E = -∂ₜB` and `∇×B = ε₀μ₀ ∂ₜE` when `E` and `H = B/μ₀` satisfy
`solvesMaxwell` with permittivity `ε₀`, permeability `μ₀` and conductivity `0` on all of space
and time; this includes that both fields are continuously differentiable. The shared identities
for field values `E, B` are `s·E = s·B = 0`, `|B| = |E|/c`, `E·B = 0`, equality of the electric
and magnetic energy densities `(ε₀/2)|E|²` and `(1/(2μ₀))|B|²`, `u = ε₀|E|²` and `S = c u s`.

1. Let `e, b : ℝ → ℝ³` be continuously differentiable with `e(ξ), b(ξ) → 0` as `ξ → +∞`. If
   `E(x, t) = e(s·x - ct)` and `B(x, t) = b(s·x - ct)` solve the vacuum Maxwell equations, then
   `B = (1/c) s × E` and the shared identities hold at every `x` and `t`.
2. For such profiles without the decay condition, `a = s·e` is a constant scalar and
   `B_c = b - (1/c) s × e` is a constant vector. The magnetic-field relation and the shared
   identities hold for `E - a s` and `B - B_c` at every `x` and `t`. Adding uniform fields
   `E_c, B_c` to a harmonic wave of part 3 increases its mean energy density, at every `x`
   and over every interval `[t₀, t₀ + T]`, by `(ε₀/2)|E_c|² + (1/(2μ₀))|B_c|²`.
3. Let `k > 0`, `δ ∈ ℝ` and `E₀ ∈ ℝ³` with `s·E₀ = 0`, and put `E = E₀ cos(k(s·x - ct) + δ)` and
   define `B = (1/c) s × E`. These fields solve the vacuum Maxwell equations, satisfy the shared
   identities at every `x` and `t`, and are periodic in `t` with period `T = 2π/(kc)`. At every `x`,
   their means over any time interval `[t₀, t₀ + T]` are `⟨u⟩ = (1/2)ε₀|E₀|²` and
   `⟨S⟩ = (1/2)cε₀|E₀|² s`. For `E₀ = 0` both fields vanish, and for `k = 0` they are constant.

Here `s·x` is the coordinate sum `∑ᵢ sᵢ xᵢ`, and a mean over `[t₀, t₀ + T]` is `1/T` times
the integral over that interval.

Source: J. C. Maxwell, *A dynamical theory of the electromagnetic field*, Phil. Trans. R. Soc.
Lond. 155 (1865), 459–512, doi:10.1098/rstl.1865.0008, Part VI, paragraphs (92), (95) and
(100): a plane wave depends on `lx + my + nz - Vt`, its magnetization lies in the plane of the
wave, and only transverse disturbances propagate. D. Tong, *Lectures on Electromagnetism*,
University of Cambridge, https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf, §4.3.1–4.3.2:
Gauss's laws make the longitudinal components constant, and the notes set these constants to
zero; a harmonic wave solves Maxwell's equations when `k·E₀ = k·B₀ = 0` and `B₀ = k̂ × E₀/c`,
with period `2π/ω`. Tong, §4.4: the energy density, the Poynting vector and, for a harmonic
wave, the period means `ε₀E₀²/2` and `c ū k̂`. The sources do not prove part 1 in this form:
for general profiles they show transversality up to the constant fields they set to zero, and
they derive the other identities only for harmonic waves. They also do not prove the constancy
of `B_c` or the identities for `E - a s` and `B - B_c` in part 2, the effect of uniform fields
on the mean energy density, or the cases `E₀ = 0` and `k = 0`. -/
public theorem vacuumPlaneWave (ε₀ μ₀ : ℝ) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀)
    (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    let c : ℝ := 1 / Real.sqrt (ε₀ * μ₀)
    let phase : Space 3 × ℝ → ℝ := fun p => (∑ i, s i * p.1 i) - c * p.2
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun E B => fieldEnergyDensity ε₀ ‖E‖ + fieldEnergyDensity (1 / μ₀) ‖B‖
    let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun E B => (1 / μ₀) • (E ⨯ₑ₃ B)
    let SolvesVacuum :
        (Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) → (Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) →
          Prop :=
      fun E B => MaxwellHomogeneousLinearMedium.solvesMaxwell univ univ ε₀ μ₀ 0 E
        (fun p => (1 / μ₀) • B p)
    let Identities : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop :=
      fun E B => inner ℝ s E = 0 ∧ inner ℝ s B = 0 ∧ ‖B‖ = ‖E‖ / c ∧ inner ℝ E B = 0 ∧
        fieldEnergyDensity ε₀ ‖E‖ = fieldEnergyDensity (1 / μ₀) ‖B‖ ∧
        u E B = ε₀ * ‖E‖ ^ 2 ∧ S E B = (c * u E B) • s
    let harmonicE : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → Space 3 × ℝ →
        EuclideanSpace ℝ (Fin 3) :=
      fun k δ E₀ p => Real.cos (k * phase p + δ) • E₀
    let harmonicB : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → Space 3 × ℝ →
        EuclideanSpace ℝ (Fin 3) :=
      fun k δ E₀ p => (1 / c) • (s ⨯ₑ₃ harmonicE k δ E₀ p)
    let period : ℝ → ℝ := fun k => 2 * Real.pi / (k * c)
    (∀ e b : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 e → ContDiff ℝ 1 b →
        Tendsto e atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
        SolvesVacuum (fun p => e (phase p)) (fun p => b (phase p)) →
        ∀ x t, b (phase (x, t)) = (1 / c) • (s ⨯ₑ₃ e (phase (x, t))) ∧
          Identities (e (phase (x, t))) (b (phase (x, t)))) ∧
    (∀ e b : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 e → ContDiff ℝ 1 b →
        SolvesVacuum (fun p => e (phase p)) (fun p => b (phase p)) →
        ∃ (a : ℝ) (Bc : EuclideanSpace ℝ (Fin 3)),
          (∀ ξ, inner ℝ s (e ξ) = a) ∧ (∀ ξ, b ξ - (1 / c) • (s ⨯ₑ₃ e ξ) = Bc) ∧
          ∀ x t,
            let E := e (phase (x, t)) - a • s
            let B := b (phase (x, t)) - Bc
            B = (1 / c) • (s ⨯ₑ₃ E) ∧ Identities E B) ∧
    (∀ k : ℝ, 0 < k → ∀ (δ : ℝ) (E₀ Ec Bc : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 →
        ∀ (x : Space 3) (t₀ : ℝ),
          1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t) + Ec) (harmonicB k δ E₀ (x, t) + Bc)) =
            1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) + u Ec Bc) ∧
    (∀ k : ℝ, 0 < k → ∀ (δ : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 →
        SolvesVacuum (harmonicE k δ E₀) (harmonicB k δ E₀) ∧
        (∀ x t, Identities (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) ∧
        (∀ x, Function.Periodic (fun t => harmonicE k δ E₀ (x, t)) (period k) ∧
          Function.Periodic (fun t => harmonicB k δ E₀ (x, t)) (period k)) ∧
        (∀ (x : Space 3) (t₀ : ℝ),
          1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) = ε₀ / 2 * ‖E₀‖ ^ 2 ∧
          (1 / period k) • (∫ t in t₀..t₀ + period k,
              S (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) =
            (c * ε₀ / 2 * ‖E₀‖ ^ 2) • s) ∧
        (E₀ = 0 → ∀ x t, harmonicE k δ E₀ (x, t) = 0 ∧ harmonicB k δ E₀ (x, t) = 0)) ∧
    (∀ (δ : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 → ∀ x t x' t',
        harmonicE 0 δ E₀ (x, t) = harmonicE 0 δ E₀ (x', t') ∧
          harmonicB 0 δ E₀ (x, t) = harmonicB 0 δ E₀ (x', t')) := by
  intro c phase u S SolvesVacuum Identities harmonicE harmonicB period
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : 1 / μ₀ = ε₀ * c ^ 2 := by
    unfold c
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ ε₀ * μ₀)]
    field_simp
  -- All three cases use the same pointwise algebra once the two field relations hold.
  have ids (E B : EuclideanSpace ℝ (Fin 3)) (hE : inner ℝ s E = 0)
      (hB : B = (1 / c) • cross s E) : Identities E B := by
    have hnorm : ‖B‖ = ‖E‖ / c := by
      rw [hB, norm_smul, Real.norm_of_nonneg (by positivity), norm_cross hs hE]
      ring
    have heq : fieldEnergyDensity ε₀ ‖E‖ = fieldEnergyDensity (1 / μ₀) ‖B‖ := by
      rw [hnorm, hc₂]
      unfold fieldEnergyDensity
      field_simp
    have hu : u E B = ε₀ * ‖E‖ ^ 2 := by
      unfold u
      rw [← heq, fieldEnergyDensity]
      ring
    refine ⟨hE, ?_, hnorm, ?_, heq, hu, ?_⟩
    · rw [hB, real_inner_smul_right]
      exact mul_eq_zero_of_right _ (Space.inner_self_cross s E)
    · rw [hB, real_inner_smul_right]
      exact mul_eq_zero_of_right _ (Space.inner_cross_self E s)
    · change (1 / μ₀) • cross E B = _
      rw [hu, hB, map_smul, triple, real_inner_self_eq_norm_sq, real_inner_comm s E, hE, hc₂]
      simp [smul_smul]
      field_simp
  have hi (k δ : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) (hE : inner ℝ s E₀ = 0)
      (p : Space 3 × ℝ) : Identities (harmonicE k δ E₀ p) (harmonicB k δ E₀ p) :=
    ids _ _ (by simp [harmonicE, real_inner_smul_right, hE]) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e b he hb he₀ hb₀ hm x t
    obtain ⟨a, Bc, ha, hB⟩ := profile_constants hc s he hb hm
    have ha₀ : a = 0 := by
      have h := ((innerSL ℝ s).continuous.tendsto 0).comp he₀
      simp only [Function.comp_def, innerSL_apply_apply, ha, inner_zero_right] at h
      exact tendsto_nhds_unique tendsto_const_nhds h
    have hBc : Bc = 0 := by
      have h := hb₀.sub ((((cross s).continuous.tendsto 0).comp he₀).const_smul (1 / c))
      simp only [Function.comp_def, hB, map_zero, smul_zero] at h
      simpa using tendsto_nhds_unique tendsto_const_nhds h
    have rel := eq_of_sub_eq_zero ((hB (phase (x, t))).trans hBc)
    exact ⟨rel, ids _ _ ((ha _).trans ha₀) rel⟩
  · intro e b he hb hm
    obtain ⟨a, Bc, ha, hB⟩ := profile_constants hc s he hb hm
    refine ⟨a, Bc, ha, hB, fun x t => ?_⟩
    let ξ := phase (x, t)
    have hss : cross s s = 0 := congrArg (WithLp.toLp 2) (cross_self s.ofLp)
    have rel : b ξ - Bc = (1 / c) • cross s (e ξ - a • s) := by
      simp [← hB ξ, map_sub, hss]
    refine ⟨rel, ids _ _ ?_ rel⟩
    rw [inner_sub_right, ha, real_inner_smul_right, real_inner_self_eq_norm_sq, hs]
    ring
  · intro k hk δ E₀ Ec Bc _ x t₀
    -- The mixed terms are a constant times the cosine, irrespective of transversality.
    let f := fun t => Real.cos (k * phase (x, t) + δ)
    let B₀ := (1 / c) • cross s E₀
    have hb (t : ℝ) : harmonicB k δ E₀ (x, t) = f t • B₀ := by
      change (1 / c) • cross s (f t • E₀) = _
      rw [map_smul, smul_comm]
    have hf : Continuous f := by unfold f phase; fun_prop
    have hzero : (∫ t in t₀..t₀ + period k, f t) = 0 :=
      (moments k c (∑ i, s i * x i) δ t₀ hk hc).2.1
    have hT : 0 < period k := by unfold period; positivity
    let g := fun t => u (f t • E₀) (f t • B₀)
    let d := ε₀ * inner ℝ E₀ Ec + (1 / μ₀) * inner ℝ B₀ Bc
    have hsum (t : ℝ) : u (f t • E₀ + Ec) (f t • B₀ + Bc) = g t + d * f t + u Ec Bc := by
      simp only [g, d, u, fieldEnergyDensity, norm_add_sq_real, real_inner_smul_left]
      ring
    simp_rw [hb]
    change 1 / period k * (∫ t in t₀..t₀ + period k, u (f t • E₀ + Ec) (f t • B₀ + Bc)) =
      1 / period k * (∫ t in t₀..t₀ + period k, g t) + u Ec Bc
    have hg : Continuous g := by unfold g u fieldEnergyDensity; fun_prop
    have hd : Continuous fun t => d * f t := continuous_const.mul hf
    have hgd : Continuous fun t => g t + d * f t := hg.add hd
    simp_rw [hsum]
    rw [intervalIntegral.integral_add (hgd.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hzero, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  · intro k hk δ E₀ hE
    refine ⟨harmonic_solves hε₀ hμ₀ hc hc₂ hs k δ hE, fun x t => hi k δ E₀ hE (x, t),
      fun x => ?_, fun x t₀ => ?_, ?_⟩
    · have hf := (moments k c (∑ i, s i * x i) δ 0 hk hc).1
      exact ⟨fun t => congrArg (fun z : ℝ => z • E₀) (hf t), fun t =>
        congrArg (fun z : ℝ => (1 / c) • cross s (z • E₀)) (hf t)⟩
    · let f := fun t => Real.cos (k * phase (x, t) + δ)
      have hsq : (∫ t in t₀..t₀ + period k, f t ^ 2) = period k / 2 :=
        (moments k c (∑ i, s i * x i) δ t₀ hk hc).2.2
      have hT : 0 < period k := by unfold period; positivity
      have hu (t : ℝ) : u (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t)) =
          (ε₀ * ‖E₀‖ ^ 2) * f t ^ 2 := by
        rw [(hi k δ E₀ hE (x, t)).2.2.2.2.2.1]
        change ε₀ * ‖f t • E₀‖ ^ 2 = _
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      have hS (t : ℝ) := (hi k δ E₀ hE (x, t)).2.2.2.2.2.2
      simp_rw [hS, hu]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul c,
        intervalIntegral.integral_const_mul, hsq, smul_smul]
      constructor
      · field_simp
      · congr 1
        field_simp
    · rintro rfl x t
      change harmonicE k δ 0 (x, t) = 0 ∧ (1 / c) • cross s (harmonicE k δ 0 (x, t)) = 0
      simp [harmonicE]
  · intro δ E₀ _ x t x' t'
    simp [harmonicB, harmonicE]

end WantedExt.Physics
