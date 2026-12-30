/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-similar spreading of a viscous Keplerian disk

The radial flux determines both the evolution equation and the change in flow direction.
The mass and angular momentum are two moments of the same exponential profile.
-/

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted

noncomputable section

/-- Power-law viscosity $\nu(R) = \nu_1(R/R_1)^\gamma$ of the spreading disk. -/
@[expose] public def lbpViscosity (ν₁ R₁ γ R : ℝ) : ℝ := ν₁ * (R / R₁) ^ γ

/-- Viscous time $t_\nu = R_1^2/(3(2 - \gamma)^2\nu_1)$ in the similarity solution. -/
@[expose] public def lbpViscousTime (ν₁ R₁ γ : ℝ) : ℝ := R₁ ^ 2 / (3 * (2 - γ) ^ 2 * ν₁)

/-- Self-similar surface density. With $r = R/R_1$ and $T = 1 + t/t_\nu$,
$\Sigma = \frac{C}{3\pi\nu_1 r^\gamma}\,T^{-(5/2 - \gamma)/(2 - \gamma)}\exp(-r^{2-\gamma}/T)$. -/
@[expose] public def lbpSigma (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  C / (3 * Real.pi * ν₁ * (R / R₁) ^ γ) *
    (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-((5 / 2 - γ) / (2 - γ))) *
    Real.exp (-((R / R₁) ^ (2 - γ) / (1 + t / lbpViscousTime ν₁ R₁ γ)))

/-- Radial velocity $v_R = -\frac{3}{\Sigma R^{1/2}}\,\partial_R(\nu\Sigma R^{1/2})$ of the gas. -/
@[expose] public def lbpRadialVelocity (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  -(3 / (lbpSigma C ν₁ R₁ γ R t * Real.sqrt R)) *
    deriv (fun r => lbpViscosity ν₁ R₁ γ r * lbpSigma C ν₁ R₁ γ r t * Real.sqrt r) R

/-- Transition radius $R_t(t) = R_1\left(\frac{T}{2(2 - \gamma)}\right)^{1/(2-\gamma)}$,
where $T = 1 + t/t_\nu$. -/
@[expose] public def lbpTransitionRadius (ν₁ R₁ γ t : ℝ) : ℝ :=
  R₁ * ((1 + t / lbpViscousTime ν₁ R₁ γ) / (2 * (2 - γ))) ^ (1 / (2 - γ))

-- The radial derivative of the similarity variable y = (R / R₁)^p / T is p y / R.
private lemma similarity_deriv {R R₁ : ℝ} (hR : 0 < R) (hR₁ : 0 < R₁) (p T : ℝ) :
    HasDerivAt (fun r => (r / R₁) ^ p / T) (p * ((R / R₁) ^ p / T) / R) R := by
  have hr := div_pos hR hR₁
  convert (((hasDerivAt_id' R).div_const R₁).rpow_const
    (p := p) (Or.inl hr.ne')).div_const T using 1
  rw [Real.rpow_sub_one hr.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

-- Multiplying the first derivative by √R leaves just a linear factor in y.
private lemma disk_flux {R R₁ ν₁ : ℝ} (hR : 0 < R) (hR₁ : 0 < R₁) (hν : 0 < ν₁)
    (C γ t : ℝ) :
    let T := 1 + t / lbpViscousTime ν₁ R₁ γ
    let p := 2 - γ
    let y := (R / R₁) ^ p / T
    Real.sqrt R * deriv (fun r => lbpViscosity ν₁ R₁ γ r * lbpSigma C ν₁ R₁ γ r t *
      Real.sqrt r) R = C / (3 * Real.pi) * T ^ (-((5 / 2 - γ) / p)) *
        Real.exp (-y) * (1 / 2 - p * y) := by
  intro T p y
  let A := C / (3 * Real.pi) * T ^ (-((5 / 2 - γ) / p))
  have heq : (fun r => lbpViscosity ν₁ R₁ γ r * lbpSigma C ν₁ R₁ γ r t * Real.sqrt r)
      =ᶠ[nhds R] fun r => A * Real.exp (-((r / R₁) ^ p / T)) * Real.sqrt r := by
    filter_upwards [lt_mem_nhds hR] with r hr
    dsimp only [lbpViscosity, lbpSigma, A, T, p]
    have hrγ := Real.rpow_pos_of_pos (div_pos hr hR₁) γ
    field_simp
  have hd := ((similarity_deriv hR hR₁ p T).neg.exp.const_mul A).mul
    ((hasDerivAt_id' R).sqrt hR.ne')
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  change Real.sqrt R * (A * (Real.exp (-y) * -(p * y / R)) * Real.sqrt R +
    A * Real.exp (-y) * (1 / (2 * Real.sqrt R))) = A * Real.exp (-y) * (1 / 2 - p * y)
  have hs := Real.sqrt_pos.2 hR
  field_simp
  rw [Real.sq_sqrt hR.le]
  ring

private lemma flux_deriv {R R₁ : ℝ} (hR : 0 < R) (hR₁ : 0 < R₁) (p T A : ℝ) :
    let y := (R / R₁) ^ p / T
    HasDerivAt (fun r => A * Real.exp (-((r / R₁) ^ p / T)) * (1 / 2 - p * ((r / R₁) ^ p / T)))
      (A * Real.exp (-y) * (p * y / R) * (p * y - p - 1 / 2)) R := by
  intro y
  have hy := similarity_deriv hR hR₁ p T
  convert (hy.neg.exp.const_mul A).mul ((hy.const_mul p).const_sub (1 / 2)) using 1
  simp only [y, Pi.neg_apply]
  ring

private lemma profile_time_deriv {t τ : ℝ} (hT : 0 < 1 + t / τ) (a x B : ℝ) :
    let T := 1 + t / τ
    HasDerivAt (fun s => B * (1 + s / τ) ^ (-a) * Real.exp (-(x / (1 + s / τ))))
      (B * T ^ (-a) * Real.exp (-(x / T)) * (x / T - a) / (τ * T)) t := by
  intro T
  have hd := ((hasDerivAt_id' t).div_const τ).const_add 1
  convert ((hd.rpow_const (p := -a) (Or.inl hT.ne')).const_mul B).mul
    (((hasDerivAt_const t x).div hd hT.ne').neg.exp) using 1
  dsimp only [T]
  rw [Real.rpow_sub_one hT.ne']
  simp only [Pi.neg_apply, Pi.div_apply]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

private lemma disk_equation {R R₁ ν₁ γ t : ℝ} (C : ℝ) (hR : 0 < R) (hR₁ : 0 < R₁)
    (hν : 0 < ν₁) (hγ : γ < 2) (hT : 0 < 1 + t / lbpViscousTime ν₁ R₁ γ) :
    deriv (fun s => lbpSigma C ν₁ R₁ γ R s) t =
      3 / R * deriv (fun r => Real.sqrt r *
        deriv (fun r' => lbpViscosity ν₁ R₁ γ r' * lbpSigma C ν₁ R₁ γ r' t * Real.sqrt r') r)
        R := by
  let T := 1 + t / lbpViscousTime ν₁ R₁ γ
  let p := 2 - γ
  let a := (5 / 2 - γ) / p
  let A := C / (3 * Real.pi) * T ^ (-a)
  let B := C / (3 * Real.pi * ν₁ * (R / R₁) ^ γ)
  let y := (R / R₁) ^ p / T
  have hd := (flux_deriv hR hR₁ p T A).congr_of_eventuallyEq
    (f₁ := fun r => Real.sqrt r * deriv (fun r' => lbpViscosity ν₁ R₁ γ r' *
      lbpSigma C ν₁ R₁ γ r' t * Real.sqrt r') r) (by
        filter_upwards [lt_mem_nhds hR] with r hr using disk_flux hr hR₁ hν C γ t)
  have ht : HasDerivAt (fun s => lbpSigma C ν₁ R₁ γ R s)
      (B * T ^ (-a) * Real.exp (-y) * (y - a) / (lbpViscousTime ν₁ R₁ γ * T)) t :=
    profile_time_deriv hT a ((R / R₁) ^ p) B
  rw [ht.deriv, hd.deriv]
  have hp : 0 < p := by unfold p; linarith
  have hfactor : p * y - p - 1 / 2 = p * (y - a) := by
    unfold a
    field_simp
    unfold p
    ring
  rw [hfactor]
  have hpow : (R / R₁) ^ p = (R / R₁) ^ 2 / (R / R₁) ^ γ := by
    rw [Real.rpow_sub (div_pos hR hR₁) 2 γ, Real.rpow_two]
  have hrγ := Real.rpow_pos_of_pos (div_pos hR hR₁) γ
  unfold A B lbpViscousTime y
  rw [hpow]
  change 0 < T at hT
  change 0 < 2 - γ at hp
  unfold p
  field_simp

-- A radial weight A R^k gives Gamma shape (k - γ + 1) / (2 - γ).
-- Use the integrability theorem as well as the value of the set integral, since
-- the statement asks for convergence of the integrals with finite upper endpoint.
private lemma disk_moment {C ν₁ R₁ γ A k : ℝ} (hC : 0 < C) (hν : 0 < ν₁) (hR₁ : 0 < R₁)
    (hγ : γ < 2) (hA : 0 < A) (hk : -1 < k - γ) (f : ℝ → ℝ)
    (hf : ∀ R > 0, f R = A * R ^ k) :
    ∃ K > 0, ∀ t : ℝ, 0 < 1 + t / lbpViscousTime ν₁ R₁ γ →
      Tendsto (fun X => ∫ R in (0 : ℝ)..X, f R * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds (K * (1 + t / lbpViscousTime ν₁ R₁ γ) ^
          ((k - γ + 1) / (2 - γ) - (5 / 2 - γ) / (2 - γ)))) := by
  let p := 2 - γ
  let q := k - γ
  let a := (5 / 2 - γ) / p
  let s := (q + 1) / p
  let B := A * C * R₁ ^ γ / (3 * Real.pi * ν₁)
  have hp : 0 < p := by unfold p; linarith
  have hs : 0 < s := div_pos (by dsimp [q]; linarith) hp
  have hΓ := Real.Gamma_pos_of_pos hs
  refine ⟨B * (R₁ ^ p) ^ s * (1 / p) * Real.Gamma s, by unfold B; positivity, ?_⟩
  intro t hT
  let T := 1 + t / lbpViscousTime ν₁ R₁ γ
  let b := (R₁ ^ p * T)⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hR₁ _) hT)
  have heq : EqOn (fun R => f R * lbpSigma C ν₁ R₁ γ R t)
      (fun R => B * T ^ (-a) * (R ^ q * Real.exp (-b * R ^ p))) (Ioi 0) := by
    intro R hR
    change 0 < R at hR
    have hy : -((R / R₁) ^ p / T) = -b * R ^ p := by
      rw [Real.div_rpow hR.le hR₁.le]
      simp only [b, div_eq_mul_inv, mul_inv_rev]
      ring
    dsimp only [lbpSigma]
    rw [hf R hR, hy, Real.div_rpow hR.le hR₁.le, Real.rpow_sub hR k γ]
    unfold B T a p
    field_simp
  have hi : IntegrableOn (fun R => B * T ^ (-a) * (R ^ q * Real.exp (-b * R ^ p))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_rpow hk hp hb) _
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
    (hi.congr_fun heq.symm measurableSet_Ioi) (show Tendsto (fun x : ℝ => x) atTop atTop from
      tendsto_id)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hp hk hb, neg_div] at hlim
  have hscale : b ^ (-s) = (R₁ ^ p) ^ s * T ^ s := by
    have h := Real.rpow_pos_of_pos hR₁ p
    rw [Real.rpow_neg hb.le, Real.inv_rpow (mul_pos h hT).le, inv_inv,
      Real.mul_rpow h.le hT.le]
  rw [hscale, Real.rpow_neg hT.le a] at hlim
  rw [Real.rpow_sub hT _ _]
  convert hlim using 2
  dsimp only [T, s, q, a, p]
  ring

private lemma flow_direction {C ν₁ R₁ γ R t : ℝ} (hC : 0 < C) (hν : 0 < ν₁)
    (hR₁ : 0 < R₁) (hγ : γ < 2) (hR : 0 < R) (hT : 0 < 1 + t / lbpViscousTime ν₁ R₁ γ) :
    (R < lbpTransitionRadius ν₁ R₁ γ t → lbpRadialVelocity C ν₁ R₁ γ R t < 0) ∧
    (lbpTransitionRadius ν₁ R₁ γ t < R → 0 < lbpRadialVelocity C ν₁ R₁ γ R t) := by
  let T := 1 + t / lbpViscousTime ν₁ R₁ γ
  let p := 2 - γ
  let z := (T / (2 * p)) ^ (1 / p)
  have hp : 0 < p := by unfold p; linarith
  change 0 < T at hT
  have hz : 0 < z := by unfold z; positivity
  have hzp : z ^ p = T / (2 * p) := by
    unfold z
    rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']
  have hSigma : 0 < lbpSigma C ν₁ R₁ γ R t := by
    unfold lbpSigma
    change 0 < 1 + t / lbpViscousTime ν₁ R₁ γ at hT
    positivity
  have hs := Real.sqrt_pos.mpr hR
  have hneg := neg_lt_zero.mpr (div_pos (by norm_num : (0 : ℝ) < 3) (mul_pos hSigma hs))
  have hflux := disk_flux hR hR₁ hν C γ t
  have hA : 0 < C / (3 * Real.pi) * T ^ (-((5 / 2 - γ) / p)) *
      Real.exp (-((R / R₁) ^ p / T)) := by positivity
  unfold lbpRadialVelocity
  constructor
  · intro h
    have hr : R / R₁ < z := (div_lt_iff₀ hR₁).mpr (by rw [mul_comm]; exact h)
    have hlt := Real.rpow_lt_rpow (div_pos hR hR₁).le hr hp
    rw [hzp, lt_div_iff₀ (by positivity)] at hlt
    apply mul_neg_of_neg_of_pos hneg
    rw [← mul_pos_iff_of_pos_left hs, hflux]
    apply mul_pos hA
    change 0 < 1 / 2 - p * ((R / R₁) ^ p / T)
    field_simp
    linarith only [hlt]
  · intro h
    have hr : z < R / R₁ := (lt_div_iff₀ hR₁).mpr (by rw [mul_comm]; exact h)
    have hlt := Real.rpow_lt_rpow hz.le hr hp
    rw [hzp, div_lt_iff₀ (by positivity)] at hlt
    apply mul_pos_of_neg_of_neg hneg
    apply (mul_lt_mul_iff_right₀ hs).mp
    rw [mul_zero, hflux]
    apply mul_neg_of_pos_of_neg hA
    change 1 / 2 - p * ((R / R₁) ^ p / T) < 0
    field_simp
    linarith only [hlt]

/-- **Lynden-Bell–Pringle self-similar viscous disk spreading theorem.**
For a thin Keplerian disk about mass $M$ ($\Omega = \sqrt{GM/R^3}$, $GM > 0$) with viscosity
$\nu = \nu_1(R/R_1)^\gamma$, $R_1, \nu_1 > 0$, $\gamma < 2$, and every $C > 0$, let
$t_\nu = R_1^2/(3(2 - \gamma)^2\nu_1)$, $T = 1 + t/t_\nu$,
$\Sigma = \frac{C}{3\pi\nu_1 r^\gamma}\,T^{-(5/2 - \gamma)/(2 - \gamma)}\exp(-r^{2-\gamma}/T)$ with
$r = R/R_1$, $v_R = -\frac{3}{\Sigma R^{1/2}}\,\partial_R(\nu\Sigma R^{1/2})$ and
$R_t(t) = R_1\left(\frac{T}{2(2 - \gamma)}\right)^{1/(2-\gamma)}$. Then $\Sigma$ is an exact
solution of
$\partial_t\Sigma = \frac{3}{R}\partial_R\left[R^{1/2}\partial_R(\nu\Sigma R^{1/2})\right]$ for
$t \ge 0$, and:
1. the disk mass $M_d(t) = \int_0^\infty 2\pi R\Sigma\,dR$ equals $M_d(0)\,T^{-1/(2(2-\gamma))}$;
2. the angular momentum $\int_0^\infty 2\pi R^3\Omega\Sigma\,dR$ is independent of $t$;
3. $v_R < 0$ for $R < R_t(t)$ and $v_R > 0$ for $R > R_t(t)$, with $R_t(t) \to \infty$ as
   $t \to \infty$.

Sources:
- D. Lynden-Bell and J. E. Pringle, The evolution of viscous discs and the origin of the nebular
  variables, *Monthly Notices of the Royal Astronomical Society* 168 (1974), no. 3, pp. 603-637,
  [DOI:10.1093/mnras/168.3.603](https://doi.org/10.1093/mnras/168.3.603), credited for the
  self-similar solution with power-law viscosity, as presented in P. J. Armitage, *Astrophysics
  of Planet Formation*, 2nd edition, Cambridge University Press (2020), Section 3.2.2 (Solutions
  to the Disk Evolution Equation), pp. 91-95,
  [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified). -/
public theorem lynden_bell_pringle_viscous_disk_spreading
    (GM C ν₁ R₁ γ : ℝ) (hGM : 0 < GM) (hC : 0 < C) (hν : 0 < ν₁) (hR₁ : 0 < R₁)
    (hγ : γ < 2) :
    (∀ R > 0, ∀ t ≥ 0,
      deriv (fun s => lbpSigma C ν₁ R₁ γ R s) t =
        3 / R * deriv (fun r => Real.sqrt r *
          deriv (fun r' => lbpViscosity ν₁ R₁ γ r' * lbpSigma C ν₁ R₁ γ r' t * Real.sqrt r') r)
          R) ∧
    (∃ Md₀ > 0, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X, 2 * Real.pi * R * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds (Md₀ * (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-(1 / (2 * (2 - γ))))))) ∧
    (∃ J₀ : ℝ, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X,
          2 * Real.pi * R ^ 3 * Real.sqrt (GM / R ^ 3) * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds J₀)) ∧
    (∀ t ≥ 0, ∀ R > 0,
      (R < lbpTransitionRadius ν₁ R₁ γ t → lbpRadialVelocity C ν₁ R₁ γ R t < 0) ∧
      (lbpTransitionRadius ν₁ R₁ γ t < R → 0 < lbpRadialVelocity C ν₁ R₁ γ R t)) ∧
    Tendsto (lbpTransitionRadius ν₁ R₁ γ) atTop atTop := by
  have hp : 0 < 2 - γ := by linarith
  have hτ : 0 < lbpViscousTime ν₁ R₁ γ := by unfold lbpViscousTime; positivity
  have hT (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + t / lbpViscousTime ν₁ R₁ γ := by positivity
  refine ⟨fun R hR t ht => disk_equation C hR hR₁ hν hγ (hT t ht), ?_, ?_,
    fun t ht R hR => flow_direction hC hν hR₁ hγ hR (hT t ht), ?_⟩
  · obtain ⟨M, hM, hm⟩ := disk_moment hC hν hR₁ hγ (A := 2 * Real.pi) (k := 1)
      (by positivity) (by linarith) (fun R => 2 * Real.pi * R) (by simp)
    refine ⟨M, hM, fun t ht => ?_⟩
    have he : (1 - γ + 1) / (2 - γ) - (5 / 2 - γ) / (2 - γ) = -(1 / (2 * (2 - γ))) := by
      field_simp
      ring
    rw [← he]
    exact hm t (hT t ht)
  · have hw (R : ℝ) (hR : 0 < R) : 2 * Real.pi * R ^ 3 * Real.sqrt (GM / R ^ 3) =
        2 * Real.pi * Real.sqrt GM * R ^ (3 / 2 : ℝ) := by
      have hs : Real.sqrt (R ^ 3) = R ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hR.le]
        norm_num
      rw [Real.sqrt_div hGM.le, ← hs]
      have hR3 : 0 < R ^ 3 := by positivity
      field_simp
      rw [Real.sq_sqrt hR3.le]
    obtain ⟨J, _, hj⟩ := disk_moment hC hν hR₁ hγ (A := 2 * Real.pi * Real.sqrt GM)
      (k := 3 / 2) (by positivity) (by linarith)
      (fun R => 2 * Real.pi * R ^ 3 * Real.sqrt (GM / R ^ 3)) hw
    refine ⟨J, fun t ht => ?_⟩
    have he : (3 / 2 - γ + 1) / (2 - γ) - (5 / 2 - γ) / (2 - γ) = 0 := by ring
    simpa only [he, Real.rpow_zero, mul_one] using hj t (hT t ht)
  · have ht : Tendsto (fun t => 1 + t / lbpViscousTime ν₁ R₁ γ) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hτ)
    exact Tendsto.const_mul_atTop hR₁ ((tendsto_rpow_atTop (one_div_pos.mpr hp)).comp
      (ht.atTop_div_const (mul_pos two_pos hp)))

end

end WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted
