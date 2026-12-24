/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.DenselyOrdered

/-!
# One-group criticality of a bare slab reactor

A bare slab carries a steady one-group neutron flux exactly when its material buckling equals its
geometric buckling, and the flux is then a positive multiple of the fundamental cosine mode.

## i. Overview

In steady one-group diffusion, the neutron flux $\phi$ of a homogeneous slab
$-a/2 \le x \le a/2$ satisfies $D\phi'' - \Sigma_a \phi + k_\infty \Sigma_a \phi = 0$, where $D$
is the diffusion coefficient, $\Sigma_a$ the macroscopic absorption cross-section and $k_\infty$
the infinite-medium multiplication factor. With the diffusion area $L^2 = D/\Sigma_a$, the
equation reads $\phi'' = -B_m^2 \phi$, where $B_m^2 = (k_\infty - 1)/L^2$ is the material buckling.
A flux, nonnegative, not identically zero and zero at both faces, exists exactly when
$B_m^2 = (\pi/a)^2$, the geometric buckling of the slab; it is then $A\cos(\pi x/a)$ for some
$A > 0$, and every $A > 0$ gives one.

The proof writes every solution on the open slab in a fundamental pair normalized at the centre.
It adapts the Wronskian argument of the private lemma `eq_of_fundamental` in
`MathlibExt.Analysis.ODE.DirichletEigenvalues` to a solution that is only continuous at the faces.
The boundary conditions leave no solution unless $B_m^2 > 0$, and then only the even part
$A\cos(B_m x)$ with $\cos(B_m a/2) = 0$ or the odd part $C\sin(B_m x)$ with $\sin(B_m a/2) = 0$,
where $B_m > 0$ and $A$ and $C$ are constants. Nonnegativity on the symmetric slab rules out the
odd part, and leaves only the fundamental mode $B_m = \pi/a$ of the even part.

## ii. Key results

- `WantedExt.Physics.bareSlab_criticality`: a flux exists if and only if
  $k_\infty = 1 + L^2 (\pi/a)^2$; every flux is $A\cos(\pi x/a)$ with $A > 0$; and at
  criticality every $A > 0$ gives a flux.

## iii. Table of contents

- A. Solutions on the open slab
- B. Fluxes of the bare slab
- C. Criticality

## iv. References

- M. Ragheb, *One Group Reactor Theory*, lecture notes for NPRE 402 / ME 405 Nuclear Power
  Engineering, University of Illinois (2019), Sections 2, 4, 5 and 7,
  https://mragheb.com/NPRE%20402%20ME%20405%20Nuclear%20Power%20Engineering/One%20Group%20Reactor%20Theory.pdf.
-/

@[expose] public section

open Set Real

namespace WantedExt.Physics

/-! ## A. Solutions on the open slab -/

-- Let `c` and `s` solve `u'' = -μ u` on `ℝ`, with `c 0 = 1`, `c' 0 = 0`, `s 0 = 0`, `s' 0 = 1` and
-- Wronskian `c s' - c' s = 1`. A solution `y` of `y'' = -μ y` on the open slab that is continuous
-- on the closed slab equals `y 0 * c + y' 0 * s` there.
private lemma eq_of_fundamental {a μ : ℝ} (ha : 0 < a) {y c c' s s' : ℝ → ℝ}
    (hyc : ContinuousOn y (Icc (-a / 2) (a / 2)))
    (hy : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt y (deriv y x) x)
    (hy' : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt (deriv y) (-(μ * y x)) x)
    (hc : ∀ x, HasDerivAt c (c' x) x) (hc' : ∀ x, HasDerivAt c' (-(μ * c x)) x)
    (hs : ∀ x, HasDerivAt s (s' x) x) (hs' : ∀ x, HasDerivAt s' (-(μ * s x)) x)
    (hc0 : c 0 = 1) (hc'0 : c' 0 = 0) (hs0 : s 0 = 0) (hs'0 : s' 0 = 1)
    (hW : ∀ x, c x * s' x - c' x * s x = 1) :
    ∀ x ∈ Icc (-a / 2) (a / 2), y x = y 0 * c x + deriv y 0 * s x := by
  have h0 : (0 : ℝ) ∈ Ioo (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
  have hopen : EqOn y (fun x => y 0 * c x + deriv y 0 * s x) (Ioo (-a / 2) (a / 2)) := by
    intro x hx
    -- the Wronskian of `y` with a solution `u` of `u'' = -μ u` is constant on the open slab
    have key : ∀ u u' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) →
        (∀ t, HasDerivAt u' (-(μ * u t)) t) →
        y x * u' x - deriv y x * u x = y 0 * u' 0 - deriv y 0 * u 0 := by
      intro u u' hu hu'
      have hd : ∀ t ∈ Ioo (-a / 2) (a / 2),
          HasDerivAt (fun t => y t * u' t - deriv y t * u t) 0 t := fun t ht =>
        (((hy t ht).mul (hu' t)).sub ((hy' t ht).mul (hu t))).congr_deriv (by ring)
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) hx h0
    have e₁ := key s s' hs hs'
    have e₂ := key c c' hc hc'
    simp only [hc0, hc'0, hs0, hs'0, mul_one, mul_zero, sub_zero, zero_sub] at e₁ e₂
    linear_combination c x * e₁ - s x * e₂ - y x * hW x
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun x => (hs x).continuousAt
  refine hopen.of_subset_closure hyc
    ((continuous_const.mul hcc).add (continuous_const.mul hsc)).continuousOn
    Ioo_subset_Icc_self ?_
  rw [closure_Ioo (by linarith : -a / 2 < a / 2).ne]

-- If a solution `p c + q s` vanishes at both faces, with `c` even and `s` odd, then each part
-- vanishes at the faces.
private lemma parts_eq_zero {p q cₕ sₕ cₙ sₙ : ℝ} (hcn : cₙ = cₕ) (hsn : sₙ = -sₕ)
    (hr : 0 = p * cₕ + q * sₕ) (hl : 0 = p * cₙ + q * sₙ) : p * cₕ = 0 ∧ q * sₕ = 0 := by
  subst hcn hsn
  constructor <;> linarith

/-! ## B. Fluxes of the bare slab -/

-- A flux of `y'' = -μ y` on the slab `[-a / 2, a / 2]`, nonnegative, not identically zero and
-- zero at both faces, forces `μ = (π / a) ^ 2` and is a positive multiple of `cos (π x / a)`.
private lemma eq_cos_of_flux {a μ : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Icc (-a / 2) (a / 2)))
    (hd : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt φ (deriv φ x) x)
    (hd2 : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt (deriv φ) (-(μ * φ x)) x)
    (hl : φ (-a / 2) = 0) (hr : φ (a / 2) = 0) (hnn : ∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x)
    (hne : ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0) :
    μ = (π / a) ^ 2 ∧ ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a) := by
  have hra : a / 2 ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, le_rfl⟩
  have hla : -a / 2 ∈ Icc (-a / 2) (a / 2) := ⟨le_rfl, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
  -- a solution whose two parts vanish is identically zero, against `hne`
  have hzero : ∀ c s : ℝ → ℝ, (∀ x ∈ Icc (-a / 2) (a / 2), φ x = φ 0 * c x + deriv φ 0 * s x) →
      φ 0 = 0 → deriv φ 0 = 0 → False := fun c s hrep hp hq => by
    obtain ⟨x, hx, hφx⟩ := hne
    exact hφx (by rw [hrep x hx, hp, hq]; ring)
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · -- `μ < 0`: the fundamental pair `cosh (k x)`, `sinh (k x) / k` with `k = √(-μ)`
    exfalso
    obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = -μ :=
      ⟨√(-μ), Real.sqrt_pos.2 (neg_pos.2 hμ), Real.sq_sqrt (neg_nonneg.2 hμ.le)⟩
    have hk0 : k ≠ 0 := hk.ne'
    have hrep := eq_of_fundamental ha hc hd hd2
      (c := fun x => Real.cosh (k * x)) (c' := fun x => k * Real.sinh (k * x))
      (s := fun x => Real.sinh (k * x) / k) (s' := fun x => Real.cosh (k * x))
      (fun x => (hasDerivAt_const_mul (x := x) k).cosh.congr_deriv (by ring))
      (fun x => ((hasDerivAt_const_mul (x := x) k).sinh.const_mul k).congr_deriv
        (by linear_combination Real.cosh (k * x) * hk2))
      (fun x => ((hasDerivAt_const_mul (x := x) k).sinh.div_const k).congr_deriv
        (by field_simp))
      (fun x => (hasDerivAt_const_mul (x := x) k).cosh.congr_deriv
        (by field_simp; linear_combination Real.sinh (k * x) * hk2))
      (by simp) (by simp) (by simp) (by simp)
      (fun x => by field_simp; linear_combination Real.cosh_sq_sub_sinh_sq (k * x))
    obtain ⟨hp, hq⟩ := parts_eq_zero
      (by rw [show k * (-a / 2) = -(k * (a / 2)) by ring, Real.cosh_neg])
      (by rw [show k * (-a / 2) = -(k * (a / 2)) by ring, Real.sinh_neg, neg_div])
      (hr ▸ hrep _ hra) (hl ▸ hrep _ hla)
    have hka : 0 < k * (a / 2) := by positivity
    exact hzero _ _ hrep
      ((mul_eq_zero.1 hp).resolve_right (Real.cosh_pos _).ne')
      ((mul_eq_zero.1 hq).resolve_right (div_pos (Real.sinh_pos_iff.2 hka) hk).ne')
  · -- `μ = 0`: the fundamental pair `1`, `x`
    exfalso
    have hrep := eq_of_fundamental ha hc hd hd2
      (c := fun _ => 1) (c' := fun _ => 0) (s := fun x => x) (s' := fun _ => 1)
      (fun x => (hasDerivAt_const x 1).congr_deriv (by ring))
      (fun x => (hasDerivAt_const x 0).congr_deriv (by ring))
      (fun x => hasDerivAt_id' x)
      (fun x => (hasDerivAt_const x 1).congr_deriv (by ring))
      rfl rfl rfl rfl (fun x => by ring)
    obtain ⟨hp, hq⟩ := parts_eq_zero rfl (by ring) (hr ▸ hrep _ hra) (hl ▸ hrep _ hla)
    exact hzero _ _ hrep (by simpa using hp)
      ((mul_eq_zero.1 hq).resolve_right (by positivity))
  · -- `μ > 0`: the fundamental pair `cos (k x)`, `sin (k x) / k` with `k = √μ`
    obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = μ :=
      ⟨√μ, Real.sqrt_pos.2 hμ, Real.sq_sqrt hμ.le⟩
    have hk0 : k ≠ 0 := hk.ne'
    have hrep := eq_of_fundamental ha hc hd hd2
      (c := fun x => Real.cos (k * x)) (c' := fun x => -(k * Real.sin (k * x)))
      (s := fun x => Real.sin (k * x) / k) (s' := fun x => Real.cos (k * x))
      (fun x => (hasDerivAt_const_mul (x := x) k).cos.congr_deriv (by ring))
      (fun x => ((hasDerivAt_const_mul (x := x) k).sin.const_mul k).neg.congr_deriv
        (by linear_combination -Real.cos (k * x) * hk2))
      (fun x => ((hasDerivAt_const_mul (x := x) k).sin.div_const k).congr_deriv
        (by field_simp))
      (fun x => (hasDerivAt_const_mul (x := x) k).cos.congr_deriv
        (by field_simp; linear_combination -Real.sin (k * x) * hk2))
      (by simp) (by simp) (by simp) (by simp)
      (fun x => by field_simp; linear_combination Real.sin_sq_add_cos_sq (k * x))
    obtain ⟨hp, hq⟩ := parts_eq_zero
      (by rw [show k * (-a / 2) = -(k * (a / 2)) by ring, Real.cos_neg])
      (by rw [show k * (-a / 2) = -(k * (a / 2)) by ring, Real.sin_neg, neg_div])
      (hr ▸ hrep _ hra) (hl ▸ hrep _ hla)
    -- nonnegativity on the symmetric slab rules out the odd part alone
    have hp0 : φ 0 ≠ 0 := by
      intro hp0
      refine hzero _ _ hrep hp0 ?_
      obtain ⟨x, hx, hφx⟩ := hne
      have hmx : -x ∈ Icc (-a / 2) (a / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hrep x hx
      have h2 := hrep (-x) hmx
      rw [hp0, zero_mul, zero_add] at h1 h2
      rw [show k * -x = -(k * x) by ring, Real.sin_neg, neg_div, mul_neg, ← h1] at h2
      exact absurd (le_antisymm (by linarith [hnn (-x) hmx]) (hnn x hx)) hφx
    have hcos : Real.cos (k * (a / 2)) = 0 := (mul_eq_zero.1 hp).resolve_left hp0
    have hsin : Real.sin (k * (a / 2)) ≠ 0 := fun h => by
      simpa [hcos, h] using Real.sin_sq_add_cos_sq (k * (a / 2))
    have hq0 : deriv φ 0 = 0 := (mul_eq_zero.1 hq).resolve_right (div_ne_zero hsin hk0)
    have hpos : 0 < φ 0 := lt_of_le_of_ne (hnn 0 h0) (Ne.symm hp0)
    have hrep' : ∀ x ∈ Icc (-a / 2) (a / 2), φ x = φ 0 * Real.cos (k * x) := fun x hx => by
      rw [hrep x hx, hq0, zero_mul, add_zero]
    -- `k a / 2` is an odd multiple of `π / 2`, and nonnegativity leaves only `k a = π`
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 hcos
    have hm0 : 0 ≤ m := by
      have : (0 : ℝ) < 2 * m + 1 := by
        by_contra! h
        nlinarith [Real.pi_pos, mul_pos hk ha]
      have : (-1 : ℝ) < m := by linarith
      have : (-1 : ℤ) < m := by exact_mod_cast this
      omega
    have hm1 : m = 0 := by
      by_contra hm1
      have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
      have hx₁ : π / k ∈ Icc (-a / 2) (a / 2) := by
        have hπk : 0 < π / k := div_pos Real.pi_pos hk
        refine ⟨by linarith, ?_⟩
        rw [div_le_iff₀ hk]
        nlinarith [Real.pi_pos]
      have h := hnn _ hx₁
      rw [hrep' _ hx₁, mul_div_cancel₀ _ hk0, Real.cos_pi] at h
      linarith
    have hk' : k = π / a := by
      rw [hm1] at hm
      field_simp
      push_cast at hm
      linarith
    refine ⟨by rw [← hk2, hk'], φ 0, hpos, fun x hx => ?_⟩
    rw [hrep' x hx, hk', div_mul_eq_mul_div]

/-! ## C. Criticality -/

-- At `k∞ = 1 + (D / Σₐ) (π / a) ^ 2`, every positive multiple of `cos (π x / a)` is a flux.
private lemma flux_cos {a D sa kinf A : ℝ} (ha : 0 < a) (hsa : 0 < sa)
    (hk : kinf = 1 + D / sa * (π / a) ^ 2) (hA : 0 < A) :
    ContinuousOn (fun x => A * cos (π * x / a)) (Icc (-a / 2) (a / 2)) ∧
      ContDiffOn ℝ 2 (fun x => A * cos (π * x / a)) (Ioo (-a / 2) (a / 2)) ∧
      (∀ x ∈ Ioo (-a / 2) (a / 2), D * deriv (deriv fun x => A * cos (π * x / a)) x -
        sa * (A * cos (π * x / a)) + kinf * sa * (A * cos (π * x / a)) = 0) ∧
      A * cos (π * (-a / 2) / a) = 0 ∧ A * cos (π * (a / 2) / a) = 0 ∧
      (∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ A * cos (π * x / a)) ∧
      ∃ x ∈ Icc (-a / 2) (a / 2), A * cos (π * x / a) ≠ 0 := by
  have ha0 : a ≠ 0 := ha.ne'
  have hd : ∀ x, HasDerivAt (fun x => A * cos (π * x / a)) (-(A * (π / a)) * sin (π * x / a))
      x := fun x =>
    ((((hasDerivAt_id' x).const_mul π).div_const a).cos.const_mul A).congr_deriv (by ring)
  have hd' : deriv (fun x => A * cos (π * x / a)) =
      fun x => -(A * (π / a)) * sin (π * x / a) := funext fun x => (hd x).deriv
  have hdd : ∀ x, deriv (deriv fun x => A * cos (π * x / a)) x =
      -(A * (π / a) ^ 2) * cos (π * x / a) := fun x => by
    rw [hd']
    exact ((((hasDerivAt_id' x).const_mul π).div_const a).sin.const_mul
      (-(A * (π / a)))).deriv.trans (by ring)
  refine ⟨(by fun_prop : Continuous fun x => A * cos (π * x / a)).continuousOn,
    (by fun_prop : ContDiff ℝ 2 fun x => A * cos (π * x / a)).contDiffOn,
    fun x _ => ?_, ?_, ?_, fun x hx => ?_, 0, ⟨by linarith, by linarith⟩, by simp [hA.ne']⟩
  · rw [hdd, hk]
    field_simp
    ring
  · rw [show π * (-a / 2) / a = -(π / 2) by field_simp, Real.cos_neg, Real.cos_pi_div_two,
      mul_zero]
  · rw [show π * (a / 2) / a = π / 2 by field_simp, Real.cos_pi_div_two, mul_zero]
  · refine mul_nonneg hA.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · rw [le_div_iff₀ ha]
      nlinarith [Real.pi_pos, hx.1]
    · rw [div_le_iff₀ ha]
      nlinarith [Real.pi_pos, hx.2]

/-- Consider a homogeneous slab reactor occupying `-a / 2 ≤ x ≤ a / 2`, with `a > 0`, infinite in
the other two directions, in steady one-group neutron diffusion with diffusion coefficient `D > 0`,
macroscopic absorption cross-section `Σₐ`, written `sa > 0`, and infinite-medium multiplication
factor `k∞`, written `kinf > 0`. A *flux* is a function `φ`, continuous on `[-a / 2, a / 2]` and
twice continuously differentiable on `(-a / 2, a / 2)`, that satisfies
`D * φ'' x - sa * φ x + kinf * sa * φ x = 0` on the open slab and the zero-flux boundary conditions
`φ (-a / 2) = φ (a / 2) = 0`, with the extrapolation distance neglected, and that is nonnegative on
the slab and not identically zero on it. With the diffusion area `L² = D / sa` and the geometric
buckling `B = π / a`:

1. a flux exists if and only if `kinf = 1 + L² * B²`, i.e. the material buckling `(kinf - 1) / L²`
   equals the geometric buckling `B²`;
2. every flux is `φ x = A * cos (π * x / a)` on the slab, for some `A > 0`;
3. if `kinf = 1 + L² * B²`, every `A > 0` gives a flux `x ↦ A * cos (π * x / a)`. The equation
   does not determine the amplitude `A`, which sets the power level.

The hypothesis $k_\infty > 0$ is kept as the setting of the model; the three conclusions hold
without it.

The criticality condition is an eigenvalue identity for an idealized model; it is no statement
about operating limits or safety.

Source: derived here, for the criticality of a bare slab in M. Ragheb,
[*One Group Reactor Theory*][ragheb], lecture notes for NPRE 402 / ME 405, University of Illinois
(2019), which is stated there for the one-group diffusion equation of Section 2 with the fission
source $k_\infty P_f \Sigma_a \phi$ of Section 4, where $P_f$ is the fast non-leakage probability.
There, criticality is the equality of the material buckling $B_m^2 = (k_\infty P_f - 1)/L^2$ and
the geometric buckling (Sections 4 and 5). Section 7 takes the slab of thickness $a$ with flux
$A\cos(B_m x) + C\sin(B_m x)$ for constants $A$ and $C$, writing $B$ for $B_m$, sets $C = 0$, the
flux being largest at the centre, finds $B_m a = n\pi$ for odd $n$ with the extrapolation length
neglected, chooses the fundamental mode $n = 1$, and leaves the amplitude, hence the power level,
free. Here $P_f = 1$, nonnegativity of the flux replaces the choices $C = 0$ and $n = 1$,
and the cases $k_\infty \le 1$, where no flux exists, are included.

[ragheb]: https://mragheb.com/NPRE%20402%20ME%20405%20Nuclear%20Power%20Engineering/One%20Group%20Reactor%20Theory.pdf -/
public theorem bareSlab_criticality {a D sa kinf : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hsa : 0 < sa) (hk : 0 < kinf) :
    let IsFlux : (ℝ → ℝ) → Prop := fun φ =>
      ContinuousOn φ (Icc (-a / 2) (a / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)) ∧
        (∀ x ∈ Ioo (-a / 2) (a / 2),
          D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0) ∧
        φ (-a / 2) = 0 ∧ φ (a / 2) = 0 ∧ (∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x) ∧
        ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0
    ((∃ φ, IsFlux φ) ↔ kinf = 1 + D / sa * (π / a) ^ 2) ∧
    (∀ φ, IsFlux φ → ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a)) ∧
    (kinf = 1 + D / sa * (π / a) ^ 2 → ∀ A : ℝ, 0 < A → IsFlux (fun x => A * cos (π * x / a))) := by
  have _ := hk
  intro IsFlux
  have hclass : ∀ φ, IsFlux φ → kinf = 1 + D / sa * (π / a) ^ 2 ∧
      ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a) := by
    rintro φ ⟨hc, hcd, hode, hl, hr, hnn, hne⟩
    obtain ⟨hdiff, -, hcd'⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
      (by norm_num; exact hcd)
    have hdiff' := hcd'.differentiableOn one_ne_zero
    have hd : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt φ (deriv φ x) x := fun x hx =>
      ((hdiff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hd2 : ∀ x ∈ Ioo (-a / 2) (a / 2),
        HasDerivAt (deriv φ) (-(sa * (kinf - 1) / D * φ x)) x := fun x hx => by
      have h := ((hdiff' x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      convert h using 1
      field_simp
      linear_combination -hode x hx
    obtain ⟨hμ, hA⟩ := eq_cos_of_flux ha hc hd hd2 hl hr hnn hne
    refine ⟨?_, hA⟩
    rw [← hμ]
    field_simp
    ring
  exact ⟨⟨fun ⟨φ, hφ⟩ => (hclass φ hφ).1,
      fun h => ⟨_, flux_cos ha hsa h one_pos⟩⟩,
    fun φ hφ => (hclass φ hφ).2, fun h A hA => flux_cos ha hsa h hA⟩

end WantedExt.Physics
