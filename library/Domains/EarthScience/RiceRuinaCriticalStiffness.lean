/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Polynomial.CubicHopf
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic

/-!
# Critical stiffness for rate-and-state friction

Both state laws give the same first derivative at steady sliding. The inertial and quasi-static
Jacobians lead to a cubic and a quadratic, respectively. We compare their Routh–Hurwitz
conditions with the critical stiffness, treating imaginary roots separately at equality.

The model definitions and theorem statement come from
`WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted`.
-/

set_option autoImplicit false

namespace WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted

noncomputable section

/-! ## Rate-and-state friction -/

-- Rate-and-state friction. The friction coefficient
-- $\mu_f(V, \theta) = \mu_0 + a \ln(V/V_0) + b \ln(V_0 \theta / D_c)$.
private def rsFriction (μ₀ a b V₀ Dc V θ : ℝ) : ℝ :=
  μ₀ + a * Real.log (V / V₀) + b * Real.log (V₀ * θ / Dc)

-- State evolution law. The state rate given by the aging law
-- $\dot\theta = 1 - V\theta/D_c$ when the slip flag is false, and by the slip law
-- $\dot\theta = -(V\theta/D_c) \ln(V\theta/D_c)$ when it is true.
private def stateRate (slip : Bool) (Dc V θ : ℝ) : ℝ :=
  if slip then -(V * θ / Dc) * Real.log (V * θ / Dc) else 1 - V * θ / Dc

/-- The **inertial spring-block field** in coordinates $(x,V,\theta)$, where $x$ is slip
relative to the driver. Its components are $V-V_0$, $(-kx-\sigma\mu_f)/m$ and $g$, where
$\mu_f=\mu_0+a\log(V/V_0)+b\log(V_0\theta/D_c)$. With $u=V\theta/D_c$, the state rate
$g$ is $-u\log u$ for `slip = true` and $1-u$ otherwise. The real logarithm uses absolute
values off zero, with $\log 0=0$; division by zero gives zero. -/
public def blockField (slip : Bool) (m k σ μ₀ a b V₀ Dc : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![X 1 - V₀, (-k * X 0 - σ * rsFriction μ₀ a b V₀ Dc (X 1) (X 2)) / m,
    stateRate slip Dc (X 1) (X 2)]

/-- The **quasi-static spring-block field** in coordinates $(V,\theta)$ has components
$(V/a)((k/\sigma)(V_0-V)-bg/\theta)$ and $g$. With $u=V\theta/D_c$, the state rate $g$ is
$-u\log u$ for `slip = true` and $1-u$ otherwise. The logarithm uses absolute values off zero,
with $\log 0=0$; division by zero gives zero. -/
public def quasiStaticField (slip : Bool) (k σ a b V₀ Dc : ℝ) (Y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Y 0 / a * (k / σ * (V₀ - Y 0) - b * stateRate slip Dc (Y 0) (Y 1) / Y 1),
    stateRate slip Dc (Y 0) (Y 1)]

/-- A complex number $s$ is an **eigenvalue** of a real square matrix $J$ if
$\det(J-sI)=0$ after extension of scalars to $\mathbb C$. -/
@[expose] public def IsEigenvalue {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : Prop :=
  (J.map (algebraMap ℝ ℂ) - s • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0

/-- A real square matrix is **linearly asymptotically stable** if every complex eigenvalue
has strictly negative real part. -/
@[expose] public def LinStable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s, IsEigenvalue J s → s.re < 0

/-- A real square matrix is **linearly unstable** if some complex eigenvalue has strictly
positive real part. -/
@[expose] public def LinUnstable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s, IsEigenvalue J s ∧ 0 < s.re

/-! ## Linearization at steady sliding -/

variable {σ a b V D m k : ℝ}

private lemma stateRate_eq_zero (slip : Bool) (hV : 0 < V) (hD : 0 < D) :
    stateRate slip D V (D / V) = 0 := by
  simp [stateRate, mul_div_cancel₀ _ hV.ne', div_self hD.ne']

-- At unit normalized slip rate, both laws have slope -1.
private lemma hasFDerivAt_stateRate (slip : Bool) (hV : 0 < V) (hD : 0 < D)
    {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (hi : x i = V) (hj : x j = D / V) :
    let p : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun r => ContinuousLinearMap.proj r
    HasFDerivAt (fun y : Fin n → ℝ => stateRate slip D (y i) (y j))
      (-(V⁻¹ • p i + (V / D) • p j)) x := by
  intro p
  let u := fun y : Fin n → ℝ => y i * y j / D
  have hone : u x = 1 := by dsimp [u]; rw [hi, hj]; field_simp
  have hu : HasFDerivAt u (V⁻¹ • p i + (V / D) • p j) x := by
    simp only [u, div_eq_mul_inv]
    convert! ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul
      (hasFDerivAt_apply (𝕜 := ℝ) j x)).mul_const D⁻¹ using 1
    ext w
    simp [hi, hj, p]
    field_simp
    ring
  cases slip
  · exact hu.const_sub 1
  · have h := hu.neg.mul (hu.log (hone.trans_ne one_ne_zero))
    simp only [Pi.neg_apply, hone, Real.log_one, zero_smul, add_zero, inv_one, one_smul,
      neg_smul] at h
    exact h

private lemma block_jacobian (slip : Bool) (m k σ μ₀ a b : ℝ) (hV : 0 < V) (hD : 0 < D) :
    LinearMap.toMatrix'
        (fderiv ℝ (blockField slip m k σ μ₀ a b V D) ![-σ * μ₀ / k, V, D / V]).toLinearMap =
      !![0, 1, 0; -k / m, -σ * (a / V) / m, -σ * (b * (V / D)) / m; 0, -V⁻¹, -(V / D)] := by
  let x := ![-σ * μ₀ / k, V, D / V]
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h₀ := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h₁ := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have h₂ := hasFDerivAt_apply (𝕜 := ℝ) 2 x
  have hμ : HasFDerivAt (fun y : Fin 3 → ℝ => rsFriction μ₀ a b V D (y 1) (y 2))
      ((a / V) • p 1 + (b * (V / D)) • p 2) x := by
    have hl := (h₁.mul_const V⁻¹).log (by change V * V⁻¹ ≠ 0; positivity)
    have hr := ((h₂.const_mul V).mul_const D⁻¹).log
      (by change V * (D / V) * D⁻¹ ≠ 0; positivity)
    simp only [rsFriction, div_eq_mul_inv]
    convert! ((hl.const_mul a).const_add μ₀).add (hr.const_mul b) using 1
    ext w
    simp [x, p]
    field_simp
  have hF : HasFDerivAt (blockField slip m k σ μ₀ a b V D)
      (ContinuousLinearMap.pi ![p 1, m⁻¹ • (-k • p 0 - σ • ((a / V) • p 1 +
        (b * (V / D)) • p 2)), -(V⁻¹ • p 1 + (V / D) • p 2)]) x := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · exact h₁.sub_const V
    · simp only [blockField, div_eq_mul_inv]
      exact ((h₀.const_mul (-k)).sub (hμ.const_mul σ)).mul_const m⁻¹
    · exact hasFDerivAt_stateRate slip hV hD x 1 2 rfl rfl
  rw [hF.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, p, div_eq_mul_inv] <;> ring

private lemma quasiStatic_jacobian (slip : Bool) (k σ a b : ℝ) (hV : 0 < V) (hD : 0 < D) :
    LinearMap.toMatrix'
        (fderiv ℝ (quasiStaticField slip k σ a b V D) ![V, D / V]).toLinearMap =
      !![V / a * (b / D - k / σ), V / a * b * (V / D) ^ 2; -V⁻¹, -(V / D)] := by
  let x := ![V, D / V]
  let p : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let dg := -(V⁻¹ • p 0 + (V / D) • p 1)
  have hv := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have hθ := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have hg := hasFDerivAt_stateRate slip hV hD x 0 1 rfl rfl
  have hinv := (hasDerivAt_inv (show x 1 ≠ 0 by change D / V ≠ 0; positivity)).comp_hasFDerivAt x hθ
  have hG : HasFDerivAt (quasiStaticField slip k σ a b V D)
      (ContinuousLinearMap.pi ![(V / a) • ((k / σ) • (-p 0) - (D / V)⁻¹ • (b • dg)), dg]) x := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · have h := (hv.mul_const a⁻¹).mul (((hv.const_sub V).const_mul (k / σ)).sub
        ((hg.const_mul b).mul hinv))
      simp only [quasiStaticField, div_eq_mul_inv]
      convert! h using 1
      ext w
      simp [x, p, dg, stateRate_eq_zero slip hV hD]
      simp [div_eq_mul_inv]
    · exact hg
  rw [hG.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, dg, p, div_eq_mul_inv] <;> field_simp
  ring_nf
  simp

/-! ## Root tests, including the imaginary axis -/

private lemma cubic_test {J : Matrix (Fin 3) (Fin 3) ℝ} {A B C : ℝ}
    (hJ : ∀ z : ℂ, IsEigenvalue J z ↔ z ^ 3 + A * z ^ 2 + B * z + C = 0)
    (hA : 0 < A) (hC : 0 < C) :
    (C < A * B → LinStable J) ∧ (A * B < C → LinUnstable J) ∧
    (C = A * B → ∀ ω : ℝ, 0 ≤ ω → ω ^ 2 = B →
      IsEigenvalue J (Complex.I * ω) ∧ IsEigenvalue J (-(Complex.I * ω)) ∧
      ∀ s, IsEigenvalue J s → s ≠ Complex.I * ω → s ≠ -(Complex.I * ω) →
        s.im = 0 ∧ s.re < 0) := by
  have h := MetaMathlibExt.routhHurwitzCubic_iff C B A
  refine ⟨fun hlt z hz => h.mpr ⟨hA, hC, hlt⟩ z ((hJ z).mp hz), ?_, ?_⟩
  · intro hlt
    -- The linear coefficient B need not be nonnegative. A root in the closed right
    -- half-plane exists by Routh–Hurwitz; a purely imaginary one would force AB = C.
    have hn := h.not.mpr (fun hp => hlt.not_ge hp.2.2.le)
    push Not at hn
    obtain ⟨z, hz, hr⟩ := hn
    refine ⟨z, (hJ z).mpr hz, hr.lt_of_ne ?_⟩
    intro he
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      ← he, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] at hre him
    have hh : z.im * (B - z.im ^ 2) = 0 := by linear_combination him
    rcases mul_eq_zero.mp hh with hi | hi
    · simp [hi, hC.ne'] at hre
    · apply hlt.ne
      linear_combination A * hi - hre
  · intro he ω hω hsq
    have hB : 0 < B := pos_of_mul_pos_right (he ▸ hC) hA.le
    have roots (z : ℂ) : IsEigenvalue J z ↔
        z = -(A : ℂ) ∨ z = Complex.I * ω ∨ z = -(Complex.I * ω) := by
      rw [hJ]
      have hsqrt : Real.sqrt B = ω := by rw [← hsq, Real.sqrt_sq hω]
      simpa [Polynomial.IsRoot, hsqrt, mul_comm (ω : ℂ) Complex.I] using
        (MathlibExt.CubicHopf.roots_of_eq_mul hB he).1 z
    refine ⟨(roots _).mpr (.inr (.inl rfl)), (roots _).mpr (.inr (.inr rfl)), ?_⟩
    intro z hz hp hn
    rw [((roots z).mp hz).resolve_right (not_or.mpr ⟨hp, hn⟩)]
    simp [hA]

private lemma quadratic_test {J : Matrix (Fin 2) (Fin 2) ℝ} {B C : ℝ}
    (hJ : ∀ z : ℂ, IsEigenvalue J z ↔ z ^ 2 + B * z + C = 0) (hC : 0 < C) :
    (0 < B → LinStable J) ∧ (B < 0 → LinUnstable J) ∧
    (B = 0 → ∀ ω : ℝ, ω ^ 2 = C →
      IsEigenvalue J (Complex.I * ω) ∧ IsEigenvalue J (-(Complex.I * ω))) := by
  have h : (∀ z : ℂ, z ^ 2 + B * z + C = 0 → z.re < 0) ↔ 0 < B ∧ 0 < C := by
    simpa [Polynomial.IsHurwitz] using Polynomial.isHurwitz_monicQuadratic_iff B C
  refine ⟨fun hb z hz => h.mpr ⟨hb, hC⟩ z ((hJ z).mp hz), ?_, ?_⟩
  · intro hb
    have hn := h.not.mpr (fun hp => hb.not_ge hp.1.le)
    push Not at hn
    obtain ⟨z, hz, hr⟩ := hn
    refine ⟨z, (hJ z).mpr hz, hr.lt_of_ne ?_⟩
    intro he
    have him := congrArg Complex.im hz
    have hi : z.im = 0 := by simpa [sq, Complex.mul_im, ← he, hb.ne] using him
    have hz0 : z = 0 := Complex.ext he.symm hi
    simp [hz0, hC.ne'] at hz
  · intro he ω hsq
    simp [hJ, he, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hsq]

/-! ## Characteristic equations -/

private lemma block_spectrum (slip : Bool) (m k σ μ₀ a b : ℝ) (hV : 0 < V) (hD : 0 < D)
    (z : ℂ) :
    IsEigenvalue (LinearMap.toMatrix'
        (fderiv ℝ (blockField slip m k σ μ₀ a b V D) ![-σ * μ₀ / k, V, D / V]).toLinearMap) z ↔
      z ^ 3 + ↑(V / D + σ * a / (m * V)) * z ^ 2 + ↑(k / m + σ * (a - b) / (m * D)) * z +
        ↑(k / m * (V / D)) = 0 := by
  rw [block_jacobian slip m k σ μ₀ a b hV hD, IsEigenvalue, Matrix.det_fin_three, ← neg_eq_zero]
  apply Iff.of_eq
  congr 1
  simp [Complex.coe_algebraMap]
  have hV' : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

private lemma quasiStatic_spectrum (slip : Bool) (k σ b : ℝ) (ha : 0 < a) (hV : 0 < V) (hD : 0 < D)
    (z : ℂ) :
    IsEigenvalue (LinearMap.toMatrix'
        (fderiv ℝ (quasiStaticField slip k σ a b V D) ![V, D / V]).toLinearMap) z ↔
      z ^ 2 + ↑(V / a * (k / σ + (a - b) / D)) * z + ↑(V / a * (k / σ) * (V / D)) = 0 := by
  rw [quasiStatic_jacobian slip k σ a b hV hD, IsEigenvalue, Matrix.det_fin_two]
  apply Iff.of_eq
  congr 1
  simp [Complex.coe_algebraMap]
  have hV' : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [div_eq_mul_inv]
  field_simp
  ring

/-! ## Stiffness thresholds -/

private lemma block_test (slip : Bool) (μ₀ b : ℝ) (hσ : 0 < σ) (ha : 0 < a)
    (hV : 0 < V) (hD : 0 < D) (hm : 0 < m) (hk : 0 < k) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (blockField slip m k σ μ₀ a b V D) ![-σ * μ₀ / k, V, D / V]).toLinearMap
    let kc := σ * (b - a) / D * (1 + m * V ^ 2 / (σ * D) / a)
    (kc < k → LinStable J) ∧ (k < kc → LinUnstable J) ∧
    (k = kc →
      let ω := V / D * Real.sqrt (k * D / σ / (m * V ^ 2 / (σ * D) + a))
      IsEigenvalue J (Complex.I * ω) ∧ IsEigenvalue J (-(Complex.I * ω)) ∧
      ∀ s, IsEigenvalue J s → s ≠ Complex.I * ω → s ≠ -(Complex.I * ω) →
        s.im = 0 ∧ s.re < 0) := by
  intro J kc
  let A := V / D + σ * a / (m * V)
  let B := k / m + σ * (a - b) / (m * D)
  let C := k / m * (V / D)
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨stable, unstable, boundary⟩ :=
    cubic_test (block_spectrum slip m k σ μ₀ a b hV hD) hA hC
  have hdet : A * B - C = σ * a / (m ^ 2 * V) * (k - kc) := by
    dsimp [A, B, C, kc]
    field_simp
    ring
  have hpos : 0 < σ * a / (m ^ 2 * V) := by positivity
  refine ⟨fun h => stable (sub_pos.mp (hdet.symm ▸ mul_pos hpos (sub_pos.mpr h))),
    fun h => unstable (sub_neg.mp (hdet.symm ▸ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h))), ?_⟩
  intro he ω
  have hc : C = A * B := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [hdet, he, sub_self, mul_zero]
  apply boundary hc ω (by unfold ω; positivity)
  apply mul_left_cancel₀ hA.ne'
  rw [← hc]
  dsimp [ω, A, C]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

private lemma quasiStatic_test (slip : Bool) (b : ℝ) (hσ : 0 < σ) (ha : 0 < a)
    (hV : 0 < V) (hD : 0 < D) (hk : 0 < k) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField slip k σ a b V D) ![V, D / V]).toLinearMap
    let kc := σ * (b - a) / D
    (kc < k → LinStable J) ∧ (k < kc → LinUnstable J) ∧
    (k = kc → a < b →
      let ω := V / D * Real.sqrt ((b - a) / a)
      IsEigenvalue J (Complex.I * ω) ∧ IsEigenvalue J (-(Complex.I * ω))) := by
  intro J kc
  obtain ⟨stable, unstable, boundary⟩ :=
    quadratic_test (quasiStatic_spectrum slip k σ b ha hV hD) (by positivity)
  have hlin : V / a * (k / σ + (a - b) / D) = V / (a * σ) * (k - kc) := by
    dsimp [kc]
    field_simp
    ring
  have hpos : 0 < V / (a * σ) := by positivity
  refine ⟨fun h => stable (hlin.symm ▸ mul_pos hpos (sub_pos.mpr h)),
    fun h => unstable (hlin.symm ▸ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)), ?_⟩
  intro he hab ω
  apply boundary (by rw [hlin, he, sub_self, mul_zero]) ω
  dsimp [ω]
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) ha.le), he]
  dsimp [kc]
  field_simp

/-- **Rice–Ruina critical stiffness for rate-and-state friction.**
Let $\sigma, a, b, V_0, D_c > 0$ and $\mu_0 \in \mathbb{R}$. The rate-and-state friction
coefficient is $\mu_f(V, \theta) = \mu_0 + a \ln(V/V_0) + b \ln(V_0 \theta/D_c)$, and the state rate
$g(V, \theta)$ is given either by the aging law $g = 1 - V\theta/D_c$ or by the slip law
$g = -(V\theta/D_c) \ln(V\theta/D_c)$; the statement holds for each of the two laws. For a mass
$m > 0$ and a spring stiffness $k > 0$, the inertial spring-block system is $\dot X = F(X)$ on
$\mathbb{R}^3$, in the variables $X = (X_0, X_1, X_2) = (\delta - V_0 t, V, \theta)$, with
$F(X) = \bigl(X_1 - V_0, \ (-k X_0 - \sigma \mu_f(X_1, X_2))/m, \ g(X_1, X_2)\bigr)$. The
quasi-static system ($m = 0$), obtained by differentiating the force balance
$k(V_0 t - \delta) = \sigma \mu_f$, is $\dot Y = G(Y)$ on $\mathbb{R}^2$, in the variables
$Y = (Y_0, Y_1) = (V, \theta)$, with
$G(Y) = \bigl((Y_0/a)((k/\sigma)(V_0 - Y_0) - b \, g(Y_0, Y_1)/Y_1), \ g(Y_0, Y_1)\bigr)$.
Then $(-\sigma\mu_0/k, V_0, D_c/V_0)$ is an equilibrium of the inertial system for all $m, k > 0$,
and steady sliding $(V_0, D_c/V_0)$ is an equilibrium of the quasi-static system for all $k > 0$.
Let $J_m(k)$ be the Jacobian matrix of $F$ at $(-\sigma\mu_0/k, V_0, D_c/V_0)$ and $J_0(k)$ the
Jacobian matrix of $G$ at $(V_0, D_c/V_0)$. A complex number $s$ is an eigenvalue of a real square
matrix $J$ when $\det(J - sI) = 0$; $J$ is linearly stable when every eigenvalue has negative real
part, and linearly unstable when some eigenvalue has positive real part. With
$\mathcal{M} = m V_0^2/(\sigma D_c)$:
1. if $a \ge b$, then $J_m(k)$ is stable for all $m, k > 0$, and $J_0(k)$ is stable for all
   $k > 0$;
2. if $b > a$, then for each $m > 0$, with
   $k_c = \frac{\sigma(b - a)}{D_c}\left(1 + \frac{\mathcal{M}}{a}\right)$, $J_m(k)$ is stable for
   $k > k_c$ and unstable for $0 < k < k_c$; and, with $k_c = \sigma(b - a)/D_c$ when $m = 0$,
   $J_0(k)$ is stable for $k > k_c$ and unstable for $0 < k < k_c$;
3. if $b > a$, then for each $m > 0$ the matrix $J_m(k_c)$ has the eigenvalues $\pm i\omega_c$
   with $\omega_c = (V_0/D_c)\sqrt{(k_c D_c/\sigma)/(\mathcal{M} + a)}$, and every other
   eigenvalue of $J_m(k_c)$ is real and negative; for $m = 0$ the matrix $J_0(k_c)$ has the
   eigenvalues $\pm i\omega_c$ with $\omega_c = (V_0/D_c)\sqrt{(b - a)/a}$.

Sources:
- J. H. Dieterich, Modeling of rock friction 1. Experimental results and constitutive equations,
  *Journal of Geophysical Research* 84(B5) (1979), pp. 2161–2168,
  [DOI:10.1029/jb084ib05p02161](https://doi.org/10.1029/jb084ib05p02161), credited for the rate- and
  state-dependent friction law in the setup, as presented in C. H. Scholz, *The Mechanics of
  Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002),
  [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified).
- A. Ruina, Slip instability and state variable friction laws, *Journal of Geophysical Research*
  88(B12) (1983), pp. 10359–10370,
  [DOI:10.1029/jb088ib12p10359](https://doi.org/10.1029/jb088ib12p10359), credited for the aging and
  slip laws in the setup and for items 1 and 2 in the quasi-static case $m=0$, as presented in
  C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press
  (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified).
- J. R. Rice and A. L. Ruina, Stability of steady frictional slipping, *Journal of Applied
  Mechanics* 50 (1983), pp. 343–349, [DOI:10.1115/1.3167042](https://doi.org/10.1115/1.3167042),
  credited for items 1 to 3, as presented in C. H. Scholz, *The Mechanics of Earthquakes and
  Faulting*, 2nd ed., Cambridge University Press (2002),
  [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified). -/
public theorem rice_ruina_rate_and_state_critical_stiffness
    (slip : Bool) (σ μ₀ a b V₀ Dc : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hV₀ : 0 < V₀) (hDc : 0 < Dc) :
    let Jm : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun m k => LinearMap.toMatrix'
      (fderiv ℝ (blockField slip m k σ μ₀ a b V₀ Dc) ![-σ * μ₀ / k, V₀, Dc / V₀]).toLinearMap
    let J0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun k => LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField slip k σ a b V₀ Dc) ![V₀, Dc / V₀]).toLinearMap
    (∀ m k : ℝ, 0 < m → 0 < k →
      blockField slip m k σ μ₀ a b V₀ Dc ![-σ * μ₀ / k, V₀, Dc / V₀] = 0) ∧
    (∀ k : ℝ, 0 < k → quasiStaticField slip k σ a b V₀ Dc ![V₀, Dc / V₀] = 0) ∧
    (b ≤ a → (∀ m k : ℝ, 0 < m → 0 < k → LinStable (Jm m k)) ∧
      ∀ k : ℝ, 0 < k → LinStable (J0 k)) ∧
    (a < b →
      (∀ m : ℝ, 0 < m →
        let kc := σ * (b - a) / Dc * (1 + m * V₀ ^ 2 / (σ * Dc) / a)
        (∀ k, kc < k → LinStable (Jm m k)) ∧ (∀ k, 0 < k → k < kc → LinUnstable (Jm m k)) ∧
        let ωc := V₀ / Dc * Real.sqrt (kc * Dc / σ / (m * V₀ ^ 2 / (σ * Dc) + a))
        IsEigenvalue (Jm m kc) (Complex.I * ωc) ∧ IsEigenvalue (Jm m kc) (-(Complex.I * ωc)) ∧
        ∀ s, IsEigenvalue (Jm m kc) s → s ≠ Complex.I * ωc → s ≠ -(Complex.I * ωc) →
          s.im = 0 ∧ s.re < 0) ∧
      let kc0 := σ * (b - a) / Dc
      (∀ k, kc0 < k → LinStable (J0 k)) ∧ (∀ k, 0 < k → k < kc0 → LinUnstable (J0 k)) ∧
      let ωc0 := V₀ / Dc * Real.sqrt ((b - a) / a)
      IsEigenvalue (J0 kc0) (Complex.I * ωc0) ∧ IsEigenvalue (J0 kc0) (-(Complex.I * ωc0))) := by
  intro Jm J0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m k _ hk
    have hμ : rsFriction μ₀ a b V₀ Dc V₀ (Dc / V₀) = μ₀ := by
      simp [rsFriction, mul_div_cancel₀ _ hV₀.ne', div_self hDc.ne', div_self hV₀.ne']
    ext i
    fin_cases i <;>
      simp [blockField, hμ, mul_div_cancel₀ _ hk.ne', stateRate_eq_zero slip hV₀ hDc]
  · intro k _
    ext i
    fin_cases i <;> simp [quasiStaticField, stateRate_eq_zero slip hV₀ hDc]
  · intro hba
    have hc : σ * (b - a) / Dc ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ.le
        (sub_nonpos.mpr hba)) hDc.le
    constructor
    · intro m k hm hk
      apply (block_test slip μ₀ b hσ (hb.trans_le hba) hV₀ hDc hm hk).1
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) hk
    · intro k hk
      exact (quasiStatic_test slip b hσ (hb.trans_le hba) hV₀ hDc hk).1 (hc.trans_lt hk)
  · intro hab
    have hc : 0 < σ * (b - a) / Dc := div_pos (mul_pos hσ (sub_pos.mpr hab)) hDc
    constructor
    · intro m hm kc
      have hkc : 0 < kc := mul_pos hc (by positivity)
      exact ⟨fun k h => (block_test slip μ₀ b hσ ha hV₀ hDc hm (hkc.trans h)).1 h,
        fun k hk h => (block_test slip μ₀ b hσ ha hV₀ hDc hm hk).2.1 h,
        (block_test slip μ₀ b hσ ha hV₀ hDc hm hkc).2.2 rfl⟩
    · exact ⟨fun k h => (quasiStatic_test slip b hσ ha hV₀ hDc (hc.trans h)).1 h,
        fun k hk h => (quasiStatic_test slip b hσ ha hV₀ hDc hk).2.1 h,
        (quasiStatic_test slip b hσ ha hV₀ hDc hc).2.2 rfl hab⟩

end

end WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted
