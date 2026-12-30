/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-!
# Linear Stark effect in the `n = 2` manifold of hydrogen

The four `n = 2` states of the nonrelativistic spinless hydrogen atom are written on `ℝ³` from the
radial functions `hydrogenRadial20` and `hydrogenRadial21`, in units of the Bohr radius `a₀`, and
the spherical harmonics `Y₀₀`, `Y₁₀`, `Y₁₁` and `Y₁,₋₁` of the polar and azimuthal angles. The
matrix elements of the coordinate `z` between them are Lebesgue integrals over `ℝ³`, and the
secular matrix of the Stark perturbation `H_S = e ℰ z` is the matrix of the integrals of `e ℰ z`.

## Main definitions

* `sphericalHarmonic11`, `sphericalHarmonic1m1`: the spherical harmonics `Y₁₁` and `Y₁,₋₁`.
* `hydrogenN2State a₀ i`: the states `|2,0,0⟩`, `|2,1,0⟩`, `|2,1,1⟩`, `|2,1,-1⟩` for
  `i = 0, 1, 2, 3`.
* `zMatrixElement a₀ i j`: the matrix element `⟨i|z|j⟩`.
* `starkSecularMatrix a₀ e ℰ`: the matrix of `e ℰ z` on these states.

## Main results

* `linear_stark_effect_n2`: the only nonzero matrix elements of `z` are
  `⟨2,0,0|z|2,1,0⟩ = ⟨2,1,0|z|2,0,0⟩ = -3 a₀`; the secular matrix has the eigenvalue `3 e a₀ ℰ`
  on `(|2,0,0⟩ - |2,1,0⟩)/√2`, `-3 e a₀ ℰ` on `(|2,0,0⟩ + |2,1,0⟩)/√2` and `0` on `|2,1,±1⟩`, an
  orthonormal eigenbasis; the dipole moments of `(|2,0,0⟩ ∓ |2,1,0⟩)/√2` are `∓3 e a₀ ẑ`.

## Implementation notes

The coordinates of `ℝ³ = EuclideanSpace ℝ (Fin 3)` are `x 0`, `x 1`, `x 2`, written `x`, `y`, `z`.
The polar angle is `arccos (z / r)` and the azimuthal angle is `arg (x + i y)`. The zero matrix
elements follow from the parity `r ↦ -r` and the rotation by `π` about the `z`-axis, which
preserve the Lebesgue measure, and the value `-3 a₀` from the integration formula for radial
functions on `ℝ³` and the Gamma integral. The theorem takes any real charge `e` and field `ℰ`.

## References

* [J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*
  (not read; unverified)][sakurai2020modern]
-/

@[expose] public section

open Real MeasureTheory Set Metric Matrix
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

noncomputable section

namespace PhyslibExt.QuantumMechanics.LinearStarkHydrogen

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Spherical harmonic $Y_{1,1}$.** For a polar angle $\theta$ and an azimuthal angle
$\varphi$, $Y_{1,1}(\theta, \varphi) = -\sqrt{3/(8\pi)}\,\sin\theta\,e^{i\varphi}$, with the
Condon–Shortley sign.

Source: introduced here. -/
def sphericalHarmonic11 (θ φ : ℝ) : ℂ :=
  -(Real.sqrt (3 / (8 * π)) : ℂ) * Real.sin θ * Complex.exp (φ * Complex.I)

/-- **Spherical harmonic $Y_{1,-1}$.** For a polar angle $\theta$ and an azimuthal angle
$\varphi$, $Y_{1,-1}(\theta, \varphi) = \sqrt{3/(8\pi)}\,\sin\theta\,e^{-i\varphi}$.

Source: introduced here. -/
def sphericalHarmonic1m1 (θ φ : ℝ) : ℂ :=
  (Real.sqrt (3 / (8 * π)) : ℂ) * Real.sin θ * Complex.exp (-(φ * Complex.I))

/-- **The $n = 2$ states of hydrogen.** Let $a_0$ be the Bohr radius. For a point
$\mathbf{r} = (x, y, z)$ of $\mathbb{R}^3$ with $r = \lVert \mathbf{r} \rVert$, polar angle
$\theta = \arccos(z / r)$ and azimuthal angle $\varphi = \arg(x + iy)$, the state $|2, l, m\rangle$
of the nonrelativistic spinless hydrogen atom is
$\psi_{2lm}(\mathbf{r}) = a_0^{-3/2} R_{2l}(r / a_0)\, Y_{lm}(\theta, \varphi)$. Here
$R_{20}(u) = \frac{1}{2\sqrt 2}(2 - u)e^{-u/2}$ and $R_{21}(u) = \frac{1}{2\sqrt 6}\,u\,e^{-u/2}$
are the radial functions in units of the Bohr radius, and $Y_{00} = (4\pi)^{-1/2}$,
$Y_{10} = \sqrt{3/(4\pi)}\cos\theta$ and
$Y_{1,\pm1} = \mp\sqrt{3/(8\pi)}\sin\theta\,e^{\pm i\varphi}$ are the spherical harmonics. The
index $i = 0, 1, 2, 3$ selects $(l, m) = (0, 0), (1, 0), (1, 1), (1, -1)$. The factor
$a_0^{-3/2}$ is written $1/\sqrt{a_0^3}$, which is $0$ for $a_0 \le 0$. At the origin, where
$z/r = 0$ and $\arg 0 = 0$ by convention, the angles are $\theta = \pi/2$ and $\varphi = 0$.

Source: introduced here. -/
def hydrogenN2State (a₀ : ℝ) (i : Fin 4) (x : ℝ³) : ℂ :=
  ((1 / Real.sqrt (a₀ ^ 3) : ℝ) : ℂ) *
    match i with
    | 0 => (hydrogenRadial20 (‖x‖ / a₀) : ℂ) *
        sphericalHarmonic00 (Real.arccos (x 2 / ‖x‖)) (Complex.arg (x 0 + x 1 * Complex.I))
    | 1 => (hydrogenRadial21 (‖x‖ / a₀) : ℂ) *
        sphericalHarmonic10 (Real.arccos (x 2 / ‖x‖)) (Complex.arg (x 0 + x 1 * Complex.I))
    | 2 => (hydrogenRadial21 (‖x‖ / a₀) : ℂ) *
        sphericalHarmonic11 (Real.arccos (x 2 / ‖x‖)) (Complex.arg (x 0 + x 1 * Complex.I))
    | 3 => (hydrogenRadial21 (‖x‖ / a₀) : ℂ) *
        sphericalHarmonic1m1 (Real.arccos (x 2 / ‖x‖)) (Complex.arg (x 0 + x 1 * Complex.I))

/-- **Matrix elements of $z$ between the $n = 2$ states of hydrogen.** For a Bohr radius $a_0$ and
$i, j \in \{0, 1, 2, 3\}$ indexing the states $\psi_0, \dots, \psi_3$ given by $|2,0,0\rangle$,
$|2,1,0\rangle$, $|2,1,1\rangle$ and $|2,1,-1\rangle$ (`hydrogenN2State`), the matrix element is
$\langle i | z | j \rangle = \int_{\mathbb{R}^3} \overline{\psi_i(\mathbf{r})}\, z\,
\psi_j(\mathbf{r})\, d\mathbf{r}$, the Bochner integral with respect to Lebesgue measure, where
$z$ is the third coordinate of $\mathbf{r}$.

Source: introduced here. -/
def zMatrixElement (a₀ : ℝ) (i j : Fin 4) : ℂ :=
  ∫ x, star (hydrogenN2State a₀ i x) * (x 2 : ℂ) * hydrogenN2State a₀ j x

/-- **Secular matrix of the Stark perturbation on the $n = 2$ states.** For a Bohr radius $a_0$,
a charge $e$ and a field strength $\mathcal{E}$, the matrix of the Stark perturbation
$H_S = e\mathcal{E}z$ on the states $\psi_0, \dots, \psi_3$ given by $|2,0,0\rangle$,
$|2,1,0\rangle$, $|2,1,1\rangle$ and $|2,1,-1\rangle$ (`hydrogenN2State`) is the $4 \times 4$
matrix with entries $\int_{\mathbb{R}^3} \overline{\psi_i(\mathbf{r})}\, e\mathcal{E}z\,
\psi_j(\mathbf{r})\, d\mathbf{r}$, Bochner integrals with respect to Lebesgue measure.

Source: introduced here. -/
def starkSecularMatrix (a₀ e ℰ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ ∫ x, star (hydrogenN2State a₀ i x) * ((e * ℰ * x 2 : ℝ) : ℂ) *
    hydrogenN2State a₀ j x

private theorem norm_mul_cos_arccos (x : ℝ³) : ‖x‖ * Real.cos (Real.arccos (x 2 / ‖x‖)) = x 2 := by
  rcases eq_or_ne ‖x‖ 0 with h | h
  · have : x = 0 := norm_eq_zero.1 h
    simp [this]
  · have hle : |x 2 / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
      simpa using PiLp.norm_apply_le x 2
    rw [Real.cos_arccos (abs_le.1 hle).1 (abs_le.1 hle).2]
    field_simp

private theorem norm_mul_sin_arccos (x : ℝ³) :
    ‖x‖ * Real.sin (Real.arccos (x 2 / ‖x‖)) = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rcases eq_or_ne ‖x‖ 0 with h | h
  · have : x = 0 := norm_eq_zero.1 h
    simp [this]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq x
    have h1 : 1 - (x 2 / ‖x‖) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 2 := by
      field_simp
      linarith
    rw [Real.sin_arccos, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
    field_simp


private theorem state_zero (a₀ : ℝ) (x : ℝ³) :
    hydrogenN2State a₀ 0 x = ((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 2)) *
      (1 / Real.sqrt (4 * π)) * ((2 - ‖x‖ / a₀) * Real.exp (-(‖x‖ / a₀) / 2)) : ℝ) : ℂ) := by
  simp only [hydrogenN2State, hydrogenRadial20, sphericalHarmonic00]
  push_cast
  ring

private theorem state_one (a₀ : ℝ) (x : ℝ³) :
    hydrogenN2State a₀ 1 x = ((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) *
      Real.sqrt (3 / (4 * π)) / a₀ * (Real.exp (-(‖x‖ / a₀) / 2) * x 2) : ℝ) : ℂ) := by
  have h := norm_mul_cos_arccos x
  simp only [hydrogenN2State, hydrogenRadial21, sphericalHarmonic10]
  generalize Real.arccos (x 2 / ‖x‖) = θ at h ⊢
  rw [← h]
  push_cast
  ring

private theorem state_two (a₀ : ℝ) (x : ℝ³) :
    hydrogenN2State a₀ 2 x = ((-(1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) *
      Real.sqrt (3 / (8 * π)) / a₀ * Real.exp (-(‖x‖ / a₀) / 2)) : ℝ) : ℂ) *
        ((x 0 : ℂ) + x 1 * Complex.I) := by
  have h := norm_mul_sin_arccos x
  have hw := Complex.norm_mul_exp_arg_mul_I ((x 0 : ℂ) + x 1 * Complex.I)
  rw [Complex.norm_add_mul_I (x 0) (x 1), ← h] at hw
  simp only [hydrogenN2State, hydrogenRadial21, sphericalHarmonic11]
  generalize Real.arccos (x 2 / ‖x‖) = θ at hw ⊢
  generalize Complex.arg ((x 0 : ℂ) + x 1 * Complex.I) = φ at hw ⊢
  rw [← hw]
  push_cast
  ring

private theorem state_three (a₀ : ℝ) (x : ℝ³) :
    hydrogenN2State a₀ 3 x = ((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) *
      Real.sqrt (3 / (8 * π)) / a₀ * Real.exp (-(‖x‖ / a₀) / 2) : ℝ) : ℂ) *
        ((x 0 : ℂ) - x 1 * Complex.I) := by
  have h := norm_mul_sin_arccos x
  have hw := congrArg (starRingEnd ℂ)
    (Complex.norm_mul_exp_arg_mul_I ((x 0 : ℂ) + x 1 * Complex.I))
  rw [Complex.norm_add_mul_I (x 0) (x 1), ← h] at hw
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add, Complex.conj_I] at hw
  simp only [hydrogenN2State, hydrogenRadial21, sphericalHarmonic1m1]
  generalize Real.arccos (x 2 / ‖x‖) = θ at hw ⊢
  generalize Complex.arg ((x 0 : ℂ) + x 1 * Complex.I) = φ at hw ⊢
  have hsub : (x 0 : ℂ) - x 1 * Complex.I = x 0 + x 1 * -Complex.I := by ring
  rw [hsub, ← hw]
  push_cast
  ring_nf

/-- The rotation by `π` about the `z`-axis. -/
private def rotPi : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = 2 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

private theorem rotPi_apply (x : ℝ³) : rotPi x 0 = -x 0 ∧ rotPi x 1 = -x 1 ∧ rotPi x 2 = x 2 := by
  simp [rotPi, LinearIsometryEquiv.piLpCongrRight_apply]

private theorem integral_eq_zero_of_odd (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {F : ℝ³ → ℂ} (h : ∀ x, F (σ x) = -F x) :
    ∫ x, F x = 0 := by
  have h1 : ∫ x, F (σ x) = ∫ x, F x :=
    (σ.measurePreserving).integral_comp σ.toHomeomorph.measurableEmbedding F
  simp only [h, integral_neg] at h1
  have : (2 : ℂ) * ∫ x, F x = 0 := by linear_combination -h1
  simpa using this

private def parityNeg : Fin 4 → ℂ := ![1, -1, -1, -1]
private def parityRot : Fin 4 → ℂ := ![1, 1, -1, -1]

private theorem state_neg (a₀ : ℝ) (i : Fin 4) (x : ℝ³) :
    hydrogenN2State a₀ i (-x) = parityNeg i * hydrogenN2State a₀ i x := by
  fin_cases i
  · simp [state_zero, parityNeg]
  · simp [state_one, parityNeg]
  · simp [state_two, parityNeg]; ring
  · simp [state_three, parityNeg]; ring

private theorem state_rot (a₀ : ℝ) (i : Fin 4) (x : ℝ³) :
    hydrogenN2State a₀ i (rotPi x) = parityRot i * hydrogenN2State a₀ i x := by
  obtain ⟨h0, h1, h2⟩ := rotPi_apply x
  have hn : ‖rotPi x‖ = ‖x‖ := rotPi.norm_map x
  fin_cases i
  · simp [state_zero, parityRot, hn]
  · simp [state_one, parityRot, hn, h2]
  · simp [state_two, parityRot, hn, h0, h1]; ring
  · simp [state_three, parityRot, hn, h0, h1]; ring

private theorem zMatrixElement_eq_zero (a₀ : ℝ) {i j : Fin 4}
    (hij : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    zMatrixElement a₀ i j = 0 := by
  -- parity (negation) kills pairs with parityNeg i * parityNeg j = 1; rotation kills the rest
  by_cases hp : parityNeg i * parityNeg j = 1
  · refine integral_eq_zero_of_odd (LinearIsometryEquiv.neg ℝ) fun x ↦ ?_
    simp only [LinearIsometryEquiv.coe_neg, state_neg, star_mul']
    have hs : star (parityNeg i) = parityNeg i := by fin_cases i <;> simp [parityNeg]
    rw [hs]
    have : (((-x) 2 : ℝ) : ℂ) = -(x 2 : ℂ) := by simp
    rw [this]
    linear_combination -(star (hydrogenN2State a₀ i x) * ↑(x 2) * hydrogenN2State a₀ j x) * hp
  · have hr : parityRot i * parityRot j = -1 := by
      fin_cases i <;> fin_cases j <;> simp_all [parityNeg, parityRot]
    refine integral_eq_zero_of_odd rotPi fun x ↦ ?_
    simp only [state_rot, star_mul']
    have hs : star (parityRot i) = parityRot i := by fin_cases i <;> simp [parityRot]
    rw [hs, (rotPi_apply x).2.2]
    linear_combination (star (hydrogenN2State a₀ i x) * ↑(x 2) * hydrogenN2State a₀ j x) * hr


/-- The radial profile `(2 - r/a) e^{-r/a}`. -/
private def g (a r : ℝ) : ℝ := (2 - r / a) * Real.exp (-r / a)

private theorem integrable_g_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ³ ↦ g a ‖x‖ * ‖x‖ ^ 2) := by
  have := (integrable_fun_norm_addHaar (volume : Measure ℝ³) (f := fun r ↦ g a r * r ^ 2)).2
  refine this ?_
  rw [finrank_euclideanSpace_fin]
  have hI : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t / a)) (Ioi 0) := fun n ↦ by
    simpa [Real.rpow_natCast, neg_div, div_eq_inv_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := a⁻¹)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) one_pos (by positivity)
  have h4 := hI 4
  have h5 := hI 5
  have h45 : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ 4 * Real.exp (-t / a)) -
      1 / a * (t ^ 5 * Real.exp (-t / a))) (Ioi 0) := (h4.const_mul 2).sub (h5.const_mul (1 / a))
  refine h45.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [g, smul_eq_mul]
  ring

private theorem integral_g_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ³, g a ‖x‖ * ‖x‖ ^ 2 = -288 * π * a ^ 5 := by
  have h := integral_fun_norm_addHaar (volume : Measure ℝ³) (fun r ↦ g a r * r ^ 2)
  rw [h, finrank_euclideanSpace_fin]
  have hball : (volume : Measure ℝ³).real (ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
  rw [hball]
  have hI : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t / a)) (Ioi 0) := fun n ↦ by
    simpa [Real.rpow_natCast, neg_div, div_eq_inv_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := a⁻¹)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) one_pos (by positivity)
  have h4 := hI 4
  have h5 := hI 5
  have hint : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (g a y * y ^ 2) =
      2 * (∫ y in Ioi (0 : ℝ), y ^ 4 * Real.exp (-y / a)) -
        (1 / a) * (∫ y in Ioi (0 : ℝ), y ^ 5 * Real.exp (-y / a)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h4.const_mul 2)
      (h5.const_mul (1 / a))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [g, smul_eq_mul]
    ring
  have hG : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t / a) =
      n.factorial * a ^ (n + 1) := fun n ↦ by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1 / a)
      (by positivity) (by positivity)
    have h1 : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
    simp only [h1, Real.rpow_natCast, one_div_one_div] at h
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      Nat.cast_succ, Real.Gamma_nat_eq_factorial] at h
    rw [mul_comm, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2
    field_simp
  rw [hint, hG 4, hG 5]
  simp [Nat.factorial]
  field_simp
  ring

private theorem integrable_g_mul_sq_coord {a : ℝ} (ha : 0 < a) (k : Fin 3) :
    Integrable (fun x : ℝ³ ↦ g a ‖x‖ * x k ^ 2) := by
  have hg : Continuous fun x : ℝ³ ↦ g a ‖x‖ := by
    unfold g
    fun_prop
  refine (integrable_g_mul_norm_sq ha).mono
    (hg.mul ((PiLp.continuous_apply 2 _ k).pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hk : x k ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x k) 2
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

/-- Swapping coordinates `k` and `2`. -/
private def swapCoord (k : Fin 3) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k 2)

private theorem integral_g_mul_sq_coord_eq {a : ℝ} (k : Fin 3) :
    ∫ x : ℝ³, g a ‖x‖ * x k ^ 2 = ∫ x : ℝ³, g a ‖x‖ * x 2 ^ 2 := by
  have h := ((swapCoord k).measurePreserving).integral_comp
    (swapCoord k).toHomeomorph.measurableEmbedding (fun x : ℝ³ ↦ g a ‖x‖ * x 2 ^ 2)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [LinearIsometryEquiv.norm_map, swapCoord, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft'_apply, Equiv.swap_apply_right]

private theorem integral_g_mul_sq_coord_two {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ³, g a ‖x‖ * x 2 ^ 2 = -96 * π * a ^ 5 := by
  have hsum : ∫ x : ℝ³, g a ‖x‖ * ‖x‖ ^ 2 =
      ∫ x : ℝ³, (g a ‖x‖ * x 0 ^ 2 + g a ‖x‖ * x 1 ^ 2 + g a ‖x‖ * x 2 ^ 2) := by
    congr 1
    funext x
    have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq x
    rw [hx]
    ring
  have h01 : Integrable (fun x : ℝ³ ↦ g a ‖x‖ * x 0 ^ 2 + g a ‖x‖ * x 1 ^ 2) :=
    (integrable_g_mul_sq_coord ha 0).add (integrable_g_mul_sq_coord ha 1)
  rw [integral_add h01 (integrable_g_mul_sq_coord ha 2),
    integral_add (integrable_g_mul_sq_coord ha 0) (integrable_g_mul_sq_coord ha 1),
    integral_g_mul_norm_sq ha, integral_g_mul_sq_coord_eq 0, integral_g_mul_sq_coord_eq 1] at hsum
  linarith


private theorem key_const {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt (4 * π))) *
      (1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) * Real.sqrt (3 / (4 * π)) / a₀) *
        (-96 * π * a₀ ^ 5) = -3 * a₀ := by
  have hπ : 0 < π := Real.pi_pos
  have ha3 : Real.sqrt (a₀ ^ 3) ^ 2 = a₀ ^ 3 := Real.sq_sqrt (by positivity)
  have h4π : Real.sqrt (4 * π) ^ 2 = 4 * π := Real.sq_sqrt (by positivity)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h34 : Real.sqrt (3 / (4 * π)) = Real.sqrt 3 / Real.sqrt (4 * π) :=
    Real.sqrt_div' 3 (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hsa : 0 < Real.sqrt (a₀ ^ 3) := by positivity
  have hs4 : 0 < Real.sqrt (4 * π) := by positivity
  rw [h6, h34]
  field_simp
  rw [ha3, h2, h4π]
  ring

private theorem integrand_zero_one (a₀ : ℝ) (x : ℝ³) :
    star (hydrogenN2State a₀ 0 x) * (x 2 : ℂ) * hydrogenN2State a₀ 1 x =
      ((((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt (4 * π))) *
        (1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) * Real.sqrt (3 / (4 * π)) / a₀)) *
          (g a₀ ‖x‖ * x 2 ^ 2) : ℝ) : ℂ) := by
  rw [state_zero, state_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  unfold g
  rw [show -‖x‖ / a₀ = -(‖x‖ / a₀) / 2 + -(‖x‖ / a₀) / 2 by ring, Real.exp_add]
  ring

private theorem zMatrixElement_zero_one {a₀ : ℝ} (ha₀ : 0 < a₀) :
    zMatrixElement a₀ 0 1 = ((-3 * a₀ : ℝ) : ℂ) := by
  simp only [zMatrixElement, integrand_zero_one]
  rw [integral_complex_ofReal, integral_const_mul, integral_g_mul_sq_coord_two ha₀,
    key_const ha₀]

private theorem zMatrixElement_one_zero {a₀ : ℝ} (ha₀ : 0 < a₀) :
    zMatrixElement a₀ 1 0 = ((-3 * a₀ : ℝ) : ℂ) := by
  rw [← zMatrixElement_zero_one ha₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [state_zero, state_one, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem zMatrixElement_eq {a₀ : ℝ} (ha₀ : 0 < a₀) (i j : Fin 4) :
    zMatrixElement a₀ i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ((-3 * a₀ : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact zMatrixElement_zero_one ha₀
    · exact zMatrixElement_one_zero ha₀
  · exact zMatrixElement_eq_zero a₀ h

private theorem starkSecularMatrix_apply (a₀ e ℰ : ℝ) (i j : Fin 4) :
    starkSecularMatrix a₀ e ℰ i j = ((e * ℰ : ℝ) : ℂ) * zMatrixElement a₀ i j := by
  rw [starkSecularMatrix, zMatrixElement, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  push_cast
  ring

private theorem mulVec_eigen {a₀ : ℝ} (ha₀ : 0 < a₀) (e ℰ : ℝ) :
    starkSecularMatrix a₀ e ℰ *ᵥ ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] =
        ((3 * e * a₀ * ℰ : ℝ) : ℂ) • ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] ∧
      starkSecularMatrix a₀ e ℰ *ᵥ ![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0] =
        ((-3 * e * a₀ * ℰ : ℝ) : ℂ) • ![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0] ∧
      starkSecularMatrix a₀ e ℰ *ᵥ Pi.single 2 1 = 0 ∧
      starkSecularMatrix a₀ e ℰ *ᵥ Pi.single 3 1 = 0 := by
  have hM : ∀ i j, starkSecularMatrix a₀ e ℰ i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ((e * ℰ : ℝ) : ℂ) * ((-3 * a₀ : ℝ) : ℂ) else 0 := by
    intro i j
    rw [starkSecularMatrix_apply, zMatrixElement_eq ha₀]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, hM, Pi.single_apply] <;> ring

/-! ### Dipole moments of the mixed states -/

/-- Flipping the sign of coordinate `k`. -/
private def flipCoord (k : Fin 3) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flipCoord_apply (k i : Fin 3) (x : ℝ³) :
    flipCoord k x i = if i = k then -x i else x i := by
  by_cases h : i = k <;> simp [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply, h]

private theorem state_flip {k : Fin 3} (hk : k ≠ 2) (a₀ : ℝ) {i : Fin 4} (hi : i = 0 ∨ i = 1)
    (x : ℝ³) : hydrogenN2State a₀ i (flipCoord k x) = hydrogenN2State a₀ i x := by
  have hn : ‖flipCoord k x‖ = ‖x‖ := (flipCoord k).norm_map x
  have h2 : flipCoord k x 2 = x 2 := by rw [flipCoord_apply]; simp [Ne.symm hk]
  rcases hi with rfl | rfl
  · simp [state_zero, hn]
  · simp [state_one, hn, h2]

private theorem integrable_norm_pow_mul_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ³ ↦ ‖x‖ ^ n * Real.exp (-‖x‖ / a)) := by
  refine (integrable_fun_norm_addHaar (volume : Measure ℝ³)
    (f := fun r ↦ r ^ n * Real.exp (-r / a))).2 ?_
  rw [finrank_euclideanSpace_fin]
  have hI : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-t / a)) (Ioi 0) := fun m ↦ by
    simpa [Real.rpow_natCast, neg_div, div_eq_inv_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1) (b := a⁻¹)
        (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) one_pos (by positivity)
  refine (hI (n + 2)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  ring

private theorem integrand_zero_zero (a₀ : ℝ) (x : ℝ³) :
    star (hydrogenN2State a₀ 0 x) * (x 2 : ℂ) * hydrogenN2State a₀ 0 x =
      ((((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt (4 * π))) ^ 2) *
          ((2 - ‖x‖ / a₀) ^ 2 * Real.exp (-‖x‖ / a₀) * x 2) : ℝ) : ℂ) := by
  rw [state_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [show -‖x‖ / a₀ = -(‖x‖ / a₀) / 2 + -(‖x‖ / a₀) / 2 by ring, Real.exp_add]
  ring

private theorem integrand_one_one (a₀ : ℝ) (x : ℝ³) :
    star (hydrogenN2State a₀ 1 x) * (x 2 : ℂ) * hydrogenN2State a₀ 1 x =
      ((((1 / Real.sqrt (a₀ ^ 3) * (1 / (2 * Real.sqrt 6)) * Real.sqrt (3 / (4 * π)) / a₀) ^ 2) *
          (Real.exp (-‖x‖ / a₀) * x 2 ^ 3) : ℝ) : ℂ) := by
  rw [state_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [show -‖x‖ / a₀ = -(‖x‖ / a₀) / 2 + -(‖x‖ / a₀) / 2 by ring, Real.exp_add]
  ring

/-- The products `ψᵢ z ψⱼ` for `i, j ∈ {0, 1}` are integrable. -/
private theorem integrable_integrand {a₀ : ℝ} (ha₀ : 0 < a₀) {i j : Fin 4}
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    Integrable (fun x : ℝ³ ↦ star (hydrogenN2State a₀ i x) * (x 2 : ℂ) *
      hydrogenN2State a₀ j x) := by
  have hb1 := integrable_norm_pow_mul_exp ha₀ 1
  have hb2 := integrable_norm_pow_mul_exp ha₀ 2
  have hb3 := integrable_norm_pow_mul_exp ha₀ 3
  have hxr : ∀ x : ℝ³, |x 2| ≤ ‖x‖ := fun x ↦ by simpa using PiLp.norm_apply_le x 2
  have hbound : Integrable (fun x : ℝ³ ↦ 4 * (‖x‖ ^ 1 * Real.exp (-‖x‖ / a₀)) +
      4 / a₀ * (‖x‖ ^ 2 * Real.exp (-‖x‖ / a₀)) + 1 / a₀ ^ 2 * (‖x‖ ^ 3 * Real.exp (-‖x‖ / a₀))) :=
    ((hb1.const_mul 4).add (hb2.const_mul (4 / a₀))).add (hb3.const_mul (1 / a₀ ^ 2))
  have h00 : Integrable (fun x : ℝ³ ↦ (2 - ‖x‖ / a₀) ^ 2 * Real.exp (-‖x‖ / a₀) * x 2) := by
    refine Integrable.mono' hbound (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hr : 0 ≤ ‖x‖ / a₀ := by positivity
    have hsq : (2 - ‖x‖ / a₀) ^ 2 ≤ (2 + ‖x‖ / a₀) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.exp_pos _).le]
    calc (2 - ‖x‖ / a₀) ^ 2 * Real.exp (-‖x‖ / a₀) * |x 2|
        ≤ (2 + ‖x‖ / a₀) ^ 2 * Real.exp (-‖x‖ / a₀) * ‖x‖ := by
          gcongr
          exact hxr x
      _ = _ := by field_simp; ring
  have h11 : Integrable (fun x : ℝ³ ↦ Real.exp (-‖x‖ / a₀) * x 2 ^ 3) := by
    refine Integrable.mono' hb3 (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hxr x) 3)
      (Real.exp_pos _).le
  have h01 := integrable_g_mul_sq_coord ha₀ 2
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [integrand_zero_zero]
    exact (h00.const_mul _).ofReal
  · simp only [integrand_zero_one]
    exact (h01.const_mul _).ofReal
  · have : (fun x : ℝ³ ↦ star (hydrogenN2State a₀ 1 x) * (x 2 : ℂ) * hydrogenN2State a₀ 0 x) =
        fun x ↦ star (hydrogenN2State a₀ 0 x) * (x 2 : ℂ) * hydrogenN2State a₀ 1 x := by
      funext x
      simp only [state_zero, state_one, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [this]
    simp only [integrand_zero_one]
    exact (h01.const_mul _).ofReal
  · simp only [integrand_one_one]
    exact (h11.const_mul _).ofReal

/-- The `k`-th dipole component (`k = 0, 1`) of `(ψ₂₀₀ + s ψ₂₁₀)/√2` vanishes. -/
private theorem dipole_xy {a₀ : ℝ} (e s : ℝ) {k : Fin 3} (hk : k ≠ 2) :
    ∫ x : ℝ³, star ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
      ((-e * x k : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) /
        Real.sqrt 2) = 0 := by
  refine integral_eq_zero_of_odd (flipCoord k) fun x ↦ ?_
  rw [state_flip hk a₀ (Or.inl rfl), state_flip hk a₀ (Or.inr rfl), flipCoord_apply]
  simp only
  push_cast
  ring

/-- The `z` dipole component of `(ψ₂₀₀ + s ψ₂₁₀)/√2` is `3 e s a₀`. -/
private theorem dipole_z {a₀ : ℝ} (ha₀ : 0 < a₀) (e s : ℝ) :
    ∫ x : ℝ³, star ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
      ((-e * x 2 : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) /
        Real.sqrt 2) = ((3 * e * s * a₀ : ℝ) : ℂ) := by
  set F : Fin 4 → Fin 4 → ℝ³ → ℂ := fun i j x ↦
    star (hydrogenN2State a₀ i x) * (x 2 : ℂ) * hydrogenN2State a₀ j x with hF
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hpt : ∀ x : ℝ³,
      star ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
        ((-e * x 2 : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) /
          Real.sqrt 2) =
      ((-e / 2 : ℝ) : ℂ) * (F 0 0 x + (s : ℂ) * F 0 1 x + (s : ℂ) * F 1 0 x +
        (s : ℂ) ^ 2 * F 1 1 x) := by
    intro x
    simp only [hF, star_div₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [h2]
    push_cast
    ring
  simp_rw [hpt]
  have i00 := integrable_integrand ha₀ (i := 0) (j := 0) (Or.inl rfl) (Or.inl rfl)
  have i01 := integrable_integrand ha₀ (i := 0) (j := 1) (Or.inl rfl) (Or.inr rfl)
  have i10 := integrable_integrand ha₀ (i := 1) (j := 0) (Or.inr rfl) (Or.inl rfl)
  have i11 := integrable_integrand ha₀ (i := 1) (j := 1) (Or.inr rfl) (Or.inr rfl)
  have ia : Integrable (fun x ↦ F 0 0 x + (s : ℂ) * F 0 1 x) := i00.add (i01.const_mul _)
  have ib : Integrable (fun x ↦ F 0 0 x + (s : ℂ) * F 0 1 x + (s : ℂ) * F 1 0 x) :=
    ia.add (i10.const_mul _)
  rw [integral_const_mul, integral_add ib (i11.const_mul _), integral_add ia (i10.const_mul _),
    integral_add i00 (i01.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  have e00 : ∫ x, F 0 0 x = 0 := (zMatrixElement_eq ha₀ 0 0).trans (by simp)
  have e01 : ∫ x, F 0 1 x = ((-3 * a₀ : ℝ) : ℂ) := (zMatrixElement_eq ha₀ 0 1).trans (by simp)
  have e10 : ∫ x, F 1 0 x = ((-3 * a₀ : ℝ) : ℂ) := (zMatrixElement_eq ha₀ 1 0).trans (by simp)
  have e11 : ∫ x, F 1 1 x = 0 := (zMatrixElement_eq ha₀ 1 1).trans (by simp)
  rw [e00, e01, e10, e11]
  push_cast
  ring

/-- The eigenvectors `(1, ∓1, 0, 0)/√2`, `e₂`, `e₃`, as the columns of a unitary matrix. -/
private theorem eigenbasis_unitary :
    star (Matrix.of ![![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0],
        ![-(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]) *
      Matrix.of ![![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0],
        ![-(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> rw [h2] <;> norm_num

/-- The dipole moment components of `(ψ₂₀₀ + s ψ₂₁₀)/√2`. -/
private theorem dipole {a₀ : ℝ} (ha₀ : 0 < a₀) (e s : ℝ) (k : Fin 3) :
    ∫ x : ℝ³, star ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
      ((-e * x k : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x + s * hydrogenN2State a₀ 1 x) /
        Real.sqrt 2) = if k = 2 then ((3 * e * s * a₀ : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    exact dipole_z ha₀ e s
  · exact dipole_xy e s hk

/-- **Linear Stark effect in the $n = 2$ manifold of hydrogen.** Let $a_0 > 0$ be the Bohr radius
and $e, \mathcal{E} \in \mathbb{R}$, and let $\psi_0, \psi_1, \psi_2, \psi_3$ be the states
$|2,0,0\rangle$, $|2,1,0\rangle$, $|2,1,1\rangle$ and $|2,1,-1\rangle$ of hydrogen on
$\mathbb{R}^3$ (`hydrogenN2State`).

1. Among the matrix elements $\langle i | z | j \rangle = \int \overline{\psi_i}\, z\, \psi_j$
   (`zMatrixElement`), the only nonzero ones are
   $\langle 2,0,0 | z | 2,1,0 \rangle = \langle 2,1,0 | z | 2,0,0 \rangle = -3a_0$.
2. The secular matrix $M$ of $H_S = e\mathcal{E}z$ on these states (`starkSecularMatrix`) satisfies
   $M v_+ = 3ea_0\mathcal{E}\, v_+$ and $M v_- = -3ea_0\mathcal{E}\, v_-$ for the coefficient
   vectors $v_\pm = (1, \mp1, 0, 0)/\sqrt2$ of $(|2,0,0\rangle \mp |2,1,0\rangle)/\sqrt2$, and
   $M e_2 = M e_3 = 0$ for the coefficient vectors $e_2$, $e_3$ of $|2,1,1\rangle$ and
   $|2,1,-1\rangle$. The matrix with columns $v_+, v_-, e_2, e_3$ is unitary, so these vectors
   form an orthonormal eigenbasis of $M$, with eigenvalues $3ea_0\mathcal{E}$,
   $-3ea_0\mathcal{E}$, $0$ and $0$.
3. The dipole moment $\int \overline{\psi}\,(-e\mathbf{r})\,\psi$ of
   $\psi = (\psi_0 - \psi_1)/\sqrt2$ is $(0, 0, -3ea_0)$, and that of
   $\psi = (\psi_0 + \psi_1)/\sqrt2$ is $(0, 0, 3ea_0)$.

Source: [J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics* (Section 5.2.1,
pp. 303–305) (not read; unverified)][sakurai2020modern]. -/
theorem linear_stark_effect_n2 {a₀ : ℝ} (ha₀ : 0 < a₀) (e ℰ : ℝ) :
    (∀ i j : Fin 4, zMatrixElement a₀ i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ((-3 * a₀ : ℝ) : ℂ) else 0) ∧
    starkSecularMatrix a₀ e ℰ *ᵥ ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] =
      ((3 * e * a₀ * ℰ : ℝ) : ℂ) • ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] ∧
    starkSecularMatrix a₀ e ℰ *ᵥ ![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0] =
      ((-3 * e * a₀ * ℰ : ℝ) : ℂ) • ![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0] ∧
    starkSecularMatrix a₀ e ℰ *ᵥ Pi.single 2 1 = 0 ∧
    starkSecularMatrix a₀ e ℰ *ᵥ Pi.single 3 1 = 0 ∧
    star (Matrix.of ![![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0],
        ![-(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]) *
      Matrix.of ![![(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0],
        ![-(1 / Real.sqrt 2 : ℂ), 1 / Real.sqrt 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] = 1 ∧
    (∀ k : Fin 3, ∫ x : ℝ³,
      star ((hydrogenN2State a₀ 0 x - hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
        ((-e * x k : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x - hydrogenN2State a₀ 1 x) /
          Real.sqrt 2) = if k = 2 then ((-3 * e * a₀ : ℝ) : ℂ) else 0) ∧
    (∀ k : Fin 3, ∫ x : ℝ³,
      star ((hydrogenN2State a₀ 0 x + hydrogenN2State a₀ 1 x) / Real.sqrt 2) *
        ((-e * x k : ℝ) : ℂ) * ((hydrogenN2State a₀ 0 x + hydrogenN2State a₀ 1 x) /
          Real.sqrt 2) = if k = 2 then ((3 * e * a₀ : ℝ) : ℂ) else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := mulVec_eigen ha₀ e ℰ
  refine ⟨zMatrixElement_eq ha₀, h1, h2, h3, h4, eigenbasis_unitary, fun k ↦ ?_, fun k ↦ ?_⟩
  · have := dipole ha₀ e (-1) k
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at this
    rw [this]
    split_ifs <;> push_cast <;> ring
  · have := dipole ha₀ e 1 k
    simp only [Complex.ofReal_one, one_mul] at this
    rw [this]
    split_ifs <;> push_cast <;> ring

end PhyslibExt.QuantumMechanics.LinearStarkHydrogen
