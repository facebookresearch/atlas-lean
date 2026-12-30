/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSLowerBound
public import MathlibExt.Probability.Geometry.KLSPoincareCheeger
public import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Geometry.LogConcaveUniform
import MathlibExt.Probability.Geometry.ThinShellMoments
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.LinearCombination

/-!
# The KLS constant against the thin-shell variance constant

This module bounds the square of the dimensional KLS constant by a squared logarithm of the
dimension times the thin-shell variance constant `Σ`.

## Main results

* `MathlibExt.Probability.KLS.kls_le_thinShell_variance_log_squared`: there is a real `C > 0` such
  that the dimensional KLS constant `ψ_n` satisfies `ψ_n² ≤ C (log n)² Σ` for every integer
  `n ≥ 3`. The proof gives `C = 25344²`.

## Proof

If `Σ = ∞` the right-hand side is infinite. Otherwise `Σ = σ` is real and `σ ≥ 1`.

* Take an orthonormal projection of a centred Gaussian tilt of a log-concave law, scaled to have
  covariance at most `1 / 2`. Adding independent Gaussian noise that completes the covariance to
  the identity gives an isotropic log-concave law. The thin-shell bound for that law controls the
  third moments of every tilt.
* The expectation of a function under the tilt by `exp (⟪c, x⟫ - s ‖x‖² / 2)` solves a heat
  equation with drift in `(c, s)`. A maximum principle for this equation controls the traces of
  the powers of the covariance matrix for a short time. It also bounds the variance of a function
  with values in `[0, 1]` and Lipschitz gradient, under the tilt at a time `s > 0`, by
  `s ^ (-1 / 2)` times the integral of the norm of its gradient.
* For an isotropic law cut to a large ball these facts give
  `min (∫ f) (∫ (1 - f)) ≤ 12672 √σ log n ∫ ‖∇f‖ + 16 ∫ f (1 - f)` for functions `f` with values in
  `[0, 1]` and Lipschitz gradient. Functions for which one of the two integrals is below `n⁻⁷` need
  a separate barrier. Letting the radius tend to infinity removes the cut.
* A mollified distance cutoff of a set `A` turns this inequality into a lower bound for the growth
  of the mass of the closed enlargements of `A`, hence for its outer Minkowski boundary measure.

Source: proof derived here for the comparison stated in `WantedExt.Probability.KLSBoundsWanted`
(A. Jambulapati, Y. T. Lee and S. S. Vempala, "A slightly improved bound for the KLS constant",
arXiv:2208.11644v1 (2022), KLS/thin-shell comparison (not read; unverified)).
-/

open MeasureTheory Finset Matrix
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma mul_pow_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    x ^ a * y ^ b + y ^ a * x ^ b ≤ x ^ (a + b) + y ^ (a + b) := by
  have h : 0 ≤ (x ^ a - y ^ a) * (x ^ b - y ^ b) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h a))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx h b))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h a))
        (sub_nonneg.mpr (pow_le_pow_left₀ hy h b))
  rw [pow_add, pow_add]
  linarith

private lemma trace_diagonal_mul (d e : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ i j, K i j = K j i) :
    trace (diagonal d * K * diagonal e * K) = ∑ i, ∑ j, d i * e j * K i j ^ 2 := by
  simp only [trace, diag_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, hK j i]
  ring

/-- Second-order perturbation bound for traces of powers. -/
private lemma trace_pow_mul_le {A H : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hH : ∀ i j, H i j = H j i) (a b : ℕ) :
    trace (A ^ a * H * A ^ b * H) ≤ trace (A ^ (a + b) * H * H) := by
  obtain ⟨U, d, hU, hU', hd, hAd⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧ A = U * diagonal d * Uᵀ := by
    refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, ?_, hA.eigenvalues_nonneg, ?_⟩
    · have h := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    · have h := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
      rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    · have h := hA.1.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h
  let K := Uᵀ * H * U
  have hHt : Hᵀ = H := by ext i j; exact hH j i
  have hK (i j) : K i j = K j i := by
    have h : Kᵀ = K := by simp [K, transpose_mul, hHt, Matrix.mul_assoc]
    exact (congrFun (congrFun h j) i)
  have hpow (k : ℕ) : A ^ k = U * diagonal (fun i => d i ^ k) * Uᵀ := by
    induction k with
    | zero => simp [hU', diagonal_one]
    | succ k ih =>
      rw [pow_succ, ih, hAd]
      calc U * diagonal (fun i => d i ^ k) * Uᵀ * (U * diagonal d * Uᵀ)
          = U * diagonal (fun i => d i ^ k) * (Uᵀ * U) * diagonal d * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
            simp only [pow_succ]
  have htr (k m : ℕ) : trace (A ^ k * H * A ^ m * H) =
      ∑ i, ∑ j, d i ^ k * d j ^ m * K i j ^ 2 := by
    rw [← trace_diagonal_mul _ _ K hK, hpow, hpow]
    calc _ = trace (U * (diagonal (fun i => d i ^ k) * (Uᵀ * H * U) *
          diagonal (fun i => d i ^ m) * Uᵀ * H)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [trace_mul_comm]
        simp only [K, Matrix.mul_assoc]
  have h0 : trace (A ^ (a + b) * H * H) = ∑ i, ∑ j, d i ^ (a + b) * K i j ^ 2 := by
    simpa using htr (a + b) 0
  rw [htr, h0]
  have hs (f : Fin n → Fin n → ℝ) :
      2 * ∑ i, ∑ j, f i j * K i j ^ 2 = ∑ i, ∑ j, (f i j + f j i) * K i j ^ 2 := by
    have h : ∑ i, ∑ j, f i j * K i j ^ 2 = ∑ i, ∑ j, f j i * K i j ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hK j i]
    rw [two_mul]
    nth_rewrite 2 [h]
    simp only [← sum_add_distrib, add_mul]
  have h1 := hs fun i j => d i ^ a * d j ^ b
  have h2 := hs fun i _ => d i ^ (a + b)
  have h3 : ∑ i, ∑ j, (d i ^ a * d j ^ b + d j ^ a * d i ^ b) * K i j ^ 2 ≤
      ∑ i, ∑ j, (d i ^ (a + b) + d j ^ (a + b)) * K i j ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_pow_add_le (hd i) (hd j) a b) (sq_nonneg _)
  linarith

/-- First derivative of a matrix power in the direction `H`. -/
private def powGrad (A H : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | k + 1 => powGrad A H k * A + A ^ k * H

/-- Generator of a matrix power, for a matrix with generator `D` and gradients `H`. -/
private def powGen (A D : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | k + 1 => powGen A D H k * A + A ^ k * D + ∑ m, powGrad A (H m) k * H m

private lemma trace_powGrad_le {A H : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hH : ∀ i j, H i j = H j i) (k i j : ℕ) :
    trace (A ^ j * powGrad A H k * A ^ i * H) ≤ k * trace (A ^ (i + j + k - 1) * H * H) := by
  induction k generalizing i j with
  | zero => simp [powGrad]
  | succ k ih =>
    have h1 := ih (i + 1) j
    have h2 := trace_pow_mul_le hA hH (j + k) i
    have h3 : A ^ j * powGrad A H (k + 1) * A ^ i * H =
        A ^ j * powGrad A H k * A ^ (i + 1) * H + A ^ (j + k) * H * A ^ i * H := by
      simp only [powGrad, pow_succ', pow_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [show i + 1 + j + k - 1 = i + j + k by omega] at h1
    rw [show j + k + i = i + j + k by omega] at h2
    rw [h3, trace_add, show i + j + (k + 1) - 1 = i + j + k by omega]
    push_cast
    linarith

private lemma trace_powGen_le {A D : Matrix (Fin n) (Fin n) ℝ}
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hH : ∀ m i j, H m i j = H m j i) (k j : ℕ) :
    trace (A ^ j * powGen A D H k) ≤ k * trace (A ^ (j + k - 1) * D) +
      k * (k - 1) / 2 * ∑ m, trace (A ^ (j + k - 2) * H m * H m) := by
  induction k generalizing j with
  | zero => simp [powGen]
  | succ k ih =>
    have h1 := ih (j + 1)
    have h2 : ∑ m, trace (A ^ j * powGrad A (H m) k * H m) ≤
        k * ∑ m, trace (A ^ (j + k - 1) * H m * H m) := by
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      have h := trace_powGrad_le hA (hH m) k 0 j
      simpa using h
    have h3 : trace (A ^ j * powGen A D H (k + 1)) = trace (A ^ (j + 1) * powGen A D H k) +
        trace (A ^ (j + k) * D) + ∑ m, trace (A ^ j * powGrad A (H m) k * H m) := by
      simp only [powGen, Matrix.mul_add, trace_add, Matrix.mul_sum, trace_sum]
      congr 1
      · congr 1
        · rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
        · rw [← Matrix.mul_assoc, ← pow_add]
      · exact sum_congr rfl fun m _ => by rw [Matrix.mul_assoc]
    rw [show j + 1 + k - 1 = j + k by omega, show j + 1 + k - 2 = j + k - 1 by omega] at h1
    rw [h3, show j + (k + 1) - 1 = j + k by omega, show j + (k + 1) - 2 = j + k - 1 by omega]
    push_cast
    linarith

/-- The field `u` has gradient `g` and localization generator `l` (with drift `b`) at `(c, t)`. -/
private def HasGen (b : Fin n → ℝ) (c : E) (t : ℝ) (u : E → ℝ → ℝ) (g : Fin n → ℝ) (l : ℝ) :
    Prop :=
  ∃ (r : ℝ) (w : Fin n → ℝ → ℝ) (h : Fin n → ℝ), HasDerivAt (u c) r t ∧
    (∀ i s, HasDerivAt (fun y => u (c + EuclideanSpace.single i y) t) (w i s) s) ∧
    (∀ i, w i 0 = g i) ∧ (∀ i, HasDerivAt (w i) (h i) 0) ∧ l = r + ∑ i, (h i / 2 + b i * g i)

variable {b : Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}

private lemma shift_zero (c : E) (i : Fin n) : c + EuclideanSpace.single i (0 : ℝ) = c := by
  have h : EuclideanSpace.single i (0 : ℝ) = 0 := by ext j; simp
  rw [h, add_zero]

private lemma hasGen_const (r : ℝ) : HasGen b c t (fun _ _ => r) 0 0 :=
  ⟨0, fun _ _ => 0, 0, hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _, fun _ => rfl,
    fun _ => hasDerivAt_const _ _, by simp⟩

private lemma HasGen.mul {u v : E → ℝ → ℝ} {g g' : Fin n → ℝ} {l l' : ℝ}
    (hu : HasGen b c t u g l) (hv : HasGen b c t v g' l') :
    HasGen b c t (fun x s => u x s * v x s) (fun i => g i * v c t + u c t * g' i)
      (l * v c t + u c t * l' + ∑ i, g i * g' i) := by
  obtain ⟨r, w, h, h1, h2, h3, h4, rfl⟩ := hu
  obtain ⟨r', w', h', h1', h2', h3', h4', rfl⟩ := hv
  refine ⟨r * v c t + u c t * r', fun i s => w i s * v (c + EuclideanSpace.single i s) t +
    u (c + EuclideanSpace.single i s) t * w' i s,
    fun i => h i * v c t + 2 * (g i * g' i) + u c t * h' i, h1.mul h1',
    fun i s => (h2 i s).mul (h2' i s), fun i => ?_, fun i => ?_, ?_⟩
  · simp only [shift_zero, h3, h3']
  · have hd := ((h4 i).mul (h2' i 0)).add ((h2 i 0).mul (h4' i))
    simp only [shift_zero, h3, h3'] at hd
    refine hd.congr_deriv ?_
    ring
  · rw [add_mul, mul_add, sum_mul, mul_sum]
    have h5 : ∑ i, ((h i * v c t + 2 * (g i * g' i) + u c t * h' i) / 2 +
        b i * (g i * v c t + u c t * g' i)) = (∑ i, (h i / 2 + b i * g i) * v c t) +
        (∑ i, u c t * (h' i / 2 + b i * g' i)) + ∑ i, g i * g' i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h5]
    ring

private lemma HasGen.sum {ι : Type*} (s : Finset ι) {u : ι → E → ℝ → ℝ} {g : ι → Fin n → ℝ}
    {l : ι → ℝ} (h : ∀ k, HasGen b c t (u k) (g k) (l k)) :
    HasGen b c t (fun x y => ∑ k ∈ s, u k x y) (fun i => ∑ k ∈ s, g k i) (∑ k ∈ s, l k) := by
  choose r w d h1 h2 h3 h4 h5 using h
  refine ⟨∑ k ∈ s, r k, fun i y => ∑ k ∈ s, w k i y, fun i => ∑ k ∈ s, d k i,
    HasDerivAt.fun_sum fun k _ => h1 k, fun i y => HasDerivAt.fun_sum fun k _ => h2 k i y,
    fun i => sum_congr rfl fun k _ => h3 k i, fun i => HasDerivAt.fun_sum fun k _ => h4 k i, ?_⟩
  simp only [h5, sum_add_distrib, sum_div, mul_sum]
  rw [sum_comm (s := s), sum_comm (s := s)]

private lemma HasGen.pow_entry {A : E → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, HasGen b c t (fun x s => A x s i j) (fun m => H m i j) (D i j)) (k : ℕ)
    (i j : Fin n) : HasGen b c t (fun x s => (A x s ^ k) i j)
      (fun m => powGrad (A c t) (H m) k i j) (powGen (A c t) D H k i j) := by
  induction k generalizing i j with
  | zero => exact hasGen_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  | succ k ih =>
    have h := HasGen.sum univ fun l => (ih i l).mul (hA l j)
    convert h using 1
    · funext x s
      rw [pow_succ, Matrix.mul_apply]
    · funext m
      simp only [powGrad, Matrix.add_apply, Matrix.mul_apply, sum_add_distrib]
    · simp only [powGen, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, sum_add_distrib]
      rw [sum_comm (s := univ) (t := univ) (f := fun m l => powGrad (A c t) (H m) k i l * H m l j)]

/-- Trace powers of a positive semidefinite field with generator `D`: the drift term and the
second-order term. -/
private lemma HasGen.trace_pow {A : E → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, HasGen b c t (fun x s => A x s i j) (fun m => H m i j) (D i j))
    (hp : (A c t).PosSemidef) (hH : ∀ m i j, H m i j = H m j i) (k : ℕ) :
    ∃ l, HasGen b c t (fun x s => trace (A x s ^ k))
        (fun m => trace (powGrad (A c t) (H m) k)) l ∧
      l ≤ k * trace (A c t ^ (k - 1) * D) +
        k * (k - 1) / 2 * ∑ m, trace (A c t ^ (k - 2) * H m * H m) := by
  refine ⟨trace (powGen (A c t) D H k),
    HasGen.sum univ fun i => HasGen.pow_entry hA k i i, ?_⟩
  simpa using trace_powGen_le hp hH (D := D) k 0

private lemma trace_pow_mul_nonneg {A M : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (hM : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * M i j * v j) (k : ℕ) :
    0 ≤ trace (A ^ (2 * k) * M) := by
  have ht : Aᵀ = A := by ext i j; exact hA j i
  have hB : (A ^ k)ᵀ = A ^ k := by rw [transpose_pow, ht]
  have hB' (i j) : (A ^ k) i j = (A ^ k) j i := congrFun (congrFun hB j) i
  have h : trace (A ^ (2 * k) * M) = trace (A ^ k * M * A ^ k) := by
    rw [two_mul, pow_add, Matrix.mul_assoc, trace_mul_comm]
  rw [h]
  refine sum_nonneg fun l _ => (hM fun i => (A ^ k) l i).trans_eq ?_
  rw [diag_apply, Matrix.mul_apply, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun i _ => by rw [hB' j l]

/-- The generator of `trace (A ^ (2 k + 2))` when `A` has generator `-A ^ 2` and the squares of
its gradients are dominated by `K A`. -/
private lemma HasGen.trace_pow_le {A : E → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hA : ∀ i j, HasGen b c t (fun x s => A x s i j) (fun m => H m i j)
      ((-(A c t * A c t)) i j))
    (hp : (A c t).PosSemidef) (hH : ∀ m i j, H m i j = H m j i)
    (hK : ∀ v : Fin n → ℝ, ∑ m, ∑ i, (∑ j, H m i j * v j) ^ 2 ≤
      K * ∑ i, ∑ j, v i * A c t i j * v j) (k : ℕ) :
    ∃ l, HasGen b c t (fun x s => trace (A x s ^ (2 * k + 2)))
        (fun m => trace (powGrad (A c t) (H m) (2 * k + 2))) l ∧
      l ≤ (k + 1) * (2 * k + 1) * (K * trace (A c t ^ (2 * k + 1))) := by
  obtain ⟨l, hl, hle⟩ := HasGen.trace_pow hA hp hH (2 * k + 2)
  refine ⟨l, hl, ?_⟩
  have hs (i j) : A c t i j = A c t j i := by
    have h := hp.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact congrFun (congrFun h j) i
  have h1 : trace (A c t ^ (2 * k + 2 - 1) * -(A c t * A c t)) ≤ 0 := by
    have h := trace_pow_mul_nonneg hs (M := A c t ^ 3) (fun v => ?_) k
    · rw [Matrix.mul_neg, trace_neg, neg_nonpos]
      convert h using 2
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ← sq, ← pow_add, ← pow_add]
    · have h3 := (hp.pow 3).dotProduct_mulVec_nonneg v
      simpa [dotProduct, mulVec, mul_sum, mul_assoc] using h3
  have h2 : ∑ m, trace (A c t ^ (2 * k + 2 - 2) * H m * H m) ≤
      K * trace (A c t ^ (2 * k + 1)) := by
    have h := trace_pow_mul_nonneg hs (M := K • A c t - ∑ m, H m * H m) (fun v => ?_) k
    · rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, ← pow_succ,
        Matrix.mul_sum, trace_sum, sub_nonneg] at h
      simpa [Matrix.mul_assoc] using h
    · have h4 : ∑ i, ∑ j, v i * (K • A c t - ∑ m, H m * H m) i j * v j =
          K * (∑ i, ∑ j, v i * A c t i j * v j) - ∑ m, ∑ i, (∑ j, H m i j * v j) ^ 2 := by
        have h5 (m) : ∑ i, (∑ j, H m i j * v j) ^ 2 = ∑ i, ∑ j, v i * (H m * H m) i j * v j := by
          have h6 : ∑ i, ∑ j, v i * (H m * H m) i j * v j = v ⬝ᵥ (H m * H m) *ᵥ v := by
            simp [dotProduct, mulVec, mul_sum, mul_assoc]
          have h7 : (H m)ᵀ = H m := by ext i j; exact hH m j i
          rw [h6, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h7]
          simp [dotProduct, mulVec, sq]
        have h8 : ∑ m, ∑ i, (∑ j, H m i j * v j) ^ 2 =
            ∑ i, ∑ j, ∑ m, v i * (H m * H m) i j * v j := by
          rw [sum_congr rfl fun m _ => h5 m, sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
        rw [h8, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, mul_sub, sub_mul,
          mul_sum, sum_mul]
        ring
      rw [h4]
      exact sub_nonneg.mpr (hK v)
  have h3 : (0 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 2 : ℕ) : ℝ) - 1) / 2 := by
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : (0 : ℝ) ≤ 2 * k + 2 - 1 := by linarith
    positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have h5 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (2 * k + 2)) h1
  refine hle.trans ((add_le_add h5 h4).trans_eq ?_)
  push_cast
  ring

/-! ### Expectations under the localization flow -/

section Flow

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
include hS hμ

private lemma integrable_of_compact {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

private lemma param_deriv {F G : ℝ → E → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (hd : ∀ r x, HasDerivAt (fun s => F s x) (G r x) r)
    (r : ℝ) : HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G r x ∂μ) r := by
  have hF' (s) : Continuous (F s) := hF.comp (Continuous.prodMk_right s)
  have hG' (s) : Continuous (G s) := hG.comp (Continuous.prodMk_right s)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := r - 1) (b := r + 1)).prod hS).exists_bound_of_continuousOn
    hG.continuousOn
  have hm : Set.Icc (r - 1) (r + 1) ∈ nhds r := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) hm
    (Filter.Eventually.of_forall fun s => (hF' s).aestronglyMeasurable)
    (integrable_of_compact hS hμ (hF' r)) (hG' r).aestronglyMeasurable
    (hμ.mono fun x hx s hs => hC (s, x) ⟨hs, hx⟩) (integrable_const C)
    (Filter.Eventually.of_forall fun x s _ => hd s x)).2

variable [NeZero μ]

/-- Derivative of an expectation when the logarithm of the density varies. -/
private lemma tilt_deriv {F G : ℝ → E → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (hd : ∀ r x, HasDerivAt (fun s => F s x) (G r x) r)
    {f : E → ℝ} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (fun s => ∫ x, f x ∂μ.tilted (F s))
      ((∫ x, G r x * f x ∂μ.tilted (F r)) -
        (∫ x, f x ∂μ.tilted (F r)) * ∫ x, G r x ∂μ.tilted (F r)) r := by
  have he (s : ℝ) (g : E → ℝ) : ∫ x, g x ∂μ.tilted (F s) =
      (∫ x, Real.exp (F s x) * g x ∂μ) / ∫ x, Real.exp (F s x) ∂μ := by
    simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hF' (s) : Continuous (F s) := hF.comp (Continuous.prodMk_right s)
  have hz : (∫ x, Real.exp (F r x) ∂μ) ≠ 0 :=
    (integral_exp_pos (integrable_of_compact hS hμ (by have := hF' r; fun_prop))).ne'
  have h1 := param_deriv hS hμ (F := fun s x => Real.exp (F s x) * f x)
    (G := fun s x => Real.exp (F s x) * (G s x * f x))
    (by unfold Function.uncurry at *; fun_prop) (by unfold Function.uncurry at *; fun_prop)
    (fun s x => by simpa only [mul_assoc] using (hd s x).exp.mul_const (f x)) r
  have h2 := param_deriv hS hμ (F := fun s x => Real.exp (F s x))
    (G := fun s x => Real.exp (F s x) * G s x)
    (by unfold Function.uncurry at *; fun_prop) (by unfold Function.uncurry at *; fun_prop)
    (fun s x => (hd s x).exp) r
  simp only [he]
  refine (h1.div h2 hz).congr_deriv ?_
  field_simp

private noncomputable def mean (μ : Measure E) (f : E → ℝ) (c : E) (s : ℝ) : ℝ :=
  ∫ x, f x ∂μ.tilted (shellTilt c s)

private lemma mean_line {f : E → ℝ} (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) (r : ℝ) :
    HasDerivAt (fun y => mean μ f (c + EuclideanSpace.single i y) t)
      (mean μ (fun x => x i * f x) (c + EuclideanSpace.single i r) t -
        mean μ f (c + EuclideanSpace.single i r) t *
          mean μ (fun x => x i) (c + EuclideanSpace.single i r) t) r := by
  have he (y : ℝ) (x : E) : shellTilt (c + EuclideanSpace.single i y) t x =
      shellTilt c t x + y * x i := by
    rw [shellTilt, shellTilt, inner_add_left, EuclideanSpace.inner_single_left, conj_trivial]
    ring
  refine tilt_deriv hS hμ (F := fun y => shellTilt (c + EuclideanSpace.single i y) t)
    (G := fun _ x => x i) ?_ (by unfold Function.uncurry; fun_prop) (fun y x => ?_) hf r
  · unfold Function.uncurry
    simp only [he]
    unfold shellTilt
    fun_prop
  · simp only [he]
    simpa using ((hasDerivAt_id' y).mul_const (x i)).const_add (shellTilt c t x)

private lemma mean_time {f : E → ℝ} (hf : Continuous f) (c : E) (t : ℝ) :
    HasDerivAt (mean μ f c) (mean μ (fun x => -(‖x‖ ^ 2 / 2) * f x) c t -
      mean μ f c t * mean μ (fun x => -(‖x‖ ^ 2 / 2)) c t) t := by
  refine tilt_deriv hS hμ (F := fun s => shellTilt c s) (G := fun _ x => -(‖x‖ ^ 2 / 2))
    (by unfold Function.uncurry shellTilt; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun s x => ?_) hf t
  unfold shellTilt
  refine ((((hasDerivAt_id' s).mul_const (‖x‖ ^ 2)).div_const 2).const_sub _).congr_deriv ?_
  ring

private lemma integrable_tilt (c : E) (t : ℝ) {f : E → ℝ} (hf : Continuous f) :
    Integrable f (μ.tilted (shellTilt c t)) :=
  have : IsProbabilityMeasure (μ.tilted (shellTilt c t)) := isProbabilityMeasure_tilted
    (integrable_of_compact hS hμ (by unfold shellTilt; fun_prop))
  integrable_of_compact hS (hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le) hf

/-- Expectations are martingales: they are killed by the generator whose drift is the mean. -/
private lemma hasGen_mean {f : E → ℝ} (hf : Continuous f) (c : E) (t : ℝ) :
    HasGen (fun i => mean μ (fun x => x i) c t) c t (mean μ f)
      (fun i => mean μ (fun x => x i * f x) c t - mean μ f c t * mean μ (fun x => x i) c t) 0 := by
  have hx (i : Fin n) : Continuous (fun x : E => x i) := by fun_prop
  refine ⟨_, _, fun i => _, mean_time hS hμ hf c t, fun i r => mean_line hS hμ hf c t i r,
    fun i => by simp only [shift_zero], fun i => (mean_line hS hμ (by fun_prop) c t i 0).sub
      ((mean_line hS hμ hf c t i 0).mul (mean_line hS hμ (hx i) c t i 0)), ?_⟩
  simp only [shift_zero]
  have h1 (g : E → ℝ) (hg : Continuous g) :
      mean μ (fun x => -(‖x‖ ^ 2 / 2) * g x) c t =
        -(∑ i, mean μ (fun x => x i * (x i * g x)) c t) / 2 := by
    unfold mean
    rw [← integral_finsetSum _ fun i _ => integrable_tilt hS hμ c t (by fun_prop), ← integral_neg,
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [EuclideanSpace.real_norm_sq_eq, ← mul_assoc, ← sq, ← sum_mul]
    ring
  have h2 := h1 (fun _ => 1) continuous_const
  simp only [mul_one] at h2
  rw [h1 f hf, h2]
  have h3 : ∀ a b : ℝ, -a / 2 - mean μ f c t * (-b / 2) = (-a + mean μ f c t * b) / 2 := by
    intro a b; ring
  rw [h3, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, sum_div, ← sum_add_distrib]
  symm
  refine sum_eq_zero fun i _ => ?_
  ring

end Flow

/-! ### Maximum principle -/

private lemma HasGen.congr {u v : E → ℝ → ℝ} {g : Fin n → ℝ} {l l' : ℝ}
    (hu : HasGen b c t u g l) (h : ∀ x s, v x s = u x s) (hl : l' = l) :
    HasGen b c t v g l' := by
  have hv : v = u := funext fun x => funext (h x)
  rwa [hv, hl]

private lemma HasGen.congr_grad {u : E → ℝ → ℝ} {g g' : Fin n → ℝ} {l : ℝ}
    (hu : HasGen b c t u g l) (h : ∀ i, g' i = g i) : HasGen b c t u g' l := by
  rwa [show g' = g from funext h]

private lemma HasGen.lin {u v : E → ℝ → ℝ} {g g' : Fin n → ℝ} {l l' : ℝ} (a a' : ℝ)
    (hu : HasGen b c t u g l) (hv : HasGen b c t v g' l') :
    HasGen b c t (fun x s => a * u x s + a' * v x s) (fun i => a * g i + a' * g' i)
      (a * l + a' * l') := by
  obtain ⟨r, w, h, h1, h2, h3, h4, rfl⟩ := hu
  obtain ⟨r', w', h', h1', h2', h3', h4', rfl⟩ := hv
  refine ⟨a * r + a' * r', fun i s => a * w i s + a' * w' i s, fun i => a * h i + a' * h' i,
    (h1.const_mul a).add (h1'.const_mul a'),
    fun i s => ((h2 i s).const_mul a).add ((h2' i s).const_mul a'),
    fun i => by simp only [h3, h3'], fun i => ((h4 i).const_mul a).add ((h4' i).const_mul a'), ?_⟩
  have h5 : ∑ i, ((a * h i + a' * h' i) / 2 + b i * (a * g i + a' * g' i)) =
      a * (∑ i, (h i / 2 + b i * g i)) + a' * ∑ i, (h' i / 2 + b i * g' i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h5]
  ring

private lemma HasGen.time_mul {u : E → ℝ → ℝ} {g : Fin n → ℝ} {l r : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f r t) (hu : HasGen b c t u g l) :
    HasGen b c t (fun x s => f s * u x s) (fun i => f t * g i) (r * u c t + f t * l) := by
  have h : HasGen b c t (fun _ s => f s) 0 r :=
    ⟨r, fun _ _ => 0, 0, hf, fun _ _ => hasDerivAt_const _ _, fun _ => rfl,
      fun _ => hasDerivAt_const _ _, by simp⟩
  simpa using h.mul hu

private lemma second_deriv_nonpos {f w : ℝ → ℝ} {h : ℝ} (hf : ∀ s, HasDerivAt f (w s) s)
    (h0 : w 0 = 0) (hw : HasDerivAt w h 0) (hm : ∀ s, f s ≤ f 0) : h ≤ 0 := by
  by_contra! hh
  have h1 := hw.tendsto_slope_zero_right.eventually (lt_mem_nhds hh)
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f w (show (0 : ℝ) < d from hd)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have h2 : 0 < s⁻¹ • (w (0 + s) - w 0) := hd' hs
  rw [zero_add, h0, sub_zero, smul_eq_mul] at h2
  have h3 : 0 < w s := (mul_pos_iff_of_pos_left (inv_pos.mpr hs.1)).mp h2
  have h4 : w s ≤ 0 := he ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm d))
    (sub_nonneg.mpr (le_of_lt hd))
  linarith

private lemma HasGen.nonpos_of_max {u : E → ℝ → ℝ} {g : Fin n → ℝ} {l : ℝ}
    (hu : HasGen b c t u g l) (hx : ∀ x, u x t ≤ u c t)
    (ht : ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), u c (t + s) ≤ u c t) : l ≤ 0 := by
  obtain ⟨r, w, h, h1, h2, h3, h4, rfl⟩ := hu
  have hm (i : Fin n) (s : ℝ) : u (c + EuclideanSpace.single i s) t ≤
      u (c + EuclideanSpace.single i (0 : ℝ)) t := by rw [shift_zero]; exact hx _
  have h0 (i) : w i 0 = 0 :=
    (show IsLocalMax _ _ from Filter.Eventually.of_forall (hm i)).hasDerivAt_eq_zero (h2 i 0)
  have hr : r ≤ 0 := by
    refine le_of_tendsto h1.tendsto_slope_zero_right ?_
    filter_upwards [ht, self_mem_nhdsWithin] with s hs hs0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hs0)) (sub_nonpos.mpr hs)
  refine add_nonpos hr (sum_nonpos fun i _ => ?_)
  have h5 := second_deriv_nonpos (h2 i) (h0 i) (h4 i) (hm i)
  rw [← h3 i, h0 i]
  linarith

private lemma hasGen_weight (b : Fin n → ℝ) (c : E) (t : ℝ) :
    HasGen b c t (fun x _ => 1 + ‖x‖ ^ 2) (fun i => 2 * c i) (∑ i, (1 + b i * (2 * c i))) := by
  have he (i : Fin n) (y : ℝ) : 1 + ‖c + EuclideanSpace.single i y‖ ^ 2 =
      1 + ‖c‖ ^ 2 + 2 * c i * y + y ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  refine ⟨0, fun i s => 2 * c i + 2 * s, fun _ => 2, hasDerivAt_const _ _, fun i s => ?_,
    fun i => by simp, fun i => ?_, by simp⟩
  · simp only [he]
    refine ((((hasDerivAt_id' s).const_mul (2 * c i)).const_add _).add
      ((hasDerivAt_id' s).pow 2)).congr_deriv ?_
    norm_num
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * c i)

/-- A bounded field with nonnegative generator where it is positive, and nonpositive at the final
time, is nonpositive at the initial point. -/
private lemma max_principle {W : E → ℝ → ℝ} {a T B M : ℝ} (haT : a ≤ T) (hM : 0 ≤ M)
    (hW : Continuous (Function.uncurry W)) (hB : ∀ x, ∀ s ∈ Set.Icc a T, W x s ≤ B)
    (hT : ∀ x, W x T ≤ 0)
    (hg : ∀ x, ∀ s ∈ Set.Ico a T, 0 < W x s →
      ∃ b g l, ∑ i, b i ^ 2 ≤ M ∧ HasGen b x s W g l ∧ 0 ≤ l) : W 0 a ≤ 0 := by
  by_contra! h0
  let L : ℝ := n + M + 1
  let f (s : ℝ) := W 0 a / 2 * Real.exp (-L * (s - a))
  have hf (s) : 0 < f s := by unfold f; positivity
  have hfd (s) : HasDerivAt f (-L * f s) s := by
    unfold f
    refine ((((hasDerivAt_id' s).sub_const a).const_mul (-L)).exp.const_mul
      (W 0 a / 2)).congr_deriv ?_
    ring
  let w (x : E) (s : ℝ) := f s * (1 + ‖x‖ ^ 2)
  have hw : Continuous (Function.uncurry w) := by unfold Function.uncurry w f; fun_prop
  have hw0 (x s) : 0 < w x s := mul_pos (hf s) (by positivity)
  let R := max B 0 / f T
  have hR : 0 ≤ R := div_nonneg (le_max_right _ _) (hf T).le
  have hK : IsCompact (Metric.closedBall (0 : E) (R + 1) ×ˢ Set.Icc a T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hmem : ((0 : E), a) ∈ Metric.closedBall (0 : E) (R + 1) ×ˢ Set.Icc a T :=
    ⟨Metric.mem_closedBall_self (by positivity), le_rfl, haT⟩
  obtain ⟨⟨x, s⟩, hxs, hmax⟩ := hK.exists_isMaxOn ⟨_, hmem⟩ (hW.sub hw).continuousOn
  have hs : s ∈ Set.Icc a T := hxs.2
  have hv : W 0 a / 2 ≤ W x s - w x s := by
    have h : W 0 a - w 0 a ≤ W x s - w x s := hmax hmem
    have h' : w 0 a = W 0 a / 2 := by simp [w, f]
    linarith
  have hsT : s < T := by
    refine lt_of_le_of_ne hs.2 fun h => ?_
    subst h
    linarith [hT x, hw0 x s]
  have hall (y : E) (r : ℝ) (hr : r ∈ Set.Icc a T) : W y r - w y r ≤ W x s - w x s := by
    by_cases hy : ‖y‖ ≤ R + 1
    · exact hmax (show (y, r) ∈ _ from ⟨by simpa using hy, hr⟩)
    have h1 : f T ≤ f r := by
      unfold f
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : 0 ≤ L := by unfold L; positivity
      nlinarith [hr.2]
    have h2 : max B 0 ≤ f T * (1 + ‖y‖ ^ 2) := by
      rw [mul_comm, ← div_le_iff₀ (hf T)]
      change R ≤ _
      nlinarith [not_le.mp hy, sq_nonneg (‖y‖ - 1)]
    have h3 : f T * (1 + ‖y‖ ^ 2) ≤ w y r := mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [hB y r hr, le_max_left B 0]
  obtain ⟨b, g, l, hb, hgen, hl⟩ := hg x s ⟨hs.1, hsT⟩ (by linarith [hw0 x s])
  have h1 := hgen.lin 1 (-1) ((hasGen_weight b x s).time_mul (hfd s))
  have h2 := h1.nonpos_of_max (fun y => by linarith [hall y s hs]) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hsT))] with r hr hr'
    have h3 := hall x (s + r) ⟨by linarith [hs.1, show 0 < r from hr],
      by linarith [show r < T - s from hr']⟩
    linarith)
  have h3 : ∑ i, (1 + b i * (2 * x i)) ≤ n + M + ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h4 : ∑ i, (1 + b i * (2 * x i)) ≤ ∑ i, (1 + b i ^ 2 + x i ^ 2) :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (b i - x i)]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h4 ⊢
    linarith
  have h4 : ∑ i, (1 + b i * (2 * x i)) < L * (1 + ‖x‖ ^ 2) := by
    unfold L
    have : 0 ≤ ((n : ℝ) + M) * ‖x‖ ^ 2 := by positivity
    nlinarith
  have h5 := mul_lt_mul_of_pos_left h4 (hf s)
  linarith

/-! ### Covariance along the flow -/

section Fields

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)

/-- Barycentre of a tilt. -/
private noncomputable def bary (μ : Measure E) (c : E) (s : ℝ) (i : Fin n) : ℝ :=
  mean μ (fun x => x i) c s

/-- Covariance matrix of a tilt. -/
private noncomputable def cov (μ : Measure E) (c : E) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => mean μ (fun x => x i * x j) c s - bary μ c s i * bary μ c s j

/-- Third central moments of a tilt. -/
private noncomputable def third (μ : Measure E) (c : E) (s : ℝ) (m : Fin n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  mean μ (fun x => (x m - bary μ c s m) * (x i - bary μ c s i) * (x j - bary μ c s j)) c s

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma cov_symm (c : E) (s : ℝ) (i j : Fin n) : cov μ c s i j = cov μ c s j i := by
  simp only [cov, mul_comm]

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma third_symm (c : E) (s : ℝ) (m i j : Fin n) :
    third μ c s m i j = third μ c s m j i := by
  simp only [third, mul_right_comm]

include hS hμ

private lemma prob_tilt (c : E) (s : ℝ) : IsProbabilityMeasure (μ.tilted (shellTilt c s)) :=
  isProbabilityMeasure_tilted (integrable_of_compact hS hμ (by unfold shellTilt; fun_prop))

private lemma cov_eq (c : E) (s : ℝ) (i j : Fin n) :
    cov μ c s i j = mean μ (fun x => (x i - bary μ c s i) * (x j - bary μ c s j)) c s := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  have h1 : (fun x : E => (x i - bary μ c s i) * (x j - bary μ c s j)) = fun x =>
      x i * x j - bary μ c s j * x i - bary μ c s i * x j + bary μ c s i * bary μ c s j := by
    funext x; ring
  rw [h1]
  unfold cov mean
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change _ - bary μ c s i * bary μ c s j = _ - _ * bary μ c s i - _ * bary μ c s j + _
  ring

private lemma third_eq (c : E) (s : ℝ) (m i j : Fin n) : third μ c s m i j =
    mean μ (fun x => x m * (x i * x j)) c s - mean μ (fun x => x i * x j) c s * bary μ c s m -
      cov μ c s m i * bary μ c s j - bary μ c s i * cov μ c s m j := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  have h1 : (fun x : E => (x m - bary μ c s m) * (x i - bary μ c s i) * (x j - bary μ c s j)) =
      fun x => x m * (x i * x j) - bary μ c s m * (x i * x j) - bary μ c s i * (x m * x j) -
        bary μ c s j * (x m * x i) + bary μ c s m * bary μ c s i * x j +
        bary μ c s m * bary μ c s j * x i + bary μ c s i * bary μ c s j * x m -
        bary μ c s m * bary μ c s i * bary μ c s j := by
    funext x; ring
  unfold third
  rw [h1]
  unfold cov mean
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  change _ - _ - _ - _ + _ * bary μ c s j + _ * bary μ c s i + _ * bary μ c s m - _ = _
  ring

/-- The covariance matrix solves the matrix Riccati equation along the localization flow. -/
private lemma hasGen_cov (c : E) (t : ℝ) (i j : Fin n) :
    HasGen (bary μ c t) c t (fun x s => cov μ x s i j) (fun m => third μ c t m i j)
      ((-(cov μ c t * cov μ c t)) i j) := by
  have hx (i : Fin n) : Continuous (fun x : E => x i) := by fun_prop
  have h1 := hasGen_mean hS hμ (f := fun x => x i * x j) (by fun_prop) c t
  have h2 := (hasGen_mean hS hμ (hx i) c t).mul (hasGen_mean hS hμ (hx j) c t)
  have h3 := h1.lin 1 (-1) h2
  have hl : (-(cov μ c t * cov μ c t)) i j = -∑ m, cov μ c t m i * cov μ c t m j := by
    rw [Matrix.neg_apply, Matrix.mul_apply]
    exact congrArg Neg.neg (sum_congr rfl fun m _ => by rw [cov_symm c t i m])
  rw [hl]
  refine (h3.congr_grad (g' := fun m => third μ c t m i j) fun m => ?_).congr
    (fun x s => ?_) ?_
  · rw [third_eq hS hμ]
    simp only [cov, bary]
    ring
  · simp only [cov, bary]
    ring
  · simp only [zero_mul, mul_zero, zero_add, neg_mul, one_mul, neg_inj]
    refine sum_congr rfl fun m _ => ?_
    simp only [cov, bary]
    ring

private lemma cov_quad (c : E) (s : ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * cov μ c s i j * v j =
      mean μ (fun x => (∑ i, v i * (x i - bary μ c s i)) ^ 2) c s := by
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  have h1 : (fun x : E => (∑ i, v i * (x i - bary μ c s i)) ^ 2) = fun x => ∑ i, ∑ j,
      v i * v j * ((x i - bary μ c s i) * (x j - bary μ c s j)) := by
    funext x
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1]
  unfold mean
  rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, cov_eq hS hμ]
  unfold mean
  ring

private lemma cov_posSemidef (c : E) (s : ℝ) : (cov μ c s).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact cov_symm c s j i
  · have h := cov_quad hS hμ c s v
    have h1 : star v ⬝ᵥ cov μ c s *ᵥ v = ∑ i, ∑ j, v i * cov μ c s i j * v j := by
      simp [dotProduct, mulVec, mul_sum, mul_assoc]
    rw [h1, h]
    exact integral_nonneg fun _ => sq_nonneg _

end Fields

/-! ### Sharp variance inequality -/

section Sharp

open Filter Topology RealInnerProductSpace

private lemma cubic_le_exp (s : ℝ) : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s := by
  let F (x : ℝ) := Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  have hd (x : ℝ) : HasDerivAt F (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
      refine ((hasDerivAt_pow 3 x).div_const 6).congr_deriv ?_
      norm_num
      ring
    exact (Real.hasDerivAt_exp x).sub ((((hasDerivAt_id' x).const_add 1).add h2).add h3)
  have hq {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x :=
    Real.quadratic_le_exp_of_nonneg hx
  rcases le_total 0 s with hs | hs
  · have h : MonotoneOn F (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hd x).deriv]
      linarith [hq hx.le]
    have h' := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    simp only [F, Real.exp_zero] at h'
    linarith
  · have hn {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
      have h1 := hq (neg_nonneg.mpr hx)
      have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have h3 : 0 < 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      nlinarith [Real.exp_pos x, sq_nonneg (x ^ 2),
        mul_le_mul_of_nonneg_left h4 h3.le]
    have h : AntitoneOn F (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Iic, Set.mem_Iio] at hx
      rw [(hd x).deriv]
      linarith [hn hx.le]
    have h' := h (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr le_rfl) hs
    simp only [F, Real.exp_zero] at h'
    linarith

variable {μ : Measure (EuclideanSpace ℝ (Fin n))}

private lemma variance_le_aux [IsProbabilityMeasure μ] {ρ L κ : ℝ} (hμ : MidpointBound μ ρ)
    (hκ : 0 < κ) (hκρ : 1 < ρ * κ)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f μ)
    {f : E → ℝ} {g : E → E} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x y, f x ≤ f y + ⟪g y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  let D (x : E) := κ * |f x| * ‖g x‖ ^ 2 + (|f x| + κ * ‖g x‖ ^ 2) ^ 3 / 6
  have hD : Continuous D := by unfold D; fun_prop
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x ^ 2 ∂μ
  let m := ∫ x, ‖g x‖ ^ 2 ∂μ
  let d := ∫ x, D x ∂μ
  let P (e : ℝ) := 1 + e * a + e ^ 2 * (b / 2) - e ^ 3 * d
  let Q (e : ℝ) := 1 - e * a + e ^ 2 * (b / 2 - κ * m) - e ^ 3 * d
  have hP (e : ℝ) (he : 0 ≤ e) : P e ≤ ∫ x, Real.exp (e * f x) ∂μ := by
    have h1 : P e = ∫ x, (1 + e * f x + e ^ 2 * (f x ^ 2 / 2) - e ^ 3 * D x) ∂μ := by
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_div]
      simp [P, a, b, d]
    rw [h1]
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    have h2 := cubic_le_exp (e * f x)
    have h3 : -(f x ^ 3 / 6) ≤ D x := by
      have h4 : -(f x ^ 3) ≤ |f x| ^ 3 := by
        rw [← abs_pow]; exact neg_le_abs _
      have h5 : |f x| ^ 3 ≤ (|f x| + κ * ‖g x‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (by positivity)) 3
      have h6 : 0 ≤ κ * |f x| * ‖g x‖ ^ 2 := by positivity
      simp only [D]
      linarith
    have h7 := mul_le_mul_of_nonneg_left h3 (pow_nonneg he 3)
    simp only
    nlinarith
  have hQ (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
      Q e ≤ ∫ x, Real.exp (-(e * f x) - e ^ 2 * κ * ‖g x‖ ^ 2) ∂μ := by
    have h1 : Q e = ∫ x, (1 - e * f x + e ^ 2 * (f x ^ 2 / 2 - κ * ‖g x‖ ^ 2)
        - e ^ 3 * D x) ∂μ := by
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul, integral_const_mul,
        integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_div, integral_const_mul]
      simp [Q, a, b, m, d]
    rw [h1]
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    have h2 := cubic_le_exp (-(e * f x) - e ^ 2 * κ * ‖g x‖ ^ 2)
    set G := κ * ‖g x‖ ^ 2 with hG
    have hG0 : 0 ≤ G := by positivity
    have h3 : (f x + e * G) ^ 3 ≤ (|f x| + G) ^ 3 := by
      have h4 : f x + e * G ≤ |f x| + G :=
        add_le_add (le_abs_self _) (mul_le_of_le_one_left hG0 he1)
      exact (Odd.strictMono_pow (by decide : Odd 3)).monotone h4
    have h5 : -(f x * G) ≤ |f x| * G := by
      nlinarith [neg_abs_le (f x)]
    have h6 : 0 ≤ e * G ^ 2 / 2 := by positivity
    have h7 : -(f x * G + e * G ^ 2 / 2 - (f x + e * G) ^ 3 / 6) ≤ D x := by
      have h8 : D x = |f x| * G + (|f x| + G) ^ 3 / 6 := by simp only [D, hG]; ring
      rw [h8]
      linarith
    have h9 := mul_le_mul_of_nonneg_left h7 (pow_nonneg he 3)
    have h10 : -(e * f x) - e ^ 2 * κ * ‖g x‖ ^ 2 = -(e * (f x + e * G)) := by rw [hG]; ring
    rw [h10] at h2 ⊢
    simp only
    nlinarith
  have hmid (e : ℝ) (he : 0 ≤ e) (hk : 1 ≤ (ρ - 2 * e * L) * κ) :
      (∫ x, Real.exp (e * f x) ∂μ) *
        (∫ x, Real.exp (-(e * f x) - e ^ 2 * κ * ‖g x‖ ^ 2) ∂μ) ≤ 1 := by
    have h := hμ (fun x => Real.exp (e * f x))
      (fun x => Real.exp (-(e * f x) - e ^ 2 * κ * ‖g x‖ ^ 2)) (fun _ => 1)
      (by fun_prop) (by fun_prop) continuous_const (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one) (hi (by fun_prop)) (hi (by fun_prop))
      (integrable_const _) fun x y => by
        rw [← Real.exp_add, one_pow, one_mul, Real.exp_le_exp]
        have h1 := mul_le_mul_of_nonneg_left
          ((hfg x y).trans (add_le_add_left (add_le_add_right
            (real_inner_le_norm (g y) (x - y)) _) _)) he
        have h2 := mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x - y‖)
        have h3 : 0 ≤ κ * (e ^ 2 * κ * ‖g y‖ ^ 2 + (ρ - 2 * e * L) * ‖x - y‖ ^ 2 / 4 -
            e * (‖g y‖ * ‖x - y‖)) := by
          nlinarith [sq_nonneg (κ * e * ‖g y‖ - ‖x - y‖ / 2)]
        have h4 := nonneg_of_mul_nonneg_right h3 hκ
        nlinarith
    simpa using h
  let R (e : ℝ) := (b - κ * m - a ^ 2) + e * ((-2 * d + a * (b / 2 - κ * m) - a * (b / 2)) +
    e * (b / 2 * (b / 2 - κ * m)) - e ^ 2 * (d * (b - κ * m)) + e ^ 3 * d ^ 2)
  have hR : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) :=
    (Continuous.tendsto (by unfold R; fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), R e ≤ 0 := by
    have h0 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < P e ∧ 0 < Q e ∧ e < 1 ∧ 1 < (ρ - 2 * e * L) * κ := by
      have hc1 : Continuous P := by unfold P; fun_prop
      have hc2 : Continuous Q := by unfold Q; fun_prop
      have hc3 : Continuous fun e : ℝ => (ρ - 2 * e * L) * κ := by fun_prop
      refine (hc1.continuousAt.eventually_const_lt (by simp [P])).and
        ((hc2.continuousAt.eventually_const_lt (by simp [Q])).and
        ((eventually_lt_nhds zero_lt_one).and
        (hc3.continuousAt.eventually_const_lt (by simpa using hκρ))))
    filter_upwards [h0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he hpos
    have hpos' : 0 < e := hpos
    obtain ⟨h1, h2, h3, h4⟩ := he
    have h5 : P e * Q e ≤ 1 := (mul_le_mul (hP e hpos'.le) (hQ e hpos'.le h3.le) h2.le
      (h1.le.trans (hP e hpos'.le))).trans (hmid e hpos'.le h4.le)
    have h6 : P e * Q e = 1 + e ^ 2 * R e := by simp only [P, Q, R]; ring
    have h7 : 0 < e ^ 2 := by positivity
    by_contra! h8
    nlinarith [mul_pos h7 h8]
  have h := le_of_tendsto hR hev
  simp only [R, zero_mul, add_zero] at h
  change b - a ^ 2 ≤ κ * m
  linarith

/-- Sharp variance inequality from the midpoint integral inequality. -/
private theorem MidpointBound.variance_le [IsProbabilityMeasure μ] {ρ L : ℝ}
    (hμ : MidpointBound μ ρ) (hρ : 0 < ρ)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f μ)
    {f : E → ℝ} {g : E → E} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x y, f x ≤ f y + ⟪g y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2) :
    ρ * ((∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hlim : Tendsto (fun κ : ℝ => ρ * (κ * ∫ x, ‖g x‖ ^ 2 ∂μ)) (𝓝[>] ρ⁻¹)
      (𝓝 (ρ * (ρ⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂μ))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  rw [mul_inv_cancel_left₀ hρ.ne'] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ' : ρ⁻¹ < κ := hκ
  exact mul_le_mul_of_nonneg_left (variance_le_aux hμ ((inv_pos.mpr hρ).trans hκ')
    (by rwa [inv_lt_iff_one_lt_mul₀ hρ, mul_comm] at hκ') hi hf hg hfg) hρ.le

end Sharp

/-! ### Traces of powers and square roots -/

private lemma spectral_data {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), U * Uᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧
      A = U * diagonal d * Uᵀ ∧ ∀ k, trace (A ^ k) = ∑ i, d i ^ k := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.1.eigenvectorUnitary
  let d := hA.1.eigenvalues
  have h1 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have h2 : U * Uᵀ = 1 := mul_eq_one_comm.mp h1
  have h3 : A = U * diagonal d * Uᵀ := by
    have h := hA.1.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h
  have h4 (k : ℕ) : A ^ k = U * diagonal (fun i => d i ^ k) * Uᵀ := by
    induction k with
    | zero => simp [h2, diagonal_one]
    | succ k ih =>
      rw [pow_succ, ih]
      nth_rewrite 1 [h3]
      calc U * diagonal (fun i => d i ^ k) * Uᵀ * (U * diagonal d * Uᵀ)
          = U * diagonal (fun i => d i ^ k) * (Uᵀ * U) * diagonal d * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
            simp only [pow_succ]
  refine ⟨U, d, h2, hA.eigenvalues_nonneg, h3, fun k => ?_⟩
  rw [h4, trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]

private lemma trace_pow_le_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (k : ℕ) :
    trace (A ^ k) ≤ n + trace (A ^ (k + 1)) := by
  obtain ⟨U, d, -, hd, -, ht⟩ := spectral_data hA
  rw [ht, ht]
  have h : ∑ i, d i ^ k ≤ ∑ i, (1 + d i ^ (k + 1)) := by
    refine sum_le_sum fun i _ => ?_
    rcases le_total (d i) 1 with h | h
    · linarith [pow_le_one₀ (n := k) (hd i) h, pow_nonneg (hd i) (k + 1)]
    · linarith [pow_le_pow_right₀ h (show k ≤ k + 1 by omega)]
  simpa [sum_add_distrib] using h

private lemma quad_le_of_trace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) {k : ℕ} (h : trace (A ^ k) < a ^ k) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * A i j * v j ≤ a * ∑ i, v i ^ 2 := by
  obtain ⟨U, d, hU, hd, he, ht⟩ := spectral_data hA
  have hda (i) : d i ≤ a := by
    by_contra! h1
    have h2 := pow_le_pow_left₀ ha h1.le k
    have h3 : d i ^ k ≤ ∑ j, d j ^ k :=
      single_le_sum (f := fun j => d j ^ k) (fun j _ => pow_nonneg (hd j) k) (mem_univ i)
    rw [ht] at h
    linarith
  have h1 : ∑ i, ∑ j, v i * A i j * v j = v ⬝ᵥ A *ᵥ v := by
    simp [dotProduct, mulVec, mul_sum, mul_assoc]
  have h2 (w : Fin n → ℝ) : v ⬝ᵥ U *ᵥ w = (Uᵀ *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h3 : ∑ i, (Uᵀ *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := by
    have h4 := h2 (Uᵀ *ᵥ v)
    rw [mulVec_mulVec, hU, one_mulVec] at h4
    simpa [dotProduct, sq] using h4.symm
  rw [h1, he, ← h3, mul_sum, ← mulVec_mulVec, ← mulVec_mulVec, h2, dotProduct]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  nlinarith [mul_le_mul_of_nonneg_right (hda i) (sq_nonneg ((Uᵀ *ᵥ v) i))]

private lemma covariance_sq_le [IsProbabilityMeasure ν]
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    {X : Fin n → E → ℝ} (hX : ∀ i, Continuous (X i)) (hX0 : ∀ i, ∫ x, X i x ∂ν = 0)
    {a : ℝ} (ha : 0 < a)
    (hcov : ∀ v : Fin n → ℝ, ∫ x, (∑ i, v i * X i x) ^ 2 ∂ν ≤ a * ∑ i, v i ^ 2)
    {f : E → ℝ} (hf : Continuous f) :
    ∑ i, (∫ x, X i x * f x ∂ν) ^ 2 ≤ a * ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) := by
  let v (i : Fin n) := ∫ x, X i x * f x ∂ν
  let l (x : E) := ∑ i, v i * X i x
  have hl : Continuous l := by unfold l; fun_prop
  have hl0 : ∫ x, l x ∂ν = 0 := by
    unfold l
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    simp [integral_const_mul, hX0]
  have hfl : ∫ x, f x * l x ∂ν = ∑ i, v i ^ 2 := by
    unfold l
    simp_rw [mul_sum]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  let e := ∫ x, f x ∂ν
  have h1 : 0 ≤ ∫ x, (a * (f x - e) - l x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h2 : ∫ x, (a * (f x - e) - l x) ^ 2 ∂ν =
      a ^ 2 * ((∫ x, f x ^ 2 ∂ν) - e ^ 2) - 2 * a * (∑ i, v i ^ 2) + ∫ x, l x ^ 2 ∂ν := by
    have h3 : (fun x => (a * (f x - e) - l x) ^ 2) = fun x => a ^ 2 * f x ^ 2 -
        2 * a ^ 2 * e * f x + a ^ 2 * e ^ 2 - 2 * a * (f x * l x) + 2 * a * e * l x + l x ^ 2 := by
      funext x; ring
    rw [h3, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    simp only [integral_const_mul, hfl, hl0, integral_const, probReal_univ, one_smul]
    change _ - _ * e + _ - _ + _ + _ = _
    ring
  have h3 := hcov v
  change ∑ i, v i ^ 2 ≤ a * ((∫ x, f x ^ 2 ∂ν) - e ^ 2)
  have h4 : 0 ≤ a * (a * ((∫ x, f x ^ 2 ∂ν) - e ^ 2) - ∑ i, v i ^ 2) := by
    change ∫ x, l x ^ 2 ∂ν ≤ _ at h3
    nlinarith
  linarith [nonneg_of_mul_nonneg_right h4 ha]

/-- The chain rule for the gradient and generator of `√(u + e)`. -/
private lemma HasGen.sqrt_add {u : E → ℝ → ℝ} {g : Fin n → ℝ} {l e : ℝ} (he : 0 < e)
    (hu : HasGen b c t u g l) (h0 : ∀ x s, 0 ≤ u x s) :
    HasGen b c t (fun x s => √(u x s + e)) (fun i => g i / (2 * √(u c t + e)))
      (l / (2 * √(u c t + e)) - (∑ i, g i ^ 2) / (8 * √(u c t + e) ^ 3)) := by
  obtain ⟨r, w, h, h1, h2, h3, h4, rfl⟩ := hu
  have hp (x s) : u x s + e ≠ 0 := (add_pos_of_nonneg_of_pos (h0 x s) he).ne'
  have hV0 : 0 < √(u c t + e) := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (h0 _ _) he)
  have h5 (i : Fin n) (s : ℝ) := ((h2 i s).add_const e).sqrt (hp _ _)
  have h6 (i : Fin n) : HasDerivAt
      (fun s => w i s / (2 * √(u (c + EuclideanSpace.single i s) t + e)))
      (h i / (2 * √(u c t + e)) - g i ^ 2 / (4 * √(u c t + e) ^ 3)) 0 := by
    have h7 := (h4 i).div ((h5 i 0).const_mul 2) (by rw [shift_zero]; positivity)
    refine h7.congr_deriv ?_
    rw [shift_zero, h3 i]
    field_simp
    ring
  refine ⟨_, _, _, (h1.add_const e).sqrt (hp _ _), h5, fun i => by rw [h3, shift_zero], h6, ?_⟩
  have h8 : ∑ i, ((h i / (2 * √(u c t + e)) - g i ^ 2 / (4 * √(u c t + e) ^ 3)) / 2 +
      b i * (g i / (2 * √(u c t + e)))) = (∑ i, (h i / 2 + b i * g i)) / (2 * √(u c t + e)) -
      (∑ i, g i ^ 2) / (8 * √(u c t + e) ^ 3) := by
    rw [sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h8]
  ring

private lemma HasGen.shift {u : E → ℝ → ℝ} {g : Fin n → ℝ} {l : ℝ} (c₀ : E)
    (hu : HasGen b (c₀ + c) t u g l) : HasGen b c t (fun x s => u (c₀ + x) s) g l := by
  obtain ⟨r, w, h, h1, h2, h3, h4, h5⟩ := hu
  exact ⟨r, w, h, h1, fun i s => by simpa only [add_assoc] using h2 i s, h3, h4, h5⟩

/-! ### Slope of the expectation and a Cheeger inequality for tilts -/

section Cheeger

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)

/-- The gradient in the tilt parameter of the expectation of `f`. -/
private noncomputable def slope (μ : Measure E) (f : E → ℝ) (i : Fin n) (c : E) (s : ℝ) : ℝ :=
  mean μ (fun x => x i * f x) c s - mean μ f c s * mean μ (fun x => x i) c s

include hS hμ

private lemma mean_cont {f : E → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (mean μ f)) := by
  have h1 (g : E → ℝ) (hg : Continuous g) :
      Continuous (fun p : E × ℝ => ∫ x, Real.exp (shellTilt p.1 p.2 x) * g x ∂μ) := by
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun p : E × ℝ => fun x => Real.exp (shellTilt p.1 p.2 x) * g x)
      (by unfold Function.uncurry shellTilt; fun_prop) hS
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h
  have h2 : Function.uncurry (mean μ f) = fun p : E × ℝ =>
      (∫ x, Real.exp (shellTilt p.1 p.2 x) * f x ∂μ) /
        ∫ x, Real.exp (shellTilt p.1 p.2 x) * 1 ∂μ := by
    funext p
    simp only [Function.uncurry, mean, integral_tilted, smul_eq_mul, div_mul_eq_mul_div,
      integral_div, mul_one]
  rw [h2]
  refine (h1 f hf).div (h1 _ continuous_const) fun p => ?_
  simp only [mul_one]
  exact (integral_exp_pos (integrable_of_compact hS hμ (by unfold shellTilt; fun_prop))).ne'

private lemma mean_abs_le {f : E → ℝ} {B : ℝ} (hB : ∀ x ∈ S, |f x| ≤ B) (c : E) (s : ℝ) :
    |mean μ f c s| ≤ B := by
  have := prob_tilt hS hμ c s
  have h : ∀ᵐ x ∂μ.tilted (shellTilt c s), ‖f x‖ ≤ B :=
    (hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le).mono fun x hx => hB x hx
  simpa [mean] using norm_integral_le_of_norm_le_const h

private lemma cov_le {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (c : E) {s : ℝ} (hs : 0 < s)
    (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ s⁻¹ * ∑ i, v i ^ 2 := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  let e : E := WithLp.toLp 2 v
  have h := MidpointBound.variance_le (hp.midpointBound_tilted hd c s) hs
    (fun hf => integrable_tilt hS hμ c s hf) (f := fun x => ∑ i, v i * (x i - bary μ c s i))
    (g := fun _ => e) (L := 0) (by fun_prop) (by fun_prop) (fun x y => by
      have h1 : inner ℝ e (x - y) = ∑ i, v i * (x i - y i) := by
        simp [e, PiLp.inner_apply, mul_comm]
      rw [h1, zero_div, zero_mul, add_zero, ← sum_add_distrib]
      exact le_of_eq (sum_congr rfl fun i _ => by ring))
  have h0 : ∫ x, ∑ i, v i * (x i - bary μ c s i) ∂μ.tilted (shellTilt c s) = 0 := by
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const,
      probReal_univ, one_smul]
    exact mul_eq_zero_of_right _ (sub_self _)
  have h2 : ‖e‖ ^ 2 = ∑ i, v i ^ 2 := by simp [e, EuclideanSpace.real_norm_sq_eq]
  rw [h0, integral_const, probReal_univ, one_smul, h2] at h
  rw [cov_quad hS hμ, inv_mul_eq_div, le_div_iff₀ hs]
  change s * ((mean μ _ c s) - 0 ^ 2) ≤ _ at h
  linarith

private lemma hasGen_slope {f : E → ℝ} (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) :
    ∃ g, HasGen (bary μ c t) c t (slope μ f i) g (-∑ j, slope μ f j c t * cov μ c t j i) := by
  have h1 := hasGen_mean hS hμ (f := fun x => x i * f x) (by fun_prop) c t
  have h2 := (hasGen_mean hS hμ hf c t).mul (hasGen_mean hS hμ (f := fun x => x i)
    (by fun_prop) c t)
  refine ⟨_, (h1.lin 1 (-1) h2).congr (fun x s => by unfold slope; ring) ?_⟩
  simp only [zero_mul, mul_zero, zero_add, neg_mul, one_mul, neg_inj]
  refine sum_congr rfl fun j _ => ?_
  simp only [slope, cov, bary]
  ring

/-- The scaled gradient is a subsolution, which is the infinitesimal form of the contraction. -/
private lemma hasGen_scaled {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {f : E → ℝ} (hf : Continuous f)
    (c : E) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∃ g l, HasGen (bary μ c t) c t
      (fun x s => s * √((∑ i, slope μ f i x s * slope μ f i x s) + e)) g l ∧ 0 ≤ l := by
  choose d hg using fun i => hasGen_slope hS hμ hf c t i
  have h1 := HasGen.sum univ fun i => (hg i).mul (hg i)
  have h2 := (h1.sqrt_add he fun x s => sum_nonneg fun i _ => mul_self_nonneg _).time_mul
    (hasDerivAt_id' t)
  refine ⟨_, _, h2, ?_⟩
  set q := ∑ i, slope μ f i c t * slope μ f i c t with hq
  set V := √(q + e) with hV
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => mul_self_nonneg _
  have hV0 : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hV2 : V ^ 2 = q + e := Real.sq_sqrt (by positivity)
  let D := ∑ i, ∑ m, d i m * d i m
  have hD : 0 ≤ D := sum_nonneg fun i _ => sum_nonneg fun m _ => mul_self_nonneg _
  let Q := ∑ i, ∑ j, slope μ f i c t * cov μ c t i j * slope μ f j c t
  have hQ : t * Q ≤ q := by
    have h := cov_le hS hμ hp hd c ht (fun i => slope μ f i c t)
    rw [inv_mul_eq_div, le_div_iff₀ ht] at h
    simp only [Q, hq, ← sq] at h ⊢
    linarith
  have h3 : ∑ i, (-(∑ j, slope μ f j c t * cov μ c t j i) * slope μ f i c t +
      slope μ f i c t * -(∑ j, slope μ f j c t * cov μ c t j i) + ∑ m, d i m * d i m) =
      D - 2 * Q := by
    have h4 : Q = ∑ i, (∑ j, slope μ f j c t * cov μ c t j i) * slope μ f i c t := by
      simp only [Q, sum_mul]
      exact sum_comm
    rw [h4, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h5 : ∑ m, (∑ i, (d i m * slope μ f i c t + slope μ f i c t * d i m)) ^ 2 ≤
      4 * q * D := by
    have h6 (m : Fin n) : (∑ i, (d i m * slope μ f i c t + slope μ f i c t * d i m)) ^ 2 ≤
        4 * q * ∑ i, d i m * d i m := by
      have h7 := sum_mul_sq_le_sq_mul_sq univ (fun i => slope μ f i c t) (fun i => d i m)
      have h8 : ∑ i, (d i m * slope μ f i c t + slope μ f i c t * d i m) =
          2 * ∑ i, slope μ f i c t * d i m := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [h8]
      simp only [hq, ← sq]
      linarith
    refine (sum_le_sum fun m _ => h6 m).trans_eq ?_
    rw [← mul_sum]
    exact congrArg _ sum_comm
  rw [h3]
  have h9 : (∑ m, (∑ i, (d i m * slope μ f i c t + slope μ f i c t * d i m)) ^ 2) /
      (8 * V ^ 3) ≤ D / (2 * V) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 : 4 * q * D ≤ 4 * V ^ 2 * D := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right (h5.trans h10) hV0.le]
  have h11 : (D - 2 * Q) / (2 * V) = D / (2 * V) - Q / V := by field_simp
  have h12 : t * (Q / V) ≤ V := by
    rw [mul_div_assoc', div_le_iff₀ hV0]
    nlinarith
  rw [h11]
  have h13 : 0 ≤ t * (D / (2 * V) - (∑ m, (∑ i, (d i m * slope μ f i c t +
      slope μ f i c t * d i m)) ^ 2) / (8 * V ^ 3)) := mul_nonneg ht.le (sub_nonneg.mpr h9)
  linarith

private lemma moments {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (c : E) {s : ℝ} (hs : 0 < s)
    {m : E} (hm : ∀ i, m i = bary μ c s i) :
    ∫ x, ‖x - m‖ ^ 2 ∂μ.tilted (shellTilt c s) ≤ n / s ∧
      ∫ x, (‖x - m‖ ^ 2) ^ 2 ∂μ.tilted (shellTilt c s) ≤ (n + 2) ^ 2 / s ^ 2 := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  have h1 : ∫ x, ‖x - m‖ ^ 2 ∂μ.tilted (shellTilt c s) ≤ n / s := by
    have h2 (x : E) : ‖x - m‖ ^ 2 = ∑ i, (x i - bary μ c s i) * (x i - bary μ c s i) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun i _ => by rw [PiLp.sub_apply, hm, sq]
    simp_rw [h2]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    have h3 (i : Fin n) : ∫ x, (x i - bary μ c s i) * (x i - bary μ c s i)
        ∂μ.tilted (shellTilt c s) ≤ s⁻¹ := by
      have h4 := cov_le hS hμ hp hd c hs (Pi.single i 1)
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h4
      simp only [Pi.single_eq_same, one_mul, mul_one, one_pow] at h4
      rw [cov_eq hS hμ] at h4
      exact h4
    refine (sum_le_sum fun i _ => h3 i).trans_eq ?_
    simp [div_eq_mul_inv]
  refine ⟨h1, ?_⟩
  have h := MidpointBound.variance_le (hp.midpointBound_tilted hd c s) hs
    (fun hf => integrable_tilt hS hμ c s hf) (f := fun x => ‖x - m‖ ^ 2)
    (g := fun x => (2 : ℝ) • (x - m)) (L := 2) (by fun_prop) (by fun_prop) (fun x y => by
      have h1 : x - m = (y - m) + (x - y) := by abel
      rw [h1, norm_add_sq_real, real_inner_smul_left]
      linarith)
  simp only [norm_smul, mul_pow, integral_const_mul] at h
  norm_num at h
  set A := ∫ x, ‖x - m‖ ^ 2 ∂μ.tilted (shellTilt c s)
  set B := ∫ x, (‖x - m‖ ^ 2) ^ 2 ∂μ.tilted (shellTilt c s)
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  have h5 : s * A ≤ n := by rwa [le_div_iff₀ hs, mul_comm] at h1
  rw [le_div_iff₀ (by positivity)]
  have h6 : (s * A) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

/-- At time `s` the scaled gradient is at most the mean gradient norm, up to `O(s^{-1/2})`. -/
private lemma terminal {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {f : E → ℝ} {F : E → E}
    {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (c : E) {s : ℝ} (hs : 0 < s) :
    s * √(∑ i, slope μ f i c s * slope μ f i c s) ≤
      mean μ (fun x => ‖F x‖) c s + L * (2 * n + 3) / 2 * (√s)⁻¹ := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  let m : E := WithLp.toLp 2 (bary μ c s)
  have hm (i) : m i = bary μ c s i := rfl
  obtain ⟨hA, hB⟩ := moments hS hμ hp hd c hs hm
  set r := (√s)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have hrs : s * r ^ 2 = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hs.le, mul_inv_cancel₀ hs.ne']
  have hrs' : s⁻¹ = r ^ 2 := by rw [hr, inv_pow, Real.sq_sqrt hs.le]
  have hX0 (i : Fin n) : ∫ x, (x i - bary μ c s i) ∂μ.tilted (shellTilt c s) = 0 := by
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ,
      one_smul]
    exact sub_self _
  have hcov (v : Fin n → ℝ) : ∫ x, (∑ i, v i * (x i - bary μ c s i)) ^ 2
      ∂μ.tilted (shellTilt c s) ≤ s⁻¹ * ∑ i, v i ^ 2 := by
    have h := cov_le hS hμ hp hd c hs v
    rwa [cov_quad hS hμ] at h
  have key {g : E → ℝ} (hg : Continuous g) := covariance_sq_le (ν := μ.tilted (shellTilt c s))
    (fun hf => hi hf) (X := fun i x => x i - bary μ c s i) (fun i => by fun_prop) hX0
    (inv_pos.mpr hs) hcov hg
  let R (x : E) := f x - f m - inner ℝ (F m) (x - m)
  have hR : Continuous R := by unfold R; fun_prop
  let P : E := WithLp.toLp 2 fun i =>
    ∫ x, (x i - bary μ c s i) * inner ℝ (F m) (x - m) ∂μ.tilted (shellTilt c s)
  let Q : E := WithLp.toLp 2 fun i =>
    ∫ x, (x i - bary μ c s i) * R x ∂μ.tilted (shellTilt c s)
  have hPQ (i : Fin n) : slope μ f i c s = (P + Q) i := by
    have h3 : ∫ x, (x i - bary μ c s i) * f x ∂μ.tilted (shellTilt c s) = slope μ f i c s := by
      simp_rw [sub_mul]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul]
      unfold slope bary mean
      ring
    have h4 : (fun x : E => (x i - bary μ c s i) * f x) = fun x =>
        (x i - bary μ c s i) * inner ℝ (F m) (x - m) + (x i - bary μ c s i) * R x +
          (x i - bary μ c s i) * f m := by
      funext x; simp only [R]; ring
    rw [← h3, h4, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_mul_const, hX0]
    simp [P, Q]
  have hn : √(∑ i, slope μ f i c s * slope μ f i c s) = ‖P + Q‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [hPQ, Real.norm_eq_abs, sq_abs, sq]
  have hP : ‖P‖ ≤ r ^ 2 * ‖F m‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq]
    have h3 := key (g := fun x => inner ℝ (F m) (x - m)) (by fun_prop)
    have h4 := hcov (fun i => F m i)
    have h5 (x : E) : ∑ i, F m i * (x i - bary μ c s i) = inner ℝ (F m) (x - m) := by
      rw [PiLp.inner_apply]
      exact sum_congr rfl fun i _ => by simp [hm, mul_comm]
    simp_rw [h5] at h4
    rw [← EuclideanSpace.real_norm_sq_eq] at h4
    refine h3.trans ?_
    rw [hrs'] at h4 ⊢
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg r)
    nlinarith [mul_nonneg (sq_nonneg r)
      (sq_nonneg (∫ x, inner ℝ (F m) (x - m) ∂μ.tilted (shellTilt c s)))]
  have hQ : ‖Q‖ ≤ L / 2 * (n + 2) * r ^ 3 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (key hR).trans ?_
    have h3 : ∫ x, R x ^ 2 ∂μ.tilted (shellTilt c s) ≤
        (L / 2) ^ 2 * ∫ x, (‖x - m‖ ^ 2) ^ 2 ∂μ.tilted (shellTilt c s) := by
      rw [← integral_const_mul]
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
      simp only
      rw [← mul_pow, ← sq_abs (R x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 x m) 2
    have h4 : ((n : ℝ) + 2) ^ 2 / s ^ 2 = (n + 2) ^ 2 * r ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow, hrs']; ring
    rw [h4] at hB
    rw [hrs']
    have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hB
      (sq_nonneg (L / 2)))) (sq_nonneg r)
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (∫ x, R x ∂μ.tilted (shellTilt c s)))]
  have hD : ∫ x, ‖x - m‖ ∂μ.tilted (shellTilt c s) ≤ (n + 1) / 2 * r := by
    have h3 : ∫ x, ‖x - m‖ ∂μ.tilted (shellTilt c s) ≤
        ∫ x, ((2 * r)⁻¹ * ‖x - m‖ ^ 2 + r / 2) ∂μ.tilted (shellTilt c s) := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
      simp only
      have h4 : (2 * r)⁻¹ * ‖x - m‖ ^ 2 + r / 2 - ‖x - m‖ = (2 * r)⁻¹ * (‖x - m‖ - r) ^ 2 := by
        field_simp; ring
      nlinarith [mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * r))
        (sq_nonneg (‖x - m‖ - r))]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h3
    refine h3.trans ?_
    have h5 : (2 * r)⁻¹ * ∫ x, ‖x - m‖ ^ 2 ∂μ.tilted (shellTilt c s) ≤
        (2 * r)⁻¹ * (n * r ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hA.trans_eq ?_) (by positivity)
      rw [div_eq_mul_inv, hrs']
    have h6 : (2 * r)⁻¹ * (n * r ^ 2) = n / 2 * r := by field_simp
    linarith
  have hE : ‖F m‖ ≤ mean μ (fun x => ‖F x‖) c s + L * ((n + 1) / 2 * r) := by
    have h3 : ∫ _x, ‖F m‖ ∂μ.tilted (shellTilt c s) ≤
        ∫ x, (‖F x‖ + L * ‖x - m‖) ∂μ.tilted (shellTilt c s) :=
      integral_mono (integrable_const _) (hi (by fun_prop)) fun x => h2 x m
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h3
    exact h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left hD hL) _)
  rw [hn]
  have h7 := mul_le_mul_of_nonneg_left ((norm_add_le P Q).trans (add_le_add hP hQ)) hs.le
  have h8 : s * (r ^ 2 * ‖F m‖ + L / 2 * (n + 2) * r ^ 3) = ‖F m‖ + L / 2 * (n + 2) * r := by
    linear_combination (‖F m‖ + L / 2 * (n + 2) * r) * hrs
  rw [h8] at h7
  linarith

private lemma slope_bound {f : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hBx : ∀ x ∈ S, ∀ i, |x i| ≤ B)
    (hBf : ∀ x ∈ S, |f x| ≤ B) (c : E) (s : ℝ) :
    ∑ i, slope μ f i c s * slope μ f i c s ≤ n * (2 * B ^ 2) ^ 2 := by
  have h (i : Fin n) : slope μ f i c s * slope μ f i c s ≤ (2 * B ^ 2) ^ 2 := by
    have h1 : |mean μ (fun x => x i * f x) c s| ≤ B * B := mean_abs_le hS hμ (fun x hx => by
      rw [abs_mul]; exact mul_le_mul (hBx x hx i) (hBf x hx) (abs_nonneg _) hB0) c s
    have h2 : |mean μ f c s| ≤ B := mean_abs_le hS hμ hBf c s
    have h3 : |mean μ (fun x => x i) c s| ≤ B := mean_abs_le hS hμ (fun x hx => hBx x hx i) c s
    have h4 : |mean μ f c s * mean μ (fun x => x i) c s| ≤ B * B := by
      rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hB0
    have h5 : |slope μ f i c s| ≤ 2 * B ^ 2 := (abs_sub _ _).trans (by linarith)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp)

private lemma bary_bound {B : ℝ} (hBx : ∀ x ∈ S, ∀ i, |x i| ≤ B) (c : E) (s : ℝ) :
    ∑ i, bary μ c s i ^ 2 ≤ n * B ^ 2 := by
  refine (sum_le_sum fun i _ => ?_).trans_eq (by simp : ∑ _i : Fin n, B ^ 2 = n * B ^ 2)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (mean_abs_le hS hμ (fun x hx => hBx x hx i) c s) 2

omit hμ in
private lemma exists_bound {f : E → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ S, ∀ i, |x i| ≤ B) ∧ ∀ x ∈ S, |f x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hS.exists_bound_of_continuousOn (f := fun x : E => x) continuousOn_id
  obtain ⟨B₂, h₂⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 0 (max B₁ B₂), le_max_left _ _, fun x hx i => (PiLp.norm_apply_le x i).trans
    ((h₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))),
    fun x hx => (h₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma shift_cont {g : E → ℝ} (hg : Continuous g) (c : E) :
    Continuous fun q : E × ℝ => mean μ g (c + q.1) q.2 :=
  (mean_cont hS hμ hg).comp (f := fun q : E × ℝ => (c + q.1, q.2)) (by fun_prop)

/-- **Gradient contraction.** For a log-concave density with compact support, the gradient in the
tilt parameter of an expectation is at most `s⁻¹` times the expected gradient norm. -/
private theorem contraction {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {f : E → ℝ} {F : E → E}
    {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (c : E) {s : ℝ} (hs : 0 < s) :
    s * √(∑ i, slope μ f i c s * slope μ f i c s) ≤ mean μ (fun x => ‖F x‖) c s := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let K := L * (2 * n + 3) / 2
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨T, hTs, hTK⟩ : ∃ T, s ≤ T ∧ K * (√T)⁻¹ ≤ δ / 2 := by
    refine ⟨max s ((2 * K / δ) ^ 2), le_max_left _ _, ?_⟩
    have h : 2 * K / δ ≤ √(max s ((2 * K / δ) ^ 2)) := Real.le_sqrt_of_sq_le (le_max_right _ _)
    have hpos : 0 < √(max s ((2 * K / δ) ^ 2)) :=
      Real.sqrt_pos.mpr (hs.trans_le (le_max_left _ _))
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    rw [div_le_iff₀ hδ] at h
    linarith
  have hT0 : 0 < T := hs.trans_le hTs
  let e := (δ / (2 * T)) ^ 2
  have he : 0 < e := by positivity
  have hes : T * √e = δ / 2 := by
    rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨B, hB0, hBx, hBf⟩ := exists_bound hS hf
  let q (x : E) (r : ℝ) := ∑ i, slope μ f i x r * slope μ f i x r
  have hq0 (x r) : 0 ≤ q x r := sum_nonneg fun i _ => mul_self_nonneg _
  let W (x : E) (r : ℝ) := r * √(q (c + x) r + e) - mean μ (fun x => ‖F x‖) (c + x) r - δ
  have hW : W 0 s ≤ 0 := by
    refine max_principle (W := W) (B := T * √(n * (2 * B ^ 2) ^ 2 + e)) (M := n * B ^ 2) hTs
      (by positivity) ?_ ?_ ?_ ?_
    · have h (g : E → ℝ) (hg : Continuous g) := shift_cont hS hμ hg c
      have h3 := h f hf
      have h4 := h (fun x => ‖F x‖) (by fun_prop)
      have h5 (i : Fin n) := h (fun x => x i) (by fun_prop)
      have h6 (i : Fin n) := h (fun x => x i * f x) (by fun_prop)
      unfold Function.uncurry W q slope
      fun_prop
    · intro x r hr
      have h3 : 0 ≤ mean μ (fun x => ‖F x‖) (c + x) r := integral_nonneg fun _ => norm_nonneg _
      have h4 : r * √(q (c + x) r + e) ≤ T * √(n * (2 * B ^ 2) ^ 2 + e) :=
        mul_le_mul hr.2 (Real.sqrt_le_sqrt (by
          linarith [show q (c + x) r ≤ _ from slope_bound hS hμ hB0 hBx hBf (c + x) r]))
          (Real.sqrt_nonneg _) hT0.le
      simp only [W]
      linarith
    · intro x
      have h3 := terminal hS hμ hp hd hL hf hF h1 h2 (c + x) hT0
      have h4 : √(q (c + x) T + e) ≤ √(q (c + x) T) + √e := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (hq0 (c + x) T), Real.sq_sqrt he.le,
          mul_nonneg (Real.sqrt_nonneg (q (c + x) T)) (Real.sqrt_nonneg e)]
      have h5 := mul_le_mul_of_nonneg_left h4 hT0.le
      change T * √(q (c + x) T) ≤ _ + K * _ at h3
      simp only [W]
      linarith
    · intro x r hr _
      obtain ⟨g, l, h, hl⟩ := hasGen_scaled hS hμ hp hd hf (c + x) (hs.trans_le hr.1) he
      have h3 := hasGen_mean hS hμ (f := fun x => ‖F x‖) (by fun_prop) (c + x) r
      have h4 := ((h.lin 1 (-1) h3).lin 1 (-δ) (hasGen_const 1)).shift c
      refine ⟨_, _, _, bary_bound hS hμ hBx (c + x) r, h4.congr (l' := l) (fun y τ => ?_)
        (by ring), hl⟩
      simp only [W, q]
      ring
  simp only [W, add_zero] at hW
  have h3 : √(q c s) ≤ √(q c s + e) := Real.sqrt_le_sqrt (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hs.le
  change s * √(q c s) ≤ _
  linarith

/-- **Cheeger-type inequality for tilts.** For a log-concave density with compact support and a
function `f` with values in `[0, 1]`, the variance under the tilt at time `s` is at most
`s^{-1/2}` times the expected gradient norm. -/
private theorem tilt_cheeger {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {f : E → ℝ} {F : E → E}
    {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (c : E) {s : ℝ} (hs : 0 < s) :
    mean μ (fun x => f x ^ 2) c s - mean μ f c s ^ 2 ≤ (√s)⁻¹ * mean μ (fun x => ‖F x‖) c s := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨B, hB0, hBx, -⟩ := exists_bound hS hf
  obtain ⟨A, hA0, -, hAF⟩ := exists_bound hS (f := fun x => ‖F x‖) (by fun_prop)
  let T := max s (A ^ 2 / δ)
  have hTs : s ≤ T := le_max_left _ _
  have hT0 : 0 < T := hs.trans_le hTs
  let G := mean μ (fun x => ‖F x‖)
  have hG0 (x r) : 0 ≤ G x r := integral_nonneg fun _ => norm_nonneg _
  let V (x : E) (r : ℝ) := mean μ (fun x => f x ^ 2) x r - mean μ f x r * mean μ f x r
  have hV (x r) : V x r ≤ 1 / 4 := by
    have := prob_tilt hS hμ x r
    have h3 : mean μ (fun x => f x ^ 2) x r ≤ mean μ f x r :=
      integral_mono (integrable_tilt hS hμ x r (by fun_prop)) (integrable_tilt hS hμ x r hf)
        fun y => by simp only; nlinarith [(h01 y).1, (h01 y).2]
    simp only [V]
    nlinarith [sq_nonneg (mean μ f x r - 1 / 2)]
  let q (x : E) (r : ℝ) := ∑ i, slope μ f i x r * slope μ f i x r
  have hq0 (x r) : 0 ≤ q x r := sum_nonneg fun i _ => mul_self_nonneg _
  have hqV (x : E) {r : ℝ} (hr : 0 < r) : q x r ≤ r⁻¹ * (1 / 4) := by
    have := prob_tilt hS hμ x r
    have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ x r hf
    have h3 := covariance_sq_le (ν := μ.tilted (shellTilt x r)) (fun hf => hi hf)
      (X := fun i y => y i - bary μ x r i) (fun i => by fun_prop) (fun i => by
        rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ,
          one_smul]
        exact sub_self _) (inv_pos.mpr hr) (fun v => by
        have h := cov_le hS hμ hp hd x hr v
        rwa [cov_quad hS hμ] at h) hf
    have h4 (i : Fin n) : ∫ y, (y i - bary μ x r i) * f y ∂μ.tilted (shellTilt x r) =
        slope μ f i x r := by
      simp_rw [sub_mul]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul]
      unfold slope bary mean
      ring
    simp only [h4] at h3
    have h5 : q x r = ∑ i, slope μ f i x r ^ 2 := sum_congr rfl fun i _ => (sq _).symm
    rw [h5]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le))
    refine le_trans (le_of_eq ?_) (hV x r)
    simp only [V, mean, sq (∫ _, _ ∂_)]
  let W (x : E) (r : ℝ) := V (c + x) r - (√r)⁻¹ * G (c + x) r - δ
  have hW : W 0 s ≤ 0 := by
    -- the inverse square root is made continuous on the whole line by clamping the time
    let W' (x : E) (r : ℝ) := V (c + x) r - (√(max r (s / 2)))⁻¹ * G (c + x) r - δ
    have hWW {x : E} {r : ℝ} (hr : s / 2 ≤ r) : W' x r = W x r := by
      simp only [W', W, max_eq_left hr]
    rw [← hWW (by linarith)]
    refine max_principle (W := W') (B := 1 / 4) (M := n * B ^ 2) hTs (by positivity)
      ?_ ?_ ?_ ?_
    · have h3 := shift_cont hS hμ hf c
      have h4 := shift_cont hS hμ (g := fun x => ‖F x‖) (by fun_prop) c
      have h5 := shift_cont hS hμ (g := fun x => f x ^ 2) (by fun_prop) c
      have h6 : Continuous fun q : E × ℝ => (√(max q.2 (s / 2)))⁻¹ := by
        refine Continuous.inv₀ (by fun_prop) fun q => (Real.sqrt_pos.mpr ?_).ne'
        exact (half_pos hs).trans_le (le_max_right _ _)
      exact ((h5.sub (h3.mul h3)).sub (h6.mul h4)).sub continuous_const
    · intro x r _
      have h3 : 0 ≤ (√(max r (s / 2)))⁻¹ * G (c + x) r :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hG0 _ _)
      simp only [W']
      linarith [hV (c + x) r]
    · intro x
      have := prob_tilt hS hμ (c + x) T
      have h3 := MidpointBound.variance_le (hp.midpointBound_tilted hd (c + x) T) hT0
        (fun hf => integrable_tilt hS hμ (c + x) T hf) hf hF (L := L)
        (fun y z => by linarith [(abs_le.mp (h1 y z)).2])
      have h4 : mean μ (fun x => ‖F x‖ ^ 2) (c + x) T ≤ A ^ 2 :=
        (le_abs_self _).trans (mean_abs_le hS hμ (fun y hy => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAF y hy) 2) _ _)
      have h5 : T * V (c + x) T ≤ A ^ 2 := by
        refine le_trans (le_of_eq ?_) (h3.trans h4)
        simp only [V, mean, sq (∫ _, _ ∂_)]
      have h6 : A ^ 2 ≤ T * δ := by
        have := le_max_right s (A ^ 2 / δ)
        rwa [div_le_iff₀ hδ] at this
      have h7 : V (c + x) T ≤ δ := le_of_mul_le_mul_left (h5.trans h6) hT0
      have h8 : 0 ≤ (√T)⁻¹ * G (c + x) T :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hG0 _ _)
      rw [hWW (by linarith)]
      simp only [W]
      linarith
    · intro x r hr _
      have hr0 : 0 < r := hs.trans_le hr.1
      have h3 := hasGen_mean hS hμ hf (c + x) r
      have h4 := (hasGen_mean hS hμ (f := fun x => f x ^ 2) (by fun_prop) (c + x) r).lin 1 (-1)
        (h3.mul h3)
      have hR0 : 0 < √r := Real.sqrt_pos.mpr hr0
      have hdt : HasDerivAt (fun τ : ℝ => (√(max τ (s / 2)))⁻¹) (-(1 / (2 * √r)) / √r ^ 2) r := by
        refine ((Real.hasDerivAt_sqrt hr0.ne').inv hR0.ne').congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (show s / 2 < r by linarith [hr.1])] with τ hτ
        simp only [Pi.inv_apply, max_eq_left hτ.le]
      have h5 := (hasGen_mean hS hμ (f := fun x => ‖F x‖) (by fun_prop) (c + x) r).time_mul hdt
      have h6 := ((h4.lin 1 (-1) h5).lin 1 (-δ) (hasGen_const 1)).shift c
      refine ⟨_, _, _, bary_bound hS hμ hBx (c + x) r, h6.congr
        (l' := (1 / (2 * √r)) / √r ^ 2 * G (c + x) r - q (c + x) r) (fun y τ => ?_) ?_, ?_⟩
      · simp only [W', V, G]
        ring
      · simp only [q, slope, G]
        ring
      · have h7 := contraction hS hμ hp hd hL hf hF h1 h2 (c + x) hr0
        change r * √(q (c + x) r) ≤ G (c + x) r at h7
        have h8 : √(q (c + x) r) ≤ (2 * √r)⁻¹ := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, (hqV (c + x) hr0).trans_eq ?_⟩
          rw [mul_inv, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hr0.le]
          ring
        have h9 := Real.mul_self_sqrt (hq0 (c + x) r)
        rw [Real.sq_sqrt hr0.le, sub_nonneg, ← h9, one_div, div_mul_eq_mul_div, le_div_iff₀ hr0]
        nlinarith [mul_le_mul h8 h7 (by positivity) (by positivity)]
  simp only [W, V, add_zero] at hW
  rw [sq]
  linarith

end Cheeger

/-! ### Thin-shell bounds for linear images -/

section Projection

open ProbabilityTheory WithLp
open scoped MatrixOrder

variable {k : ℕ}

private lemma norm_convex_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a b : F)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖(1 - t) • a + t • b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h2 := norm_add_sq_real ((1 - t) • a) (t • b)
  have h3 := norm_sub_sq_real a b
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (sub_pos.mpr h1).le] at h2
  have h4 := mul_nonneg (mul_nonneg h0.le (sub_pos.mpr h1).le) (sq_nonneg ‖a - b‖)
  rw [h3] at h4
  rw [h2]
  linarith

private lemma gauss_factor_logConcave {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (a b : F) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (c * Real.exp (-(‖a‖ ^ 2) / 2)) ^ (1 - t) * (c * Real.exp (-(‖b‖ ^ 2) / 2)) ^ t ≤
      c * Real.exp (-(‖(1 - t) • a + t • b‖ ^ 2) / 2) := by
  have h4 := norm_convex_sq a b h0 h1
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hc, sub_add_cancel,
    Real.rpow_one, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  linarith

private lemma ofReal_logConcave_mul {a b c d x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h0 : 0 < t) (h1 : t < 1) (h2 : a ^ (1 - t) * b ^ t ≤ x)
    (h3 : c ^ (1 - t) * d ^ t ≤ y) :
    (ENNReal.ofReal a * ENNReal.ofReal c) ^ (1 - t) * (ENNReal.ofReal b * ENNReal.ofReal d) ^ t ≤
      ENNReal.ofReal x * ENNReal.ofReal y := by
  have h1t := (sub_pos.mpr h1).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1t, ENNReal.mul_rpow_of_nonneg _ _ h0.le,
    mul_mul_mul_comm, ENNReal.ofReal_rpow_of_nonneg ha h1t,
    ENNReal.ofReal_rpow_of_nonneg hb h0.le, ENNReal.ofReal_rpow_of_nonneg hc h1t,
    ENNReal.ofReal_rpow_of_nonneg hd h0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) (ENNReal.ofReal_le_ofReal h3)

private lemma marginal_logConcave {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E → ℝ}
    (hp : IsLogConcaveDensity p) {q : E → G → ℝ} (hq0 : ∀ x z, 0 ≤ q x z)
    (hqm : ∀ z, Measurable fun x => ENNReal.ofReal (q x z))
    (hq : ∀ x y z w (t : ℝ), 0 < t → t < 1 →
      q x z ^ (1 - t) * q y w ^ t ≤ q ((1 - t) • x + t • y) ((1 - t) • z + t • w))
    (z w : G) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (q x z)) ^ (1 - t) *
      (∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (q x w)) ^ t ≤
        ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (q x ((1 - t) • z + t • w)) := by
  have hm (z) : Measurable fun x => ENNReal.ofReal (p x) * ENNReal.ofReal (q x z) :=
    (ENNReal.measurable_ofReal.comp hp.1).mul (hqm z)
  exact MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler h0 h1
    (hm z) (hm w) (hm ((1 - t) • z + t • w)) fun x y =>
      ofReal_logConcave_mul (hp.2.1 x) (hp.2.1 y) (hq0 x z) (hq0 y w) h0 h1
        (hp.2.2 x y t h0 h1) (hq x y z w t h0 h1)

/-- The law of an affine image of a log-concave law plus independent Gaussian noise with
positive-definite covariance has a log-concave density. -/
private lemma exists_smeared_density {p : E → ℝ} (hp : IsLogConcaveDensity p)
    [IsProbabilityMeasure ν] (hd : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (m : EuclideanSpace ℝ (Fin k))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∃ f : EuclideanSpace ℝ (Fin k) → ℝ, IsLogConcaveDensity f ∧
      ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞, Measurable ψ →
        ∫⁻ z, ψ z ∂(volume.withDensity fun z => ENNReal.ofReal (f z)) =
          ∫⁻ x, ∫⁻ z, ψ z ∂(multivariateGaussian (L x - m) S) ∂ν := by
  let D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  let c : ℝ := ((√(2 * Real.pi)) ^ Fintype.card (Fin k))⁻¹ * (√S.det)⁻¹
  have hc : 0 < c := by
    have := hS.det_pos
    positivity
  let q (x : E) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
    c * Real.exp (-(‖D (z - (L x - m))‖ ^ 2) / 2)
  have hq (x z) : MetaMathlibExt.multivariateGaussianPDFReal (L x - m) S z = q x z := by
    simp only [MetaMathlibExt.multivariateGaussianPDFReal, q, c, D,
      MetaMathlibExt.norm_sq_sqrt_inv_apply hS]
  have hq0 (x z) : 0 ≤ q x z := by unfold q; positivity
  have hqlc (x y z w) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
      q x z ^ (1 - t) * q y w ^ t ≤ q ((1 - t) • x + t • y) ((1 - t) • z + t • w) := by
    have h3 : D ((1 - t) • z + t • w - (L ((1 - t) • x + t • y) - m)) =
        (1 - t) • D (z - (L x - m)) + t • D (w - (L y - m)) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [map_add, map_smul, map_smul]
      module
    have h2 := gauss_factor_logConcave hc (D (z - (L x - m))) (D (w - (L y - m))) h0 h1
    rw [← h3] at h2
    exact h2
  have hqc (x z) : q x z ≤ c := by
    refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg ‖D (z - (L x - m))‖
    linarith
  have hqm : Measurable (fun w : E × EuclideanSpace ℝ (Fin k) => ENNReal.ofReal (q w.1 w.2)) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold q
    fun_prop
  have hqx (z) : Measurable fun x : E => ENNReal.ofReal (q x z) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold q
    fun_prop
  have hqz (x) : Measurable fun z : EuclideanSpace ℝ (Fin k) => ENNReal.ofReal (q x z) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold q
    fun_prop
  have hpm : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp.1
  let h (z : EuclideanSpace ℝ (Fin k)) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (q x z) ∂ν
  have hh : Measurable h := hqm.lintegral_prod_left'
  have hhc (z) : h z ≤ ENNReal.ofReal c := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hqc x z)).trans ?_
    simp
  have hht (z) : h z ≠ ⊤ := ((hhc z).trans_lt ENNReal.ofReal_lt_top).ne
  have hhp (z) : h z = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (q x z) := by
    simp only [h]
    rw [hd, lintegral_withDensity_eq_lintegral_mul _ hpm (hqx z)]
    rfl
  refine ⟨fun z => (h z).toReal, ⟨hh.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · intro z w t ht0 ht1
    have hpl := marginal_logConcave hp hq0 hqx hqlc z w ht0 ht1
    rw [← hhp, ← hhp, ← hhp] at hpl
    change (h z).toReal ^ (1 - t) * (h w).toReal ^ t ≤ _
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hht _) hpl
  · intro ψ hψ
    have h1 : (fun z => ENNReal.ofReal (h z).toReal) = h := funext fun z =>
      ENNReal.ofReal_toReal (hht z)
    rw [h1, lintegral_withDensity_eq_lintegral_mul _ hh hψ]
    calc ∫⁻ z, (h * ψ) z =
          ∫⁻ z : EuclideanSpace ℝ (Fin k), (∫⁻ x, ENNReal.ofReal (q x z) * ψ z ∂ν) := by
          refine lintegral_congr fun z => ?_
          rw [lintegral_mul_const _ (hqx z)]
          rfl
      _ = ∫⁻ x, (∫⁻ z : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (q x z) * ψ z) ∂ν := by
          refine lintegral_lintegral_swap ?_
          exact ((hqm.comp measurable_swap).mul (hψ.comp measurable_fst)).aemeasurable
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [MetaMathlibExt.multivariateGaussian_eq_withDensity _ hS,
            lintegral_withDensity_eq_lintegral_mul _ _ hψ]
          · simp only [hq, Pi.mul_apply]
          · simp only [hq]
            exact hqz x

/-- The square of an integral is at most the integral of the square, in extended form. -/
private lemma ofReal_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ENNReal.ofReal ((∫ x, f x ∂P) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := by
  by_cases h : Integrable (fun x => f x ^ 2) P
  · rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := variance_nonneg f P
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hf).mpr h)] at h1
    simpa using h1
  · have h1 : ¬ HasFiniteIntegral (fun x => f x ^ 2) P := fun h2 => h ⟨hf.pow 2, h2⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _),
      not_lt, top_le_iff] at h1
    rw [h1]
    exact le_top

/-- **Thin-shell bound for affine images.** If the centred affine image `L x - m` has covariance
at most one half, the variance of its squared norm is at most the dimension times the thin-shell
variance constant. -/
private lemma thin_shell_affine {p : E → ℝ} (hp : IsLogConcaveDensity p) [IsProbabilityMeasure ν]
    (hd : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) (hk : 0 < k)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (m : EuclideanSpace ℝ (Fin k))
    (hm : ∀ i, ∫ x, (L x - m) i ∂ν = 0)
    (hcov : ∀ v : Fin k → ℝ, ∫ x, (∑ i, v i * (L x - m) i) ^ 2 ∂ν ≤ 1 / 2 * ∑ i, v i ^ 2) :
    ∫ x, (‖L x - m‖ ^ 2 - ∫ y, ‖L y - m‖ ^ 2 ∂ν) ^ 2 ∂ν ≤ k * σ := by
  let U (x : E) := L x - m
  have hU : Continuous U := by unfold U; fun_prop
  have hUi (i : Fin k) : Continuous fun x => U x i := by unfold U; fun_prop
  let B : Matrix (Fin k) (Fin k) ℝ := fun i j => ∫ x, U x i * U x j ∂ν
  let S : Matrix (Fin k) (Fin k) ℝ := 1 - B
  have hBs (i j) : B i j = B j i := by simp only [B, mul_comm]
  have hSa (i j) : S i j = (if i = j then 1 else 0) - B i j := by
    simp only [S, Matrix.sub_apply, Matrix.one_apply]
  have hBq (v : Fin k → ℝ) : v ⬝ᵥ B *ᵥ v = ∫ x, (∑ i, v i * U x i) ^ 2 ∂ν := by
    have h1 (x) : (∑ i, v i * U x i) ^ 2 = ∑ i, ∑ j, v i * v j * (U x i * U x j) := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    simp only [B]
    ring
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · ext i j
      simp [S, hBs i j, Matrix.one_apply, eq_comm]
    · have h1 := hcov v
      rw [← hBq v] at h1
      have h2 : 0 < ∑ i, v i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ i, by
          have : v i ≠ 0 := hi
          positivity⟩
      have h3 : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp [dotProduct, sq]
      simp only [star_trivial, S, sub_mulVec, one_mulVec, dotProduct_sub, h3]
      linarith
  obtain ⟨f, hf, hρ⟩ := exists_smeared_density hp hd L m hS
  let ρ : Measure (EuclideanSpace ℝ (Fin k)) := volume.withDensity fun z => ENNReal.ofReal (f z)
  let N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S
  have hNt (u : EuclideanSpace ℝ (Fin k)) : multivariateGaussian u S = N.map (fun g => u + g) := by
    simp only [N, multivariateGaussian]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp
  have hNi (i : Fin k) : MemLp (fun g : EuclideanSpace ℝ (Fin k) => g i) 2 N :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have hN0 (i : Fin k) : ∫ g, g i ∂N = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := N))
    simpa [N] using h
  have hN2 (i j : Fin k) : ∫ g, g i * g j ∂N = S i j := by
    have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k)))
      hS.posSemidef i j
    rw [covariance_eq_sub (hNi i) (hNi j)] at h
    have h1 : ∫ g, g i ∂N = 0 := hN0 i
    simpa [N, h1] using h
  have hρm : ρ = (ν.prod N).map (fun w => U w.1 + w.2) := by
    refine Measure.ext fun A hA => ?_
    have h1 := hρ (A.indicator 1) (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA] at h1
    change ρ A = _ at h1
    rw [h1, Measure.map_apply (by fun_prop) hA, Measure.prod_apply
      ((show Measurable fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 + w.2 by fun_prop) hA)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_indicator_one hA, hNt, Measure.map_apply (by fun_prop) hA]
    rfl
  have hTm : Measurable fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 + w.2 := by fun_prop
  have hNi1 (i : Fin k) : Integrable (fun g : EuclideanSpace ℝ (Fin k) => g i) N :=
    (hNi i).integrable one_le_two
  have hiso : IsIsotropicLogConcave ρ := by
    refine ⟨?_, ⟨f, hf, rfl⟩, fun i => ?_, fun i j => ?_⟩
    · rw [hρm]
      exact (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).mpr inferInstance
    · have h1 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 i + w.2 i) (ν.prod N) :=
        ((hi (hUi i)).comp_fst N).add ((hNi1 i).comp_snd ν)
      rw [hρm]
      refine ⟨(integrable_map_measure (by fun_prop) hTm.aemeasurable).mpr h1, ?_⟩
      rw [integral_map hTm.aemeasurable (by fun_prop)]
      change ∫ w, (U w.1 i + w.2 i) ∂(ν.prod N) = 0
      rw [integral_add ((hi (hUi i)).comp_fst N) ((hNi1 i).comp_snd ν),
        integral_fun_fst (fun x => U x i),
        integral_fun_snd (fun g : EuclideanSpace ℝ (Fin k) => g i), hN0 i]
      simpa [U] using hm i
    · have a1 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 i * U w.1 j)
          (ν.prod N) := (hi ((hUi i).mul (hUi j))).comp_fst N
      have a2 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 i * w.2 j)
          (ν.prod N) := (hi (hUi i)).mul_prod (hNi1 j)
      have a3 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) => U w.1 j * w.2 i)
          (ν.prod N) := (hi (hUi j)).mul_prod (hNi1 i)
      have a4 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) => w.2 i * w.2 j)
          (ν.prod N) := ((hNi i).integrable_mul (hNi j)).comp_snd ν
      have h1 (w : E × EuclideanSpace ℝ (Fin k)) : (U w.1 + w.2) i * (U w.1 + w.2) j =
          (U w.1 i * U w.1 j + U w.1 i * w.2 j) + (U w.1 j * w.2 i + w.2 i * w.2 j) := by
        simp only [PiLp.add_apply]
        ring
      rw [hρm]
      refine ⟨(integrable_map_measure (by fun_prop) hTm.aemeasurable).mpr ?_, ?_⟩
      · refine ((a1.add a2).add (a3.add a4)).congr (Filter.Eventually.of_forall fun w => ?_)
        exact (h1 w).symm
      · rw [integral_map hTm.aemeasurable (by fun_prop)]
        simp_rw [h1]
        have a12 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) =>
            U w.1 i * U w.1 j + U w.1 i * w.2 j) (ν.prod N) := a1.add a2
        have a34 : Integrable (fun w : E × EuclideanSpace ℝ (Fin k) =>
            U w.1 j * w.2 i + w.2 i * w.2 j) (ν.prod N) := a3.add a4
        rw [integral_add a12 a34, integral_add a1 a2, integral_add a3 a4,
          integral_prod_mul (fun x => U x i) (fun g : EuclideanSpace ℝ (Fin k) => g j),
          integral_prod_mul (fun x => U x j) (fun g : EuclideanSpace ℝ (Fin k) => g i),
          integral_fun_fst (fun x => U x i * U x j),
          integral_fun_snd (fun g : EuclideanSpace ℝ (Fin k) => g i * g j), hN0, hN0, hN2]
        rw [hSa]
        change _ • B i j + _ + (_ + _) = _
        simp
  let T := ∫ y, ‖U y‖ ^ 2 ∂ν
  have hTr : T = ∑ i, B i i := by
    simp only [T, EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    exact sum_congr rfl fun i _ => by simp only [B, sq]
  have hmean (u : EuclideanSpace ℝ (Fin k)) :
      ∫ g, (‖u + g‖ ^ 2 - (k : ℝ)) ∂N = ‖u‖ ^ 2 - T := by
    have h1 (g : EuclideanSpace ℝ (Fin k)) : ‖u + g‖ ^ 2 - (k : ℝ) =
        ∑ i, (u i ^ 2 + 2 * u i * g i + g i * g i - 1) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.add_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have h2 (i : Fin k) : Integrable (fun g : EuclideanSpace ℝ (Fin k) => 2 * u i * g i) N :=
      (hNi1 i).const_mul _
    have h3 (i : Fin k) : Integrable (fun g : EuclideanSpace ℝ (Fin k) => g i * g i) N :=
      (hNi i).integrable_mul (hNi i)
    have h4 (i : Fin k) : Integrable (fun g : EuclideanSpace ℝ (Fin k) =>
        u i ^ 2 + 2 * u i * g i + g i * g i - 1) N :=
      (((integrable_const _).add (h2 i)).add (h3 i)).sub (integrable_const _)
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => h4 i, hTr, EuclideanSpace.real_norm_sq_eq,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h5 : Integrable (fun g : EuclideanSpace ℝ (Fin k) => u i ^ 2 + 2 * u i * g i) N :=
      (integrable_const _).add (h2 i)
    have h6 : Integrable (fun g : EuclideanSpace ℝ (Fin k) =>
        u i ^ 2 + 2 * u i * g i + g i * g i) N := h5.add (h3 i)
    rw [integral_sub h6 (integrable_const _), integral_add h5 (h3 i),
      integral_add (integrable_const _) (h2 i), integral_const_mul, hN0, hN2]
    rw [hSa]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, ite_true]
    ring
  have h1 := (normalizedRadiusVariance_le_constant hk hiso).trans hσ
  rw [normalizedRadiusVariance, ENNReal.div_le_iff (by simp [hk.ne']) (by simp)] at h1
  rw [hρ _ (by fun_prop)] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal ((‖U x‖ ^ 2 - T) ^ 2) ∂ν ≤ ENNReal.ofReal σ * (k : ℝ≥0∞) := by
    refine (lintegral_mono fun x => ?_).trans h1
    rw [hNt, lintegral_map (by fun_prop) (by fun_prop), ← hmean]
    exact ofReal_sq_integral_le (Continuous.aestronglyMeasurable (by fun_prop))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi (by fun_prop))
    (Filter.Eventually.of_forall fun x => sq_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hσ0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [mul_comm]
  exact h2

end Projection

/-! ### Third moments from the thin-shell constant -/

/-- A family whose partial sums over `s` have absolute value at most `R √|s|` has square sum at
most `2 (1 + log n) R ^ 2`. -/
private lemma sum_sq_le_of_partial {d : Fin n → ℝ} {R : ℝ}
    (h : ∀ s : Finset (Fin n), |∑ i ∈ s, d i| ≤ R * √(#s)) :
    ∑ i, d i ^ 2 ≤ 2 * (1 + Real.log n) * R ^ 2 := by
  let σ := Tuple.sort d
  let g : Fin n → ℝ := d ∘ σ
  have hg : Monotone g := Tuple.monotone_sort d
  have hs (s : Finset (Fin n)) : |∑ i ∈ s, g i| ≤ R * √(#s) := by
    have h1 := h (s.map σ.toEmbedding)
    rwa [sum_map, card_map] at h1
  have key {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (h1 : c * x ≤ R * √c) : x ^ 2 ≤ R ^ 2 * c⁻¹ := by
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ hc]
    have h3 : c * (x ^ 2 * c) ≤ c * R ^ 2 := by linarith
    exact le_of_mul_le_mul_left h3 hc
  have hi (i : Fin n) : g i ^ 2 ≤ R ^ 2 * ((n - i : ℕ) : ℝ)⁻¹ + R ^ 2 * ((i + 1 : ℕ) : ℝ)⁻¹ := by
    have hn : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by
      have := i.isLt
      exact_mod_cast (by omega : 0 < n - (i : ℕ))
    have hn' : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    rcases le_total 0 (g i) with h0 | h0
    · have h1 : ((n - i : ℕ) : ℝ) * g i ≤ ∑ j ∈ Finset.Ici i, g j := by
        have h2 := Finset.card_nsmul_le_sum (Finset.Ici i) g (g i)
          fun j hj => hg (Finset.mem_Ici.mp hj)
        rwa [Fin.card_Ici, nsmul_eq_mul] at h2
      have h2 := (le_abs_self _).trans (hs (Finset.Ici i))
      rw [Fin.card_Ici] at h2
      have h3 := key h0 hn (h1.trans h2)
      have : 0 ≤ R ^ 2 * ((i + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · have h1 : ∑ j ∈ Finset.Iic i, g j ≤ ((i + 1 : ℕ) : ℝ) * g i := by
        have h2 := Finset.sum_le_card_nsmul (Finset.Iic i) g (g i)
          fun j hj => hg (Finset.mem_Iic.mp hj)
        rwa [Fin.card_Iic, nsmul_eq_mul] at h2
      have h2 := (neg_abs_le _).trans h1
      have h4 := hs (Finset.Iic i)
      rw [Fin.card_Iic] at h4
      have h3 := key (x := -g i) (by linarith) hn' (by linarith)
      rw [neg_sq] at h3
      have : 0 ≤ R ^ 2 * ((n - i : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have hH : ∑ i : Fin n, ((i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h1 := harmonic_le_one_add_log n
    rw [harmonic] at h1
    push_cast at h1
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)⁻¹)] at h1
    simpa using h1
  have hH' : ∑ i : Fin n, ((n - i : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log n := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) hH
    have := i.isLt
    congr 2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  calc ∑ i, d i ^ 2 = ∑ i, g i ^ 2 := (Equiv.sum_comp σ fun i => d i ^ 2).symm
    _ ≤ ∑ i : Fin n, (R ^ 2 * ((n - i : ℕ) : ℝ)⁻¹ + R ^ 2 * ((i + 1 : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun i _ => hi i
    _ = R ^ 2 * (∑ i : Fin n, ((n - i : ℕ) : ℝ)⁻¹) + R ^ 2 * ∑ i : Fin n, ((i + 1 : ℕ) : ℝ)⁻¹ := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (add_le_add hH hH') (sq_nonneg R)
        linarith

private lemma symm_spectral {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Uᵀ * U = 1 ∧
      Uᵀ * A * U = diagonal d ∧ ∑ i, ∑ j, A i j ^ 2 = ∑ i, d i ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have h1 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have h3 : A = U * diagonal d * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h
  have h4 : Uᵀ * A * U = diagonal d := by
    rw [h3]
    calc Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨U, d, h1, h4, ?_⟩
  have h5 : ∑ i, ∑ j, A i j ^ 2 = trace (A * A) := by
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h := hA
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    rw [sq, ← congrFun (congrFun h i) j, transpose_apply]
  have h6 : trace (A * A) = trace (diagonal d * diagonal d) := by
    nth_rewrite 1 [h3]
    rw [Matrix.mul_assoc, trace_mul_comm, ← h4]
    simp only [Matrix.mul_assoc]
  rw [h5, h6, diagonal_mul_diagonal, trace_diagonal]
  exact sum_congr rfl fun i _ => (sq _).symm

/-- The variance of the squared norm of a projection, from the thin-shell constant. -/
private lemma partial_variance {p : E → ℝ} (hp : IsLogConcaveDensity p) [IsProbabilityMeasure ν]
    (hd : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) {b : Fin n → ℝ}
    (hb : ∀ i, ∫ x, (x i - b i) ∂ν = 0) {ι : Type*} (s : Finset ι) (U : Fin n → ι → ℝ)
    {a : ℝ} (ha : 0 < a)
    (hcov : ∀ v : ι → ℝ, ∫ x, (∑ j ∈ s, v j * ∑ i, U i j * (x i - b i)) ^ 2 ∂ν ≤
      a * ∑ j ∈ s, v j ^ 2) :
    let Q := fun x : E => ∑ j ∈ s, (∑ i, U i j * (x i - b i)) ^ 2
    ∫ x, (Q x - ∫ y, Q y ∂ν) ^ 2 ∂ν ≤ 4 * a ^ 2 * (#s * σ) := by
  intro Q
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Q]
  let e := s.equivFin.symm
  let r := (√(2 * a))⁻¹
  have hr2 : r ^ 2 = (2 * a)⁻¹ := by
    simp only [r, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
  have hr0 : 0 < r := by positivity
  have hsum (g : ι → ℝ) : ∑ l : Fin #s, g (e l) = ∑ j ∈ s, g j := by
    rw [← Finset.sum_coe_sort s g]
    exact Equiv.sum_comp e fun j => g j
  let L₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin #s) :=
    { toFun := fun x => WithLp.toLp 2 fun l => r * ∑ i, U i (e l) * x i
      map_add' := fun x y => by
        ext l
        simp [mul_add, sum_add_distrib]
      map_smul' := fun t x => by
        ext l
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun i _ => by ring }
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin #s) := LinearMap.toContinuousLinearMap L₀
  let m : EuclideanSpace ℝ (Fin #s) := WithLp.toLp 2 fun l => r * ∑ i, U i (e l) * b i
  have hLm (x : E) (l) : (L x - m) l = r * ∑ i, U i (e l) * (x i - b i) := by
    have : (L x - m) l = r * ∑ i, U i (e l) * x i - r * ∑ i, U i (e l) * b i := rfl
    rw [this, ← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hQ (x : E) : ‖L x - m‖ ^ 2 = r ^ 2 * Q x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hLm, mul_pow, ← mul_sum]
    rw [hsum fun j => (∑ i, U i j * (x i - b i)) ^ 2]
  have h := thin_shell_affine hp hd hi hσ0 hσ (Finset.card_pos.mpr hs) L m (fun l => by
    simp only [hLm]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi (by fun_prop)]
    simp [integral_const_mul, hb]) (fun v => by
    have h1 := hcov fun j => if hj : j ∈ s then v (e.symm ⟨j, hj⟩) else 0
    have h2 (g : ι → ℝ) : ∑ j ∈ s, (if hj : j ∈ s then v (e.symm ⟨j, hj⟩) else 0) * g j =
        ∑ l, v l * g (e l) := by
      rw [← hsum fun j => (if hj : j ∈ s then v (e.symm ⟨j, hj⟩) else 0) * g j]
      refine sum_congr rfl fun l _ => ?_
      rw [dite_eq_left (e l).2]
      simp
    have h3 : ∑ j ∈ s, (if hj : j ∈ s then v (e.symm ⟨j, hj⟩) else 0) ^ 2 = ∑ l, v l ^ 2 := by
      rw [← hsum fun j => (if hj : j ∈ s then v (e.symm ⟨j, hj⟩) else 0) ^ 2]
      refine sum_congr rfl fun l _ => ?_
      rw [dite_eq_left (e l).2]
      simp
    simp only [h2, h3] at h1
    have h4 (x : E) : (∑ l, v l * (L x - m) l) ^ 2 =
        r ^ 2 * (∑ l, v l * ∑ i, U i (e l) * (x i - b i)) ^ 2 := by
      rw [← mul_pow, mul_sum]
      congr 1
      exact sum_congr rfl fun l _ => by rw [hLm]; ring
    simp_rw [h4]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg r)).trans_eq ?_
    rw [hr2]
    field_simp)
  simp only [hQ, integral_const_mul, ← mul_sub, mul_pow] at h
  have h5 : (r ^ 2) ^ 2 = (4 * a ^ 2)⁻¹ := by
    rw [hr2, inv_pow]
    congr 1
    ring
  rw [h5, inv_mul_le_iff₀ (by positivity)] at h
  exact h

/-- **Third moments from the thin-shell constant.** The logarithm comes from summing the bounds
for the partial sums of the ordered eigenvalues. -/
private lemma third_moment_thin_shell {p : E → ℝ} (hp : IsLogConcaveDensity p)
    [IsProbabilityMeasure ν] (hd : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) {b : Fin n → ℝ}
    (hb : ∀ i, ∫ x, (x i - b i) ∂ν = 0) {a : ℝ} (ha : 0 < a)
    (hcov : ∀ v : Fin n → ℝ, ∫ x, (∑ i, v i * (x i - b i)) ^ 2 ∂ν ≤ a * ∑ i, v i ^ 2)
    (v : Fin n → ℝ) :
    ∑ i, ∑ j, (∫ x, (x i - b i) * (x j - b j) * ∑ k, v k * (x k - b k) ∂ν) ^ 2 ≤
      8 * (1 + Real.log n) * σ * a ^ 2 * ∫ x, (∑ k, v k * (x k - b k)) ^ 2 ∂ν := by
  let l (x : E) := ∑ k, v k * (x k - b k)
  have hl : Continuous l := by unfold l; fun_prop
  have hl0 : ∫ x, l x ∂ν = 0 := by
    unfold l
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    simp [integral_const_mul, hb]
  let T : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, (x i - b i) * (x j - b j) * l x ∂ν
  have hT : T.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, T, mul_comm (_ - b j)]
  obtain ⟨U, d, hU, hUT, hsq⟩ := symm_spectral hT
  let Λ := ∫ x, l x ^ 2 ∂ν
  have hΛ : 0 ≤ Λ := integral_nonneg fun _ => sq_nonneg _
  let R := √(4 * a ^ 2 * σ * Λ)
  have hdj (j : Fin n) : d j = ∫ x, (∑ i, U i j * (x i - b i)) ^ 2 * l x ∂ν := by
    have h1 : d j = (Uᵀ * T * U) j j := by rw [hUT, diagonal_apply_eq]
    have h2 (x : E) : (∑ i, U i j * (x i - b i)) ^ 2 * l x =
        ∑ k, ∑ i, U i j * ((x i - b i) * (x k - b k) * l x) * U k j := by
      rw [sq, sum_mul_sum, sum_mul, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [h1, h2, Matrix.mul_apply, sum_mul, transpose_apply]
    rw [integral_finsetSum _ fun k _ => hi (by fun_prop)]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_const_mul]
  have hR (s : Finset (Fin n)) : |∑ j ∈ s, d j| ≤ R * √(#s) := by
    let Q (x : E) := ∑ j ∈ s, (∑ i, U i j * (x i - b i)) ^ 2
    have hQ : Continuous Q := by unfold Q; fun_prop
    have h1 := partial_variance hp hd hi hσ0 hσ hb s U ha (fun w => by
      have h2 := hcov fun i => ∑ j ∈ s, U i j * w j
      have h3 (x : E) : ∑ i, (∑ j ∈ s, U i j * w j) * (x i - b i) =
          ∑ j ∈ s, w j * ∑ i, U i j * (x i - b i) := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      have h4 : ∑ i, (∑ j ∈ s, U i j * w j) ^ 2 = ∑ j ∈ s, w j ^ 2 := by
        have h5 (i : Fin n) : (∑ j ∈ s, U i j * w j) ^ 2 =
            ∑ j ∈ s, ∑ k ∈ s, w j * w k * (U i j * U i k) := by
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        simp_rw [h5]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_comm]
        have h6 (k : Fin n) : ∑ i, w j * w k * (U i j * U i k) =
            if j = k then w j * w k else 0 := by
          rw [← mul_sum]
          have h7 : ∑ i, U i j * U i k = (Uᵀ * U) j k := by simp [Matrix.mul_apply]
          rw [h7, hU, Matrix.one_apply]
          split_ifs <;> simp
        simp_rw [h6]
        rw [sum_ite_eq, ite_eq_left hj, sq]
      simp only [h3, h4] at h2
      exact h2)
    have h2 : ∑ j ∈ s, d j = ∫ x, (Q x - ∫ y, Q y ∂ν) * l x ∂ν := by
      simp_rw [sub_mul]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, hl0, mul_zero,
        sub_zero]
      simp only [Q, sum_mul, hdj]
      rw [integral_finsetSum _ fun k _ => hi (by fun_prop)]
    rw [h2]
    let V := ∫ x, (Q x - ∫ y, Q y ∂ν) ^ 2 ∂ν
    have hcs : (∫ x, (Q x - ∫ y, Q y ∂ν) * l x ∂ν) ^ 2 ≤ V * Λ := by
      set I := ∫ x, (Q x - ∫ y, Q y ∂ν) * l x ∂ν with hI
      have h3 (t : ℝ) : 0 ≤ V * (t * t) + 2 * I * t + Λ := by
        have h4 : 0 ≤ ∫ x, (t * (Q x - ∫ y, Q y ∂ν) + l x) ^ 2 ∂ν :=
          integral_nonneg fun _ => sq_nonneg _
        have h5 (x : E) : (t * (Q x - ∫ y, Q y ∂ν) + l x) ^ 2 =
            t * t * (Q x - ∫ y, Q y ∂ν) ^ 2 + 2 * t * ((Q x - ∫ y, Q y ∂ν) * l x) + l x ^ 2 := by
          ring
        simp_rw [h5] at h4
        rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
          integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
          integral_const_mul] at h4
        simp only [V, Λ]
        linarith
      have h6 := discrim_le_zero h3
      rw [discrim] at h6
      linarith
    refine Real.abs_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right h1 hΛ)) |>.trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have h := sum_sq_le_of_partial hR
  rw [← hsq, Real.sq_sqrt (by positivity)] at h
  refine h.trans_eq ?_
  ring

/-! ### Tilts of a log-concave law -/

section Tilts

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma tilt_density {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (c : E) {s : ℝ} (hs : 0 ≤ s) :
    ∃ q : E → ℝ, IsLogConcaveDensity q ∧
      μ.tilted (shellTilt c s) = volume.withDensity (fun x => ENNReal.ofReal (q x)) := by
  let Z := ∫ x, Real.exp (shellTilt c s x) ∂μ
  have hZ : 0 ≤ Z := integral_nonneg fun _ => (Real.exp_pos _).le
  let w (x : E) := Real.exp (shellTilt c s x) / Z
  have hw0 (x) : 0 ≤ w x := div_nonneg (Real.exp_pos _).le hZ
  have hwm : Measurable w := by
    refine Continuous.measurable ?_
    unfold w shellTilt
    fun_prop
  refine ⟨fun x => p x * w x, ⟨hp.1.mul hwm, fun x => mul_nonneg (hp.2.1 x) (hw0 x),
    fun x y t h0 h1 => ?_⟩, ?_⟩
  · have h2 := hp.2.2 x y t h0 h1
    change p x ^ (1 - t) * p y ^ t ≤ _ at h2
    change (p x * w x) ^ (1 - t) * (p y * w y) ^ t ≤ _
    rw [Real.mul_rpow (hp.2.1 x) (hw0 x), Real.mul_rpow (hp.2.1 y) (hw0 y), mul_mul_mul_comm]
    refine mul_le_mul h2 ?_ (mul_nonneg (Real.rpow_nonneg (hw0 x) _)
      (Real.rpow_nonneg (hw0 y) _)) (hp.2.1 _)
    rcases hZ.eq_or_lt with h | h
    · simp only [w, ← h, div_zero]
      rw [Real.zero_rpow h0.ne', mul_zero]
    · simp only [w, div_eq_mul_inv]
      rw [Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr hZ),
        Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr hZ), mul_mul_mul_comm,
        ← Real.rpow_add (inv_pos.mpr h), sub_add_cancel, Real.rpow_one, ← Real.exp_mul,
        ← Real.exp_mul, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hZ)
      have h3 := mul_le_mul_of_nonneg_left (norm_convex_sq x y h0 h1) hs
      simp only [shellTilt, inner_add_right, real_inner_smul_right]
      linarith
  · have h2 : (fun x => ENNReal.ofReal (p x * w x)) =
        (fun x => ENNReal.ofReal (p x)) * fun x => ENNReal.ofReal (w x) :=
      funext fun x => ENNReal.ofReal_mul (hp.2.1 x)
    have h3 : Measurable fun x => ENNReal.ofReal (p x) := ENNReal.measurable_ofReal.comp hp.1
    have h4 : Measurable fun x => ENNReal.ofReal (w x) := ENNReal.measurable_ofReal.comp hwm
    rw [h2, withDensity_mul _ h3 h4, ← hd]
    rfl

private lemma sq_integral_mul_le {f g : E → ℝ} [IsFiniteMeasure ν]
    (hff : Integrable (fun x => f x * f x) ν) (hfg : Integrable (fun x => f x * g x) ν)
    (hgg : Integrable (fun x => g x * g x) ν) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x * f x ∂ν) * ∫ x, g x * g x ∂ν := by
  have h3 (t : ℝ) : 0 ≤ (∫ x, f x * f x ∂ν) * (t * t) + 2 * (∫ x, f x * g x ∂ν) * t +
      ∫ x, g x * g x ∂ν := by
    have h4 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have h5 (x : E) : (t * f x + g x) ^ 2 =
        t * t * (f x * f x) + 2 * t * (f x * g x) + g x * g x := by ring
    simp_rw [h5] at h4
    have h6 : Integrable (fun x => t * t * (f x * f x) + 2 * t * (f x * g x)) ν :=
      (hff.const_mul _).add (hfg.const_mul _)
    rw [integral_add h6 hgg, integral_add (hff.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h4
    linarith
  have h6 := discrim_le_zero h3
  rw [discrim] at h6
  linarith

include hS hμ

private lemma third_le_of_thin_shell {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) (c : E) (s a : ℝ) (hs : 0 ≤ s) (ha : 0 < a)
    (hcov : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2)
    (v : Fin n → ℝ) : ∑ m, ∑ i, (∑ j, third μ c s m i j * v j) ^ 2 ≤
        8 * (1 + Real.log n) * σ * a ^ 2 * ∑ i, ∑ j, v i * cov μ c s i j * v j := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  obtain ⟨q, hq, hqd⟩ := tilt_density hp hd c hs
  have h1 := third_moment_thin_shell hq hqd (fun hf => hi hf) hσ0 hσ (b := bary μ c s) (fun i => by
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ,
        one_smul]
      exact sub_self _) ha (fun v => by
      have h2 := hcov v
      rw [cov_quad hS hμ] at h2
      exact h2) v
  rw [cov_quad hS hμ]
  refine le_of_eq_of_le (sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_) h1
  congr 1
  simp_rw [mul_sum]
  rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
  refine sum_congr rfl fun j _ => ?_
  unfold third mean
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)

private lemma third_dir_of_thin_shell {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) (c : E) (s : ℝ) (hs : 0 ≤ s) (θ : E) :
    let m := mean μ (fun x => inner ℝ θ x) c s
    let v := mean μ (fun x => (inner ℝ θ x - m) ^ 2) c s
    mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s ^ 2 ≤ 4 * σ * v ^ 3 := by
  intro m v
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  obtain ⟨q, hq, hqd⟩ := tilt_density hp hd c hs
  let Y (x : E) := inner ℝ θ x - m
  have hY : Continuous Y := by unfold Y; fun_prop
  have hv0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hY0 : ∫ x, Y x ∂μ.tilted (shellTilt c s) = 0 := by
    unfold Y
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have h1 : mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s =
      ∫ x, Y x * (Y x ^ 2 - v) ∂μ.tilted (shellTilt c s) := by
    have h2 (x : E) : Y x * (Y x ^ 2 - v) = Y x ^ 3 - v * Y x := by ring
    simp_rw [h2]
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, hY0, mul_zero,
      sub_zero]
    rfl
  have h2 := sq_integral_mul_le (ν := μ.tilted (shellTilt c s)) (f := Y)
    (g := fun x => Y x ^ 2 - v) (hi (by fun_prop)) (hi (by fun_prop)) (hi (by fun_prop))
  have h3 : ∫ x, Y x * Y x ∂μ.tilted (shellTilt c s) = v := by
    simp only [v, mean, Y, sq]
  rw [h1]
  rw [h3] at h2
  rcases hv0.eq_or_lt with h | h
  · rw [← h, zero_mul] at h2
    rw [← h]
    simpa using h2
  have hin (x : E) : ∑ i, θ i * (x i - bary μ c s i) = Y x := by
    have h4 : m = ∑ i, θ i * bary μ c s i := by
      simp only [m, mean, bary, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, mul_comm]
    simp only [Y, h4, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h4 := partial_variance hq hqd (fun hf => hi hf) hσ0 hσ (b := bary μ c s) (fun i => by
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ,
        one_smul]
      exact sub_self _) (univ : Finset Unit) (fun i _ => θ i) h (fun w => by
      simp only [univ_unique, sum_singleton, hin, mul_pow]
      rw [integral_const_mul]
      refine le_of_eq ?_
      rw [mul_comm]
      rfl)
  simp only [univ_unique, sum_singleton, hin, card_singleton, Nat.cast_one, one_mul] at h4
  have h5 : ∫ x, (Y x ^ 2 - v) * (Y x ^ 2 - v) ∂μ.tilted (shellTilt c s) ≤ 4 * v ^ 2 * σ := by
    refine le_of_eq_of_le ?_ h4
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sq _).symm)
  refine h2.trans ((mul_le_mul_of_nonneg_left h5 hv0).trans_eq ?_)
  ring

end Tilts

/-! ### Tails of the gradient at small expectations -/

section Tail

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
include hS hμ

/-- The derivative of an expectation along a line of tilts. -/
private lemma mean_dir {f : E → ℝ} (hf : Continuous f) (c θ : E) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => mean μ f (c + r • θ) s)
      (mean μ (fun x => inner ℝ θ x * f x) (c + t • θ) s -
        mean μ f (c + t • θ) s * mean μ (fun x => inner ℝ θ x) (c + t • θ) s) t := by
  have h := tilt_deriv hS hμ (F := fun r x => shellTilt (c + r • θ) s x)
    (G := fun _ x => inner ℝ θ x) (by unfold Function.uncurry shellTilt; fun_prop) (by fun_prop)
    (fun r x => by
      have h1 : HasDerivAt (fun r : ℝ => inner ℝ c x + r * inner ℝ θ x - s * ‖x‖ ^ 2 / 2)
          (1 * inner ℝ θ x) r :=
        (((hasDerivAt_id' r).mul_const _).const_add _).sub_const _
      simpa [shellTilt, inner_add_left, real_inner_smul_left] using h1) hf t
  exact h

/-- The variance of a linear form grows by a bounded factor along a short line of tilts. -/
private lemma var_dir_le {σ : ℝ} (hσ0 : 0 < σ)
    (hthird : ∀ (c : E) (s : ℝ), 0 ≤ s → ∀ θ : E,
      let m := mean μ (fun x => inner ℝ θ x) c s
      let v := mean μ (fun x => (inner ℝ θ x - m) ^ 2) c s
      mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s ^ 2 ≤ 4 * σ * v ^ 3)
    (c θ : E) {s a r : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hr : 0 ≤ r) (hr1 : r ≤ (4 * √(2 * a * σ))⁻¹)
    (h0 : mean μ (fun x => (inner ℝ θ x - mean μ (fun x => inner ℝ θ x) c s) ^ 2) c s ≤ a) :
    mean μ (fun x => (inner ℝ θ x -
      mean μ (fun x => inner ℝ θ x) (c + r • θ) s) ^ 2) (c + r • θ) s ≤ 8 * a := by
  let m (r : ℝ) := mean μ (fun x => inner ℝ θ x) (c + r • θ) s
  let v (r : ℝ) := mean μ (fun x => (inner ℝ θ x - m r) ^ 2) (c + r • θ) s
  let k (r : ℝ) := mean μ (fun x => (inner ℝ θ x - m r) ^ 3) (c + r • θ) s
  have hv0 (r) : 0 ≤ v r := integral_nonneg fun _ => sq_nonneg _
  have hkv (r) : k r ^ 2 ≤ 4 * σ * v r ^ 3 := hthird (c + r • θ) s hs θ
  have hvd (r) : HasDerivAt v (k r) r := by
    have := prob_tilt hS hμ (c + r • θ) s
    have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ (c + r • θ) s hf
    have h1 := mean_dir hS hμ (f := fun x => inner ℝ θ x) (by fun_prop) c θ s r
    have h2 := mean_dir hS hμ (f := fun x => inner ℝ θ x ^ 2) (by fun_prop) c θ s r
    have h3 (r) : v r = mean μ (fun x => inner ℝ θ x ^ 2) (c + r • θ) s - m r ^ 2 := by
      have := prob_tilt hS hμ (c + r • θ) s
      have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ (c + r • θ) s hf
      have h4 (x : E) : (inner ℝ θ x - m r) ^ 2 =
          inner ℝ θ x ^ 2 - 2 * m r * inner ℝ θ x + m r ^ 2 := by ring
      simp only [v, mean, h4]
      rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change _ - 2 * m r * m r + _ = _
      ring
    have h5 : k r = mean μ (fun x => inner ℝ θ x * inner ℝ θ x ^ 2) (c + r • θ) s -
        3 * m r * mean μ (fun x => inner ℝ θ x ^ 2) (c + r • θ) s + 2 * m r ^ 3 := by
      have h4 (x : E) : (inner ℝ θ x - m r) ^ 3 = inner ℝ θ x * inner ℝ θ x ^ 2 -
          3 * m r * inner ℝ θ x ^ 2 + 3 * m r ^ 2 * inner ℝ θ x - m r ^ 3 := by ring
      simp only [k, mean, h4]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - _ + 3 * m r ^ 2 * m r - _ = _
      ring
    refine ((h2.sub (h1.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => h3 r)).congr_deriv ?_
    rw [h5]
    have h6 : mean μ (fun x => inner ℝ θ x * inner ℝ θ x) (c + r • θ) s =
        mean μ (fun x => inner ℝ θ x ^ 2) (c + r • θ) s := by simp only [sq]
    simp only [h6, m]
    push_cast
    ring
  let w (r : ℝ) := v r + a
  have hw (r) : 0 < w r := add_pos_of_nonneg_of_pos (hv0 r) ha
  let F (r : ℝ) := (√(w r))⁻¹ + √σ * r
  have hF : Monotone F := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun r => -(k r / (2 * √(w r))) / √(w r) ^ 2 +
      √σ * 1) (fun r => ?_) fun r => ?_
    · exact ((((hvd r).add_const a).sqrt (hw r).ne').inv (Real.sqrt_pos.mpr (hw r)).ne').add
        ((hasDerivAt_id' r).const_mul _)
    · have hsw : 0 < √(w r) := Real.sqrt_pos.mpr (hw r)
      have h1 : k r ≤ 2 * √σ * √(w r) ^ 3 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h2 : (2 * √σ * √(w r) ^ 3) ^ 2 = 4 * σ * w r ^ 3 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hσ0.le, ← pow_mul, mul_comm 3 2, pow_mul,
            Real.sq_sqrt (hw r).le]
          ring
        rw [h2]
        refine (hkv r).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact pow_le_pow_left₀ (hv0 r) (le_add_of_nonneg_right ha.le) 3
      simp only [Pi.zero_apply]
      have h3 : k r / (2 * √(w r)) / √(w r) ^ 2 ≤ √σ := by
        rw [div_div, div_le_iff₀ (by positivity)]
        linarith
      rw [neg_div]
      linarith
  have h1 := hF hr
  have h2 : w 0 ≤ 2 * a := by
    simp only [w, v, m, zero_smul, add_zero]
    linarith
  have h3 : (√(2 * a))⁻¹ ≤ (√(w 0))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (hw 0)) (Real.sqrt_le_sqrt h2)
  have hs2 : 0 < √(2 * a) := Real.sqrt_pos.mpr (by positivity)
  have h4 : √σ * r ≤ (√(2 * a))⁻¹ / 2 := by
    have hσs : 0 < √σ := Real.sqrt_pos.mpr hσ0
    rw [Real.sqrt_mul (by positivity)] at hr1
    calc √σ * r ≤ √σ * (4 * (√(2 * a) * √σ))⁻¹ := mul_le_mul_of_nonneg_left hr1 hσs.le
      _ = (√(2 * a))⁻¹ / 4 := by field_simp
      _ ≤ _ := by linarith [inv_pos.mpr hs2]
  have h5 : (√(2 * a))⁻¹ / 2 ≤ (√(w r))⁻¹ := by
    simp only [F, mul_zero, add_zero] at h1
    linarith
  have h6 : √(w r) ≤ 2 * √(2 * a) := by
    have h7 : (2 * √(2 * a))⁻¹ ≤ (√(w r))⁻¹ := by rw [mul_inv]; linarith
    exact (inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr (hw r))).mp h7
  have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
  rw [Real.sq_sqrt (hw r).le, mul_pow, Real.sq_sqrt (by positivity)] at h7
  change v r ≤ _
  have h8 : w r = v r + a := rfl
  linarith

/-- The derivative of the expectation of a `[0, 1]`-valued function in a unit direction. -/
private lemma slope_dir_le {σ a s : ℝ} (hσ : 1 ≤ σ) (ha : 0 < a) (c θ : E)
    (hvar : ∀ r : ℝ, 0 ≤ r → r ≤ (4 * √(2 * a * σ))⁻¹ → mean μ (fun x => (inner ℝ θ x -
      mean μ (fun x => inner ℝ θ x) (c + r • θ) s) ^ 2) (c + r • θ) s ≤ 8 * a)
    {f : E → ℝ} (hf : Continuous f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ c s, 0 < mean μ f c s) :
    mean μ (fun x => inner ℝ θ x * f x) c s - mean μ f c s * mean μ (fun x => inner ℝ θ x) c s ≤
      4 * √(2 * a * σ) * mean μ f c s * (1 + Real.log (mean μ f c s)⁻¹) := by
  let u (r : ℝ) := mean μ f (c + r • θ) s
  let m (r : ℝ) := mean μ (fun x => inner ℝ θ x) (c + r • θ) s
  let y (r : ℝ) := mean μ (fun x => inner ℝ θ x * f x) (c + r • θ) s
  let z (r : ℝ) := mean μ (fun x => inner ℝ θ x * (inner ℝ θ x * f x)) (c + r • θ) s
  let v (r : ℝ) := mean μ (fun x => (inner ℝ θ x - m r) ^ 2) (c + r • θ) s
  let R := (4 * √(2 * a * σ))⁻¹
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hR : 0 < R := by positivity
  have hu (r) : 0 < u r := hpos _ _
  have hu1 (r) : u r ≤ 1 := by
    have := prob_tilt hS hμ (c + r • θ) s
    have h := integral_mono (integrable_tilt hS hμ (c + r • θ) s hf) (integrable_const (1 : ℝ))
      fun x => (h01 x).2
    simpa [u, mean] using h
  have hud (r) : HasDerivAt u (y r - u r * m r) r := mean_dir hS hμ hf c θ s r
  have hyd (r) : HasDerivAt y (z r - y r * m r) r :=
    mean_dir hS hμ (f := fun x => inner ℝ θ x * f x) (by fun_prop) c θ s r
  have hmd (r) : HasDerivAt m (v r) r := by
    have := prob_tilt hS hμ (c + r • θ) s
    have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ (c + r • θ) s hf
    refine (mean_dir hS hμ (f := fun x => inner ℝ θ x) (by fun_prop) c θ s r).congr_deriv ?_
    have h4 (x : E) : (inner ℝ θ x - m r) ^ 2 =
        inner ℝ θ x * inner ℝ θ x - 2 * m r * inner ℝ θ x + m r ^ 2 := by ring
    simp only [v, mean, h4]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change _ - m r * m r = _ - 2 * m r * m r + m r ^ 2
    ring
  have hcs (r) : y r ^ 2 ≤ z r * u r := by
    have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ (c + r • θ) s hf
    have h1 : 0 ≤ ∫ x, f x * (u r * inner ℝ θ x - y r) ^ 2 ∂μ.tilted (shellTilt (c + r • θ) s) :=
      integral_nonneg fun x => mul_nonneg (h01 x).1 (sq_nonneg _)
    have h2 (x : E) : f x * (u r * inner ℝ θ x - y r) ^ 2 =
        u r ^ 2 * (inner ℝ θ x * (inner ℝ θ x * f x)) - 2 * u r * y r * (inner ℝ θ x * f x) +
          y r ^ 2 * f x := by ring
    simp_rw [h2] at h1
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_const_mul] at h1
    change 0 ≤ u r ^ 2 * z r - 2 * u r * y r * y r + y r ^ 2 * u r at h1
    have h3 : 0 ≤ u r * (z r * u r - y r ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right h3 (hu r)]
  let G (r : ℝ) := y r / u r - m r + 8 * a * r
  have hGd (r) : HasDerivAt G (((z r - y r * m r) * u r - y r * (y r - u r * m r)) / u r ^ 2 -
      v r + 8 * a * 1) r :=
    (((hyd r).div (hud r) (hu r).ne').sub (hmd r)).add ((hasDerivAt_id' r).const_mul _)
  have hG : MonotoneOn G (Set.Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hGd r).continuousAt.continuousWithinAt)
      (fun r _ => (hGd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hGd r).deriv]
    have h1 : 0 ≤ ((z r - y r * m r) * u r - y r * (y r - u r * m r)) / u r ^ 2 := by
      refine div_nonneg ?_ (sq_nonneg _)
      linarith [hcs r]
    have h2 : v r ≤ 8 * a := hvar r hr.1.le hr.2.le
    linarith
  let H (r : ℝ) := Real.log (u r) + 4 * a * r ^ 2 - G 0 * r
  have hHd (r) : HasDerivAt H ((y r - u r * m r) / u r + 4 * a * (((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1) -
      G 0 * 1) r :=
    (((hud r).log (hu r).ne').add (((hasDerivAt_id' r).pow 2).const_mul _)).sub
      ((hasDerivAt_id' r).const_mul _)
  have hH : MonotoneOn H (Set.Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hHd r).continuousAt.continuousWithinAt)
      (fun r _ => (hHd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hHd r).deriv]
    have h1 := hG (Set.left_mem_Icc.mpr hR.le) (Set.Ioo_subset_Icc_self hr) hr.1.le
    have h2 : (y r - u r * m r) / u r = y r / u r - m r := by
      have := (hu r).ne'
      field_simp
    rw [h2]
    have h3 : G r = y r / u r - m r + 8 * a * r := rfl
    norm_num
    linarith
  have h1 := hH (Set.left_mem_Icc.mpr hR.le) (Set.right_mem_Icc.mpr hR.le) hR.le
  have h2 : Real.log (u R) ≤ 0 := Real.log_nonpos (hu R).le (hu1 R)
  simp only [H] at h1
  have hsq : 0 < √(2 * a * σ) := by positivity
  have h3 : 4 * a * R ^ 2 ≤ 1 := by
    have h4 : R ^ 2 = (16 * (2 * a * σ))⁻¹ := by
      simp only [R, inv_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a * σ)]
      norm_num
    rw [h4, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have h5 : G 0 * R ≤ 1 + Real.log (u 0)⁻¹ := by
    rw [Real.log_inv]
    linarith
  have h6 : G 0 ≤ 4 * √(2 * a * σ) * (1 + Real.log (u 0)⁻¹) := by
    have h7 := (le_div_iff₀ hR).mpr h5
    have h8 : (1 + Real.log (u 0)⁻¹) / R = 4 * √(2 * a * σ) * (1 + Real.log (u 0)⁻¹) := by
      simp only [R, div_inv_eq_mul]
      ring
    rwa [h8] at h7
  have h7 : y 0 - u 0 * m 0 = u 0 * G 0 := by
    have := (hu 0).ne'
    simp only [G]
    field_simp
    ring
  have h8 := mul_le_mul_of_nonneg_left h6 (hu 0).le
  rw [← h7] at h8
  simp only [u, y, m, zero_smul, add_zero] at h8
  linarith

/-- **Tail bound for the gradient.** With covariance at most `a` along the flow and thin-shell
constant `σ`, the gradient at a point of expectation `u` is of order `u (1 + log (1 / u))`. -/
private lemma slope_sq_le {σ : ℝ} (hσ : 1 ≤ σ)
    (hthird : ∀ (c : E) (s : ℝ), 0 ≤ s → ∀ θ : E,
      let m := mean μ (fun x => inner ℝ θ x) c s
      let v := mean μ (fun x => (inner ℝ θ x - m) ^ 2) c s
      mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s ^ 2 ≤ 4 * σ * v ^ 3)
    (c : E) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (hcov : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2)
    {f : E → ℝ} (hf : Continuous f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ c s, 0 < mean μ f c s) :
    ∑ i, slope μ f i c s * slope μ f i c s ≤
      32 * a * σ * (mean μ f c s * (1 + Real.log (mean μ f c s)⁻¹)) ^ 2 := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  let g : E := WithLp.toLp 2 fun i => slope μ f i c s
  have hg : ‖g‖ ^ 2 = ∑ i, slope μ f i c s * slope μ f i c s := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun i _ => sq _
  rw [← hg]
  have hu1 : mean μ f c s ≤ 1 := by
    have h := integral_mono (hi hf) (integrable_const (1 : ℝ)) fun x => (h01 x).2
    simpa [mean] using h
  have hlog : 0 ≤ Real.log (mean μ f c s)⁻¹ := by
    rw [Real.log_inv]
    linarith [Real.log_nonpos (hpos c s).le hu1]
  have hu := hpos c s
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  rcases eq_or_ne g 0 with h | h
  · rw [h, norm_zero, zero_pow two_ne_zero]
    positivity
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr h
  let θ : E := ‖g‖⁻¹ • g
  have hθ : ∑ i, θ i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hg0.ne', one_pow]
  have hin (x : E) : inner ℝ θ x = ∑ i, θ i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  have h0 : mean μ (fun x => (inner ℝ θ x - mean μ (fun x => inner ℝ θ x) c s) ^ 2) c s ≤ a := by
    have h1 := hcov θ
    rw [cov_quad hS hμ, hθ, mul_one] at h1
    have h2 : mean μ (fun x => inner ℝ θ x) c s = ∑ i, θ i * bary μ c s i := by
      simp only [mean, hin, bary]
      rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
      exact sum_congr rfl fun i _ => integral_const_mul _ _
    refine le_of_eq_of_le ?_ h1
    congr 1
    funext x
    rw [h2, hin, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h1 := slope_dir_le hS hμ hσ ha c θ (fun r hr hr1 =>
    var_dir_le hS hμ hσ0 hthird c θ hs ha hr hr1 h0) hf h01 hpos
  have h2 : mean μ (fun x => inner ℝ θ x * f x) c s -
      mean μ f c s * mean μ (fun x => inner ℝ θ x) c s = ‖g‖ := by
    have h3 : mean μ (fun x => inner ℝ θ x * f x) c s -
        mean μ f c s * mean μ (fun x => inner ℝ θ x) c s = ∑ i, θ i * g i := by
      simp only [mean, hin, sum_mul]
      rw [integral_finsetSum _ fun i _ => hi (by fun_prop),
        integral_finsetSum _ fun i _ => hi (by fun_prop), mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, integral_const_mul]
      simp only [g, slope, mean]
      ring
    rw [h3]
    simp only [θ, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ← sq]
    rw [← EuclideanSpace.real_norm_sq_eq]
    field_simp
  rw [h2] at h1
  refine (pow_le_pow_left₀ hg0.le h1 2).trans_eq ?_
  rw [mul_assoc, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

end Tail

/-! ### Barriers -/

/-- The chain rule for the generator. -/
private lemma HasGen.comp {u : E → ℝ → ℝ} {g : Fin n → ℝ} {l d : ℝ} {φ φ₁ : ℝ → ℝ} {I : Set ℝ}
    (hu : HasGen b c t u g l) (h0 : ∀ x s, u x s ∈ I) (hφ : ∀ y ∈ I, HasDerivAt φ (φ₁ y) y)
    (hφ₁ : HasDerivAt φ₁ d (u c t)) :
    HasGen b c t (fun x s => φ (u x s)) (fun i => φ₁ (u c t) * g i)
      (φ₁ (u c t) * l + d / 2 * ∑ i, g i * g i) := by
  obtain ⟨r, w, h, h1, h2, h3, h4, rfl⟩ := hu
  have hz (i : Fin n) : u (c + EuclideanSpace.single i 0) t = u c t := by rw [shift_zero]
  refine ⟨φ₁ (u c t) * r, fun i s => φ₁ (u (c + EuclideanSpace.single i s) t) * w i s,
    fun i => d * g i * g i + φ₁ (u c t) * h i, (hφ _ (h0 _ _)).comp t h1,
    fun i s => HasDerivAt.comp s (hφ (u (c + EuclideanSpace.single i s) t) (h0 _ _)) (h2 i s),
    fun i => by simp only [hz, h3], fun i => ?_, ?_⟩
  · have h5 : HasDerivAt φ₁ d (u (c + EuclideanSpace.single i 0) t) := by rwa [hz]
    have h6 := (h5.comp 0 (h2 i 0)).mul (h4 i)
    refine h6.congr_deriv ?_
    simp only [Function.comp_apply, hz, h3]
  · rw [mul_add, mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring

section Barrier

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
include hS hμ

/-- **Barrier principle.** A field with nonnegative generator wherever it is positive and the
covariance is at most `4`, and nonpositive terminal values, is controlled at the initial time by a
trace power of the covariance. -/
private lemma barrier_principle {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (c : E) (s a : ℝ), 0 ≤ s → 0 < a →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2) →
      ∀ v : Fin n → ℝ, ∑ m, ∑ i, (∑ j, third μ c s m i j * v j) ^ 2 ≤
        K * a ^ 2 * ∑ i, ∑ j, v i * cov μ c s i j * v j)
    {Φ : E → ℝ → ℝ} (hΦ : Continuous (Function.uncurry Φ)) {T B N : ℝ} (k : ℕ) (hT0 : 0 ≤ T)
    (hB : ∀ x, ∀ s ∈ Set.Icc 0 T, Φ x s ≤ B) (hT : ∀ x, Φ x T ≤ 0) (hN : 0 ≤ N)
    (hBN : B ≤ N * Real.exp (-(8 * K * (2 * k + 2) ^ 2 * T)) * 4 ^ (2 * k + 2))
    (hg : ∀ x, ∀ s ∈ Set.Ico 0 T, 0 < Φ x s →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ x s i j * v j ≤ 4 * ∑ i, v i ^ 2) →
      ∃ g l, HasGen (bary μ x s) x s Φ g l ∧ 0 ≤ l) :
    Φ 0 0 ≤ N * (n + trace (cov μ 0 0 ^ (2 * k + 2))) := by
  let κ := 8 * K * (2 * k + 2) ^ 2
  have hκ : 0 ≤ κ := by positivity
  let g (s : ℝ) := Real.exp (-(κ * s))
  let F (x : E) (s : ℝ) := trace (cov μ x s ^ (2 * k + 2))
  have hF0 (x s) (i : ℕ) : 0 ≤ trace (cov μ x s ^ i) := by
    obtain ⟨U, d, -, hd, -, ht⟩ := spectral_data (cov_posSemidef hS hμ x s)
    rw [ht]
    exact sum_nonneg fun i _ => pow_nonneg (hd i) _
  let W (x : E) (s : ℝ) := Φ x s - N * (g s * (n + F x s))
  have hAc : Continuous (fun p : E × ℝ => cov μ p.1 p.2) := by
    refine continuous_matrix fun i j => ?_
    exact (mean_cont hS hμ (f := fun x : E => x i * x j) (by fun_prop)).sub
      ((mean_cont hS hμ (f := fun x : E => x i) (by fun_prop)).mul
        (mean_cont hS hμ (f := fun x : E => x j) (by fun_prop)))
  have hFc : Continuous (Function.uncurry F) := (hAc.pow _).matrix_trace
  have hWc : Continuous (Function.uncurry W) := by
    unfold Function.uncurry at *
    unfold W g
    fun_prop
  obtain ⟨R, hR0, hRx, -⟩ := exists_bound hS (f := fun _ => 0) continuous_const
  have hmain : W 0 0 ≤ 0 := by
    refine max_principle (B := B) (M := n * R ^ 2) hT0 (by positivity) hWc (fun x s hs => ?_)
      (fun x => ?_) (fun x s hs hW => ?_)
    · have h1 : 0 ≤ N * (g s * (n + F x s)) :=
        mul_nonneg hN (mul_nonneg (Real.exp_pos _).le (add_nonneg (Nat.cast_nonneg _) (hF0 x s _)))
      simp only [W]
      linarith [hB x s hs]
    · have h1 : 0 ≤ N * (g T * (n + F x T)) :=
        mul_nonneg hN (mul_nonneg (Real.exp_pos _).le (add_nonneg (Nat.cast_nonneg _) (hF0 x T _)))
      simp only [W]
      linarith [hT x]
    · have hsI : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hY : 0 ≤ (n : ℝ) + F x s := add_nonneg (Nat.cast_nonneg _) (hF0 x s _)
      have hY' : 0 ≤ N * (g s * (n + F x s)) := mul_nonneg hN (mul_nonneg (Real.exp_pos _).le hY)
      have hFa : F x s < 4 ^ (2 * k + 2) := by
        by_contra! h
        have h1 : g T ≤ g s := Real.exp_le_exp.mpr (by nlinarith [hs.2])
        have h2 : g T * 4 ^ (2 * k + 2) ≤ g s * (n + F x s) :=
          mul_le_mul h1 (h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)
            (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h2 hN
        have h4 := hB x s hsI
        change B ≤ N * g T * _ at hBN
        simp only [W] at hW
        linarith
      have hcov := quad_le_of_trace (cov_posSemidef hS hμ x s) (by norm_num : (0 : ℝ) ≤ 4) hFa
      obtain ⟨g₁, l, h1, hl⟩ := hg x s hs (by simp only [W] at hW; linarith) hcov
      obtain ⟨l', h2, hl'⟩ := HasGen.trace_pow_le (hasGen_cov hS hμ x s)
        (cov_posSemidef hS hμ x s) (third_symm x s) (hK x s 4 hs.1 (by norm_num) hcov) k
      have hgd : HasDerivAt g (-κ * g s) s := by
        refine (((hasDerivAt_id' s).const_mul κ).neg.exp).congr_deriv ?_
        simp only [g, Pi.neg_apply]
        ring
      have h3 := h1.lin 1 (-N) (((hasGen_const (n : ℝ)).lin 1 1 h2).time_mul hgd)
      refine ⟨bary μ x s, _, _, bary_bound hS hμ hRx x s, h3.congr (v := W) (fun y z => ?_) rfl, ?_⟩
      · simp only [W, F]
        ring
      · have h4 := trace_pow_le_add (cov_posSemidef hS hμ x s) (2 * k + 1)
        have h5 : l' ≤ κ * (n + F x s) := by
          have h6 : (k + 1 : ℝ) * (2 * k + 1) * (K * 4 ^ 2) ≤ κ := by
            have h7 : (k + 1 : ℝ) * (2 * k + 1) * 4 ^ 2 ≤ 8 * (2 * k + 2) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
            have h8 := mul_le_mul_of_nonneg_right h7 hK0
            simp only [κ]
            linarith
          refine hl'.trans ?_
          rw [← mul_assoc]
          exact mul_le_mul h6 h4 (hF0 x s _) hκ
        have h6 : 0 ≤ N * (g s * (κ * (n + F x s) - l')) :=
          mul_nonneg hN (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h5))
        simp only [F] at h6
        linarith
  have hg0 : g 0 = 1 := by simp [g]
  simp only [W, hg0, one_mul] at hmain
  linarith

private lemma slope_sq_le_var (c : E) (s : ℝ) {a : ℝ} (ha : 0 < a)
    (hcov : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2)
    {f : E → ℝ} (hf : Continuous f) :
    ∑ i, slope μ f i c s * slope μ f i c s ≤
      a * (mean μ (fun x => f x ^ 2) c s - mean μ f c s * mean μ f c s) := by
  have := prob_tilt hS hμ c s
  have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ c s hf
  have h3 := covariance_sq_le (ν := μ.tilted (shellTilt c s)) (fun hf => hi hf)
    (X := fun i y => y i - bary μ c s i) (fun i => by fun_prop) (fun i => by
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const, probReal_univ,
        one_smul]
      exact sub_self _) ha (fun v => by
      have h := hcov v
      rwa [cov_quad hS hμ] at h) hf
  have h4 (i : Fin n) : ∫ y, (y i - bary μ c s i) * f y ∂μ.tilted (shellTilt c s) =
      slope μ f i c s := by
    simp_rw [sub_mul]
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul]
    unfold slope bary mean
    ring
  simp only [h4] at h3
  refine le_of_eq_of_le (sum_congr rfl fun i _ => (sq _).symm) (h3.trans_eq ?_)
  simp only [mean, sq (∫ _, _ ∂_)]

private lemma hasGen_mean' {f : E → ℝ} (hf : Continuous f) (x : E) (s : ℝ) :
    HasGen (bary μ x s) x s (mean μ f) (fun i => slope μ f i x s) 0 :=
  hasGen_mean hS hμ hf x s

private lemma mean_mem {f : E → ℝ} (hf : Continuous f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (x : E) (s : ℝ) : mean μ f x s ∈ Set.Icc (0 : ℝ) 1 := by
  have := prob_tilt hS hμ x s
  refine ⟨integral_nonneg fun x => (h01 x).1, ?_⟩
  have h := integral_mono (integrable_tilt hS hμ x s hf) (integrable_const (1 : ℝ))
    fun x => (h01 x).2
  simpa [mean] using h

/-- **Balanced case.** The variance at the initial time is bounded by the expected gradient norm
plus a covariance-trace error term. -/
private lemma balanced_bound {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (c : E) (s a : ℝ), 0 ≤ s → 0 < a →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2) →
      ∀ v : Fin n → ℝ, ∑ m, ∑ i, (∑ j, third μ c s m i j * v j) ^ 2 ≤
        K * a ^ 2 * ∑ i, ∑ j, v i * cov μ c s i j * v j)
    {f : E → ℝ} {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1 / 4) (k : ℕ) :
    mean μ (fun x => f x ^ 2) 0 0 - mean μ f 0 0 * mean μ f 0 0 ≤
      3 * (√T)⁻¹ * mean μ (fun x => ‖F x‖) 0 0 +
        Real.exp (8 * K * (2 * k + 2) ^ 2 * T) * (4 ^ (2 * k + 2))⁻¹ *
          (n + trace (cov μ 0 0 ^ (2 * k + 2))) := by
  let G := mean μ (fun x => ‖F x‖)
  have hG0 (x r) : 0 ≤ G x r := integral_nonneg fun _ => norm_nonneg _
  let V (x : E) (r : ℝ) := mean μ (fun x => f x ^ 2) x r - mean μ f x r * mean μ f x r
  have hV (x r) : V x r ≤ 1 / 4 := by
    have := prob_tilt hS hμ x r
    have h3 : mean μ (fun x => f x ^ 2) x r ≤ mean μ f x r :=
      integral_mono (integrable_tilt hS hμ x r (by fun_prop)) (integrable_tilt hS hμ x r hf)
        fun y => by simp only; nlinarith [(h01 y).1, (h01 y).2]
    simp only [V]
    nlinarith [sq_nonneg (mean μ f x r - 1 / 2)]
  have he : Real.exp (4 * T) ≤ 3 := by
    have h3 : Real.exp (4 * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  let Φ (x : E) (s : ℝ) := Real.exp (4 * s) * V x s - Real.exp (4 * T) * (√T)⁻¹ * G x s
  have hΦ : Continuous (Function.uncurry Φ) := by
    have h3 := mean_cont hS hμ hf
    have h4 := mean_cont hS hμ (f := fun x => ‖F x‖) (by fun_prop)
    have h5 := mean_cont hS hμ (f := fun x => f x ^ 2) (by fun_prop)
    unfold Function.uncurry at *
    unfold Φ V G
    fun_prop
  have h := barrier_principle hS hμ hK0 hK hΦ (B := 1)
    (N := Real.exp (8 * K * (2 * k + 2) ^ 2 * T) * (4 ^ (2 * k + 2))⁻¹) k hT.le
    (fun x s hs => ?_) (fun x => ?_) (by positivity) ?_ (fun x s hs _ hcov => ?_)
  · have h3 : (1 : ℝ) ≤ Real.exp (4 * T) := Real.one_le_exp (by positivity)
    have h4 : Real.exp (4 * T) * (√T)⁻¹ * G 0 0 ≤ 3 * (√T)⁻¹ * G 0 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (hG0 _ _)
    simp only [Φ, mul_zero, Real.exp_zero, one_mul] at h
    change V 0 0 ≤ 3 * (√T)⁻¹ * G 0 0 + _
    linarith
  · have h3 : 0 ≤ Real.exp (4 * T) * (√T)⁻¹ * G x s := mul_nonneg (by positivity) (hG0 _ _)
    have h4 : Real.exp (4 * s) ≤ 3 := (Real.exp_le_exp.mpr (by linarith [hs.2])).trans he
    have h5 := mul_le_mul_of_nonneg_left (hV x s) (Real.exp_pos (4 * s)).le
    simp only [Φ]
    linarith
  · have h3 := tilt_cheeger hS hμ hp hd hL hf hF h1 h2 h01 x hT
    rw [sq (mean μ f x T)] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (4 * T)).le
    simp only [Φ, V, G]
    linarith
  · refine le_of_eq ?_
    rw [Real.exp_neg]
    field_simp
  · have h3 := hasGen_mean' hS hμ hf x s
    have h4 := (hasGen_mean' hS hμ (f := fun x => f x ^ 2) (by fun_prop) x s).lin 1 (-1) (h3.mul h3)
    have h5 : HasDerivAt (fun s => Real.exp (4 * s)) (4 * Real.exp (4 * s)) s := by
      refine ((hasDerivAt_id' s).const_mul 4).exp.congr_deriv ?_
      ring
    have h6 := (h4.time_mul h5).lin 1 (-(Real.exp (4 * T) * (√T)⁻¹))
      (hasGen_mean' hS hμ (f := fun x => ‖F x‖) (by fun_prop) x s)
    refine ⟨_, _, h6.congr (v := Φ) (fun y z => ?_) rfl, ?_⟩
    · simp only [Φ, V, G]
      ring
    · have h7 := slope_sq_le_var hS hμ x s (by norm_num) hcov hf
      have h8 := mul_nonneg (Real.exp_pos (4 * s)).le (sub_nonneg.mpr h7)
      linarith

/-- **Middle range.** Bounds the gap `u - u ^ (1 + α)` by the expected gradient norm, the mixing
term `E[f (1 - f)]`, and a time-dependent error term. -/
private lemma middle_bound {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    {f : E → ℝ} {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ c s, 0 < mean μ f c s) {α C s T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hC : 1 ≤ C)
    (hs : 0 < s) (hsT : s ≤ T) (c : E) :
    mean μ f c s - mean μ f c s ^ (1 + α) ≤
      C * (√T)⁻¹ * mean μ (fun x => ‖F x‖) c s + mean μ (fun x => f x * (1 - f x)) c s +
        α * T / C ^ 2 * s⁻¹ * mean μ f c s := by
  have hT0 : 0 < T := hs.trans_le hsT
  have hC0 : 0 < C := one_pos.trans_le hC
  let G := mean μ (fun x => ‖F x‖)
  let e := mean μ (fun x => f x * (1 - f x))
  let u := mean μ f
  have hG0 (x r) : 0 ≤ G x r := integral_nonneg fun _ => norm_nonneg _
  have he0 (x r) : 0 ≤ e x r :=
    integral_nonneg fun y => mul_nonneg (h01 y).1 (sub_nonneg.mpr (h01 y).2)
  have hu (x r) : u x r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos x r, (mean_mem hS hμ hf h01 x r).2⟩
  obtain ⟨B, hB0, hBx, -⟩ := exists_bound hS hf
  let D := α * T / C ^ 2
  have hD : 0 < D := by positivity
  let Φ (x : E) (r : ℝ) := u (c + x) r - u (c + x) r ^ (1 + α) - C * (√T)⁻¹ * G (c + x) r -
    e (c + x) r - D * ((max r (s / 2))⁻¹ * u (c + x) r)
  have hW : Φ 0 s ≤ 0 := by
    refine max_principle (W := Φ) (B := 1) (M := n * B ^ 2) hsT (by positivity) ?_ ?_ ?_ ?_
    · have h3 := shift_cont hS hμ hf c
      have h4 := shift_cont hS hμ (g := fun x => ‖F x‖) (by fun_prop) c
      have h5 := shift_cont hS hμ (g := fun x => f x * (1 - f x)) (by fun_prop) c
      have h6 : Continuous fun q : E × ℝ => (max q.2 (s / 2))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun q => ((half_pos hs).trans_le (le_max_right _ _)).ne'
      have h7 : Continuous fun q : E × ℝ => mean μ f (c + q.1) q.2 ^ (1 + α) :=
        h3.rpow_const fun q => Or.inr (by linarith)
      exact (((h3.sub h7).sub (continuous_const.mul h4)).sub h5).sub
        (continuous_const.mul (h6.mul h3))
    · intro x r _
      have h3 := hu (c + x) r
      have h4 : 0 ≤ u (c + x) r ^ (1 + α) := Real.rpow_nonneg h3.1.le _
      have h5 : 0 ≤ C * (√T)⁻¹ * G (c + x) r := mul_nonneg (by positivity) (hG0 _ _)
      have h6 : 0 ≤ D * ((max r (s / 2))⁻¹ * u (c + x) r) :=
        mul_nonneg hD.le (mul_nonneg (inv_nonneg.mpr ((half_pos hs).le.trans (le_max_right _ _)))
          h3.1.le)
      simp only [Φ]
      linarith [h3.2, he0 (c + x) r]
    · intro x
      have := prob_tilt hS hμ (c + x) T
      have hi {f : E → ℝ} (hf : Continuous f) := integrable_tilt hS hμ (c + x) T hf
      have h3 := hu (c + x) T
      have h4 := tilt_cheeger hS hμ hp hd hL hf hF h1 h2 h01 (c + x) hT0
      have h5 : e (c + x) T = u (c + x) T - mean μ (fun x => f x ^ 2) (c + x) T := by
        simp only [e, u, mean]
        rw [← integral_sub (hi hf) (hi (by fun_prop))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
      have h6 : u (c + x) T ^ 2 ≤ u (c + x) T ^ (1 + α) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h3.1 h3.2 (by push_cast; linarith)
      have h7 : (√T)⁻¹ * G (c + x) T ≤ C * (√T)⁻¹ * G (c + x) T := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (by positivity) (hG0 _ _)) hC
      have h8 : 0 ≤ D * ((max T (s / 2))⁻¹ * u (c + x) T) :=
        mul_nonneg hD.le (mul_nonneg (inv_nonneg.mpr ((half_pos hs).le.trans (le_max_right _ _)))
          h3.1.le)
      change _ - u (c + x) T ^ 2 ≤ (√T)⁻¹ * G (c + x) T at h4
      simp only [Φ]
      linarith
    · intro x r hr hΦ
      have hr0 : 0 < r := hs.trans_le hr.1
      have h3 := hu (c + x) r
      have hu0 := h3.1
      set U := u (c + x) r with hU
      have h4 := hasGen_mean' hS hμ hf (c + x) r
      have hφ : ∀ y ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y ^ (1 + α))
          ((1 + α) * y ^ α) y := fun y hy => by
        have h := Real.hasDerivAt_rpow_const (p := 1 + α) (Or.inl hy.1.ne')
        rwa [add_sub_cancel_left] at h
      have hφ₁ : HasDerivAt (fun y : ℝ => (1 + α) * y ^ α) ((1 + α) * (α * U ^ (α - 1))) U :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul _
      have h5 := h4.comp (I := Set.Ioc 0 1) hu hφ hφ₁
      have hdt : HasDerivAt (fun τ : ℝ => (max τ (s / 2))⁻¹) (-1 / r ^ 2) r := by
        refine ((hasDerivAt_id' r).inv hr0.ne').congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (show s / 2 < r by linarith [hr.1])] with τ hτ
        simp only [Pi.inv_apply, max_eq_left hτ.le]
      have h6 := h4.time_mul hdt
      have h7 := hasGen_mean' hS hμ (f := fun x => ‖F x‖) (by fun_prop) (c + x) r
      have h8 := hasGen_mean' hS hμ (f := fun x => f x * (1 - f x)) (by fun_prop) (c + x) r
      have h9 := ((((h4.lin 1 (-1) h5).lin 1 (-(C * (√T)⁻¹)) h7).lin 1 (-1) h8).lin 1
        (-D) h6).shift c
      refine ⟨_, _, _, bary_bound hS hμ hBx (c + x) r, h9.congr (v := Φ) (fun y τ => ?_) rfl, ?_⟩
      · simp only [Φ, u, G, e]
        ring
      · let q := ∑ i, slope μ f i (c + x) r * slope μ f i (c + x) r
        have hq0 : 0 ≤ q := sum_nonneg fun i _ => mul_self_nonneg _
        have h10 := contraction hS hμ hp hd hL hf hF h1 h2 (c + x) hr0
        change r * √q ≤ G (c + x) r at h10
        have h11 : C * (√T)⁻¹ * G (c + x) r ≤ U := by
          have h12 : 0 ≤ U ^ (1 + α) := Real.rpow_nonneg hu0.le _
          have h13 : 0 ≤ D * ((max r (s / 2))⁻¹ * U) :=
            mul_nonneg hD.le (mul_nonneg
              (inv_nonneg.mpr ((half_pos hs).le.trans (le_max_right _ _))) hu0.le)
          simp only [Φ] at hΦ
          linarith [he0 (c + x) r]
        have hsT : 0 < √T := Real.sqrt_pos.mpr hT0
        have h12 : C * r * √q ≤ √T * U := by
          have h13 : C * (√T)⁻¹ * (r * √q) ≤ U :=
            (mul_le_mul_of_nonneg_left h10 (by positivity)).trans h11
          have h14 := mul_le_mul_of_nonneg_left h13 hsT.le
          have h15 : √T * (C * (√T)⁻¹ * (r * √q)) = C * r * √q := by field_simp
          rwa [h15] at h14
        have h13 : C ^ 2 * r ^ 2 * q ≤ T * U ^ 2 := by
          have h14 := pow_le_pow_left₀ (by positivity) h12 2
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hT0.le] at h14
          exact h14
        have h14 : U ^ (α - 1) * U ^ 2 ≤ U := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
          refine (Real.rpow_le_rpow_of_exponent_ge hu0 h3.2 (z := 1) ?_).trans_eq (Real.rpow_one U)
          push_cast
          linarith
        have h15 : 0 < U ^ (α - 1) := Real.rpow_pos_of_pos hu0 _
        have h16 : (1 + α) * (α * U ^ (α - 1)) / 2 * q ≤ D * (1 / r ^ 2 * U) := by
          have h17 : q ≤ T * U ^ 2 / (C ^ 2 * r ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc (1 + α) * (α * U ^ (α - 1)) / 2 * q ≤ α * U ^ (α - 1) * q := by
                have h18 : (1 + α) / 2 ≤ 1 := by linarith
                have h19 := mul_le_mul_of_nonneg_right h18
                  (mul_nonneg (mul_nonneg hα.le h15.le) hq0)
                linarith
            _ ≤ α * U ^ (α - 1) * (T * U ^ 2 / (C ^ 2 * r ^ 2)) :=
                mul_le_mul_of_nonneg_left h17 (by positivity)
            _ = α * T / (C ^ 2 * r ^ 2) * (U ^ (α - 1) * U ^ 2) := by ring
            _ ≤ α * T / (C ^ 2 * r ^ 2) * U := mul_le_mul_of_nonneg_left h14 (by positivity)
            _ = _ := by simp only [D]; field_simp
        change _ ≤ _
        have h17 : D * (-1 / r ^ 2 * U) = -(D * (1 / r ^ 2 * U)) := by ring
        simp only [mul_zero, add_zero, zero_add]
        change 0 ≤ 1 * (1 * _) + _ * _ at *
        nlinarith [h16, h17]
  simp only [Φ, add_zero, max_eq_left (show s / 2 ≤ s by linarith)] at hW
  simp only [D, u, G, e] at hW
  linarith

end Barrier

/-! ### Small sets -/

section Small

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)

private lemma hasDerivAt_inv_one_sub_log {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun y => (1 - Real.log y)⁻¹) (y⁻¹ * (1 - Real.log y)⁻¹ ^ 2) y := by
  have h1 : 1 - Real.log y ≠ 0 := by linarith [Real.log_nonpos hy.1.le hy.2]
  refine (((Real.hasDerivAt_log hy.1.ne').const_sub 1).inv h1).congr_deriv ?_
  field_simp

include hS hμ

/-- **Small sets.** Bounds the initial mean of `f` by a weighted expected gradient norm, a mixing
term, and a covariance-trace error. -/
private lemma outer_bound {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {K σ : ℝ} (hσ : 1 ≤ σ)
    (hKσ : 8 * σ ≤ K)
    (hK : ∀ (c : E) (s a : ℝ), 0 ≤ s → 0 < a →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2) →
      ∀ v : Fin n → ℝ, ∑ m, ∑ i, (∑ j, third μ c s m i j * v j) ^ 2 ≤
        K * a ^ 2 * ∑ i, ∑ j, v i * cov μ c s i j * v j)
    (hthird : ∀ (c : E) (s : ℝ), 0 ≤ s → ∀ θ : E,
      let m := mean μ (fun x => inner ℝ θ x) c s
      let v := mean μ (fun x => (inner ℝ θ x - m) ^ 2) c s
      mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s ^ 2 ≤ 4 * σ * v ^ 3)
    {f : E → ℝ} {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ c s, 0 < mean μ f c s) {Λ q T : ℝ} (hΛ : Λ = 1 + Real.log (mean μ f 0 0)⁻¹)
    (hΛ8 : 8 ≤ Λ) (hq : 0 < q) (hT : T = (32 * K * q)⁻¹) (k : ℕ) (hqk : q ≤ 2 * k + 2)
    (hΛk : Λ ≤ 2 * k + 2) (hkq : 10 * (2 * k + 2) ≤ 11 * q * Λ) :
    mean μ f 0 0 ≤ 48 * (√T)⁻¹ * mean μ (fun x => ‖F x‖) 0 0 +
      8 * mean μ (fun x => f x * (1 - f x)) 0 0 + 2 * (Real.exp ((2 * k + 2) / 4) *
        (4 ^ (2 * k + 2))⁻¹ * (n + trace (cov μ 0 0 ^ (2 * k + 2)))) := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hK0 : 0 < K := by linarith
  have hQ : (0 : ℝ) < 2 * k + 2 := by positivity
  have hΛ0 : 0 < Λ := by linarith
  let R : ℝ := (32 * K * (2 * k + 2))⁻¹
  have hR : 0 < R := by positivity
  have hT0 : 0 < T := by rw [hT]; positivity
  have hRT : R ≤ T := by
    rw [hT]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hqk (by positivity))
  let G := mean μ (fun x => ‖F x‖)
  let e := mean μ (fun x => f x * (1 - f x))
  let u := mean μ f
  have hG0 (x r) : 0 ≤ G x r := integral_nonneg fun _ => norm_nonneg _
  have he0 (x r) : 0 ≤ e x r :=
    integral_nonneg fun y => mul_nonneg (h01 y).1 (sub_nonneg.mpr (h01 y).2)
  have hu (x r) : u x r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos x r, (mean_mem hS hμ hf h01 x r).2⟩
  have hl (x r) : 1 ≤ 1 - Real.log (u x r) := by
    linarith [Real.log_nonpos (hu x r).1.le (hu x r).2]
  let ρ := 48 * σ * Λ
  have hρ : 0 < ρ := by positivity
  have hρR : ρ * R ≤ 1 / 4 := by
    simp only [ρ, R]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : 8 * σ * (2 * k + 2) ≤ K * (2 * k + 2) := mul_le_mul_of_nonneg_right hKσ hQ.le
    have h4 : σ * Λ ≤ σ * (2 * k + 2) := mul_le_mul_of_nonneg_left hΛk hσ0.le
    linarith
  let Φ (x : E) (s : ℝ) := (1 - ρ * (R - s)) * u x s - Λ / 4 * (u x s * (1 - Real.log (u x s))⁻¹) -
    24 * (√T)⁻¹ * G x s - 4 * e x s
  have hΦ : Continuous (Function.uncurry Φ) := by
    have h3 := mean_cont hS hμ hf
    have h4 := mean_cont hS hμ (f := fun x => ‖F x‖) (by fun_prop)
    have h5 := mean_cont hS hμ (f := fun x => f x * (1 - f x)) (by fun_prop)
    have h6 : Continuous fun q : E × ℝ => Real.log (mean μ f q.1 q.2) :=
      h3.log fun q => (hpos _ _).ne'
    have h7 : Continuous fun q : E × ℝ => (1 - Real.log (mean μ f q.1 q.2))⁻¹ :=
      (continuous_const.sub h6).inv₀ fun q => (one_pos.trans_le (hl q.1 q.2)).ne'
    unfold Function.uncurry at *
    unfold Φ u G e
    fun_prop
  have h := barrier_principle hS hμ hK0.le hK hΦ (B := 1)
    (N := Real.exp ((2 * k + 2) / 4) * (4 ^ (2 * k + 2))⁻¹) k hR.le
    (fun x s hs => ?_) (fun x => ?_) (by positivity) ?_ (fun x s hs _ hcov => ?_)
  · have h3 : 1 - Real.log (mean μ f 0 0) = Λ := by rw [hΛ, Real.log_inv]; ring
    simp only [Φ, u, h3, sub_zero] at h
    have h4 : Λ / 4 * (mean μ f 0 0 * Λ⁻¹) = mean μ f 0 0 / 4 := by field_simp
    rw [h4] at h
    have h5 := mul_le_mul_of_nonneg_right hρR (hpos 0 0).le
    simp only [G, e] at h
    linarith
  · have h3 : 0 ≤ Λ / 4 * (u x s * (1 - Real.log (u x s))⁻¹) :=
      mul_nonneg (by positivity) (mul_nonneg (hu x s).1.le
        (inv_nonneg.mpr (zero_le_one.trans (hl x s))))
    have h4 : 0 ≤ 24 * (√T)⁻¹ * G x s := mul_nonneg (by positivity) (hG0 _ _)
    have h5 : 0 ≤ ρ * (R - s) * u x s :=
      mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hs.2)) (hu x s).1.le
    simp only [Φ]
    linarith [(hu x s).2, he0 x s]
  · have h3 := middle_bound hS hμ hp hd hL hf hF h1 h2 h01 hpos (α := 8 / Λ) (C := 6)
      (by positivity) ((div_le_one hΛ0).mpr hΛ8) (by norm_num) hR hRT x
    have hu0 := (hu x R).1
    have h4 : 8 / Λ * T / 6 ^ 2 * R⁻¹ ≤ 1 / 4 := by
      have h5 : 8 / Λ * T / 6 ^ 2 * R⁻¹ = 2 * (2 * k + 2) / (9 * (Λ * q)) := by
        simp only [R, hT, inv_inv]
        field_simp
        norm_num
      rw [h5, div_le_iff₀ (by positivity)]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hu0.le
    have h6 : u x R ^ (1 + 8 / Λ) = u x R * u x R ^ (8 / Λ) := by
      rw [Real.rpow_add hu0, Real.rpow_one]
    change u x R - u x R ^ (1 + 8 / Λ) ≤ 6 * (√T)⁻¹ * G x R + e x R + _ at h3
    rw [h6] at h3
    simp only [Φ, sub_self, mul_zero, sub_zero, one_mul]
    have hY : 0 ≤ Λ / 4 * (u x R * (1 - Real.log (u x R))⁻¹) :=
      mul_nonneg (by positivity) (mul_nonneg hu0.le
        (inv_nonneg.mpr (zero_le_one.trans (hl x R))))
    rcases le_total (u x R ^ (8 / Λ)) (1 / 2) with h7 | h7
    · have h8 := mul_le_mul_of_nonneg_left h7 hu0.le
      change _ ≤ _ + 8 / Λ * T / 6 ^ 2 * R⁻¹ * u x R at h3
      linarith
    · have h8 := Real.log_le_log (by norm_num) h7
      rw [Real.log_rpow hu0, one_div, Real.log_inv] at h8
      have h9 : -Real.log (u x R) ≤ Λ / 8 := by
        have h10 : 8 * -Real.log (u x R) ≤ Λ * Real.log 2 := by
          have h11 : 8 / Λ * -Real.log (u x R) ≤ Real.log 2 := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hΛ0] at h11
          linarith
        have h11 : Λ * Real.log 2 ≤ Λ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hΛ0.le
        linarith
      have h10 : 1 - Real.log (u x R) ≤ Λ / 4 := by linarith
      have h11 : 1 ≤ Λ / 4 * (1 - Real.log (u x R))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (hl x R)), one_mul]
        exact h10
      have h12 := mul_le_mul_of_nonneg_left h11 hu0.le
      have h13 : 0 ≤ 24 * (√T)⁻¹ * G x R := mul_nonneg (by positivity) (hG0 _ _)
      linarith [he0 x R]
  · have h3 : 8 * K * (2 * k + 2) ^ 2 * R = (2 * k + 2) / 4 := by
      simp only [R]
      field_simp
      norm_num
    rw [h3]
    refine le_of_eq ?_
    rw [Real.exp_neg]
    field_simp
  · have h3 := hasGen_mean' hS hμ hf x s
    set U := u x s with hU
    have hu0 : 0 < U := (hu x s).1
    let y := (1 - Real.log U)⁻¹
    have hy0 : 0 < y := inv_pos.mpr (one_pos.trans_le (hl x s))
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (hl x s)
    have hφ : ∀ y ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y * (1 - Real.log y)⁻¹)
        ((1 - Real.log y)⁻¹ + (1 - Real.log y)⁻¹ ^ 2) y := fun y hy => by
      refine ((hasDerivAt_id' y).mul (hasDerivAt_inv_one_sub_log hy)).congr_deriv ?_
      have := hy.1.ne'
      field_simp
    have hφ₁ : HasDerivAt (fun y : ℝ => (1 - Real.log y)⁻¹ + (1 - Real.log y)⁻¹ ^ 2)
        (U⁻¹ * y ^ 2 + 2 * y * (U⁻¹ * y ^ 2)) U := by
      have h4 := hasDerivAt_inv_one_sub_log (hu x s)
      refine (h4.add (h4.pow 2)).congr_deriv ?_
      simp only [y]
      push_cast
      ring
    have h5 := h3.comp (I := Set.Ioc 0 1) hu hφ hφ₁
    have hdt : HasDerivAt (fun s : ℝ => 1 - ρ * (R - s)) ρ s := by
      refine ((((hasDerivAt_id' s).const_sub R).const_mul ρ).const_sub 1).congr_deriv ?_
      ring
    have h6 := (((h3.time_mul hdt).lin 1 (-(Λ / 4)) h5).lin 1 (-(24 * (√T)⁻¹))
      (hasGen_mean' hS hμ (f := fun x => ‖F x‖) (by fun_prop) x s)).lin 1 (-4)
      (hasGen_mean' hS hμ (f := fun x => f x * (1 - f x)) (by fun_prop) x s)
    refine ⟨_, _, h6.congr (v := Φ) (fun z r => ?_) rfl, ?_⟩
    · simp only [Φ, u, G, e]
      ring
    · have h7 := slope_sq_le hS hμ hσ hthird x hs.1 (by norm_num) hcov hf h01 hpos
      let Q := ∑ i, slope μ f i x s * slope μ f i x s
      have h8 : Q ≤ 128 * σ * (U * y⁻¹) ^ 2 := by
        refine h7.trans_eq ?_
        simp only [y, inv_inv, Real.log_inv]
        change 32 * 4 * σ * (U * (1 + -Real.log U)) ^ 2 = _
        ring
      have h9 : (U⁻¹ * y ^ 2 + 2 * y * (U⁻¹ * y ^ 2)) / 2 * Q ≤ 192 * σ * U := by
        have h10 : (U⁻¹ * y ^ 2 + 2 * y * (U⁻¹ * y ^ 2)) / 2 ≤ 3 / 2 * (U⁻¹ * y ^ 2) := by
          have h11 : 0 < U⁻¹ * y ^ 2 := by positivity
          nlinarith
        have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => mul_self_nonneg _
        refine (mul_le_mul h10 h8 hQ0 (by positivity)).trans_eq ?_
        field_simp
        norm_num
      have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ Λ / 4)
      have h11 : Λ / 4 * (192 * σ * U) = ρ * U := by simp only [ρ]; ring
      rw [h11] at h10
      simp only [Q] at h10
      simp only [mul_zero, add_zero, zero_add]
      linarith

end Small

/-! ### The functional inequality -/

section Functional

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
  {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma mean_zero_zero [IsProbabilityMeasure μ] (f : E → ℝ) : mean μ f 0 0 = ∫ x, f x ∂μ := by
  have h : shellTilt (0 : E) 0 = 0 := by funext x; simp [shellTilt]
  rw [mean, h, tilted_zero]

include hS hμ

private lemma mean_pos [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hp : 0 < ∫ x, f x ∂μ) (c : E) (s : ℝ) : 0 < mean μ f c s := by
  rw [integral_pos_iff_support_of_nonneg h0 (integrable_of_compact hS hμ hf)] at hp
  rw [mean, integral_pos_iff_support_of_nonneg h0 (integrable_tilt hS hμ c s hf)]
  have h := absolutelyContinuous_tilted (μ := μ) (f := shellTilt c s)
    (integrable_of_compact hS hμ (by unfold shellTilt; fun_prop))
  exact pos_iff_ne_zero.mpr fun h1 => hp.ne' (h h1)

private lemma penalty_le (hcov : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ 0 0 i j * v j ≤
      2 * ∑ i, v i ^ 2) (k : ℕ) :
    Real.exp ((2 * k + 2) / 4) * (4 ^ (2 * k + 2))⁻¹ * (n + trace (cov μ 0 0 ^ (2 * k + 2))) ≤
      2 * n * Real.exp (-(2 / 5 * (2 * k + 2))) := by
  obtain ⟨U, d, hU, hd0, hA, ht⟩ := spectral_data (cov_posSemidef hS hμ 0 0)
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hd2 (i : Fin n) : d i ≤ 2 := by
    have h1 : (Uᵀ * cov μ 0 0 * U) i i = d i := by
      rw [hA]
      have h2 : Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hU', Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq]
    have h3 : (Uᵀ * cov μ 0 0 * U) i i = ∑ a, ∑ b, U a i * cov μ 0 0 a b * U b i := by
      simp only [Matrix.mul_apply, transpose_apply, sum_mul]
      rw [sum_comm]
    have h4 : ∑ a, U a i ^ 2 = 1 := by
      have h5 := congrFun (congrFun hU' i) i
      simpa [Matrix.mul_apply, sq] using h5
    have h5 := hcov fun a => U a i
    rw [← h3, h1, h4] at h5
    linarith
  have h1 : trace (cov μ 0 0 ^ (2 * k + 2)) ≤ n * 2 ^ (2 * k + 2) := by
    rw [ht]
    refine (sum_le_sum fun i _ => pow_le_pow_left₀ (hd0 i) (hd2 i) _).trans_eq ?_
    simp
  have h2 : (n : ℝ) ≤ n * 2 ^ (2 * k + 2) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have h3 : Real.exp ((2 * k + 2) / 4) * (2 ^ (2 * k + 2))⁻¹ ≤
      Real.exp (-(2 / 5 * (2 * k + 2))) := by
    have h4 : ((2 : ℝ) ^ (2 * k + 2))⁻¹ = Real.exp (-((2 * k + 2) * Real.log 2)) := by
      rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]
      congr 1
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [h4, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : (0 : ℝ) < 2 * k + 2 := by positivity
    nlinarith [Real.log_two_gt_d9]
  have h4 : ((4 : ℝ) ^ (2 * k + 2))⁻¹ = (2 ^ (2 * k + 2))⁻¹ * (2 ^ (2 * k + 2))⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    norm_num
  calc _ ≤ Real.exp ((2 * k + 2) / 4) * (4 ^ (2 * k + 2))⁻¹ * (2 * (n * 2 ^ (2 * k + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * n * (Real.exp ((2 * k + 2) / 4) * (2 ^ (2 * k + 2))⁻¹) := by
        rw [h4]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Functional inequality for a compactly supported law.** The constants are explicit. -/
private lemma function_bound [IsProbabilityMeasure μ] {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (hn : 3 ≤ n) {σ : ℝ}
    (hσ : 1 ≤ σ)
    (hK : ∀ (c : E) (s a : ℝ), 0 ≤ s → 0 < a →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ c s i j * v j ≤ a * ∑ i, v i ^ 2) →
      ∀ v : Fin n → ℝ, ∑ m, ∑ i, (∑ j, third μ c s m i j * v j) ^ 2 ≤
        8 * (1 + Real.log n) * σ * a ^ 2 * ∑ i, ∑ j, v i * cov μ c s i j * v j)
    (hthird : ∀ (c : E) (s : ℝ), 0 ≤ s → ∀ θ : E,
      let m := mean μ (fun x => inner ℝ θ x) c s
      let v := mean μ (fun x => (inner ℝ θ x - m) ^ 2) c s
      mean μ (fun x => (inner ℝ θ x - m) ^ 3) c s ^ 2 ≤ 4 * σ * v ^ 3)
    (hcov : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * cov μ 0 0 i j * v j ≤ 2 * ∑ i, v i ^ 2)
    {f : E → ℝ} {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    min (∫ x, f x ∂μ) (∫ x, (1 - f x) ∂μ) ≤
      12672 * √σ * Real.log n * ∫ x, ‖F x‖ ∂μ + 16 * ∫ x, f x * (1 - f x) ∂μ := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  let l := Real.log n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl1 : 1 ≤ l := by
    rw [Real.le_log_iff_exp_le hn0]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hnl : (n : ℝ) = Real.exp l := (Real.exp_log hn0).symm
  let K := 8 * (1 + l) * σ
  have hK0 : 0 < K := by positivity
  have hKσ : 8 * σ ≤ K := by
    simp only [K]
    nlinarith
  let k := ⌈15 * l⌉₊
  let q : ℝ := 2 * k + 2
  have hk1 : 15 * l ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 15 * l + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq1 : 30 * l + 2 ≤ q := by simp only [q]; linarith
  have hq2 : q ≤ 34 * l := by simp only [q]; linarith
  have hq0 : 0 < q := by linarith
  let T := (32 * K * q)⁻¹
  have hT0 : 0 < T := by positivity
  have hX : (√T)⁻¹ ≤ 132 * √σ * l := by
    have h3 : (√T)⁻¹ = √(32 * K * q) := by simp only [T, Real.sqrt_inv, inv_inv]
    rw [h3]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ0.le]
    have h4 : (1 + l) * q ≤ 2 * l * (34 * l) :=
      mul_le_mul (by linarith) hq2 hq0.le (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 hσ0.le
    have h6 : 0 ≤ σ * l ^ 2 := by positivity
    simp only [K]
    nlinarith
  have hexp : Real.exp (-4) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h3 := Real.add_one_le_exp (4 : ℝ)
    have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.add_one_le_exp (2 : ℝ), Real.exp_pos 2]
  -- the bound for a function whose expectation is below a fixed power of the dimension
  have small {f : E → ℝ} {F : E → E} (hf : Continuous f) (hF : Continuous F)
      (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
      (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
      (hsm : ∫ x, f x ∂μ < Real.exp (-(7 * l))) :
      ∫ x, f x ∂μ ≤ 12672 * √σ * l * ∫ x, ‖F x‖ ∂μ + 16 * ∫ x, f x * (1 - f x) ∂μ := by
    have hG : 0 ≤ ∫ x, ‖F x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have he : 0 ≤ ∫ x, f x * (1 - f x) ∂μ :=
      integral_nonneg fun y => mul_nonneg (h01 y).1 (sub_nonneg.mpr (h01 y).2)
    rcases (integral_nonneg fun x => (h01 x).1 : 0 ≤ ∫ x, f x ∂μ).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    let P := ∫ x, f x ∂μ
    have hlP : Real.log P < -(7 * l) := by
      rw [← Real.log_exp (-(7 * l))]
      exact Real.log_lt_log h0 hsm
    let Λ := 1 + Real.log P⁻¹
    have hΛ : 1 + 7 * l < Λ := by simp only [Λ, Real.log_inv]; linarith
    have hPΛ : P = Real.exp (1 - Λ) := by
      simp only [Λ, Real.log_inv]
      rw [show 1 - (1 + -Real.log P) = Real.log P by ring, Real.exp_log h0]
    let j := ⌈15 * Λ⌉₊
    have hj1 : 15 * Λ ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) < 15 * Λ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 := outer_bound hS hμ hp hd hσ hKσ hK hthird hL hf hF h1 h2 h01
      (mean_pos hS hμ hf (fun x => (h01 x).1) h0) (Λ := Λ) (q := q) (T := T)
      (by rw [mean_zero_zero]) (by linarith) hq0 rfl j (by linarith) (by linarith) (by
        have h4 : 32 * Λ ≤ q * Λ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith)
    have h4 := penalty_le hS hμ hcov j
    have h5 : 2 * (2 * n * Real.exp (-(2 / 5 * (2 * j + 2)))) ≤ P / 2 := by
      have h6 : Real.exp (-(2 / 5 * (2 * j + 2))) ≤ Real.exp (-12 * Λ) :=
        Real.exp_le_exp.mpr (by linarith)
      have h7 : (n : ℝ) * Real.exp (-12 * Λ) ≤ Real.exp (-4) * P := by
        rw [hnl, hPΛ, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h8 := mul_le_mul_of_nonneg_left h6 hn0.le
      have h9 := mul_le_mul_of_nonneg_right hexp h0.le
      change _ * P ≤ _ * P at h9
      linarith
    simp only [mean_zero_zero] at h3
    have h6 := mul_le_mul_of_nonneg_right hX hG
    change P ≤ _
    change P ≤ _ at h3
    linarith
  have hi {f : E → ℝ} (hf : Continuous f) : Integrable f μ := integrable_of_compact hS hμ hf
  have hone : ∫ x, (1 - f x) ∂μ = 1 - ∫ x, f x ∂μ := by
    rw [integral_sub (integrable_const _) (hi hf)]
    simp
  have hG : 0 ≤ ∫ x, ‖F x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have he : 0 ≤ ∫ x, f x * (1 - f x) ∂μ :=
    integral_nonneg fun y => mul_nonneg (h01 y).1 (sub_nonneg.mpr (h01 y).2)
  rcases lt_or_ge (∫ x, f x ∂μ) (Real.exp (-(7 * l))) with h3 | h3
  · exact (min_le_left _ _).trans (small hf hF h1 h2 h01 h3)
  rcases lt_or_ge (∫ x, (1 - f x) ∂μ) (Real.exp (-(7 * l))) with h4 | h4
  · refine (min_le_right _ _).trans ?_
    have h5 := small (f := fun x => 1 - f x) (F := fun x => -F x) (by fun_prop) (by fun_prop)
      (fun x y => by
        have h6 := h1 x y
        rw [← abs_neg] at h6
        rw [inner_neg_left]
        refine le_of_eq_of_le ?_ h6
        congr 1
        ring) (fun x y => by simpa using h2 x y)
      (fun x => ⟨sub_nonneg.mpr (h01 x).2, sub_le_self _ (h01 x).1⟩) h4
    refine h5.trans_eq ?_
    simp only [norm_neg, sub_sub_cancel, mul_comm (1 - f _)]
    rfl
  -- the balanced case
  have h5 := balanced_bound hS hμ hp hd hK0.le hK hL hf hF h1 h2 h01 hT0 (by
    simp only [T]
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h6 : 16 ≤ K := by simp only [K]; nlinarith
    nlinarith) k
  have h6 : 8 * K * (2 * k + 2) ^ 2 * T = (2 * k + 2) / 4 := by
    simp only [T, q]
    field_simp
    norm_num
  have h7 := penalty_le hS hμ hcov k
  rw [h6] at h5
  simp only [mean_zero_zero] at h5
  have h8 : ∫ x, f x ^ 2 ∂μ = ∫ x, f x ∂μ - ∫ x, f x * (1 - f x) ∂μ := by
    rw [← integral_sub (hi hf) (hi (by fun_prop))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
  rw [h8] at h5
  let P := ∫ x, f x ∂μ
  let m := min P (∫ x, (1 - f x) ∂μ)
  have hm : Real.exp (-(7 * l)) ≤ m := le_min h3 h4
  have hm0 : 0 < m := (Real.exp_pos _).trans_le hm
  have h9 : 2 * n * Real.exp (-(2 / 5 * (2 * k + 2))) ≤ m / 4 := by
    have h10 : (n : ℝ) * Real.exp (-(2 / 5 * (2 * k + 2))) ≤
        Real.exp (-4) * Real.exp (-(7 * l)) := by
      rw [hnl, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h11 := mul_le_mul hexp hm (Real.exp_pos _).le (by norm_num)
    linarith
  have h10 : m / 2 ≤ P * (1 - P) := by
    have h11 : m ≤ P := min_le_left _ _
    have h12 : m ≤ 1 - P := (min_le_right _ _).trans_eq hone
    rcases le_total P (1 / 2) with h13 | h13
    · nlinarith
    · nlinarith
  have h11 := mul_le_mul_of_nonneg_right hX hG
  have h12 : 0 ≤ √σ * l * ∫ x, ‖F x‖ ∂μ := by positivity
  change m ≤ _
  change P - _ - P * P ≤ _ at h5
  linarith

end Functional

/-! ### Smooth cutoffs of a set -/

/-- A mollified distance cutoff: it is `1` on `A`, vanishes off the closed `r`-enlargement of `A`,
has gradient at most `2 / r`, and its gradient is Lipschitz and vanishes at both kinds of points. -/
private lemma exists_cutoff {A : Set E} (hne : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (f : E → ℝ) (F : E → E) (L : ℝ), 0 ≤ L ∧ Continuous f ∧ Continuous F ∧
      (∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2) ∧
      (∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, f x = 1 ∧ F x = 0) ∧
      (∀ x ∉ Metric.cthickening r A, f x = 0 ∧ F x = 0) ∧ ∀ x, ‖F x‖ ≤ 2 / r := by
  have hr2 : 0 < 2 / r := by positivity
  let φ (x : E) : ℝ := max 0 (min 1 (3 / 2 - 2 / r * Metric.infDist x A))
  have hφ01 (x : E) : φ x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφl (x y : E) : |φ x - φ y| ≤ 2 / r * ‖x - y‖ := by
    have h1 : |Metric.infDist x A - Metric.infDist y A| ≤ ‖x - y‖ := by
      have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul x y
      simpa [Real.dist_eq, dist_eq_norm] using h2
    have h3 : 0 ≤ 2 / r * ‖x - y‖ := by positivity
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h3)
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h3) ?_)))
    rw [show 3 / 2 - 2 / r * Metric.infDist x A - (3 / 2 - 2 / r * Metric.infDist y A) =
      -(2 / r * (Metric.infDist x A - Metric.infDist y A)) by ring, abs_neg, abs_mul,
      abs_of_pos hr2]
    exact mul_le_mul_of_nonneg_left h1 hr2.le
  have hφc : Continuous φ := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt A))))
  let ρ : ContDiffBump (0 : E) := ⟨r / 8, r / 4, by positivity, by linarith⟩
  let g : E → ℝ := ρ.normed volume
  have hg0 (t : E) : 0 ≤ g t := ρ.nonneg_normed t
  have hgi : Integrable g := ρ.integrable_normed
  have hg1 : ∫ t, g t = 1 := ρ.integral_normed
  have hgs (t : E) (ht : r / 4 ≤ ‖t‖) : g t = 0 := by
    by_contra h
    have h1 : t ∈ Function.support g := h
    rw [ρ.support_normed_eq, mem_ball_zero_iff] at h1
    exact absurd h1 (not_lt.mpr ht)
  have hgC : ContDiff ℝ 1 g := ρ.contDiff_normed (n := 1)
  have hgk : HasCompactSupport g := ρ.hasCompactSupport_normed
  have hgdi : Integrable (fderiv ℝ g) :=
    (hgC.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hgk.fderiv ℝ)
  let f : E → ℝ := convolution φ g (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hfx (x : E) : f x = ∫ t, φ (x - t) * g t := convolution_lsmul_swap
  have hφb (x t : E) : ‖φ (x - t)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hφ01 _).1]
    exact (hφ01 _).2
  have hφm (x : E) : Continuous fun t => φ (x - t) := hφc.comp (continuous_const.sub continuous_id)
  have hpi (x : E) : Integrable fun t => φ (x - t) * g t :=
    hgi.bdd_mul (hφm x).aestronglyMeasurable (Filter.Eventually.of_forall (hφb x))
  have hconst (x : E) (c : ℝ) (h : ∀ t, ‖t‖ < r / 4 → φ (x - t) = c) : f x = c := by
    have h1 : (fun t => φ (x - t) * g t) = fun t => c * g t := by
      funext t
      rcases lt_or_ge ‖t‖ (r / 4) with h2 | h2
      · rw [h t h2]
      · rw [hgs t h2, mul_zero, mul_zero]
    rw [hfx, h1, integral_const_mul, hg1, mul_one]
  have hf01 (x : E) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hfx]
    refine ⟨integral_nonneg fun t => mul_nonneg (hφ01 _).1 (hg0 t), ?_⟩
    rw [← hg1]
    exact integral_mono (hpi x) hgi fun t => mul_le_of_le_one_left (hg0 t) (hφ01 _).2
  have hfl (x y : E) : ‖f x - f y‖ ≤ 2 / r * ‖x - y‖ := by
    rw [hfx, hfx, ← integral_sub (hpi x) (hpi y)]
    refine (norm_integral_le_of_norm_le (hgi.const_mul (2 / r * ‖x - y‖))
      (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hg0 t)]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 t)
      simpa using hφl (x - t) (y - t)
    · rw [integral_const_mul, hg1, mul_one]
  have hd (x : E) := hgk.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hφc.locallyIntegrable (μ := volume)) hgC x
  have hdx (x : E) : fderiv ℝ f x = ∫ t, φ (x - t) • fderiv ℝ g t := by
    rw [(hd x).fderiv, convolution_eq_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ext v
    simp [ContinuousLinearMap.precompR_apply]
  have hdi (x : E) : Integrable fun t => φ (x - t) • fderiv ℝ g t :=
    hgdi.bdd_smul 1 (hφm x).aestronglyMeasurable (Filter.Eventually.of_forall (hφb x))
  let L := 2 / r * ∫ t, ‖fderiv ℝ g t‖
  have hL : 0 ≤ L := mul_nonneg hr2.le (integral_nonneg fun _ => norm_nonneg _)
  have hdL (x y : E) : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
    rw [hdx, hdx, ← integral_sub (hdi x) (hdi y)]
    refine (norm_integral_le_of_norm_le (hgdi.norm.const_mul (2 / r * ‖x - y‖))
      (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using hφl (x - t) (y - t)
    · rw [integral_const_mul]
      simp only [L]
      ring
  let F (x : E) : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  have hFn (x y : E) : ‖F x - F y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
    simp only [F, ← map_sub, LinearIsometryEquiv.norm_map]
  have hF0 (x : E) (h : fderiv ℝ f x = 0) : F x = 0 := by simp only [F, h, map_zero]
  have hin (y v : E) : inner ℝ (F y) v = fderiv ℝ f y v := by
    simp only [F, InnerProductSpace.toDual_symm_apply]
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hFl : LipschitzWith L.toNNReal F := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, hFn, Real.coe_toNNReal _ hL]
    exact hdL x y
  have hon (x : E) (hx : x ∈ A) : f x = 1 := hconst x 1 fun t ht => by
    have h1 := Metric.infDist_le_dist_of_mem (x := x - t) hx
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
    have h2 : 2 / r * Metric.infDist (x - t) A ≤ 2 / r * (r / 4) :=
      mul_le_mul_of_nonneg_left (h1.trans ht.le) hr2.le
    have h3 : 2 / r * (r / 4) = 1 / 2 := by field_simp; norm_num
    simp only [φ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hoff (x : E) (hx : x ∉ Metric.cthickening r A) : f x = 0 := hconst x 0 fun t ht => by
    have h0 : r < Metric.infDist x A := by
      by_contra h
      exact hx ((ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) hr.le).mpr
        (not_lt.mp h))
    have h1 := Metric.infDist_le_infDist_add_dist (s := A) (x := x) (y := x - t)
    rw [dist_eq_norm, sub_sub_cancel] at h1
    have h2 : 2 / r * (3 * r / 4) ≤ 2 / r * Metric.infDist (x - t) A :=
      mul_le_mul_of_nonneg_left (by linarith) hr2.le
    have h3 : 2 / r * (3 * r / 4) = 3 / 2 := by field_simp; norm_num
    simp only [φ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨f, F, 2 * L, by positivity, hdiff.continuous, hFl.continuous, fun x y => ?_,
    fun x y => ?_, hf01, fun x hx => ⟨hon x hx, hF0 x ?_⟩, fun x hx => ⟨hoff x hx, hF0 x ?_⟩,
    fun x => ?_⟩
  · rw [hin, ← Real.norm_eq_abs]
    refine (Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (C := L * ‖x - y‖)
      (s := Metric.closedBall y ‖x - y‖) (fun z _ => hdiff z) (fun z hz => ?_)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])).trans_eq (by ring)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hdL z y).trans (mul_le_mul_of_nonneg_left hz hL)
  · have h1 := norm_le_norm_add_norm_sub' (F y) (F x)
    have h2 := hdL y x
    rw [← hFn, norm_sub_rev y x] at h2
    have h3 : 0 ≤ L * ‖x - y‖ := by positivity
    linarith
  · exact IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by
      rw [hon x hx]
      exact (hf01 z).2)
  · exact IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by
      rw [hoff x hx]
      exact (hf01 z).1)
  · have h1 : ‖F x‖ = ‖fderiv ℝ f x‖ := by simp only [F, LinearIsometryEquiv.norm_map]
    rw [h1]
    have h2 : LipschitzWith (2 / r).toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hr2.le]
      exact hfl x y
    exact (norm_fderiv_le_of_lipschitz ℝ h2).trans_eq (Real.coe_toNNReal _ hr2.le)

/-! ### Isotropic laws -/

section Isotropic

open Filter Topology ProbabilityTheory

private lemma integral_quad {ζ : Measure E}
    (hi : ∀ i j : Fin n, Integrable (fun x : E => x i * x j) ζ) (v : Fin n → ℝ) :
    Integrable (fun x : E => (∑ i, v i * x i) ^ 2) ζ ∧
      ∫ x, (∑ i, v i * x i) ^ 2 ∂ζ = ∑ i, ∑ j, v i * (∫ x, x i * x j ∂ζ) * v j := by
  have h1 : (fun x : E => (∑ i, v i * x i) ^ 2) =
      fun x => ∑ i, ∑ j, v i * v j * (x i * x j) := by
    funext x
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 (i j : Fin n) := (hi i j).const_mul (v i * v j)
  rw [h1]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- The functional inequality for an isotropic law restricted to a ball of mass above one half. -/
private lemma cut_bound {μ : Measure E} (hμ : IsIsotropicLogConcave μ) (hn : 3 ≤ n) {σ : ℝ}
    (hσ1 : 1 ≤ σ) (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ)
    {f : E → ℝ} {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {S : Set E} {R : ℝ} (hSR : S = Metric.closedBall 0 R) (hR : 1 / 2 < μ.real S) :
    min (∫ x in S, f x ∂μ) (∫ x in S, (1 - f x) ∂μ) ≤
      12672 * √σ * Real.log n * ∫ x in S, ‖F x‖ ∂μ + 16 * ∫ x in S, f x * (1 - f x) ∂μ := by
  obtain ⟨hprob, ⟨p, hp, hd⟩, -, hc⟩ := hμ
  have hSm : MeasurableSet S := hSR ▸ Metric.isClosed_closedBall.measurableSet
  have hK : IsCompact S := hSR ▸ isCompact_closedBall (0 : E) R
  have hS0 : μ S ≠ 0 := fun h => by
    rw [Measure.real, h] at hR
    norm_num at hR
  obtain ⟨m, hm⟩ : ∃ m, m = (μ S)⁻¹.toReal := ⟨_, rfl⟩
  have hm' : m = (μ.real S)⁻¹ := by
    rw [hm, ENNReal.toReal_inv]
    rfl
  have hm0 : 0 < m := by
    rw [hm']
    exact inv_pos.mpr (by linarith)
  have hm2 : m ≤ 2 := by
    rw [hm']
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  obtain ⟨η, hη⟩ : ∃ η, η = ProbabilityTheory.cond μ S := ⟨_, rfl⟩
  have : IsProbabilityMeasure η := hη ▸ cond_isProbabilityMeasure hS0
  have hηS : ∀ᵐ x ∂η, x ∈ S := hη ▸ ae_cond_mem hSm
  have hint (g : E → ℝ) : ∫ x, g x ∂η = m * ∫ x in S, g x ∂μ := by
    rw [hη, ProbabilityTheory.cond, integral_smul_measure, hm]
    rfl
  have hq : IsLogConcaveDensity fun x => p x * S.indicator (fun _ => m) x := by
    have h3 := isLogConcaveDensity_indicator_const (hSR ▸ convex_closedBall (0 : E) R) hSm hm0
    refine ⟨hp.1.mul h3.1, fun x => mul_nonneg (hp.2.1 x) (h3.2.1 x), fun x y t ht ht1 => ?_⟩
    have h4 := hp.2.2 x y t ht ht1
    have h5 := h3.2.2 x y t ht ht1
    simp only [Real.rpow_eq_pow] at h4 h5 ⊢
    rw [Real.mul_rpow (hp.2.1 x) (h3.2.1 x), Real.mul_rpow (hp.2.1 y) (h3.2.1 y),
      mul_mul_mul_comm]
    exact mul_le_mul h4 h5 (mul_nonneg (Real.rpow_nonneg (h3.2.1 x) _)
      (Real.rpow_nonneg (h3.2.1 y) _)) (hp.2.1 _)
  have hqd : η = volume.withDensity fun x =>
      ENNReal.ofReal (p x * S.indicator (fun _ => m) x) := by
    have h3 : (fun x => ENNReal.ofReal (p x * S.indicator (fun _ => m) x)) =
        (fun x => ENNReal.ofReal (p x)) * fun x => ENNReal.ofReal (S.indicator (fun _ => m) x) := by
      funext x
      exact ENNReal.ofReal_mul (hp.2.1 x)
    rw [h3, withDensity_mul _ hp.1.ennreal_ofReal (measurable_const.indicator hSm).ennreal_ofReal,
      ← hd, hη, hm]
    exact cond_eq_withDensity_indicator μ hSm hS0
  have hcov (v : Fin n → ℝ) :
      ∑ i, ∑ j, v i * cov η 0 0 i j * v j ≤ 2 * ∑ i, v i ^ 2 := by
    have h3 := integral_quad (ζ := μ) (fun i j => (hc i j).1) v
    have h4 := integral_quad (ζ := η)
      (fun i j => integrable_of_compact hK hηS (by fun_prop)) v
    have h5 : ∑ i, ∑ j, v i * cov η 0 0 i j * v j =
        ∑ i, ∑ j, v i * (∫ x, x i * x j ∂η) * v j - (∑ i, v i * bary η 0 0 i) ^ 2 := by
      rw [sq, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [cov, mean_zero_zero]
      ring
    have h6 : ∑ i, ∑ j, v i * (∫ x, x i * x j ∂μ) * v j = ∑ i, v i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      simp [(hc _ _).2, sq]
    have h7 : ∫ x in S, (∑ i, v i * x i) ^ 2 ∂μ ≤ ∫ x, (∑ i, v i * x i) ^ 2 ∂μ :=
      setIntegral_le_integral h3.1 (Eventually.of_forall fun _ => sq_nonneg _)
    rw [h5, ← h4.2, hint]
    rw [h3.2, h6] at h7
    have h8 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h9 := mul_le_mul_of_nonneg_left h7 hm0.le
    have h10 := mul_le_mul_of_nonneg_right hm2 h8
    have h11 := sq_nonneg (∑ i, v i * bary η 0 0 i)
    linarith
  have hσ0 : 0 ≤ σ := by linarith
  have key := function_bound hK hηS hq hqd hn hσ1 (third_le_of_thin_shell hK hηS hq hqd hσ0 hσ)
    (third_dir_of_thin_shell hK hηS hq hqd hσ0 hσ) hcov hL hf hF h1 h2 h01
  rw [hint, hint, hint, hint, ← mul_min_of_nonneg _ _ hm0.le] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm0
  ring

/-- The functional inequality for an isotropic law and a function with bounded gradient. -/
private lemma isotropic_function_bound {μ : Measure E} (hμ : IsIsotropicLogConcave μ) (hn : 3 ≤ n)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ)
    {f : E → ℝ} {F : E → E} {L B : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hF : Continuous F)
    (h1 : ∀ x y, |f x - f y - inner ℝ (F y) (x - y)| ≤ L / 2 * ‖x - y‖ ^ 2)
    (h2 : ∀ x y, ‖F y‖ ≤ ‖F x‖ + L * ‖x - y‖) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ x, ‖F x‖ ≤ B) :
    min (∫ x, f x ∂μ) (∫ x, (1 - f x) ∂μ) ≤
      12672 * √σ * Real.log n * ∫ x, ‖F x‖ ∂μ + 16 * ∫ x, f x * (1 - f x) ∂μ := by
  have := hμ.1
  let S (k : ℕ) : Set E := Metric.closedBall 0 k
  have hcover : AECover μ atTop S := aecover_closedBall tendsto_natCast_atTop_atTop
  have hlim {g : E → ℝ} (hg : Integrable g μ) :
      Tendsto (fun k => ∫ x in S k, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    hcover.integral_tendsto_of_countably_generated hg
  have hmass : Tendsto (fun k => μ.real (S k)) atTop (𝓝 1) := by
    simpa using hlim (integrable_const (1 : ℝ))
  have hi {g : E → ℝ} {C : ℝ} (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g μ :=
    (integrable_const C).mono' hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hi1 : Integrable f μ := hi (C := 1) hf fun x => by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have hi2 : Integrable (fun x => 1 - f x) μ := (integrable_const 1).sub hi1
  have hi3 : Integrable (fun x => ‖F x‖) μ := hi hF.norm fun x => by
    rw [norm_norm]
    exact hB x
  have hi4 : Integrable (fun x => f x * (1 - f x)) μ := hi (C := 1) (by fun_prop) fun x => by
    have h3 := h01 x
    rw [Real.norm_of_nonneg (mul_nonneg h3.1 (sub_nonneg.mpr h3.2))]
    nlinarith [h3.1, h3.2]
  refine le_of_tendsto_of_tendsto ((hlim hi1).min (hlim hi2))
    (((hlim hi3).const_mul _).add ((hlim hi4).const_mul _)) ?_
  filter_upwards [hmass.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
  exact cut_bound hμ hn hσ1 hσ hL hf hF h1 h2 h01 rfl hk

/-- Growth of the mass under a closed enlargement. -/
private lemma enlargement_bound {μ : Measure E} (hμ : IsIsotropicLogConcave μ) (hn : 3 ≤ n)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) {A : Set E}
    (hA : MeasurableSet A) (hne : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    min (μ.real A) (1 - μ.real A) * r ≤ (25344 * √σ * Real.log n + 17 * r) *
      (μ.real (Metric.cthickening r A) - μ.real A) := by
  have := hμ.1
  obtain ⟨f, F, L, hL, hf, hF, h1, h2, h01, hon, hoff, hb⟩ := exists_cutoff hne hr
  have h3 := isotropic_function_bound hμ hn hσ1 hσ hL hf hF h1 h2 h01 hb
  let B := Metric.cthickening r A
  have hB : MeasurableSet B := Metric.isClosed_cthickening.measurableSet
  have hAB : A ⊆ B := subset_closure.trans (Metric.closure_subset_cthickening r A)
  have hD : MeasurableSet (B \ A) := hB.diff hA
  have hDm : μ.real (B \ A) = μ.real B - μ.real A := measureReal_sdiff hAB hA
  have hi1 : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h01 x).1]
      exact (h01 x).2)
  have h4 : μ.real A ≤ ∫ x, f x ∂μ := by
    rw [← integral_indicator_one hA]
    refine integral_mono ((integrable_const 1).indicator hA) hi1 fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx, (hon x hx).1]
    · simpa [hx] using (h01 x).1
  have h5 : 1 - μ.real B ≤ ∫ x, (1 - f x) ∂μ := by
    rw [← probReal_compl_eq_one_sub hB, ← integral_indicator_one hB.compl]
    refine integral_mono ((integrable_const 1).indicator hB.compl)
      ((integrable_const 1).sub hi1) fun x => ?_
    by_cases hx : x ∈ B
    · simpa [hx] using (h01 x).2
    · simp [hx, (hoff x hx).1]
  have h6 : ∫ x, ‖F x‖ ∂μ ≤ μ.real (B \ A) * (2 / r) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hD]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      ((integrable_const _).indicator hD) (Eventually.of_forall fun x => ?_)
    by_cases ha : x ∈ A
    · simp [ha, (hon x ha).2]
    · by_cases hx : x ∈ B
      · simpa [ha, hx] using hb x
      · simp [hx, (hoff x hx).2]
  have h7 : ∫ x, f x * (1 - f x) ∂μ ≤ μ.real (B \ A) := by
    rw [← integral_indicator_one hD]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (h01 x).1 (sub_nonneg.mpr (h01 x).2))
      ((integrable_const _).indicator hD) (Eventually.of_forall fun x => ?_)
    by_cases ha : x ∈ A
    · simp [ha, (hon x ha).1]
    · by_cases hx : x ∈ B
      · have h8 := h01 x
        have h9 : f x * (1 - f x) ≤ 1 := by nlinarith [h8.1, h8.2]
        simpa [ha, hx] using h9
      · simp [hx, (hoff x hx).1]
  rw [hDm] at h6 h7
  change _ ≤ _ * (μ.real B - _)
  have hQ : 0 ≤ μ.real B - μ.real A := hDm ▸ measureReal_nonneg
  let Q := μ.real B - μ.real A
  have h8 : min (μ.real A) (1 - μ.real A) - Q ≤ min (∫ x, f x ∂μ) (∫ x, (1 - f x) ∂μ) := by
    have h9 := min_le_left (μ.real A) (1 - μ.real A)
    have h10 := min_le_right (μ.real A) (1 - μ.real A)
    exact le_min (by linarith) (by simp only [Q]; linarith)
  have h9 : 0 ≤ 12672 * √σ * Real.log n := by positivity
  have h10 := mul_le_mul_of_nonneg_left h6 h9
  have h11 : min (μ.real A) (1 - μ.real A) ≤
      12672 * √σ * Real.log n * (Q * (2 / r)) + 17 * Q := by linarith
  refine (mul_le_mul_of_nonneg_right h11 hr.le).trans_eq ?_
  change _ = _ * Q
  field_simp
  ring

end Isotropic

end MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

open Filter Topology
open MathlibExt.Probability.ThinShell

/-- Isoperimetric inequality for an isotropic law, with the constant in terms of a bound for the
thin-shell variance constant. -/
private lemma minkowski_bound {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) (hn : 3 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hpos : 0 < μ A) {c : ℝ} (hc : c = 25344 * √σ * Real.log n)
    (hc0 : 0 < c) :
    ENNReal.ofReal (min (μ.real A) (1 - μ.real A) / c) ≤ outerMinkowskiBoundary μ A := by
  have := hμ.1
  have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (min (μ.real A) (1 - μ.real A) / (c + 17 * r)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (min (μ.real A) (1 - μ.real A) / c))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have h2 : Tendsto (fun r : ℝ => c + 17 * r) (𝓝 0) (𝓝 c) := by
      have h3 : Continuous fun r : ℝ => c + 17 * r := by fun_prop
      simpa using h3.tendsto 0
    exact tendsto_const_nhds.div h2 hc0.ne'
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  have h2 := enlargement_bound hμ hn hσ1 hσ hA (nonempty_of_measure_ne_zero hpos.ne') hr0
  rw [← hc] at h2
  rw [← ofReal_measureReal (μ := μ) (s := A),
    ← ofReal_measureReal (μ := μ) (s := Metric.cthickening r A),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_div_of_pos hr0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) hr0, mul_comm (_ - _)]
  exact h2

private lemma inverseCheeger_bound {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) (hn : 3 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (hσ : thinShellVarianceConstant ≤ ENNReal.ofReal σ) {c : ℝ}
    (hc : c = 25344 * √σ * Real.log n) (hc0 : 0 < c) :
    inverseCheegerConstant μ ≤ ENNReal.ofReal c := by
  have := hμ.1
  rw [inverseCheegerConstant, ENNReal.inv_le_iff_inv_le]
  refine le_sInf ?_
  rintro v ⟨A, hA, hpos, hlt, rfl⟩
  have h1 : 0 < min (μ A) (1 - μ A) := lt_min hpos (tsub_pos_of_lt hlt)
  have h2 : min (μ A) (1 - μ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ A) (min_le_left _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1.ne') (Or.inl h2)]
  refine le_trans (le_of_eq ?_) (minkowski_bound hμ hn hσ1 hσ hA hpos hc hc0)
  rw [ENNReal.ofReal_div_of_pos hc0, ENNReal.ofReal_min, ENNReal.ofReal_sub _ measureReal_nonneg,
    ENNReal.ofReal_one, ofReal_measureReal, ENNReal.div_eq_inv_mul]

/-- **Dimensional KLS constant versus thin-shell variance, up to a squared logarithm.** Let
$\Sigma \in [0, \infty]$ be the thin-shell variance constant: the supremum, over all dimensions
$m \ge 1$ and all isotropic log-concave probability measures $\mu$ on $\mathbb{R}^m$, of
$\frac{1}{m} \int (\lVert x \rVert^2 - m)^2 \, d\mu(x)$. There is a real $C > 0$ such that for
every integer $n \ge 3$ the dimensional KLS constant $\psi_n \in [0, \infty]$ satisfies
$\psi_n^2 \le C (\log n)^2 \, \Sigma$.

Source: Jambulapati--Lee--Vempala, arXiv:2208.11644v1, KLS/thin-shell comparison. -/
public theorem kls_le_thinShell_variance_log_squared :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      dimensionalKlsConstant n ^ 2 ≤
        ENNReal.ofReal (C * Real.log n ^ 2) * thinShellVarianceConstant
    := by
  refine ⟨25344 ^ 2, by norm_num, fun n hn => ?_⟩
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases eq_or_ne thinShellVarianceConstant ⊤ with h | h
  · rw [h, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, thinShellVarianceConstant = ENNReal.ofReal σ :=
    ⟨_, (ENNReal.ofReal_toReal h).symm⟩
  have hσ1 : 1 ≤ σ := by
    rw [← ENNReal.one_le_ofReal, ← hσ]
    exact one_le_two.trans two_le_thinShellVarianceConstant
  have hψ : dimensionalKlsConstant n ≤ ENNReal.ofReal (25344 * √σ * Real.log n) := by
    refine sSup_le ?_
    rintro v ⟨μ, hμ, rfl⟩
    exact inverseCheeger_bound hμ hn hσ1 hσ.le rfl (by positivity)
  refine (pow_le_pow_left' hψ 2).trans_eq ?_
  rw [hσ, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
    mul_pow, Real.sq_sqrt (by linarith)]
  congr 1
  ring

end MathlibExt.Probability.KLS
