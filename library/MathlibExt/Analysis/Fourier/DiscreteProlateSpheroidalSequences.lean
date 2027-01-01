/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import MathlibExt.Analysis.Fourier.DiscreteTimeFourier

/-!
# Slepian discrete prolate spheroidal sequences

The spectral-concentration matrix $T(N, W)$ is the real $N \times N$ Toeplitz matrix with entries
$2W \mathrm{sinc}(2\pi W (m - n))$. The discrete prolate spheroidal sequences are orthonormal
eigenvectors of $T(N, W)$ with non-increasing eigenvalues, fixed in sign by Slepian's convention,
and the discrete prolate spheroidal wave functions are their centered phase-normalized Fourier
transforms.

The entries of $T(N, W)$ are $2W$ on the diagonal and $\sin(2\pi W (m - n)) / (\pi (m - n))$ off
it, $T(N, W)$ is real symmetric, and it has an orthonormal eigenbasis with non-increasing
eigenvalues. The squared modulus of a wave function equals that of the plain discrete-time Fourier
transform of its sequence. The uniqueness of the sequences once the eigenvalues are simple is not
formalized.
-/

public section

open scoped Real lp Matrix

namespace MathlibExt.Analysis.Fourier.DiscreteProlateSpheroidalSequences

/-- **Spectral-concentration matrix.** For a sample length $N$ and a half-bandwidth parameter
$W$, the spectral-concentration matrix $T(N, W)$ is the real $N \times N$ Toeplitz matrix with
entries $T(N, W)_{m,n} = 2W \mathrm{sinc}(2\pi W (m - n))$, where $m, n \in \{0, \dots, N - 1\}$
and $\mathrm{sinc}\, x = \sin x / x$ for $x \ne 0$, $\mathrm{sinc}\, 0 = 1$; that is,
$T(N, W)_{m,n} = 2W$ for $m = n$ and $T(N, W)_{m,n} = \sin(2\pi W (m - n)) / (\pi (m - n))$ for
$m \ne n$. It does not require $N \ge 1$ or $W \in (0, 1/2)$.

Source: as defined on the repository page
[Slepian discrete prolate spheroidal sequences (DPSS)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/discrete-prolate-spheroidal-sequences.md),
which credits [D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty —
V: The discrete case* (Section 2.1, Equations (10)–(14))][slepian1978prolate] (not read; unverified)
and [D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications: Multitaper and
Conventional Univariate Techniques* (Section 8.2–8.3)][percival1993spectral] (not read; unverified).
-/
noncomputable def spectralConcentrationMatrix (N : ℕ) (W : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n => 2 * W * Real.sinc (2 * π * W * ((m : ℝ) - n))

theorem spectralConcentrationMatrix_apply_sinc (N : ℕ) (W : ℝ) (m n : Fin N) :
    spectralConcentrationMatrix N W m n = 2 * W * Real.sinc (2 * π * W * ((m : ℝ) - n)) := by
  rw [spectralConcentrationMatrix, Matrix.of_apply]

theorem spectralConcentrationMatrix_apply (N : ℕ) (W : ℝ) (m n : Fin N) :
    spectralConcentrationMatrix N W m n =
      if m = n then 2 * W else Real.sin (2 * π * W * ((m : ℝ) - n)) / (π * ((m : ℝ) - n)) := by
  rw [spectralConcentrationMatrix_apply_sinc]
  by_cases h : m = n
  · simp [h, Real.sinc_zero]
  · have hd : ((m : ℝ) - n) ≠ 0 := by
      rw [sub_ne_zero, Ne, Nat.cast_inj]
      exact fun hmn => h (Fin.ext hmn)
    simp only [h, ↓reduceIte]
    by_cases hW : W = 0
    · simp [hW]
    · rw [Real.sinc_of_ne_zero (by positivity)]
      field_simp

theorem isHermitian_spectralConcentrationMatrix (N : ℕ) (W : ℝ) :
    (spectralConcentrationMatrix N W).IsHermitian := by
  refine Matrix.IsHermitian.ext fun m n => ?_
  rw [star_trivial, spectralConcentrationMatrix_apply_sinc, spectralConcentrationMatrix_apply_sinc,
    show (n : ℝ) - m = -((m : ℝ) - n) by ring, mul_neg, Real.sinc_neg]

theorem exists_orthonormal_eigenbasis (N : ℕ) (W : ℝ) :
    ∃ (v : Fin N → EuclideanSpace ℝ (Fin N)) (μ : Fin N → ℝ), Orthonormal ℝ v ∧
      (∀ k, spectralConcentrationMatrix N W *ᵥ ⇑(v k) = μ k • ⇑(v k)) ∧ Antitone μ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_spectralConcentrationMatrix N W)
  refine ⟨hT.eigenvectorBasis finrank_euclideanSpace_fin,
    hT.eigenvalues finrank_euclideanSpace_fin,
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal, fun k => ?_,
    hT.eigenvalues_antitone finrank_euclideanSpace_fin⟩
  have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace_fin k)
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.trans_apply,
    RCLike.ofReal_real_eq_id, id, WithLp.ofLp_smul] using h

/-- **Discrete prolate spheroidal sequences.** For a sample length $N$ and a half-bandwidth
parameter $W$, let $T(N, W)$ be the real $N \times N$ Toeplitz matrix with entries
$T(N, W)_{m,n} = 2W$ for $m = n$ and $T(N, W)_{m,n} = \sin(2\pi W (m - n)) / (\pi (m - n))$
for $m \ne n$, where $m, n \in \{0, \dots, N - 1\}$. Vectors $v^{(0)}, \dots, v^{(N-1)}$ of
$\mathbb{R}^N$ and reals $\lambda_0, \dots, \lambda_{N-1}$ form a family of discrete prolate
spheroidal sequences (DPSS), or Slepian tapers, with eigenvalues $\lambda_k$ when the $v^{(k)}$
are orthonormal, $T(N, W)\, v^{(k)} = \lambda_k v^{(k)}$ for every $k$,
$\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{N-1}$, and Slepian's sign convention holds:
$\sum_{n=0}^{N-1} v^{(k)}_n > 0$ for even $k$ and $\sum_{n=0}^{N-1} (N - 1 - 2n)\, v^{(k)}_n > 0$
for odd $k$. It does not require $N \ge 1$ or $W \in (0, 1/2)$.

The reading of the sequences as a property of a family of vectors together with its eigenvalues
is introduced here.

Source: as defined on the repository page
[Slepian discrete prolate spheroidal sequences (DPSS)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/discrete-prolate-spheroidal-sequences.md),
which credits [D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty —
V: The discrete case* (Section 2.1, Equations (10)–(14), and Equation (17))][slepian1978prolate]
(not read; unverified) and [D. B. Percival and A. T. Walden, *Spectral Analysis for Physical
Applications: Multitaper and Conventional Univariate Techniques*
(Section 8.2–8.3)][percival1993spectral] (not read; unverified). -/
def IsDPSSFamily (N : ℕ) (W : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)) (μ : Fin N → ℝ) :
    Prop :=
  Orthonormal ℝ v ∧ (∀ k, spectralConcentrationMatrix N W *ᵥ ⇑(v k) = μ k • ⇑(v k)) ∧
    Antitone μ ∧ (∀ k : Fin N, Even (k : ℕ) → 0 < ∑ n, v k n) ∧
    ∀ k : Fin N, Odd (k : ℕ) → 0 < ∑ n : Fin N, ((N : ℝ) - 1 - 2 * n) * v k n

theorem isDPSSFamily_iff (N : ℕ) (W : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N))
    (μ : Fin N → ℝ) :
    IsDPSSFamily N W v μ ↔
      Orthonormal ℝ v ∧ (∀ k, spectralConcentrationMatrix N W *ᵥ ⇑(v k) = μ k • ⇑(v k)) ∧
        Antitone μ ∧ (∀ k : Fin N, Even (k : ℕ) → 0 < ∑ n, v k n) ∧
        ∀ k : Fin N, Odd (k : ℕ) → 0 < ∑ n : Fin N, ((N : ℝ) - 1 - 2 * n) * v k n := by
  rw [IsDPSSFamily]

/-- **Discrete prolate spheroidal wave functions.** For vectors $v^{(0)}, \dots, v^{(N-1)}$ of
$\mathbb{R}^N$, the discrete prolate spheroidal wave function (DPSWF) $U_k$ is the centered
phase-normalized Fourier transform
$U_k(f) = \epsilon_k \sum_{n=0}^{N-1} v^{(k)}_n e^{-2\pi i f (n - (N - 1)/2)}$ of $v^{(k)}$ at a
real frequency $f$, where $\epsilon_k = 1$ for even $k$ and $\epsilon_k = i$ for odd $k$. It does
not require the $v^{(k)}$ to be discrete prolate spheroidal sequences.

Source: as defined on the repository page
[Slepian discrete prolate spheroidal sequences (DPSS)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/discrete-prolate-spheroidal-sequences.md),
which credits [D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty —
V: The discrete case* (Equation (11))][slepian1978prolate] (not read; unverified) and [D. B.
Percival and A. T. Walden, *Spectral Analysis for Physical Applications: Multitaper and Conventional
Univariate Techniques* (Section 8.2–8.3)][percival1993spectral] (not read; unverified). -/
noncomputable def dpswf {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin N)) (k : Fin N) (f : ℝ) : ℂ :=
  (if Even (k : ℕ) then 1 else Complex.I) *
    ∑ n : Fin N, (v k n : ℂ) *
      Complex.exp (-2 * π * Complex.I * f * (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ))

theorem dpswf_apply {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin N)) (k : Fin N) (f : ℝ) :
    dpswf v k f = (if Even (k : ℕ) then 1 else Complex.I) *
      ∑ n : Fin N, (v k n : ℂ) *
        Complex.exp (-2 * π * Complex.I * f * (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ)) := by
  rw [dpswf]

theorem norm_dpswf_sq {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin N)) (k : Fin N) (f : ℝ) :
    ‖dpswf v k f‖ ^ 2 =
      ‖DiscreteTimeFourier.dtft (∑ n : Fin N, lp.single 1 (n : ℤ) ((v k n : ℝ) : ℂ))
        (f : UnitAddCircle)‖ ^ 2 := by
  -- The transform of the zero-extended sequence is the finite sum of its terms.
  have hx : ∀ m : ℤ, (∑ n : Fin N, lp.single 1 ((n : ℕ) : ℤ) ((v k n : ℝ) : ℂ) :
      ℓ¹(ℤ, ℂ)) m = ∑ n : Fin N, (Pi.single ((n : ℕ) : ℤ) ((v k n : ℝ) : ℂ) : ℤ → ℂ) m := by
    intro m
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  have hsum : HasSum (fun m : ℤ =>
      (∑ n : Fin N, lp.single 1 ((n : ℕ) : ℤ) ((v k n : ℝ) : ℂ) : ℓ¹(ℤ, ℂ)) m *
        Complex.exp (-2 * π * Complex.I * (f : ℂ) * m))
      (∑ n : Fin N, ((v k n : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * (f : ℂ) * (((n : ℕ) : ℤ) : ℂ))) := by
    have h := hasSum_sum (s := Finset.univ) fun (n : Fin N) _ =>
      hasSum_ite_eq ((n : ℕ) : ℤ)
        (((v k n : ℝ) : ℂ) * Complex.exp (-2 * π * Complex.I * (f : ℂ) * (((n : ℕ) : ℤ) : ℂ)))
    convert h using 1
    funext m
    rw [hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.single_apply]
    split_ifs with hmn
    · rw [hmn]
    · rw [zero_mul]
  rw [DiscreteTimeFourier.dtft_coe_real, hsum.tsum_eq]
  -- The centred transform differs from it by unit-modulus factors.
  have hshift : ∑ n : Fin N, (v k n : ℂ) *
      Complex.exp (-2 * π * Complex.I * f * (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ)) =
      Complex.exp (((2 * π * f * (((N : ℝ) - 1) / 2) : ℝ) : ℂ) * Complex.I) *
        ∑ n : Fin N, ((v k n : ℝ) : ℂ) *
          Complex.exp (-2 * π * Complex.I * (f : ℂ) * (((n : ℕ) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hε : ‖(if Even (k : ℕ) then 1 else Complex.I : ℂ)‖ = 1 := by
    split_ifs
    · exact norm_one
    · exact Complex.norm_I
  rw [dpswf, hshift, norm_mul, norm_mul, hε, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

end MathlibExt.Analysis.Fourier.DiscreteProlateSpheroidalSequences
