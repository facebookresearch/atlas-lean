/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing

/-!
# Self-energy perturbation lemma for the ground energy

Let $H$ be a Hermitian matrix and $P$ an orthogonal projector onto a subspace $L_-$, with
$Q = 1 - P$ projecting onto $L_+ = L_-^\perp$. Suppose $H \ge c$ on $L_+$, that is
$\langle w, H w\rangle \ge c \|w\|^2$ for $w \in L_+$. For real $z < c$ the block $H_{++} - z$
is invertible on $L_+$, and the self-energy on $L_-$ is
$$\Sigma_-(z) = H_{--} + H_{-+} (z - H_{++})^{-1} H_{+-}.$$
For $H = \tilde H + V$ with $\tilde H$ vanishing on $L_-$ this is the operator
$V_{--} + V_{-+} (z - H_{++})^{-1} V_{+-}$ of Kempe, Kitaev and Regev.

The main results are:

* the Schur-complement identity for the quadratic form of $H - z$, which gives
  $H \ge z$ as soon as $\Sigma_-(z) \ge z$ on $L_-$, and a vector $x$ with
  $\langle x, H x\rangle \le z \|x\|^2$ from any $y \in L_-$ with
  $\langle y, \Sigma_-(z) y\rangle \le z \|y\|^2$;
* the ground-energy version of the perturbation theorem: if a Hermitian $H_{\mathrm{eff}}$ on
  $L_-$ satisfies $\|\Sigma_-(z) - H_{\mathrm{eff}}\| \le \varepsilon$ for
  $z \in [\lambda - \varepsilon, \lambda + \varepsilon]$, where $\lambda$ is the ground energy
  of $H_{\mathrm{eff}}$ on $L_-$, then the ground energy of $H$ is within $\varepsilon$ of
  $\lambda$; only the two endpoints of the interval are used;
* the resolvent bound $\|(z - H_{++})^{-1}\| \le 1/(\Delta - \|V\| - z)$ and the third-order
  expansion of $\Sigma_-(z)$ with an explicit bound on the remainder.

Ground energies are expressed through quadratic forms
$\operatorname{Re}\langle x, M x\rangle$ over unit vectors, so no eigenvalues are sorted.
Matrix norms are the $\ell^2$ operator norm of the scope `Matrix.Norms.L2Operator`.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, Section 4, Theorem 3.
* R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
  square lattice*, arXiv:quant-ph/0504050, Theorem 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

-- Abstract Schur factorization in a ring.
private lemma schur_factor {R : Type*} [Ring R] (P H K G c : R)
    (hPG : P * G = 0) (hGP : G * P = 0) (hKG : K * G = P - 1) (hGK : G * K = P - 1)
    (hGc : G * c = c * G) (hK : K = (1 - P) * H * (1 - P) - c * (1 - P)) :
    H - c = (1 - P * H * G) * (P * H * P + P * H * G * H * P - c * P + K) *
      (1 - G * H * P) := by
  set S := P * H * P + P * H * G * H * P - c * P with hS
  have hSG : S * G = 0 := by
    calc S * G = P * H * (P * G) + P * H * G * H * (P * G) - c * (P * G) := by
          rw [hS]; noncomm_ring
      _ = 0 := by rw [hPG]; noncomm_ring
  have hGS : G * S = 0 := by
    calc G * S = (G * P) * H * P + (G * P) * H * G * H * P - (G * c) * P := by
          rw [hS]; noncomm_ring
      _ = (G * P) * H * P + (G * P) * H * G * H * P - c * (G * P) := by
          rw [hGc]; noncomm_ring
      _ = 0 := by rw [hGP]; noncomm_ring
  have h1 : (S + K) * (1 - G * H * P) = S + K + (1 - P) * H * P := by
    calc (S + K) * (1 - G * H * P) = S + K - (S * G) * H * P - (K * G) * H * P := by
          noncomm_ring
      _ = S + K + (1 - P) * H * P := by rw [hSG, hKG]; noncomm_ring
  have h2 : (1 - P * H * G) * (S + K + (1 - P) * H * P) =
      S + K + (1 - P) * H * P + P * H * (1 - P) - P * H * G * H * P := by
    calc (1 - P * H * G) * (S + K + (1 - P) * H * P) =
        S + K + (1 - P) * H * P - P * H * (G * S) - P * H * (G * K) - P * H * G * H * P +
          P * H * (G * P) * H * P := by noncomm_ring
      _ = _ := by rw [hGS, hGK, hGP]; noncomm_ring
  rw [mul_assoc (1 - P * H * G), h1, h2, hS, hK]
  noncomm_ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Shifted block.** For a matrix $H$, a projector $P$ with $Q = 1 - P$ and a real $z$, the
matrix $Q (H - z) Q + P$: it acts as $H_{++} - z$ on the range of $Q$ and as the identity on the
range of $P$. -/
noncomputable def resolventBlock (H P : Matrix ι ι ℂ) (z : ℝ) : Matrix ι ι ℂ :=
  (1 - P) * (H - (z : ℂ) • 1) * (1 - P) + P

/-- **Resolvent on the high-energy subspace.** For a matrix $H$, a projector $P$ with
$Q = 1 - P$ and a real $z$, the matrix $(z - H_{++})^{-1}$ on the range of $Q$, extended by zero
on the range of $P$. It is the inverse block whenever $H - z$ is positive definite on the range
of $Q$. -/
noncomputable def plusResolvent (H P : Matrix ι ι ℂ) (z : ℝ) : Matrix ι ι ℂ :=
  -((1 - P) * (resolventBlock H P z)⁻¹ * (1 - P))

/-- **Self-energy.** For a matrix $H$, a projector $P$ with $Q = 1 - P$ and a real $z$, the
operator $\Sigma_-(z) = H_{--} + H_{-+} (z - H_{++})^{-1} H_{+-}$ on the range of $P$, written as
$P H P + P H G H P$ with $G$ the resolvent of $H$ on the range of $Q$. -/
noncomputable def selfEnergy (H P : Matrix ι ι ℂ) (z : ℝ) : Matrix ι ι ℂ :=
  P * H * P + P * H * plusResolvent H P z * H * P

omit [DecidableEq ι] in
private lemma qf_conj (B M : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((Bᴴ * M * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) := by
  rw [star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

omit [DecidableEq ι] in
/-- **Quadratic form of a shifted operator.** For matrices $A$, $B$, a real number $z$ and a
vector $x$, $\operatorname{Re}\langle x, (A - zB) x\rangle =
\operatorname{Re}\langle x, A x\rangle - z \operatorname{Re}\langle x, B x\rangle$.

Source: derived here. -/
lemma qf_sub_smul (A B : Matrix ι ι ℂ) (z : ℝ) (x : ι → ℂ) :
    (star x ⬝ᵥ ((A - (z : ℂ) • B) *ᵥ x)).re =
      (star x ⬝ᵥ (A *ᵥ x)).re - z * (star x ⬝ᵥ (B *ᵥ x)).re := by
  simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]

omit [DecidableEq ι] in
/-- **The squared norm as a quadratic form.** For $x : \iota \to \mathbb{C}$, the real part of
$x^* x$ is the squared Euclidean norm of $x$.

Source: derived here. -/
lemma sqn_eq (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

omit [DecidableEq ι] in
/-- **The squared norm is nonnegative.** For $x : \iota \to \mathbb{C}$, the real part of $x^* x$
is nonnegative.

Source: derived here. -/
lemma sqn_nonneg (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  rw [sqn_eq]; positivity

omit [DecidableEq ι] in
private lemma eq_zero_of_sqn (x : ι → ℂ) (h : (star x ⬝ᵥ x).re = 0) : x = 0 := by
  rw [sqn_eq, sq_eq_zero_iff, norm_eq_zero] at h
  simpa using congrArg WithLp.ofLp h

omit [DecidableEq ι] in
private lemma abs_re_dot_le (x y : ι → ℂ) : |(star x ⬝ᵥ y).re| ≤
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact (Complex.abs_re_le_norm _).trans h

private lemma norm_toLp_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

private lemma norm_le_of_mulVec (A : Matrix ι ι ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ι → ℂ, ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤
      b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖) : ‖A‖ ≤ b := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  simpa [Matrix.toLpLin_apply] using h x.ofLp

/-- **Orthogonal projectors have norm at most one.** A Hermitian idempotent complex matrix has
$\ell^2$ operator norm at most $1$.

Source: derived here. -/
lemma norm_proj_le (P : Matrix ι ι ℂ) (hPh : P.IsHermitian) (hPP : P * P = P) :
    ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [Matrix.star_eq_conjTranspose, hPh.eq, hPP] at h
  nlinarith [norm_nonneg P]

/-- **Quadratic form bounded by the operator norm.** For a complex square matrix $M$ with
$\ell^2$ operator norm at most $b$ and every vector $x$,
$|\operatorname{Re}\langle x, M x\rangle| \le b \|x\|^2$. -/
theorem abs_quadForm_le_of_norm_le (M : Matrix ι ι ℂ) {b : ℝ} (hM : ‖M‖ ≤ b) (x : ι → ℂ) :
    |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ b * (star x ⬝ᵥ x).re := by
  rw [sqn_eq]
  calc |(star x ⬝ᵥ (M *ᵥ x)).re|
      ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ *
          ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ ι)‖ := abs_re_dot_le _ _
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ *
          (b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖) := by
        gcongr
        exact (norm_toLp_mulVec_le M x).trans (by gcongr)
    _ = _ := by ring

omit [DecidableEq ι] in
private lemma qf_smul_real (M : Matrix ι ι ℂ) (t : ℝ) (x : ι → ℂ) :
    (star ((t : ℂ) • x) ⬝ᵥ (M *ᵥ ((t : ℂ) • x))).re = t ^ 2 * (star x ⬝ᵥ (M *ᵥ x)).re := by
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp [Complex.conj_ofReal, smul_eq_mul, ← mul_assoc, sq]

omit [DecidableEq ι] in
private lemma sqn_smul_real (t : ℝ) (x : ι → ℂ) :
    (star ((t : ℂ) • x) ⬝ᵥ ((t : ℂ) • x)).re = t ^ 2 * (star x ⬝ᵥ x).re := by
  rw [star_smul, smul_dotProduct, dotProduct_smul]
  simp [Complex.conj_ofReal, smul_eq_mul, ← mul_assoc, sq]

omit [DecidableEq ι] in
private lemma exists_unit_smul (x : ι → ℂ) (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (star ((t : ℂ) • x) ⬝ᵥ ((t : ℂ) • x)).re = 1 := by
  have hpos : 0 < (star x ⬝ᵥ x).re :=
    lt_of_le_of_ne (sqn_nonneg x) (fun h => hx (eq_zero_of_sqn x h.symm))
  refine ⟨1 / Real.sqrt (star x ⬝ᵥ x).re, by positivity, ?_⟩
  rw [sqn_smul_real, div_pow, Real.sq_sqrt hpos.le]
  field_simp

section Core

variable {H P : Matrix ι ι ℂ} {c z : ℝ}

private lemma one_sub_mul_self (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, mul_sub, mul_sub, hPP]; simp

omit [DecidableEq ι] in
private lemma qf_proj (hPh : P.IsHermitian) (hPP : P * P = P) (x : ι → ℂ) :
    star x ⬝ᵥ (P *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  calc star x ⬝ᵥ (P *ᵥ x) = star x ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ x)) := by rw [mulVec_mulVec, hPh.eq, hPP]
    _ = _ := by rw [dotProduct_mulVec, star_mulVec]

private lemma qf_resolventBlock (hPh : P.IsHermitian) (hPP : P * P = P) (x : ι → ℂ) :
    (star x ⬝ᵥ (resolventBlock H P z *ᵥ x)).re =
      (star ((1 - P) *ᵥ x) ⬝ᵥ (H *ᵥ ((1 - P) *ᵥ x))).re -
        z * (star ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x)).re +
      (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re := by
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hPh.eq]
  have hA : resolventBlock H P z = (1 - P)ᴴ * (H - (z : ℂ) • 1) * (1 - P) + P := by
    rw [hQ, resolventBlock]
  rw [hA, add_mulVec, dotProduct_add, Complex.add_re, qf_proj hPh hPP, qf_conj,
    qf_sub_smul, one_mulVec]


private lemma proj_mulVec_compl (hPP : P * P = P) (x : ι → ℂ) : P *ᵥ ((1 - P) *ᵥ x) = 0 := by
  rw [mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec]

private lemma resolventBlock_isUnit_det (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c) :
    IsUnit (resolventBlock H P z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : resolventBlock H P z *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hq := qf_resolventBlock (z := z) (H := H) hPh hPP (x - y)
  rw [h0, dotProduct_zero, Complex.zero_re] at hq
  have hg := hgap _ (proj_mulVec_compl hPP (x - y))
  have h1 := sqn_nonneg ((1 - P) *ᵥ (x - y))
  have h2 := sqn_nonneg (P *ᵥ (x - y))
  have h3 := mul_nonneg (sub_pos.2 hz).le h1
  have hPv : P *ᵥ (x - y) = 0 := eq_zero_of_sqn _ (by linarith)
  have hm : (c - z) * (star ((1 - P) *ᵥ (x - y)) ⬝ᵥ ((1 - P) *ᵥ (x - y))).re = 0 := by linarith
  have hQv : (1 - P) *ᵥ (x - y) = 0 :=
    eq_zero_of_sqn _ ((mul_eq_zero.1 hm).resolve_left (sub_pos.2 hz).ne')
  rw [sub_mulVec, one_mulVec, hPv, sub_zero] at hQv
  exact sub_eq_zero.1 hQv

/-- Algebraic facts about the shifted block and the resolvent, packaged. -/
private lemma resolvent_facts (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c) :
    plusResolvent H P z = P - (resolventBlock H P z)⁻¹ ∧
    P * plusResolvent H P z = 0 ∧ plusResolvent H P z * P = 0 ∧
    (1 - P) * (H - (z : ℂ) • 1) * (1 - P) * plusResolvent H P z = P - 1 ∧
    plusResolvent H P z * ((1 - P) * (H - (z : ℂ) • 1) * (1 - P)) = P - 1 := by
  have hdet := resolventBlock_isUnit_det hPh hPP hgap hz
  set A := resolventBlock H P z with hAdef
  have hAAi : A * A⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hAiA : A⁻¹ * A = 1 := nonsing_inv_mul _ hdet
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have hAP : A * P = P := by
    rw [hAdef, resolventBlock, add_mul, mul_assoc _ (1 - P), hQP, mul_zero, zero_add, hPP]
  have hPA : P * A = P := by
    rw [hAdef, resolventBlock, mul_add, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul,
      zero_add, hPP]
  have hAiP : A⁻¹ * P = P := by
    calc A⁻¹ * P = A⁻¹ * (A * P) := by rw [hAP]
      _ = P := by rw [← mul_assoc, hAiA, one_mul]
  have hPAi : P * A⁻¹ = P := by
    calc P * A⁻¹ = (P * A) * A⁻¹ := by rw [hPA]
      _ = P := by rw [mul_assoc, hAAi, mul_one]
  have hG : plusResolvent H P z = P - A⁻¹ := by
    rw [plusResolvent, ← hAdef]
    calc -((1 - P) * A⁻¹ * (1 - P)) = -(A⁻¹ - P * A⁻¹ - A⁻¹ * P + P * (A⁻¹ * P)) := by
          noncomm_ring
      _ = P - A⁻¹ := by rw [hAiP, hPAi, hPP]; abel
  have hK : (1 - P) * (H - (z : ℂ) • 1) * (1 - P) = A - P := by
    rw [hAdef, resolventBlock]; abel
  refine ⟨hG, ?_, ?_, ?_, ?_⟩
  · rw [hG, mul_sub, hPP, hPAi, sub_self]
  · rw [hG, sub_mul, hPP, hAiP, sub_self]
  · rw [hG, hK]
    calc (A - P) * (P - A⁻¹) = A * P - A * A⁻¹ - P * P + P * A⁻¹ := by noncomm_ring
      _ = P - 1 := by rw [hAP, hAAi, hPP, hPAi]; abel
  · rw [hG, hK]
    calc (P - A⁻¹) * (A - P) = P * A - P * P - A⁻¹ * A + A⁻¹ * P := by noncomm_ring
      _ = P - 1 := by rw [hPA, hAiA, hPP, hAiP]; abel

/-- **The resolvent inverts $z - H_{++}$ on the high-energy subspace.** Let $P$ be an orthogonal
projector, $Q = 1 - P$, $H \ge c$ on the range of $Q$ and $z < c$. The resolvent
$G = (z - H_{++})^{-1}$ satisfies $P G = G P = 0$ and $Q (z - H) Q G = G Q (z - H) Q = Q$. -/
theorem plusResolvent_spec (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c) :
    P * plusResolvent H P z = 0 ∧ plusResolvent H P z * P = 0 ∧
    (1 - P) * ((z : ℂ) • 1 - H) * (1 - P) * plusResolvent H P z = 1 - P ∧
    plusResolvent H P z * ((1 - P) * ((z : ℂ) • 1 - H) * (1 - P)) = 1 - P := by
  obtain ⟨-, hPG, hGP, hKG, hGK⟩ := resolvent_facts hPh hPP hgap hz
  have hneg : (1 - P) * ((z : ℂ) • 1 - H) * (1 - P) =
      -((1 - P) * (H - (z : ℂ) • 1) * (1 - P)) := by noncomm_ring
  refine ⟨hPG, hGP, ?_, ?_⟩
  · rw [hneg, neg_mul, hKG, neg_sub]
  · rw [hneg, mul_neg, hGK, neg_sub]

/-- **The resolvent is Hermitian.** For a Hermitian $H$, an orthogonal projector $P$ with
$H \ge c$ on the range of $1 - P$, and $z < c$, the resolvent $(z - H_{++})^{-1}$ is Hermitian. -/
theorem plusResolvent_isHermitian (hH : H.IsHermitian) (hPh : P.IsHermitian)
    (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c) :
    (plusResolvent H P z).IsHermitian := by
  have hA : (resolventBlock H P z).IsHermitian := by
    simp [IsHermitian, resolventBlock, conjTranspose_mul, hPh.eq, hH.eq, mul_assoc]
  rw [(resolvent_facts hPh hPP hgap hz).1]
  exact hPh.sub hA.inv


/-- **Schur-complement identity.** Let $H$ be Hermitian, $P$ an orthogonal projector,
$Q = 1 - P$, $H \ge c$ on the range of $Q$ and $z < c$. For every vector $x$, with
$G = (z - H_{++})^{-1}$ and $d = Q x - G H P x$ (a vector in the range of $Q$),
$$\langle x, (H - z) x\rangle = \langle P x, (\Sigma_-(z) - z) P x\rangle
  + \langle d, (H - z) d\rangle,$$
real parts taken throughout. -/
theorem selfEnergy_schur_quadForm (hH : H.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c)
    (x : ι → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).re - z * (star x ⬝ᵥ x).re =
      ((star (P *ᵥ x) ⬝ᵥ (selfEnergy H P z *ᵥ (P *ᵥ x))).re -
          z * (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re) +
        ((star ((1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x))) ⬝ᵥ
            (H *ᵥ ((1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x))))).re -
          z * (star ((1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x))) ⬝ᵥ
            ((1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x)))).re) := by
  obtain ⟨-, hPG, hGP, hKG, hGK⟩ := resolvent_facts hPh hPP hgap hz
  have hGh := plusResolvent_isHermitian hH hPh hPP hgap hz
  set G := plusResolvent H P z
  set c : Matrix ι ι ℂ := (z : ℂ) • 1 with hc
  have hGc : G * c = c * G := by simp [hc]
  have hPc : P * c = c * P := by simp [hc]
  have hKexp : (1 - P) * (H - c) * (1 - P) = (1 - P) * H * (1 - P) - c * (1 - P) := by
    calc (1 - P) * (H - c) * (1 - P) = (1 - P) * H * (1 - P) - ((1 - P) * c) * (1 - P) := by
          noncomm_ring
      _ = _ := by
          have : (1 - P) * c = c * (1 - P) := by simp [hc]
          rw [this, mul_assoc c (1 - P) (1 - P), one_sub_mul_self hPP]
  have hfac := schur_factor P H _ G c hPG hGP hKG hGK hGc hKexp
  have hF : (1 - G * H * P)ᴴ = 1 - P * H * G := by
    simp [conjTranspose_mul, hGh.eq, hH.eq, hPh.eq, mul_assoc]
  have hS : P * H * P + P * H * G * H * P - c * P = Pᴴ * (H + H * G * H - c) * P := by
    rw [hPh.eq, mul_sub, sub_mul, mul_assoc P c P, ← mul_assoc P c P, hPc, mul_assoc c P P, hPP]
    noncomm_ring
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hPh.eq]
  have hSE : selfEnergy H P z = Pᴴ * (H + H * G * H) * P := by
    rw [selfEnergy, hPh.eq]; noncomm_ring
  have hPF : P *ᵥ ((1 - G * H * P) *ᵥ x) = P *ᵥ x := by
    rw [mulVec_mulVec, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hPG, zero_mul, zero_mul,
      sub_zero]
  have hQF : (1 - P) *ᵥ ((1 - G * H * P) *ᵥ x) = (1 - P) *ᵥ x - G *ᵥ (H *ᵥ (P *ᵥ x)) := by
    have : (1 - P) * (1 - G * H * P) = (1 - P) - G * H * P := by
      calc (1 - P) * (1 - G * H * P) = (1 - P) - G * H * P + (P * G) * H * P := by noncomm_ring
        _ = _ := by rw [hPG]; noncomm_ring
    rw [mulVec_mulVec, this, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  have e1 : (star x ⬝ᵥ ((H - c) *ᵥ x)).re = (star x ⬝ᵥ (H *ᵥ x)).re - z * (star x ⬝ᵥ x).re := by
    rw [hc, qf_sub_smul, one_mulVec]
  have hPPx : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [mulVec_mulVec, hPP]
  have hK2 : (1 - P) * (H - c) * (1 - P) = (1 - P)ᴴ * (H - c) * (1 - P) := by rw [hQ]
  rw [← e1, hfac, ← hF, qf_conj, add_mulVec, dotProduct_add, Complex.add_re, hS, hK2,
    qf_conj, qf_conj, hPF, hQF, hSE, qf_conj, hPPx, hc, qf_sub_smul, qf_sub_smul,
    one_mulVec, one_mulVec]


private lemma proj_mulVec_schurVec (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c)
    (x : ι → ℂ) :
    P *ᵥ ((1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x))) = 0 := by
  rw [mulVec_sub, proj_mulVec_compl hPP, mulVec_mulVec, (resolvent_facts hPh hPP hgap hz).2.1,
    zero_mulVec, sub_zero]

/-- **Lower bound from the self-energy.** Let $H$ be Hermitian, $P$ an orthogonal projector,
$H \ge c$ on the range of $1 - P$ and $z < c$. If $\Sigma_-(z) \ge z$ on the range of $P$, then
$H \ge z$: $\operatorname{Re}\langle x, H x\rangle \ge z \|x\|^2$ for every $x$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, proof of Theorem 3), SIAM J. Comput. 35 (2006). -/
theorem quadForm_ge_of_selfEnergy (hH : H.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c)
    (hS : ∀ y, P *ᵥ y = y →
      z * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (selfEnergy H P z *ᵥ y)).re)
    (x : ι → ℂ) : z * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
  have hid := selfEnergy_schur_quadForm hH hPh hPP hgap hz x
  set d := (1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x))
  have hd := hgap d (proj_mulVec_schurVec hPh hPP hgap hz x)
  have h1 := hS (P *ᵥ x) (by rw [mulVec_mulVec, hPP])
  have h2 := mul_nonneg (sub_pos.2 hz).le (sqn_nonneg d)
  nlinarith

/-- **Upper bound from the self-energy.** Let $H$ be Hermitian, $P$ an orthogonal projector,
$H \ge c$ on the range of $1 - P$ and $z < c$. If $y$ lies in the range of $P$ and
$\operatorname{Re}\langle y, \Sigma_-(z) y\rangle \le z \|y\|^2$, then the vector
$x = y + (z - H_{++})^{-1} H y$ satisfies $P x = y$ and
$\operatorname{Re}\langle x, H x\rangle \le z \|x\|^2$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, proof of Theorem 3), SIAM J. Comput. 35 (2006). -/
theorem exists_quadForm_le_of_selfEnergy (hH : H.IsHermitian) (hPh : P.IsHermitian)
    (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c)
    (y : ι → ℂ) (hy : P *ᵥ y = y)
    (hS : (star y ⬝ᵥ (selfEnergy H P z *ᵥ y)).re ≤ z * (star y ⬝ᵥ y).re) :
    ∃ x, P *ᵥ x = y ∧ (star x ⬝ᵥ (H *ᵥ x)).re ≤ z * (star x ⬝ᵥ x).re := by
  obtain ⟨-, hPG, -, -, -⟩ := resolvent_facts hPh hPP hgap hz
  set x := y + plusResolvent H P z *ᵥ (H *ᵥ y) with hx
  have hPx : P *ᵥ x = y := by
    rw [hx, mulVec_add, hy, mulVec_mulVec, hPG, zero_mulVec, add_zero]
  refine ⟨x, hPx, ?_⟩
  have hid := selfEnergy_schur_quadForm hH hPh hPP hgap hz x
  have hd : (1 - P) *ᵥ x - plusResolvent H P z *ᵥ (H *ᵥ (P *ᵥ x)) = 0 := by
    have hQG : (1 - P) * plusResolvent H P z = plusResolvent H P z := by
      rw [sub_mul, one_mul, hPG, sub_zero]
    rw [hPx, hx, mulVec_add, mulVec_mulVec (H *ᵥ y), hQG, sub_mulVec, one_mulVec, hy]
    abel
  rw [hd, hPx] at hid
  simp only [mulVec_zero, dotProduct_zero, star_zero, Complex.zero_re, mul_zero,
    sub_zero, add_zero] at hid
  linarith


/-- **Resolvent bound.** Let $P$ be an orthogonal projector, $H \ge c$ on the range of
$1 - P$ and $z < c$. Then $\|(z - H_{++})^{-1}\| \le 1/(c - z)$. -/
theorem norm_plusResolvent_le (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c) :
    ‖plusResolvent H P z‖ ≤ 1 / (c - z) := by
  obtain ⟨-, hPG, -, hKG, -⟩ := resolvent_facts hPh hPP hgap hz
  have hcz : 0 < c - z := sub_pos.2 hz
  refine norm_le_of_mulVec _ (by positivity) fun x => ?_
  set w := plusResolvent H P z *ᵥ x with hw
  have hPw : P *ᵥ w = 0 := by rw [hw, mulVec_mulVec, hPG, zero_mulVec]
  have hQw : (1 - P) *ᵥ w = w := by rw [sub_mulVec, one_mulVec, hPw, sub_zero]
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hPh.eq]
  have hK2 : (1 - P) * (H - (z : ℂ) • 1) * (1 - P) =
      (1 - P)ᴴ * (H - (z : ℂ) • 1) * (1 - P) := by rw [hQ]
  have hKw : ((1 - P) * (H - (z : ℂ) • 1) * (1 - P)) *ᵥ w = P *ᵥ x - x := by
    rw [hw, mulVec_mulVec, hKG, sub_mulVec, one_mulVec]
  have hwPx : star w ⬝ᵥ (P *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← hPh.eq, ← star_mulVec, hPw, star_zero, zero_dotProduct]
  have e : (star w ⬝ᵥ (H *ᵥ w)).re - z * (star w ⬝ᵥ w).re = -(star w ⬝ᵥ x).re := by
    have := congrArg (fun t => (star w ⬝ᵥ t).re) hKw
    rw [hK2, qf_conj, hQw, qf_sub_smul, one_mulVec, dotProduct_sub, hwPx] at this
    simpa using this
  have hg := hgap w hPw
  have hab := abs_re_dot_le w x
  have hn := sqn_eq w
  set a := ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖
  set b := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have key : (c - z) * a ^ 2 ≤ a * b := by
    have := neg_abs_le (star w ⬝ᵥ x).re
    nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcz]
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  · nlinarith

/-- **Characterization of the resolvent.** Let $P$ be an orthogonal projector, $Q = 1 - P$,
$H \ge c$ on the range of $Q$ and $z < c$. A matrix $X$ with $P X = 0$ and
$Q (H - z) Q X = P - 1$ is the resolvent $(z - H_{++})^{-1}$. -/
theorem plusResolvent_eq_of (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re) (hz : z < c)
    (X : Matrix ι ι ℂ) (hPX : P * X = 0)
    (hKX : (1 - P) * (H - (z : ℂ) • 1) * (1 - P) * X = P - 1) :
    plusResolvent H P z = X := by
  obtain ⟨-, -, hGP, -, hGK⟩ := resolvent_facts hPh hPP hgap hz
  calc plusResolvent H P z = -(plusResolvent H P z * (P - 1)) := by
        rw [mul_sub, hGP, mul_one]; abel
    _ = -(plusResolvent H P z * ((1 - P) * (H - (z : ℂ) • 1) * (1 - P) * X)) := by rw [hKX]
    _ = -((plusResolvent H P z * ((1 - P) * (H - (z : ℂ) • 1) * (1 - P))) * X) := by
        simp only [mul_assoc]
    _ = X := by rw [hGK, sub_mul, hPX, one_mul]; abel

end Core

section Perturbation

variable {H₀ V P : Matrix ι ι ℂ}

/-- **Gap under a bounded perturbation.** If $H_0 \ge \Delta$ on the kernel of $P$ and
$\|V\| \le v$, then $H_0 + V \ge \Delta - v$ on the kernel of $P$. -/
theorem quadForm_gap_add {Δ v : ℝ}
    (hgap : ∀ w, P *ᵥ w = 0 → Δ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re)
    (hVn : ‖V‖ ≤ v) (w : ι → ℂ) (hw : P *ᵥ w = 0) :
    (Δ - v) * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re := by
  have h1 := hgap w hw
  have h2 := neg_abs_le (star w ⬝ᵥ (V *ᵥ w)).re
  have h3 := abs_quadForm_le_of_norm_le V hVn w
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  nlinarith

/-- **Resolvent bound for a perturbed Hamiltonian.** If $H_0 \ge \Delta$ on the kernel of the
orthogonal projector $P$, $\|V\| \le v$ and $z < \Delta - v$, then
$\|(z - (H_0 + V)_{++})^{-1}\| \le 1/(\Delta - v - z)$. -/
theorem norm_plusResolvent_add_le (hPh : P.IsHermitian) (hPP : P * P = P) {Δ v z : ℝ}
    (hgap : ∀ w, P *ᵥ w = 0 → Δ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re)
    (hVn : ‖V‖ ≤ v) (hz : z < Δ - v) :
    ‖plusResolvent (H₀ + V) P z‖ ≤ 1 / (Δ - v - z) :=
  norm_plusResolvent_le hPh hPP (quadForm_gap_add hgap hVn) hz

/-- **Resolvent identity.** Let $P$ be an orthogonal projector, $H_0 \ge c_0$ and
$H_0 + V \ge c_1$ on the range of $1 - P$, and $z < c_0$, $z < c_1$. With
$G = (z - H_{0,++})^{-1}$ and $G_V = (z - (H_0 + V)_{++})^{-1}$, $G_V = G + G V G_V$. -/
theorem plusResolvent_add (hPh : P.IsHermitian) (hPP : P * P = P) {c₀ c₁ z : ℝ}
    (hgap₀ : ∀ w, P *ᵥ w = 0 → c₀ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re)
    (hgap₁ : ∀ w, P *ᵥ w = 0 → c₁ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re)
    (hz₀ : z < c₀) (hz₁ : z < c₁) :
    plusResolvent (H₀ + V) P z =
      plusResolvent H₀ P z + plusResolvent H₀ P z * V * plusResolvent (H₀ + V) P z := by
  obtain ⟨-, -, hG₀P, -, hG₀K⟩ := resolvent_facts hPh hPP hgap₀ hz₀
  obtain ⟨-, hPG₁, -, hKG₁, -⟩ := resolvent_facts hPh hPP hgap₁ hz₁
  set G₀ := plusResolvent H₀ P z
  set G₁ := plusResolvent (H₀ + V) P z
  have hK : (1 - P) * (H₀ + V - (z : ℂ) • 1) * (1 - P) =
      (1 - P) * (H₀ - (z : ℂ) • 1) * (1 - P) + (1 - P) * V * (1 - P) := by noncomm_ring
  have key : G₀ * ((1 - P) * (H₀ + V - (z : ℂ) • 1) * (1 - P) * G₁) =
      (G₀ * ((1 - P) * (H₀ - (z : ℂ) • 1) * (1 - P))) * G₁ +
        (G₀ * (1 - P)) * V * ((1 - P) * G₁) := by
    rw [hK]; noncomm_ring
  have hG₀Q : G₀ * (1 - P) = G₀ := by rw [mul_sub, mul_one, hG₀P, sub_zero]
  have hQG₁ : (1 - P) * G₁ = G₁ := by rw [sub_mul, one_mul, hPG₁, sub_zero]
  rw [hKG₁, hG₀K, hG₀Q, hQG₁, mul_sub, hG₀P, sub_mul, hPG₁, mul_one, one_mul] at key
  rw [← sub_eq_zero] at key ⊢
  rw [← key]
  abel

/-- **Self-energy of a perturbed Hamiltonian.** If $H_0$ is Hermitian and vanishes on the range
of the orthogonal projector $P$, the self-energy of $H_0 + V$ is
$V_{--} + V_{-+} (z - H_{++})^{-1} V_{+-}$ with $H = H_0 + V$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, definition of the self-energy), SIAM J. Comput. 35 (2006). -/
theorem selfEnergy_add_eq (hH₀ : H₀.IsHermitian) (hPh : P.IsHermitian) (hH₀P : H₀ * P = 0)
    (z : ℝ) :
    selfEnergy (H₀ + V) P z = P * V * P + P * V * plusResolvent (H₀ + V) P z * V * P := by
  have hPH₀ : P * H₀ = 0 := by
    have := congrArg conjTranspose hH₀P
    rwa [conjTranspose_mul, hH₀.eq, hPh.eq, conjTranspose_zero] at this
  set G := plusResolvent (H₀ + V) P z
  calc selfEnergy (H₀ + V) P z =
      (P * H₀) * P + P * V * P + (P * H₀) * G * (H₀ + V) * P + P * V * G * (H₀ * P) +
        P * V * G * V * P := by rw [selfEnergy]; noncomm_ring
    _ = _ := by rw [hPH₀, hH₀P]; noncomm_ring


/-- **Third-order expansion of the self-energy.** Let $H_0$ be Hermitian, vanish on the range
of the orthogonal projector $P$ and satisfy $H_0 \ge \Delta$ on the kernel of $P$; let
$\|V\| \le v$ and $z < \Delta - v$. With $G = (z - H_{0,++})^{-1}$,
$$\Sigma_-(z) = V_{--} + V_{-+} G V_{+-} + V_{-+} G V_{++} G V_{+-} + R, \qquad
  \|R\| \le \frac{v^4}{(\Delta - z)^2 (\Delta - v - z)}.$$

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, series expansion of the self-energy), SIAM J. Comput. 35 (2006). -/
theorem selfEnergy_third_order (hH₀ : H₀.IsHermitian) (hH₀P : H₀ * P = 0)
    (hPh : P.IsHermitian) (hPP : P * P = P) {Δ v z : ℝ}
    (hgap : ∀ w, P *ᵥ w = 0 → Δ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re)
    (hVn : ‖V‖ ≤ v) (hz : z < Δ - v) :
    ‖selfEnergy (H₀ + V) P z -
        (P * V * P + P * V * plusResolvent H₀ P z * V * P +
          P * V * plusResolvent H₀ P z * V * plusResolvent H₀ P z * V * P)‖ ≤
      v ^ 4 / ((Δ - z) ^ 2 * (Δ - v - z)) := by
  have hv : 0 ≤ v := (norm_nonneg V).trans hVn
  have hz₀ : z < Δ := by linarith
  have hgap₁ := quadForm_gap_add hgap hVn
  have hres := plusResolvent_add (V := V) hPh hPP hgap hgap₁ hz₀ hz
  have hG₀ := norm_plusResolvent_le hPh hPP hgap hz₀
  have hG₁ := norm_plusResolvent_le hPh hPP hgap₁ hz
  have hP := norm_proj_le P hPh hPP
  set G₀ := plusResolvent H₀ P z
  set G₁ := plusResolvent (H₀ + V) P z
  have h2 : G₁ = G₀ + G₀ * V * G₀ + G₀ * V * G₀ * V * G₁ := by
    calc G₁ = G₀ + G₀ * V * G₁ := hres
      _ = G₀ + G₀ * V * (G₀ + G₀ * V * G₁) := congrArg (fun t => G₀ + G₀ * V * t) hres
      _ = _ := by noncomm_ring
  have hR : selfEnergy (H₀ + V) P z -
      (P * V * P + P * V * G₀ * V * P + P * V * G₀ * V * G₀ * V * P) =
      P * V * G₀ * V * G₀ * V * G₁ * V * P := by
    have hmid : P * V * G₁ * V * P = P * V * G₀ * V * P + P * V * G₀ * V * G₀ * V * P +
        P * V * G₀ * V * G₀ * V * G₁ * V * P := by
      conv_lhs => rw [h2]
      noncomm_ring
    rw [selfEnergy_add_eq hH₀ hPh hH₀P, hmid]
    abel
  rw [hR]
  have hd₀ : 0 < Δ - z := by linarith
  have hd₁ : 0 < Δ - v - z := by linarith
  calc ‖P * V * G₀ * V * G₀ * V * G₁ * V * P‖
      ≤ 1 * v * (1 / (Δ - z)) * v * (1 / (Δ - z)) * v * (1 / (Δ - v - z)) * v * 1 :=
        norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
          (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
            hP hVn) hG₀) hVn) hG₀) hVn) hG₁) hVn) hP
    _ = v ^ 4 / ((Δ - z) ^ 2 * (Δ - v - z)) := by
        field_simp

end Perturbation

section GroundEnergy

variable {H P Heff : Matrix ι ι ℂ} {c : ℝ}

/-- **Perturbation theorem, lower half.** Let $H$ be Hermitian, $P$ an orthogonal projector and
$H \ge c$ on the kernel of $P$. Suppose $H_{\mathrm{eff}} \ge \lambda$ on the range of $P$,
$\lambda - \varepsilon < c$, and
$\Sigma_-(\lambda - \varepsilon) \ge H_{\mathrm{eff}} - \varepsilon$ on the range of $P$. Then
$H \ge \lambda - \varepsilon$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, Theorem 3), SIAM J. Comput. 35 (2006). -/
theorem perturbation_lower_bound (hH : H.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re)
    {lam ε : ℝ} (hlt : lam - ε < c)
    (hHeff : ∀ y, P *ᵥ y = y → lam * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (Heff *ᵥ y)).re)
    (hclose : ∀ y, P *ᵥ y = y →
      (star y ⬝ᵥ (Heff *ᵥ y)).re - ε * (star y ⬝ᵥ y).re ≤
        (star y ⬝ᵥ (selfEnergy H P (lam - ε) *ᵥ y)).re)
    (x : ι → ℂ) : (lam - ε) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
  refine quadForm_ge_of_selfEnergy hH hPh hPP hgap hlt (fun y hy => ?_) x
  have h1 := hHeff y hy
  have h2 := hclose y hy
  nlinarith

/-- **Perturbation theorem, upper half.** Let $H$ be Hermitian, $P$ an orthogonal projector and
$H \ge c$ on the kernel of $P$. Suppose $y \ne 0$ lies in the range of $P$,
$\operatorname{Re}\langle y, H_{\mathrm{eff}} y\rangle \le \lambda \|y\|^2$,
$\lambda + \varepsilon < c$, and
$\operatorname{Re}\langle y, \Sigma_-(\lambda + \varepsilon) y\rangle \le
\operatorname{Re}\langle y, H_{\mathrm{eff}} y\rangle + \varepsilon \|y\|^2$. Then some
$x \ne 0$ with $P x = y$ has
$\operatorname{Re}\langle x, H x\rangle \le (\lambda + \varepsilon) \|x\|^2$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, Theorem 3), SIAM J. Comput. 35 (2006). -/
theorem perturbation_upper_bound (hH : H.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hgap : ∀ w, P *ᵥ w = 0 → c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re)
    {lam ε : ℝ} (hlt : lam + ε < c) (y : ι → ℂ) (hy : P *ᵥ y = y) (hy0 : y ≠ 0)
    (hHeff : (star y ⬝ᵥ (Heff *ᵥ y)).re ≤ lam * (star y ⬝ᵥ y).re)
    (hclose : (star y ⬝ᵥ (selfEnergy H P (lam + ε) *ᵥ y)).re ≤
      (star y ⬝ᵥ (Heff *ᵥ y)).re + ε * (star y ⬝ᵥ y).re) :
    ∃ x, x ≠ 0 ∧ P *ᵥ x = y ∧ (star x ⬝ᵥ (H *ᵥ x)).re ≤ (lam + ε) * (star x ⬝ᵥ x).re := by
  obtain ⟨x, hPx, hx⟩ := exists_quadForm_le_of_selfEnergy hH hPh hPP hgap hlt y hy
    (by nlinarith)
  refine ⟨x, ?_, hPx, hx⟩
  rintro rfl
  exact hy0 (by rw [← hPx, mulVec_zero])

/-- **Perturbation theorem for the ground energy.** Let $H_0$ and $V$ be Hermitian, $P$ an
orthogonal projector, $H_0 \ge \Delta$ on the kernel of $P$ and $\|V\| \le v$. Let
$\lambda_H$ be the ground energy of $H = H_0 + V$ and $\lambda$ the ground energy of
$H_{\mathrm{eff}}$ on the range of $P$, both as minima of $\operatorname{Re}\langle x, M x\rangle$
over unit vectors. If $0 \le \varepsilon$, $\lambda + \varepsilon < \Delta - v$ and
$\|P (\Sigma_-(z) - H_{\mathrm{eff}}) P\| \le \varepsilon$ for all
$z \in [\lambda - \varepsilon, \lambda + \varepsilon]$, then
$|\lambda_H - \lambda| \le \varepsilon$.

Here $H_0$ need not vanish on the range of $P$; when it does, $\Sigma_-$ is the self-energy
$V_{--} + V_{-+} (z - H_{++})^{-1} V_{+-}$ of the source, and the source's hypotheses
$\|V\| \le \Delta / 2$ and $\lambda + \varepsilon < \Delta / 2$ imply the ones here.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(Section 4, Theorem 3), SIAM J. Comput. 35 (2006). -/
theorem perturbation_abs_groundEnergy_sub_le {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (hV : V.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P) {Δ v : ℝ}
    (hgap : ∀ w, P *ᵥ w = 0 → Δ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re)
    (hVn : ‖V‖ ≤ v) {lamH lamEff ε : ℝ} (hε : 0 ≤ ε) (hlt : lamEff + ε < Δ - v)
    (hHmin : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ ((H₀ + V) *ᵥ x)).re = r} lamH)
    (hEmin : IsLeast {r | ∃ y : ι → ℂ, P *ᵥ y = y ∧ (star y ⬝ᵥ y).re = 1 ∧
      (star y ⬝ᵥ (Heff *ᵥ y)).re = r} lamEff)
    (hclose : ∀ z ∈ Set.Icc (lamEff - ε) (lamEff + ε),
      ‖P * (selfEnergy (H₀ + V) P z - Heff) * P‖ ≤ ε) :
    |lamH - lamEff| ≤ ε := by
  have hH : (H₀ + V).IsHermitian := hH₀.add hV
  have hgap₁ := quadForm_gap_add hgap hVn
  -- closeness of quadratic forms on the low-energy subspace
  have hq : ∀ z ∈ Set.Icc (lamEff - ε) (lamEff + ε), ∀ y, P *ᵥ y = y →
      |(star y ⬝ᵥ (selfEnergy (H₀ + V) P z *ᵥ y)).re - (star y ⬝ᵥ (Heff *ᵥ y)).re| ≤
        ε * (star y ⬝ᵥ y).re := by
    intro z hz y hy
    have h := abs_quadForm_le_of_norm_le _ (hclose z hz) y
    have hPy : (P * (selfEnergy (H₀ + V) P z - Heff) * P) *ᵥ y =
        P *ᵥ ((selfEnergy (H₀ + V) P z - Heff) *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hy]
    rw [hPy, dotProduct_mulVec, ← hPh.eq, ← star_mulVec, hPh.eq, hy, sub_mulVec,
      dotProduct_sub, Complex.sub_re] at h
    exact h
  -- the effective Hamiltonian is bounded below by its ground energy on the subspace
  have hEff : ∀ y, P *ᵥ y = y → lamEff * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (Heff *ᵥ y)).re := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    obtain ⟨t, ht, ht1⟩ := exists_unit_smul y hy0
    have hmem := hEmin.2 ⟨(t : ℂ) • y, by rw [mulVec_smul, hy], ht1, rfl⟩
    rw [qf_smul_real] at hmem
    rw [sqn_smul_real] at ht1
    calc lamEff * (star y ⬝ᵥ y).re
        ≤ t ^ 2 * (star y ⬝ᵥ (Heff *ᵥ y)).re * (star y ⬝ᵥ y).re :=
          mul_le_mul_of_nonneg_right hmem (sqn_nonneg y)
      _ = (star y ⬝ᵥ (Heff *ᵥ y)).re * (t ^ 2 * (star y ⬝ᵥ y).re) := by ring
      _ = _ := by rw [ht1, mul_one]
  have hlow : lamEff - ε < Δ - v := by linarith
  have hmemL : lamEff - ε ∈ Set.Icc (lamEff - ε) (lamEff + ε) := ⟨le_rfl, by linarith⟩
  have hmemU : lamEff + ε ∈ Set.Icc (lamEff - ε) (lamEff + ε) := ⟨by linarith, le_rfl⟩
  rw [abs_le]
  constructor
  · -- lower bound on the ground energy of the full Hamiltonian
    obtain ⟨x, hx1, hxr⟩ := hHmin.1
    have := perturbation_lower_bound hH hPh hPP hgap₁ hlow hEff
      (fun y hy => by have := hq _ hmemL y hy; rw [abs_le] at this; linarith) x
    rw [hx1, hxr] at this
    linarith
  · -- upper bound
    obtain ⟨y, hy, hy1, hyr⟩ := hEmin.1
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
    obtain ⟨x, hx0, -, hx⟩ := perturbation_upper_bound hH hPh hPP hgap₁ hlt y hy hy0
      (by rw [hy1, hyr, mul_one])
      (by have := hq _ hmemU y hy; rw [abs_le] at this; linarith)
    obtain ⟨t, ht, ht1⟩ := exists_unit_smul x hx0
    have hmem := hHmin.2 ⟨(t : ℂ) • x, ht1, rfl⟩
    rw [qf_smul_real] at hmem
    rw [sqn_smul_real] at ht1
    have : lamH ≤ lamEff + ε :=
      calc lamH ≤ t ^ 2 * (star x ⬝ᵥ ((H₀ + V) *ᵥ x)).re := hmem
        _ ≤ t ^ 2 * ((lamEff + ε) * (star x ⬝ᵥ x).re) :=
            mul_le_mul_of_nonneg_left hx (sq_nonneg t)
        _ = (lamEff + ε) * (t ^ 2 * (star x ⬝ᵥ x).re) := by ring
        _ = lamEff + ε := by rw [ht1, mul_one]
    linarith

end GroundEnergy

end Cslib.Complexity.Classes.QMA
