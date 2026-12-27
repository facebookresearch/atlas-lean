/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of Hermitian and skew-Hermitian splitting

For the splitting $A=H+S$, one HSS iteration first solves with $\alpha I+H$ and then with
$\alpha I+S$. Cycling the factors in the error matrix separates the unitary Cayley transform
of $S$ from the Hermitian factor. Its operator norm is a maximum over the eigenvalues of $H$.
The geometric mean of the extremal eigenvalues minimizes this **bound** on the spectral radius.
-/

public section

namespace Matrix

open Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **HSS error iteration matrix.** For a split $A=H+S$ and shift $a$, the error propagator
is $(aI+S)^{-1}(aI-H)(aI+H)^{-1}(aI-S)$ when the two shifted factors are invertible.

Source: X. Yang, *The WR-HSS iteration method for a system of linear differential equations
and its applications to the unsteady discrete elliptic problem*, J. Comput. Appl. Math. 315
(2017), 208–227, [DOI](https://doi.org/10.1016/j.cam.2016.11.008),
[arXiv:1511.01226v1](https://arxiv.org/pdf/1511.01226v1), §2.2, (2.3)–(2.4), pp. 4–5,
attributing the splitting iteration to Bai, Golub and Ng. -/
@[expose] noncomputable def hssIterationMatrix (H S : Matrix ι ι ℂ) (a : ℝ) : Matrix ι ι ℂ :=
  let D := (a : ℂ) • (1 : Matrix ι ι ℂ)
  (D + S)⁻¹ * (D - H) * (D + H)⁻¹ * (D - S)

/-- **HSS spectral upper bound.** For a Hermitian matrix with eigenvalues $\lambda_i$ and
shift $a>0$, the bound is $\max_i |a-\lambda_i|/(a+\lambda_i)$ for positive eigenvalues.

Source: X. Yang, *The WR-HSS iteration method for a system of linear differential equations
and its applications to the unsteady discrete elliptic problem*, J. Comput. Appl. Math. 315
(2017), 208–227, [DOI](https://doi.org/10.1016/j.cam.2016.11.008),
[arXiv:1511.01226v1](https://arxiv.org/pdf/1511.01226v1), §2.2, Theorem 2.1, p. 5,
attributing the bound to Bai, Golub and Ng. -/
@[expose] noncomputable def IsHermitian.hssBound [Nonempty ι] {H : Matrix ι ι ℂ}
    (h : H.IsHermitian) (a : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i ↦ |a - h.eigenvalues i| / (a + h.eigenvalues i)

namespace HSS

private abbrev M := Matrix ι ι ℂ
private abbrev shift (a : ℝ) : M (ι := ι) := (a : ℂ) • 1

-- The two shifted skew factors are adjoints. Their common Gram matrix is strictly
-- positive even when S is singular, since it contains the strictly positive shift squared.
private lemma cayley_skew (S : M) (skew : Sᴴ = -S) {a : ℝ} (ha : 0 < a) :
    (shift a - S) * (shift a + S)⁻¹ ∈ unitary (Matrix ι ι ℂ) := by
  let P := shift a + S
  have adj : Pᴴ = shift a - S := by simp [P, shift, skew, sub_eq_add_neg]
  have gram : Pᴴ * P = ((a ^ 2 : ℝ) : ℂ) • 1 + Sᴴ * S := by
    rw [adj, skew]; dsimp only [P, shift]; simp only [sub_mul, mul_add, sub_add, neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      pow_two, Complex.ofReal_mul]; abel
  have normal : P * Pᴴ = Pᴴ * P := by
    rw [adj]; dsimp only [P, shift]; simp only [add_mul, sub_mul, mul_add, mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have pos : (Pᴴ * P).PosDef := by
    rw [gram]; exact (PosDef.one.smul (show (0 : ℂ) < ((a ^ 2 : ℝ) : ℂ) by
      exact_mod_cast sq_pos_of_pos ha)).add_posSemidef (posSemidef_conjTranspose_mul_self S)
  have units := (isUnit_iff_isUnit_det _).mp pos.isUnit
  rw [det_mul] at units
  have p := isUnit_of_mul_isUnit_right units
  have q := isUnit_of_mul_isUnit_left units
  rw [← adj]; apply mem_unitaryGroup_iff'.mpr
  change (Pᴴ * P⁻¹)ᴴ * (Pᴴ * P⁻¹) = 1
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᴴ, normal, Matrix.mul_assoc Pᴴ P, mul_nonsing_inv P p, Matrix.mul_one,
    nonsing_inv_mul Pᴴ q]

open scoped Matrix.Norms.L2Operator in
private lemma norm_hermitian_factor [Nonempty ι] (H : Matrix ι ι ℂ) (h : H.PosDef)
    {a : ℝ} (ha : 0 < a) :
    ‖(shift a - H) * (shift a + H)⁻¹‖ ≤ h.isHermitian.hssBound a := by
  let v := h.isHermitian.eigenvalues
  let F := Unitary.conjStarAlgAut ℂ _ h.isHermitian.eigenvectorUnitary
  let D (f : ι → ℂ) := diagonal f
  have spec : H = F (D fun i ↦ (v i : ℂ)) := h.isHermitian.spectral_theorem
  have scalar : shift (ι := ι) a = F (D fun _ ↦ (a : ℂ)) := by
    change shift a = F (diagonal _); rw [← smul_one_eq_diagonal, map_smul, map_one]
  have plus : shift a + H = F (D fun i ↦ ((a + v i : ℝ) : ℂ)) := by
    rw [scalar, spec, ← map_add]; apply congrArg F; simp [D, Complex.ofReal_add, diagonal_add]
  have minus : shift a - H = F (D fun i ↦ ((a - v i : ℝ) : ℂ)) := by
    rw [scalar, spec, ← map_sub]; apply congrArg F; simp [D, Complex.ofReal_sub, diagonal_sub]
  have inv : (shift a + H)⁻¹ = F (D fun i ↦ (((a + v i)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_right_inv; rw [plus, ← map_mul, diagonal_mul_diagonal]
    apply Eq.trans _ F.map_one; apply congrArg F; ext i j; by_cases e : i = j
    · subst j; rw [diagonal_apply_eq, Matrix.one_apply_eq]; norm_cast
      exact mul_inv_cancel₀ (add_pos ha (h.eigenvalues_pos i)).ne'
    · simp [diagonal_apply_ne _ e, Matrix.one_apply_ne e]
  rw [minus, inv, ← map_mul, diagonal_mul_diagonal]
  simp only [F, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have le (i) : |a - v i| / (a + v i) ≤ h.isHermitian.hssBound a :=
    Finset.le_sup' (fun j ↦ |a - v j| / (a + v j)) (mem_univ i)
  classical
  have pos (i : ι) : 0 < a + v i := add_pos ha (h.eigenvalues_pos i)
  let j := Classical.arbitrary ι
  refine (pi_norm_le_iff_of_nonneg ((div_nonneg (abs_nonneg _) (pos j).le).trans (le j))).mpr
    fun i ↦ ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (pos i),
    div_eq_mul_inv] using le i

end HSS

open HSS in
/-- **Bai–Golub–Ng convergence bound for HSS.** For $A=H+S$, with $H$ Hermitian positive
definite and $S^*=-S$, the HSS iteration matrix for every $a>0$ satisfies
$\rho(T_a)\le\max_{\lambda\in\sigma(H)}|a-\lambda|/(a+\lambda)<1$.

Source: X. Yang, *The WR-HSS iteration method for a system of linear differential equations
and its applications to the unsteady discrete elliptic problem*, J. Comput. Appl. Math. 315
(2017), 208–227, [DOI](https://doi.org/10.1016/j.cam.2016.11.008),
[arXiv:1511.01226v1](https://arxiv.org/pdf/1511.01226v1), §2.2, Theorem 2.1, p. 5,
attributing the result to Bai, Golub and Ng. The purely Hermitian case is included here. -/
theorem PosDef.spectralRadius_hss_le [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.PosDef)
    (S : Matrix ι ι ℂ) (skew : Sᴴ = -S) {a : ℝ} (ha : 0 < a) :
    spectralRadius ℂ (hssIterationMatrix H S a) ≤ ENNReal.ofReal (h.isHermitian.hssBound a) ∧
      h.isHermitian.hssBound a < 1 := by
  open scoped Matrix.Norms.L2Operator in
  have estimate : spectralRadius ℂ (hssIterationMatrix H S a) ≤
      ENNReal.ofReal (h.isHermitian.hssBound a) := by
    let P := shift a + S
    let K := (shift a - H) * (shift a + H)⁻¹
    let Q := shift a - S
    have cyc : spectralRadius ℂ (hssIterationMatrix H S a) = spectralRadius ℂ (K * (Q * P⁻¹)) := by
      rw [show hssIterationMatrix H S a = P⁻¹ * (K * Q) by simp [hssIterationMatrix, P, K, Q,
        shift, Matrix.mul_assoc], spectralRadius_mul_comm, Matrix.mul_assoc]
    rw [cyc]; apply (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans
    change ‖K * (Q * P⁻¹)‖ₑ ≤ _
    rw [← ofReal_norm]
    rw [CStarRing.norm_mul_mem_unitary K (cayley_skew S skew ha)]
    exact ENNReal.ofReal_le_ofReal (norm_hermitian_factor H h ha)
  refine ⟨estimate, ?_⟩
  apply (Finset.sup'_lt_iff ..).mpr; intro i _
  exact (div_lt_one (add_pos ha (h.eigenvalues_pos i))).mpr <| abs_lt.mpr
    ⟨by linarith [h.eigenvalues_pos i], by linarith [h.eigenvalues_pos i]⟩

namespace HSS

-- At the geometric mean both extreme modes are equally large and of opposite sign.
omit [DecidableEq ι] in
private lemma minimize {v : ι → ℝ} [Nonempty ι] (pos : ∀ i, 0 < v i)
    {m L : ℝ} (hm : ∃ i, m = v i) (hL : ∃ i, L = v i) (bounds : ∀ i, m ≤ v i ∧ v i ≤ L) :
    let B (a : ℝ) := univ.sup' univ_nonempty (fun i ↦ |a - v i| / (a + v i))
    let g := Real.sqrt (m * L)
    B g = (g - m) / (g + m) ∧ ∀ a > 0, B g ≤ B a := by
  intro B g
  obtain ⟨p,rfl⟩ := hm; obtain ⟨q,rfl⟩ := hL
  have m := pos p; have L := pos q; have ml := (bounds p).2
  have gp : 0 < g := Real.sqrt_pos.mpr (mul_pos m L)
  have gg : g ^ 2 = v p * v q := Real.sq_sqrt (mul_pos m L).le
  have eq : (g - v p) / (g + v p) = (v q - g) / (g + v q) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr; nlinarith only [gg]
  have between (i) : |g - v i| / (g + v i) ≤ (g - v p) / (g + v p) := by
    rcases le_total (v i) g with lo | hi
    · rw [abs_of_nonneg (sub_nonneg.mpr lo)]
      apply (div_le_div_iff₀ (add_pos gp (pos i)) (add_pos gp m)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (bounds i).1 gp.le]
    · rw [abs_of_nonpos (sub_nonpos.mpr hi), eq]
      apply (div_le_div_iff₀ (add_pos gp (pos i)) (add_pos gp L)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (bounds i).2 gp.le]
  have attain : B g = (g - v p) / (g + v p) := by
    apply le_antisymm (Finset.sup'_le _ _ fun i _ ↦ between i)
    exact (div_le_div_of_nonneg_right (le_abs_self _) (add_pos gp m).le).trans
      (Finset.le_sup' (fun i ↦ |g - v i| / (g + v i)) (mem_univ p))
  refine ⟨attain, ?_⟩; intro a ha; rw [attain]
  rcases le_total g a with lo | hi
  · apply le_trans _ (Finset.le_sup' _ (mem_univ p))
    apply le_trans _ (div_le_div_of_nonneg_right (le_abs_self _) (add_pos ha m).le)
    apply (div_le_div_iff₀ (add_pos gp m) (add_pos ha m)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right lo m.le]
  · rw [eq]; apply le_trans _ (Finset.le_sup' _ (mem_univ q))
    apply le_trans _ (div_le_div_of_nonneg_right (neg_le_abs _) (add_pos ha L).le)
    apply (div_le_div_iff₀ (add_pos gp L) (add_pos ha L)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi L.le]

end HSS

open HSS in
/-- **Optimal HSS bound at the geometric-mean shift.** If $m,L$ are the least and greatest
eigenvalues of the positive definite Hermitian part, $g=\sqrt{mL}$ minimizes the HSS bound
among all positive shifts and its value is $(g-m)/(g+m)$. This minimizes the bound, not
necessarily the spectral radius of the iteration matrix.

Source: X. Yang, *The WR-HSS iteration method for a system of linear differential equations
and its applications to the unsteady discrete elliptic problem*, J. Comput. Appl. Math. 315
(2017), 208–227, [DOI](https://doi.org/10.1016/j.cam.2016.11.008),
[arXiv:1511.01226v1](https://arxiv.org/pdf/1511.01226v1), §2.2, Theorem 2.1, p. 5,
with the interval endpoints taken to be the actual extreme eigenvalues; attributed there to
Bai, Golub and Ng. -/
theorem PosDef.hssBound_minimum [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.PosDef) :
    let v := h.isHermitian.eigenvalues
    let m := univ.inf' univ_nonempty v
    let L := univ.sup' univ_nonempty v
    let g := Real.sqrt (m * L)
    h.isHermitian.hssBound g = (g - m) / (g + m) ∧
      ∀ a > 0, h.isHermitian.hssBound g ≤ h.isHermitian.hssBound a := by
  intro v m L g
  obtain ⟨p, _, hp⟩ := univ.exists_mem_eq_inf' univ_nonempty v
  obtain ⟨q, _, hq⟩ := univ.exists_mem_eq_sup' univ_nonempty v
  exact minimize h.eigenvalues_pos ⟨p, hp⟩ ⟨q, hq⟩ fun i ↦
    ⟨Finset.inf'_le _ (mem_univ i), Finset.le_sup' _ (mem_univ i)⟩

end Matrix
