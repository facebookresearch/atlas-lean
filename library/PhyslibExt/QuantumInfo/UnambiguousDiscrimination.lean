/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import MathlibExt.LinearAlgebra.Matrix.GramIsometry
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unambiguous discrimination of two pure states

The optimum equal-prior probability of a conclusive, correct identification is one minus the
modulus of the overlap. A third outcome permits an inconclusive result but not a wrong label.

## i. Overview

The input states are normalized kets on a finite complex system; no independence assumption is
needed. The measurement is a POVM on the original space, including when its dimension is one.

## ii. Key results

`POVM.ivanovic_dieks_peres` states the attained maximum over all three-outcome measurements
with both wrong-label Born probabilities zero.

## iii. Table of contents

* A. The inconclusive outcome bounds the overlap
* B. Realizing a conclusive pair on the input space
* C. The optimal success probability

## iv. References

A. Chefles, *Quantum State Discrimination*, Contemporary Physics 41 (2000), no. 6, 401–424,
[DOI](https://doi.org/10.1080/00107510010002599), read in arXiv:quant-ph/0010114v1, equations
(3.3)–(3.5) and the sentence following (3.5), printed p. 8 (PDF p. 14). Chefles attributes
the equal-prior limit to Ivanovic [22], Dieks [23] and Peres [24], not consulted here.
-/

@[expose] public section

open Matrix HermitianMat
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace POVM

/-! ## A. The inconclusive outcome bounds the overlap -/

variable {d : Type*} [Fintype d] [DecidableEq d]
private abbrev vec (x : Ket d) : EuclideanSpace ℂ d := WithLp.toLp 2 (x : d → ℂ)
omit [DecidableEq d] in
private lemma ket_norm (x : Ket d) : ‖vec x‖ = 1 := by
  have h : ‖vec x‖^2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact x.normalized'
  nlinarith [norm_nonneg (vec x)]
private abbrev p (M : POVM (Fin 3) d) (x : Ket d) (i : Fin 3) : ℝ :=
  (M.measure (MState.pure x) i : ℝ)
private lemma born (M : POVM (Fin 3) d) (x : Ket d) (i : Fin 3) :
    p M x i = (inner ℂ (vec x) ((M.mats i).mat.toEuclideanLin (vec x))).re := by
  change inner ℝ (M.mats i) (MState.pure x).M = _
  rw [inner_eq_re_trace]
  change ((M.mats i).mat * vecMulVec (x : d → ℂ) (star (x : d → ℂ))).trace.re = _
  rw [Matrix.mul_vecMulVec, trace_vecMulVec]; rfl
private abbrev K (M : POVM (Fin 3) d) (i : Fin 3) := ((M.mats i) ^ (1/2 : ℝ)).mat.toEuclideanLin
private lemma cross (M : POVM (Fin 3) d) (a b : EuclideanSpace ℂ d) (i : Fin 3) :
    inner ℂ (K M i a) (K M i b) = inner ℂ a ((M.mats i).mat.toEuclideanLin b) := by
  let H := ((M.mats i) ^ (1/2 : ℝ)).mat
  have h : (K M i).adjoint ∘ₗ K M i = (M.mats i).mat.toEuclideanLin := by
    change H.toEuclideanLin.adjoint ∘ₗ H.toEuclideanLin = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      show Hᴴ = H from conjTranspose_mat _, pow_half_mul (M.nonneg i)]
  rw [← h, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
private lemma prob_sq (M : POVM (Fin 3) d) (x : Ket d) (i : Fin 3) :
    p M x i = ‖K M i (vec x)‖^2 := by rw [born, ← cross, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
private lemma sum_cross (M : POVM (Fin 3) d) (a b : EuclideanSpace ℂ d) :
    (∑ i, inner ℂ (K M i a) (K M i b)) = inner ℂ a b := by
  simp_rw [cross]
  rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, ← mat_finset_sum,
    M.normalized, mat_one, Matrix.toLpLin_one, LinearMap.id_apply]
private lemma upper (M : POVM (Fin 3) d) (x y : Ket d) (hx : p M x 1 = 0) (hy : p M y 0 = 0) :
    (p M x 0 + p M y 1)/2 ≤ 1 - ‖inner ℂ (vec x) (vec y)‖ := by
  have hz {v : Ket d} {i : Fin 3} (h : p M v i = 0) : K M i (vec v) = 0 := by
    rw [prob_sq, sq_eq_zero_iff, norm_eq_zero] at h; exact h
  have h := sum_cross M (vec x) (vec y)
  rw [Fin.sum_univ_three, hz hx, hz hy, inner_zero_right, inner_zero_left, zero_add, zero_add] at h
  have ha := norm_inner_le_norm (𝕜 := ℂ) (K M 2 (vec x)) (K M 2 (vec y))
  rw [h] at ha
  have total (v : Ket d) : p M v 0 + p M v 1 + p M v 2 = 1 := by
    simpa only [Fin.sum_univ_three] using (M.measure (MState.pure v)).normalized
  have h₁ := total x; have h₂ := total y
  rw [hx, add_zero, prob_sq M x 2] at h₁
  rw [hy, zero_add, prob_sq M y 2] at h₂
  nlinarith [sq_nonneg (‖K M 2 (vec x)‖ - ‖K M 2 (vec y)‖)]

/-! ## B. Realizing a conclusive pair on the input space -/

private abbrev E3 := EuclideanSpace ℂ (Fin 3)
private def D (i : Fin 3) : HermitianMat (Fin 3) ℂ :=
  HermitianMat.diagonal ℂ (Pi.single i 1 : Fin 3 → ℝ)
private lemma D_pos (i : Fin 3) : 0 ≤ D i := by
  rw [D, HermitianMat.diagonal_nonneg]; intro j; simp [Pi.single_apply]; split <;> norm_num
private lemma D_sum : ∑ i, D i = 1 := by
  apply Subtype.ext; change (∑ i, D i).mat = 1
  rw [mat_finset_sum]; ext j k
  simp [D, HermitianMat.diagonal, Matrix.diagonal_apply, Matrix.sum_apply,
    Pi.single_apply, Matrix.one_apply]
private lemma D_apply (a : E3) (i : Fin 3) :
    (D i).mat.toEuclideanLin a = EuclideanSpace.single i (a i) := by
  apply PiLp.ext; intro j
  simp [D, HermitianMat.diagonal, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec,
    dotProduct, Matrix.diagonal_apply, PiLp.single_apply, Pi.single_apply, ite_mul]
  split <;> simp_all

private lemma compress (F : EuclideanSpace ℂ d →ₗ[ℂ] E3) (hf : ∀ a, ‖F a‖ ≤ ‖a‖) :
    ∃ M : POVM (Fin 3) d, ∀ (x : Ket d) (i : Fin 3), i ≠ 2 → p M x i = ‖F (vec x) i‖^2 := by
  classical
  let T : Matrix (Fin 3) d ℂ := Matrix.toEuclideanLin.symm F
  have hT : T.toEuclideanLin = F := Matrix.toEuclideanLin.apply_symm_apply _
  let R := (1 : HermitianMat (Fin 3) ℂ).conj Tᴴ
  have hR : R.mat = Tᴴ * T := by simp [R]
  have pos : 0 ≤ (1-R) := by
    apply HermitianMat.zero_le_iff.mpr; apply Matrix.isPositive_toEuclideanLin_iff.mp
    refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (1-R).H, fun a ↦ ?_⟩
    change 0 ≤ (inner ℂ ((1-R).mat.toEuclideanLin a) a).re
    rw [mat_sub, mat_one, hR, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
      inner_sub_left, Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.comp_apply, LinearMap.adjoint_inner_left, hT]
    change 0 ≤ RCLike.re (inner ℂ a a) - RCLike.re (inner ℂ (F a) (F a))
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]
    nlinarith [hf a, norm_nonneg (F a), norm_nonneg a]
  let M : POVM (Fin 3) d := {
    mats i := (D i).conj Tᴴ + if i = 2 then 1-R else 0
    nonneg i := by
      apply add_nonneg (HermitianMat.conj_nonneg _ (D_pos i)); split <;> simp_all
    normalized := by simp [Finset.sum_add_distrib, ← map_sum, D_sum, R] }
  refine ⟨M, fun x i hi ↦ ?_⟩
  rw [born]
  change (inner ℂ (vec x)
    (((D i).conj Tᴴ + if i = 2 then 1-R else 0).mat.toEuclideanLin (vec x))).re = _
  rw [ite_eq_right hi, add_zero, conj_apply_mat, conjTranspose_conjTranspose,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT, LinearMap.adjoint_inner_right,
    D_apply, EuclideanSpace.inner_single_right, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma match_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (x y : E) (u v : E3) (hx : inner ℂ x x = inner ℂ u u)
    (hy : inner ℂ y y = inner ℂ v v) (hxy : inner ℂ x y = inner ℂ u v) :
    ∃ F : E →ₗ[ℂ] E3, (∀ a, ‖F a‖ ≤ ‖a‖) ∧ F x = u ∧ F y = v := by
  let f (i : Bool) := if i then y else x
  let g (i : Bool) := if i then v else u
  have hg : gram ℂ f = gram ℂ g := by
    apply Matrix.ext; intro i j
    change inner ℂ (f i) (f j) = inner ℂ (g i) (g j)
    cases i <;> cases j
    · exact hx
    · exact hxy
    · change inner ℂ y x = inner ℂ v u
      rw [← inner_conj_symm y x, ← inner_conj_symm v u, hxy]
    · exact hy
  obtain ⟨e, he⟩ := (gram_eq_iff_exists_linearIsometryEquiv_span f g).mp hg
  let S := Submodule.span ℂ (Set.range f)
  let W := Submodule.span ℂ (Set.range g)
  let F := W.subtype ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ S.orthogonalProjectionOnto.toLinearMap
  have hF (i : Bool) : F (f i) = g i := by
    let a : S := ⟨f i, Submodule.subset_span (Set.mem_range_self i)⟩
    change (e (S.orthogonalProjectionOnto (a : E)) : E3) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; exact he i
  refine ⟨F, fun a ↦ ?_, hF false, hF true⟩
  change ‖(e (S.orthogonalProjectionOnto a) : E3)‖ ≤ ‖a‖
  exact (e.norm_map _).le.trans (S.norm_orthogonalProjectionOnto_apply_le a)

/-! ## C. The optimal success probability -/

private lemma optimal (x y : Ket d) : ∃ M : POVM (Fin 3) d, p M x 1 = 0 ∧ p M y 0 = 0 ∧
    (p M x 0 + p M y 1)/2 = 1 - ‖inner ℂ (vec x) (vec y)‖ := by
  let z := inner ℂ (vec x) (vec y)
  let a := Real.sqrt (1 - ‖z‖)
  let b := Real.sqrt ‖z‖
  let w := z / (b : ℂ)
  have hc : ‖z‖ ≤ 1 := by simpa [z, ket_norm] using norm_inner_le_norm (𝕜 := ℂ) (vec x) (vec y)
  have ha : a^2 = 1-‖z‖ := Real.sq_sqrt (sub_nonneg.mpr hc)
  have hb : b^2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have hab : a^2 + b^2 = 1 := by rw [ha, hb]; ring
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hw : ‖w‖ = b := by
    rw [show ‖w‖ = ‖z‖ / ‖(b : ℂ)‖ from norm_div .., Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb0, ← hb]
    by_cases h : b = 0
    · simp [h]
    · field_simp
  have hwz : w * (b : ℂ) = z := by
    by_cases h : b = 0
    · have hz : z = 0 := norm_eq_zero.mp (by rw [← hb, h]; norm_num)
      simp [w, h, hz]
    · exact div_mul_cancel₀ _ (by exact_mod_cast h)
  let u : E3 := WithLp.toLp 2 ![(a : ℂ), 0, (b : ℂ)]
  let v : E3 := WithLp.toLp 2 ![0, (a : ℂ), w]
  have huu : inner ℂ u u = 1 := by
    have hu : ‖u‖^2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [u, Fin.sum_univ_three, abs_of_nonneg ha0, abs_of_nonneg hb0] using hab
    rw [inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 by nlinarith [norm_nonneg u]]; norm_num
  have hvv : inner ℂ v v = 1 := by
    have hv : ‖v‖^2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [v, Fin.sum_univ_three, abs_of_nonneg ha0, hw] using hab
    rw [inner_self_eq_norm_sq_to_K, show ‖v‖ = 1 by nlinarith [norm_nonneg v]]; norm_num
  have huv : inner ℂ u v = z := by
    simpa [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three] using hwz
  obtain ⟨F, hf, hFx, hFy⟩ := match_pair (vec x) (vec y) u v
    (by rw [huu, inner_self_eq_norm_sq_to_K, ket_norm]; norm_num)
    (by rw [hvv, inner_self_eq_norm_sq_to_K, ket_norm]; norm_num) huv.symm
  obtain ⟨M, hM⟩ := compress F hf
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [hM _ _ (by decide), hFx]; norm_num [u]
  · rw [hM _ _ (by decide), hFy]; norm_num [v]
  · rw [hM _ _ (by decide), hM _ _ (by decide), hFx, hFy]
    change (‖(a : ℂ)‖^2 + ‖(a : ℂ)‖^2)/2 = 1 - ‖z‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0, ha]; ring

/-- **Ivanovic–Dieks–Peres optimum for two equally likely pure states.** For normalized
states $ψ,φ$ on a finite-dimensional complex system, outcome $0$ identifies $ψ$, outcome $1$
identifies $φ$, and outcome $2$ is inconclusive. Among all POVMs whose probability of a wrong
identification is zero for each state, the maximum probability of a correct identification is
$1-|\langle ψ,φ\rangle|$. This includes orthogonal states (success one) and states differing
only by phase (success zero).

Source: A. Chefles, *Quantum State Discrimination*, Contemporary Physics 41 (2000), no. 6, 401–424,
[DOI](https://doi.org/10.1080/00107510010002599), read in
[arXiv:quant-ph/0010114v1, (3.3)–(3.5), p. 8](https://arxiv.org/pdf/quant-ph/0010114v1#page=14).
Chefles states the minimum failure probability in (3.5) and the attained success probability
immediately afterward, crediting Ivanovic [22], Dieks [23] and Peres [24]; those originals
were not consulted here. No unequal-prior claim is made. -/
theorem ivanovic_dieks_peres (ψ φ : Ket d) :
    IsGreatest {s : ℝ | ∃ M : POVM (Fin 3) d,
      (M.measure (MState.pure ψ) 1 : ℝ) = 0 ∧ (M.measure (MState.pure φ) 0 : ℝ) = 0 ∧
      s = ((M.measure (MState.pure ψ) 0 : ℝ) + (M.measure (MState.pure φ) 1 : ℝ)) / 2}
      (1 - ‖Braket.dot (ψ : Bra d) φ‖) := by
  have h : inner ℂ (vec ψ) (vec φ) = Braket.dot (ψ : Bra d) φ := by
    change (φ : d → ℂ) ⬝ᵥ star (ψ : d → ℂ) = star (ψ : d → ℂ) ⬝ᵥ (φ : d → ℂ)
    exact dotProduct_comm ..
  rw [← h]
  obtain ⟨M, hx, hy, hs⟩ := optimal ψ φ
  exact ⟨⟨M, hx, hy, hs.symm⟩, fun _ ⟨N, h₁, h₂, he⟩ ↦ he ▸ upper N ψ φ h₁ h₂⟩

end POVM
