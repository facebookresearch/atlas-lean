/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Spectral convex hulls containing a scalar compression

After unitarily diagonalizing the normal matrix, restrict the range of the projection to the
omitted coordinates. There are fewer of them than the rank, so some nonzero vector in the
range is supported on the selected eigenvalue indices. The compression identity makes its
normalized squared coordinates convex weights representing the scalar.
-/

open Matrix Polynomial Finset

namespace SpectralHulls

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def Compress {n : ℕ} (A : Sq n) (k : ℕ) (z : ℂ) :=
  ∃ P : Sq n, P.IsHermitian ∧ P * P = P ∧ P.rank = k ∧ P * A * P = z • P

/- A normal matrix admits a unitary diagonalization whose entries agree, up to permutation,
with any prescribed factorization of its characteristic polynomial into linear factors. -/
private theorem normal_labels {n : ℕ} (A : Sq n) (hA : IsStarNormal A) (d : Fin n → ℂ)
    (hd : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (e : Equiv.Perm (Fin n)) (v : Fin n → ℂ),
      star (U : Sq n) * A * (U : Sq n) = Matrix.diagonal v ∧ ∀ i, v (e i) = d i := by
  classical
  obtain ⟨P, hP, v, hv⟩ := Matrix.exists_unitary_diagonal_of_isStarNormal hA
  have hpoly : (∏ i, (X - C (d i))) = ∏ i, (X - C (v i)) := by
    rw [← hd, ← Matrix.charpoly_diagonal, ← hv, Matrix.charpoly_mul_comm (star P * A) P,
      ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hP, Matrix.one_mul]
  have hlabels : (univ : Finset (Fin n)).val.map d = univ.val.map v := by
    apply Polynomial.ofMultiset_injective
    simpa only [Polynomial.ofMultiset_apply, Multiset.map_map, Function.comp_def, Finset.prod]
      using hpoly
  let matchFiber (z : ℂ) : {i // d i = z} ≃ {j // v j = z} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype, Finset.card, Finset.filter_val]
    simpa only [Multiset.count_map, eq_comm (a := z)] using congrArg (Multiset.count z) hlabels)
  exact ⟨⟨P, hP⟩, Equiv.ofFiberEquiv matchFiber, v, hv, Equiv.ofFiberEquiv_map matchFiber⟩

private lemma supported_fixed {n : ℕ} (P : Sq n) (hPP : P * P = P)
    (T : Finset (Fin n)) (hc : Tᶜ.card < P.rank) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ P *ᵥ x = x ∧ ∀ i, i ∉ T → x i = 0 := by
  let R := LinearMap.range P.mulVecLin
  let f : R →ₗ[ℂ] ((Tᶜ : Finset (Fin n)) → ℂ) :=
    { toFun := fun x i ↦ x.val i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim : Module.finrank ℂ ((Tᶜ : Finset (Fin n)) → ℂ) < Module.finrank ℂ R := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, R, Matrix.finrank_range_mulVecLin] using hc
  obtain ⟨x, hx, hne⟩ := (LinearMap.ker f).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨x.val, fun h ↦ hne (Subtype.ext h), ?_, ?_⟩
  · obtain ⟨v, hv⟩ := x.property
    change P *ᵥ v = x.val at hv
    rw [← hv, Matrix.mulVec_mulVec, hPP]
  · intro i hi
    exact congrFun (f.mem_ker.mp hx) ⟨i, Finset.mem_compl.mpr hi⟩

private lemma unitary_transport {n k : ℕ} (A : Sq n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : ℂ) (h : Compress A k z) : Compress (star (U : Sq n) * A * (U : Sq n)) k z := by
  obtain ⟨P, hP, hPP, hr, hC⟩ := h
  let f := Unitary.conjStarAlgAut ℂ (Sq n) (star U)
  have hD : f A = star (U : Sq n) * A * (U : Sq n) := by
    simp [f, Unitary.conjStarAlgAut_apply]
  rw [← hD]
  refine ⟨f P, ?_, ?_, ?_, ?_⟩
  · change star (f P) = f P
    rw [← map_star, show star P = P from hP]
  · rw [← map_mul, hPP]
  · have hRank (W : Matrix.unitaryGroup (Fin n) ℂ) :
        (Unitary.conjStarAlgAut ℂ (Sq n) W P).rank = P.rank := by
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
      simp [-isUnit_iff_ne_zero, -Unitary.coe_star]
    exact (hRank (star U)).trans hr
  · rw [← map_mul, ← map_mul, hC, map_smul]

/- A nonzero fixed vector supported on `S` expresses the compression scalar as a convex
combination of the diagonal entries indexed by `S`. -/
private theorem diagonal_hull {n : ℕ} (d : Fin n → ℂ) (P : Sq n) (hP : P.IsHermitian) (z : ℂ)
    (hC : P * diagonal d * P = z • P) (S : Finset (Fin n)) (x : Fin n → ℂ) (hx : x ≠ 0)
    (hfix : P *ᵥ x = x) (hs : ∀ i, i ∉ S → x i = 0) :
    z ∈ convexHull ℝ (d '' (S : Set (Fin n))) := by
  classical
  have hrow : star x ᵥ* P = star x := by
    simpa only [star_mulVec, hP.eq] using congrArg star hfix
  have hvec := congrArg (fun A : Sq n => A *ᵥ x) hC
  change (P * diagonal d * P) *ᵥ x = (z • P) *ᵥ x at hvec
  rw [← mulVec_mulVec, hfix, ← mulVec_mulVec, smul_mulVec, hfix] at hvec
  have hform : star x ⬝ᵥ (diagonal d *ᵥ x) = z * (star x ⬝ᵥ x) := by
    calc
      _ = star x ⬝ᵥ (P *ᵥ (diagonal d *ᵥ x)) := by rw [dotProduct_mulVec (star x) P, hrow]
      _ = _ := by rw [hvec, dotProduct_smul, smul_eq_mul]
  let w (i : Fin n) : ℝ := Complex.normSq (x i)
  let t : ℝ := ∑ i ∈ S, w i
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have ht : 0 < t := Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (x i))
    ⟨j, by_contra fun h => hj (hs j h), Complex.normSq_pos.mpr hj⟩
  have hsum {f : Fin n → ℂ} (hf : ∀ i, i ∉ S → f i = 0) :
      ∑ i ∈ S, f i = ∑ i, f i :=
    Finset.sum_subset S.subset_univ fun i _ hi => hf i hi
  have hmass : (t : ℂ) = star x ⬝ᵥ x := by
    rw [show t = ∑ i ∈ S, w i from rfl, Complex.ofReal_sum, hsum]
    · simp only [dotProduct, w, Complex.normSq_eq_conj_mul_self, Pi.star_apply, Complex.star_def]
    · intro i hi
      simp [w, hs i hi]
  have hweighted : ∑ i ∈ S, (w i : ℂ) * d i = z * (t : ℂ) := by
    rw [hmass, ← hform, hsum]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [w, Complex.normSq_eq_conj_mul_self, Pi.star_apply, Complex.star_def,
        mulVec_diagonal]
      ac_rfl
    · intro i hi
      simp [w, hs i hi]
  have havg : ∑ i ∈ S, (w i / t) • d i = z := by
    simp_rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div]
    rw [← Finset.sum_div, hweighted, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [← havg]
  apply (convex_convexHull ℝ (d '' (S : Set (Fin n)))).sum_mem
  · exact fun i _ => div_nonneg (Complex.normSq_nonneg (x i)) ht.le
  · rw [← Finset.sum_div, show ∑ i ∈ S, w i = t from rfl, div_self ht.ne']
  · exact fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

end SpectralHulls

open SpectralHulls in
/-- **Spectral convex hulls containing a scalar compression of a normal matrix.**
Let $A$ be a normal complex matrix of order $n$, and list its eigenvalues with algebraic
multiplicity. If $P$ is an orthogonal projection of rank $k\ge1$ and $PAP=zP$, then $z$
belongs to the real convex hull of the eigenvalues at every choice of $n-k+1$ distinct indices.
Repeated eigenvalues may occupy distinct indices.

Source: M.-D. Choi, D. W. Kribs and K. Życzkowski, *Higher-rank numerical ranges and
compression problems*, Linear Algebra Appl. 418 (2006), nos. 2–3, 828–839
(https://doi.org/10.1016/j.laa.2006.03.019), read in
[arXiv:math/0511278v1, Thm. 2.5, Eq. (22), p. 7](https://arxiv.org/pdf/math/0511278v1#page=7).
-/
public theorem Matrix.mem_convexHull_eigenvalues_of_normal_compression {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A)
    (d : Fin n → ℂ) (hd : A.charpoly = ∏ i, (X - C (d i))) (hk : 1 ≤ k)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hPP : P * P = P) (hr : P.rank = k)
    (z : ℂ) (hC : P * A * P = z • P) (S : Finset (Fin n)) (hS : S.card = n - k + 1) :
    z ∈ convexHull ℝ (d '' (S : Set (Fin n))) := by
  classical
  have hkn : k ≤ n := by simpa [hr] using P.rank_le_width
  obtain ⟨U, e, v, hD, he⟩ := normal_labels A hA d hd
  have h := unitary_transport A U z (show Compress A k z from ⟨P, hP, hPP, hr, hC⟩)
  rw [hD] at h
  obtain ⟨Q, hQ, hQQ, hrQ, hCQ⟩ := h
  let T := S.map e.toEmbedding
  have hT : Tᶜ.card < Q.rank := by
    rw [hrQ, Finset.card_compl, Fintype.card_fin]
    change n - (S.map e.toEmbedding).card < k
    rw [Finset.card_map, hS]
    omega
  obtain ⟨x, hx, hfix, hs⟩ := supported_fixed Q hQQ T hT
  have himg : v '' (T : Set (Fin n)) = d '' (S : Set (Fin n)) := by
    ext w
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i, hi, (he i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, he i⟩
  rw [← himg]
  exact diagonal_hull v Q hQ z hCQ T x hx hfix hs
