/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.Compound
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean inverse Gram matrix under volume sampling of arbitrary size

Cauchy–Binet counts each determinant minor once per containing sample. Adjugate entries are
minors one degree lower, so they are counted with a different multiplicity. Their ratio is
the inverse-Gram factor. A singular Gram matrix contributes zero sampling weight, but its
adjugate is positive semidefinite; dropping these adjugates gives a Loewner upper bound.
-/

public section

open Set.powersetCard

namespace Matrix
namespace VolumeGram

variable {n k s : ℕ}

private abbrev slice (A : Matrix (Fin n) (Fin k) ℝ) (S : Finset (Fin n)) :=
  A.submatrix (fun i : S ↦ (i : Fin n)) id

private abbrev mix (S : Finset (Fin n)) (A B : Matrix (Fin n) (Fin k) ℝ) :=
  (slice A S)ᵀ * slice B S

private lemma sum_mixed (A B : Matrix (Fin n) (Fin k) ℝ) (h : k ≤ s) :
    ∑ S ∈ Finset.univ.powersetCard s, (mix S A B).det =
      ((n - k).choose (s - k) : ℝ) * (Aᵀ * B).det := by
  classical
  let E := fun t : Set.powersetCard (Fin n) k ↦ ofFinEmbEquiv.symm t
  let F := fun t ↦ (Aᵀ.submatrix id (E t)).det * (B.submatrix (E t) id).det
  have masked_det (S : Finset (Fin n)) : (mix S A B).det = ∑ t, if t.val ⊆ S then F t else 0 := by
    let mask : Matrix (Fin n) (Fin k) ℝ := of fun i j ↦ if i ∈ S then B i j else 0
    have prod : mix S A B = Aᵀ * mask := by
      ext i j
      change (∑ a : S, A a.val i * B a.val j) = ∑ a, A a i * (if a ∈ S then B a j else 0)
      simp only [mul_ite, mul_zero, Finset.sum_ite_mem_eq]
      exact Finset.sum_attach S (fun a ↦ A a i * B a j)
    rw [prod, det_mul_eq_sum_minors]; apply Finset.sum_congr rfl; intro t _
    by_cases le : t.val ⊆ S
    · rw [ite_eq_left le]
      have keep : mask.submatrix (E t) id = B.submatrix (E t) id := by
        ext i j; exact ite_eq_left (le ((mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨i, rfl⟩))
      change _ * (mask.submatrix (E t) id).det = _; rw [keep]
    · rw [ite_eq_right le]; obtain ⟨i, hi, hout⟩ := Finset.not_subset.mp le
      obtain ⟨a, ha⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem t i).mpr hi
      have z : (mask.submatrix (E t) id).det = 0 := det_eq_zero_of_row_eq_zero a (fun j ↦ by
        change (if (E t) a ∈ S then _ else _) = _; rw [show (E t) a = i from ha, ite_eq_right hout])
      change _ * (mask.submatrix (E t) id).det = 0; rw [z, mul_zero]
  simp_rw [masked_det]; rw [Finset.sum_comm, det_mul_eq_sum_minors, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  change (∑ S ∈ Finset.univ.powersetCard s, if t.val ⊆ S then F t else 0) = _ * F t
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _)
      ((Set.powersetCard.card_eq t).le.trans h)]
  simp

private lemma sum_adj {d : ℕ} (A : Matrix (Fin n) (Fin (d + 1)) ℝ) (h : d ≤ s) :
    ∑ S ∈ Finset.univ.powersetCard s, (mix S A A).adjugate =
      ((n - d).choose (s - d) : ℝ) • (Aᵀ * A).adjugate := by
  ext i j
  simp only [Matrix.sum_apply]
  change _ = ((n - d).choose (s - d) : ℝ) * (Aᵀ * A).adjugate i j
  simp only [adjugate_fin_succ_eq_det_submatrix]
  rw [← Finset.mul_sum]
  let X := A.submatrix id j.succAbove
  let Y := A.submatrix id i.succAbove
  have e := sum_mixed X Y h
  change _ * (∑ S ∈ Finset.univ.powersetCard s, (mix S X Y).det) = _
  rw [e]
  change _ * (_ * (Xᵀ * Y).det) = _ * (_ * (Xᵀ * Y).det)
  ring

private lemma det_smul_inv {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (h : G.det ≠ 0) :
    G.det • G⁻¹ = G.adjugate := by
  have e := congrArg (· * G⁻¹) (adjugate_mul G)
  rw [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul] at e
  exact e.symm

private lemma missing {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hp : G.PosSemidef) :
    (G.adjugate - G.det • G⁻¹).PosSemidef := by
  by_cases hz : G.det = 0
  · rw [hz, zero_smul, sub_zero]
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply isHermitian_iff_isSymm.mpr; rw [IsSymm, adjugate_transpose, hp.isHermitian.isSymm.eq]
    · intro v
      have vv : (vecMulVec v v).PosSemidef := by
        simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
      simpa only [det_add_vecMulVec, hz, zero_add, star_trivial] using (hp.add vv).det_nonneg
  · rw [det_smul_inv _ hz, sub_self]; exact PosSemidef.zero

end VolumeGram

open VolumeGram in
/-- **Expected inverse Gram matrix under fixed-size volume sampling.**
Let $A$ have $n$ rows and $d$ linearly independent columns, and fix $d\le s\le n$. For each
$s$-row subset $S$, write $G_S=A_S^TA_S$ and $G=A^TA$. With $Z=\sum_S\det(G_S)>0$, the
matrix $Z^{-1}\sum_S\det(G_S)G_S^{-1}$ is at most $\frac{n - d + 1}{s - d + 1}G^{-1}$ in Loewner
order. If every size-$s$ sample has positive determinant weight, these matrices are equal.

Source: M. Dereziński and M. K. Warmuth, *Unbiased estimates for linear regression via volume
sampling*, Advances in Neural Information Processing Systems 30 (2017), 3084–3093, §3.2,
Theorem 4 and the full-support condition immediately below it, PDF p. 4
(https://papers.nips.cc/paper/2017/file/54e36c5ff5f6a1802925ca009f3ebb68-Paper.pdf). -/
theorem volume_sampling_inverse_gram_le {n d s : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : A.rank = d) (hds : d ≤ s) (hsn : s ≤ n) :
    let G := fun S : Finset (Fin n) ↦ (A.submatrix (fun i : S ↦ (i : Fin n)) id)ᵀ *
      A.submatrix (fun i : S ↦ (i : Fin n)) id
    let sets := Finset.univ.powersetCard s
    let Z := ∑ S ∈ sets, (G S).det
    let mean := Z⁻¹ • ∑ S ∈ sets, (G S).det • (G S)⁻¹
    let upper := ((↑(n - d + 1) / ↑(s - d + 1) : ℝ) • (Aᵀ * A)⁻¹)
    0 < Z ∧ (upper - mean).PosSemidef ∧ ((∀ S ∈ sets, 0 < (G S).det) → mean = upper) := by
  intro G sets Z mean upper
  let H := Aᵀ * A
  let c := ((n - d).choose (s - d) : ℝ)
  have norm : Z = c * H.det := sum_mixed A A hds
  have pH : H.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have full : LinearMap.range H.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, show H = Aᵀ * A from rfl, rank_transpose_mul_self, hA, Module.finrank_pi,
      Fintype.card_fin]
  have unit : IsUnit H := mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp full)
  have nz := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit)
  have cp : 0 < c := by dsimp only [c]; exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hsn d)
  have pos : 0 < Z := norm ▸ mul_pos cp (lt_of_le_of_ne pH.det_nonneg nz.symm)
  refine ⟨pos, ?_⟩
  cases d with
  | zero =>
    have eq : mean = upper := Subsingleton.elim _ _
    rw [eq, sub_self]; exact ⟨PosSemidef.zero, fun _ ↦ rfl⟩
  | succ k =>
    let c' := ((n - k).choose (s - k) : ℝ)
    let f := (↑(n - (k + 1) + 1) / ↑(s - (k + 1) + 1) : ℝ)
    have ratio : c' = f * c := by
      let a := n - (k + 1); let b := s - (k + 1)
      have hn : n - k = a + 1 := by dsimp only [a]; omega
      have hs : s - k = b + 1 := by dsimp only [b]; omega
      have e := Nat.add_one_mul_choose_eq a b
      change ((n - k).choose (s - k) : ℝ) = ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (a.choose b : ℝ)
      rw [hn, hs, div_mul_eq_mul_div]
      apply (eq_div_iff (by positivity : ((b + 1 : ℕ) : ℝ) ≠ 0)).mpr
      exact_mod_cast e.symm
    have adj := sum_adj A (Nat.le_trans (Nat.le_succ k) hds)
    change (∑ S ∈ sets, (G S).adjugate) = c' • H.adjugate at adj
    have bound : upper = Z⁻¹ • ∑ S ∈ sets, (G S).adjugate := by
      rw [adj, ← det_smul_inv _ nz, smul_smul, smul_smul, ratio, norm]
      change f • H⁻¹ = _; congr 1; field_simp [cp.ne', nz]
    have diff : (∑ S ∈ sets, ((G S).adjugate - (G S).det • (G S)⁻¹)).PosSemidef := by
      apply posSemidef_sum
      intro S _; apply missing
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self (slice A S)
    constructor
    · rw [bound, show mean = _ from rfl, ← smul_sub, ← Finset.sum_sub_distrib]
      exact diff.smul (inv_nonneg.mpr pos.le)
    · intro support; rw [bound]; change Z⁻¹ • _ = Z⁻¹ • _; congr 1
      exact Finset.sum_congr rfl fun S h ↦ det_smul_inv (G S) (support S h).ne'

end Matrix
