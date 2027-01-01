/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Lattice

/-!
# The inverse of a strictly ultrametric matrix

Subtract the least off-diagonal entry from every entry. The result splits into two smaller
strictly ultrametric blocks. Restoring the subtracted constant is a rank-one update and preserves
both nonpositivity of off-diagonal inverse entries and strict positivity of the inverse row sums.
-/

namespace Matrix

/-- **Strictly ultrametric matrix.** The entries are nonnegative and symmetric, each diagonal
entry is positive and strictly dominates every other entry of its row, and $a_{ij}$ is at least
$\min(a_{ik}, a_{kj})$ for every triple of indices.

Source: J. L. Stuart, *A polynomial time spectral decomposition test for certain classes of
inverse M-matrices*, Electron. J. Linear Algebra 3 (1998), 129–141,
[§2, p. 130](https://emis.de/ft/34222#page=2). Positivity of the diagonal is explicit here so
that the definition also specifies the one-by-one case. -/
public structure IsStrictlyUltrametric {ι : Type*} (A : Matrix ι ι ℝ) : Prop where
  symm : A.IsSymm
  nonneg : ∀ i j, 0 ≤ A i j
  diag_pos : ∀ i, 0 < A i i
  strict : ∀ ⦃i j⦄, i ≠ j → A i j < A i i
  min_le : ∀ i j k, min (A i k) (A k j) ≤ A i j

namespace StrictUltrametric

private abbrev M (ι : Type*) := Matrix ι ι ℝ
private abbrev Good {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι) :=
  A.PosDef ∧ A⁻¹.IsZMatrix ∧ ∀ i, 0 < ∑ j, A⁻¹ i j

private lemma update {ι : Type*} [Fintype ι] [DecidableEq ι] {B : M ι} (h : Good B)
    {c : ℝ} (hc : 0 ≤ c) : Good (B + c • vecMulVec (1 : ι → ℝ) 1) := by
  classical
  obtain ⟨pb, zb, rb⟩ := h
  let e : ι → ℝ := 1
  let W := vecMulVec e e
  let v := B⁻¹ *ᵥ e
  have vi (i) : v i = ∑ j, B⁻¹ i j := by simp [v, e, mulVec, dotProduct]
  have vp (i) : 0 < v i := vi i ▸ rb i
  let s := ∑ i, v i
  have sn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ (vp i).le
  let t := 1 + c * s
  have tp : 0 < t := by dsimp [t]; positivity
  let k := c / t
  have kn : 0 ≤ k := div_nonneg hc tp.le
  have binv := B.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp pb.isUnit)
  have bv : B *ᵥ v = e := by dsimp [v]; rw [mulVec_mulVec, binv, one_mulVec]
  have eb : e ᵥ* B⁻¹ = v := by rw [← mulVec_transpose, pb.inv.isHermitian.isSymm.eq]
  have wpos : W.PosSemidef := by simpa [W] using posSemidef_vecMulVec_self_star e
  have cp : (B + c • W).PosDef := pb.add_posSemidef (wpos.smul hc)
  have inv : (B + c • W)⁻¹ = B⁻¹ - k • vecMulVec v v := by
    apply inv_eq_right_inv
    rw [add_mul, mul_sub, mul_sub, binv, Matrix.mul_smul, mul_vecMulVec, bv, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul]; dsimp only [W]
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul, eb]
    have inner : e ⬝ᵥ v = s := by simp [e, dotProduct, s]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, inner, Pi.smul_apply, e, Pi.one_apply, one_mul]
    dsimp only [k]; field_simp [tp.ne']; dsimp only [t]; ring
  refine ⟨cp, ?_, ?_⟩
  · intro i j ne; rw [inv]; exact sub_nonpos_of_le ((zb _ _ ne).trans
      (mul_nonneg kn (mul_nonneg (vp i).le (vp j).le)))
  · intro i; rw [inv]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, ← vi]
    change 0 < v i - k * (v i * s)
    have same : v i - k * (v i * s) = v i / t := by
      dsimp only [k]; field_simp [tp.ne']; dsimp only [t]; ring
    rw [same]; exact div_pos (vp i) tp

private lemma blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : M ι} {C : M κ} (b : Good B) (c : Good C) : Good (fromBlocks B 0 0 C) := by
  obtain ⟨pb, zb, rb⟩ := b; obtain ⟨pc, zc, rc⟩ := c
  let H := fromBlocks B 0 0 C
  have inv : H⁻¹ = fromBlocks B⁻¹ 0 0 C⁻¹ := by
    apply inv_eq_right_inv; simp [H, fromBlocks_multiply,
      B.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp pb.isUnit),
      C.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp pc.isUnit)]
  refine ⟨?_, ?_, ?_⟩
  · apply PosDef.of_dotProduct_mulVec_pos
    · rw [IsHermitian, fromBlocks_conjTranspose, pb.isHermitian.eq, pc.isHermitian.eq]; simp
    · intro x hx
      let u := x ∘ Sum.inl; let v := x ∘ Sum.inr
      have eq : x = Sum.elim u v := by ext (i|j) <;> rfl
      have nonzero : u ≠ 0 ∨ v ≠ 0 := by contrapose! hx; rw [eq, hx.1, hx.2]; ext (i|j) <;> rfl
      have q : x ⬝ᵥ H *ᵥ x = u ⬝ᵥ B *ᵥ u + v ⬝ᵥ C *ᵥ v := by
        rw [fromBlocks_mulVec]; change x ⬝ᵥ Sum.elim (B *ᵥ u + _) (_ + C *ᵥ v) = _
        simp only [zero_mulVec, add_zero, zero_add]; conv_lhs => lhs; rw [eq]
        exact sumElim_dotProduct_sumElim ..
      rw [star_trivial, q]; rcases nonzero with hu | hv
      · exact add_pos_of_pos_of_nonneg (pb.dotProduct_mulVec_pos hu)
          (pc.posSemidef.dotProduct_mulVec_nonneg _)
      · exact add_pos_of_nonneg_of_pos (pb.posSemidef.dotProduct_mulVec_nonneg _)
          (pc.dotProduct_mulVec_pos hv)
  · change H⁻¹.IsZMatrix; rw [inv]; intro i j ne
    rcases i with i|i <;> rcases j with j|j
    · exact zb _ _ (fun h ↦ ne (h ▸ rfl))
    · rfl
    · rfl
    · exact zc _ _ (fun h ↦ ne (h ▸ rfl))
  · intro i; change 0 < ∑ j, H⁻¹ i j; rw [inv, Fintype.sum_sum_type]; cases i with
    | inl i => simpa using rb i
    | inr i => simpa using rc i

private lemma transport {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {A : M κ} (g : Good (A.submatrix e e)) : Good A := by
  obtain ⟨p, z, r⟩ := g
  have inv : (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := inv_reindex e.symm e.symm A
  refine ⟨by simpa using p.submatrix e.symm.injective, ?_, ?_⟩
  · intro i j h; have s := z (e.symm i) (e.symm j) (e.symm.injective.ne h); simpa [inv] using s
  · intro i; have s := r (e.symm i); simpa [inv, submatrix_apply, e.sum_comp] using s

private lemma result (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι)
    (ha : IsStrictlyUltrametric A) (size : Fintype.card ι = n) : Good A := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases small : Subsingleton ι
    · let := small
      have eq : A = diagonal (fun i ↦ A i i) := by
        ext i j; obtain rfl := Subsingleton.elim i j; simp
      refine ⟨eq ▸ PosDef.diagonal ha.diag_pos, fun i j ne ↦ (ne (Subsingleton.elim i j)).elim, ?_⟩
      intro i; rw [inv_subsingleton]
      simpa [diagonal_apply, Ring.inverse_eq_inv] using ha.diag_pos i
    · have nt : Nontrivial ι := not_subsingleton_iff_nontrivial.mp small
      obtain ⟨i, j, ij⟩ := exists_pair_ne ι
      let pairs := Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2)
      have nonempty : pairs.Nonempty := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij⟩⟩
      obtain ⟨⟨a, b⟩, hab, low⟩ := Finset.exists_min_image pairs (fun p ↦ A p.1 p.2) nonempty
      have ab : a ≠ b := (Finset.mem_filter.mp hab).2
      let c := A a b
      have le (i j) (ij : i ≠ j) : c ≤ A i j :=
        low (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij⟩)
      have lt (i) : c < A i i := by
        obtain ⟨j, hj⟩ := exists_ne i; exact (le i j hj.symm).trans_lt (ha.strict hj.symm)
      have least (i j) : c ≤ A i j := by
        by_cases h : i = j
        · exact h ▸ (lt j).le
        · exact le i j h
      let p (i : ι) := c < A a i
      have pa : p a := lt a
      have pb : ¬ p b := lt_irrefl c
      have cross (i : {k // p k}) (j : {k // ¬ p k}) : A i j = c := by
        refine le_antisymm (le_of_not_gt fun h ↦ j.property ?_) (least _ _)
        exact (lt_min i.property h).trans_le (ha.min_le a j i)
      let B (i j : ι) := A i j - c
      have restricted (q : ι → Prop) :
          IsStrictlyUltrametric (of fun (i j : {k // q k}) ↦ B i j) := by
        refine ⟨IsSymm.ext (fun i j ↦ by dsimp [B]; rw [ha.symm.apply]),
          fun i j ↦ sub_nonneg.mpr (least i j), fun i ↦ sub_pos.mpr (lt i), ?_, ?_⟩
        · intro i j h; exact sub_lt_sub_right (ha.strict (fun e ↦ h (Subtype.ext e))) _
        · intro i j k; change min (A i k - c) (A k j - c) ≤ A i j - c
          rw [min_sub_sub_right]; exact sub_le_sub_right (ha.min_le _ _ _) _
      let B₁ := of fun (i j : {k // p k}) ↦ B i j
      let B₂ := of fun (i j : {k // ¬ p k}) ↦ B i j
      have g₁ : Good B₁ := ih _ (size ▸ Fintype.card_subtype_lt pb) _ (restricted p) rfl
      have g₂ : Good B₂ :=
        ih _ (size ▸ Fintype.card_subtype_lt (not_not.mpr pa)) _ (restricted _) rfl
      let e := Equiv.sumCompl p
      apply transport e
      let W : M ({k // p k} ⊕ {k // ¬p k}) := vecMulVec 1 1
      have eq : A.submatrix e e = fromBlocks B₁ 0 0 B₂ + c • W := by
        ext (i | i) (j | j)
        · simp [e, B₁, B, W]
        · simp [e, W, cross]
        · simp [e, W, ha.symm.apply (j : ι) (i : ι), cross]
        · simp [e, B₂, B, W]
      rw [eq]; exact update (blocks g₁ g₂) (ha.nonneg _ _)

end StrictUltrametric

/-- **Strictly ultrametric matrices have strictly diagonally dominant Stieltjes inverses.**
A finite real strictly ultrametric matrix is positive definite. Its inverse is positive definite,
has nonpositive off-diagonal entries and strictly positive row sums; in particular its diagonal
strictly exceeds the sum of the absolute off-diagonal entries in each row.

Source: J. L. Stuart, *A polynomial time spectral decomposition test for certain classes of
inverse M-matrices*, Electron. J. Linear Algebra 3 (1998), 129–141,
[§2, p. 130, before Theorem 2.2](https://emis.de/ft/34222#page=2), states the inverse M-matrix
property and strict positivity of the inverse applied to the all-ones vector, crediting
Martínez, Michon and San Martín [5] (not read). The positive-definiteness conclusions and the
empty and singleton cases are proved here. -/
public theorem IsStrictlyUltrametric.posDef_inverse_stieltjes {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (h : A.IsStrictlyUltrametric) :
    A.PosDef ∧ A⁻¹.PosDef ∧ A⁻¹.IsZMatrix ∧
      (∀ i, 0 < ∑ j, A⁻¹ i j) ∧ ∀ i, ∑ j ∈ Finset.univ.erase i, |A⁻¹ i j| < A⁻¹ i i := by
  obtain ⟨p, z, r⟩ := StrictUltrametric.result _ A h rfl
  refine ⟨p, p.inv, z, r, fun i ↦ ?_⟩
  have row := r i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A⁻¹ i j) (Finset.mem_univ i)] at row
  have off : ∑ j ∈ Finset.univ.erase i, |A⁻¹ i j| = -∑ j ∈ Finset.univ.erase i, A⁻¹ i j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦
      abs_of_nonpos (z i j (Finset.ne_of_mem_erase hj).symm)
  rw [off]; linarith

end Matrix
