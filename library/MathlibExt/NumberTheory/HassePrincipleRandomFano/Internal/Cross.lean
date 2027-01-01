/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cross products over a commutative ring and Gram determinants over the reals
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoCross

open Matrix

variable {n : ℕ} {R : Type*}

/-- The square matrix with rows `u` and last row `y`. -/
def withLast (u : Fin n → Fin (n + 1) → R) (y : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun r => Fin.lastCases y u r

private lemma withLast_last (u : Fin n → Fin (n + 1) → R) (y : Fin (n + 1) → R) (j : Fin (n + 1)) :
    withLast u y (Fin.last n) j = y j := by
  simp [withLast]

private lemma withLast_castSucc (u : Fin n → Fin (n + 1) → R) (y : Fin (n + 1) → R) (r : Fin n)
    (j : Fin (n + 1)) : withLast u y r.castSucc j = u r j := by
  simp [withLast]

variable [CommRing R]

/-- The cross product of `n` vectors in `R^(n+1)`. -/
def cross (u : Fin n → Fin (n + 1) → R) : Fin (n + 1) → R :=
  fun i => (withLast u (Pi.single i 1)).det

/-- Over a commutative ring, dotting `y` with the cross product gives the determinant with last row
`y`. -/
private lemma dot_cross (u : Fin n → Fin (n + 1) → R) (y : Fin (n + 1) → R) :
    ∑ i, y i * cross u i = (withLast u y).det := by
  classical
  rw [Matrix.det_succ_row _ (Fin.last n)]
  unfold cross
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [Finset.sum_eq_single i]
  · have hs : ∀ j : Fin n, ∀ k : Fin n,
        (withLast u (Pi.single i 1)).submatrix (Fin.last n).succAbove i.succAbove j k =
          (withLast u y).submatrix (Fin.last n).succAbove i.succAbove j k := by
      intro j k
      simp [withLast, Fin.succAbove_last]
    have hsub : (withLast u (Pi.single i 1)).submatrix (Fin.last n).succAbove i.succAbove =
        (withLast u y).submatrix (Fin.last n).succAbove i.succAbove := Matrix.ext hs
    rw [withLast_last, withLast_last, Pi.single_eq_same, mul_one, hsub]
    ring
  · intro j _ hj
    rw [withLast_last, Pi.single_eq_of_ne hj]; ring
  · simp

/-- Over a commutative ring, each input row has zero dot product with the cross product. -/
private lemma cross_dot_self (u : Fin n → Fin (n + 1) → R) (k : Fin n) :
    ∑ i, u k i * cross u i = 0 := by
  rw [dot_cross]
  apply Matrix.det_zero_of_row_eq (i := k.castSucc) (j := Fin.last n)
  · exact (Fin.castSucc_lt_last k).ne
  · funext j; rw [withLast_castSucc, withLast_last]

/-- Over a commutative ring, if the last row vanishes off its last entry, the determinant is that
entry times its principal minor. -/
private lemma det_last_row_corner (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ j : Fin n, G (Fin.last n) j.castSucc = 0) :
    G.det = G (Fin.last n) (Fin.last n) * (G.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  rw [Finset.sum_eq_zero fun j _ => by rw [h j]; ring, zero_add]
  simp only [Fin.succAbove_last, Fin.val_last]
  rw [show (-1 : R) ^ (n + n) = 1 by rw [← two_mul, pow_mul]; simp]
  ring

/-- Over an integral domain, if the dot product of `cross b` with itself is nonzero, the dot product
of `cross a` and `cross b` is the determinant of the matrix of pairwise dot products. -/
private lemma cross_dot_cross [IsDomain R] (a b : Fin n → Fin (n + 1) → R)
    (hb : ∑ i, cross b i * cross b i ≠ 0) :
    ∑ i, cross a i * cross b i = (Matrix.of fun i k => ∑ j, a i j * b k j).det := by
  set cb := cross b
  have hMa : (withLast a cb).det = ∑ i, cross a i * cb i := by
    rw [← dot_cross]; exact Finset.sum_congr rfl fun i _ => by ring
  have hMb : (withLast b cb).det = ∑ i, cb i * cb i := by
    rw [← dot_cross]
  have hprod : (withLast a cb * (withLast b cb)ᵀ).det =
      (∑ i, cb i * cb i) * (Matrix.of fun i k => ∑ j, a i j * b k j).det := by
    rw [det_last_row_corner]
    · congr 1
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, withLast_last]
      · congr 1
        ext i k
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
          withLast_castSucc, Matrix.of_apply]
    · intro j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, withLast_last, withLast_castSucc]
      rw [← cross_dot_self b j]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [Matrix.det_mul, Matrix.det_transpose, hMa, hMb] at hprod
  have hne : ∑ i, cb i * cb i ≠ 0 := hb
  exact mul_right_cancel₀ hne (by rw [mul_comm (∑ i, cb i * cb i)] at hprod; exact hprod)

section Real

variable {u a : Fin n → Fin (n + 1) → ℝ}

/-- For a real square matrix with independent first `n` rows, vanishing determinant puts its last
row in their span. -/
private lemma mem_span_of_det_eq_zero (ha : LinearIndependent ℝ a) {y : Fin (n + 1) → ℝ}
    (h : (withLast a y).det = 0) : y ∈ Submodule.span ℝ (Set.range a) := by
  classical
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hsum : ∑ r, v r • (withLast a y r) = 0 := by
    ext j
    have := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
  rw [Fin.sum_univ_castSucc] at hsum
  have hrows : ∀ r : Fin n, withLast a y r.castSucc = a r := fun r => by
    funext j; exact withLast_castSucc a y r j
  have hlast : withLast a y (Fin.last n) = y := by funext j; exact withLast_last a y j
  simp only [hrows, hlast] at hsum
  by_cases hl : v (Fin.last n) = 0
  · exfalso
    apply hv0
    have h0 : ∑ r : Fin n, v r.castSucc • a r = 0 := by simpa [hl] using hsum
    have := (Fintype.linearIndependent_iff.mp ha) (fun r => v r.castSucc) h0
    funext r
    refine Fin.lastCases ?_ (fun r => ?_) r
    · exact hl
    · exact this r
  · have hy : y = ∑ r : Fin n, (-(v (Fin.last n))⁻¹ * v r.castSucc) • a r := by
      have : v (Fin.last n) • y = -∑ r : Fin n, v r.castSucc • a r := by
        exact (add_eq_zero_iff_neg_eq.mp hsum).symm
      calc y = (v (Fin.last n))⁻¹ • (v (Fin.last n) • y) := by
            rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
        _ = _ := by
            rw [this, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [smul_smul, ← neg_smul, neg_mul]
    rw [hy]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- The cross product of `n` independent real vectors in dimension `n + 1` is nonzero. -/
private lemma cross_ne_zero (ha : LinearIndependent ℝ a) : cross a ≠ 0 := by
  intro h0
  have hall : ∀ y : Fin (n + 1) → ℝ, y ∈ Submodule.span ℝ (Set.range a) := by
    intro y
    apply mem_span_of_det_eq_zero ha
    rw [← dot_cross, h0]; simp
  have htop : Submodule.span ℝ (Set.range a) = ⊤ := eq_top_iff.mpr fun y _ => hall y
  have h1 := finrank_span_eq_card ha
  rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
  omega

private lemma cross_sq_ne_zero (ha : LinearIndependent ℝ a) : ∑ i, cross a i * cross a i ≠ 0 := by
  intro h0
  apply cross_ne_zero ha
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (cross a j))).mp h0 i
    (Finset.mem_univ i)
  simpa using mul_self_eq_zero.mp h

/-- A real vector in dimension `n + 1` orthogonal to `n` independent vectors and their cross product
vanishes. -/
private lemma eq_zero_of_perp (ha : LinearIndependent ℝ a) {r : Fin (n + 1) → ℝ}
    (hr : ∀ k, ∑ i, a k i * r i = 0) (hc : ∑ i, r i * cross a i = 0) : r = 0 := by
  have hdet : (withLast a r).det = 0 := by rw [← dot_cross]; exact hc
  have hmem := mem_span_of_det_eq_zero ha hdet
  have hself : ∑ i, r i * r i = 0 := by
    obtain ⟨c, hcr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    calc ∑ i, r i * r i = ∑ i, (∑ k, c k * a k i) * r i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcr]; simp [Finset.sum_apply]
      _ = ∑ k, c k * ∑ i, a k i * r i := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hr]
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (r j))).mp hself i
    (Finset.mem_univ i)
  simpa using mul_self_eq_zero.mp h

end Real

section Gram

/-- The Gram matrix of a family of vectors. -/
noncomputable def gramMat {m k : ℕ} (w : Fin m → Fin k → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ l, w i l * w j l

private lemma lastCases_eq_snoc {m k : ℕ} (w : Fin m → Fin k → ℝ) (x : Fin k → ℝ) :
    (Fin.lastCases x w : Fin (m + 1) → Fin k → ℝ) = Fin.snoc w x := by
  funext r
  refine Fin.lastCases ?_ (fun r => ?_) r
  · simp
  · simp

/-- For an independent family `w` of `m` real vectors in dimension `m + 2`, with `x` orthogonal to
every member and `x · x' = 1`, the Gram determinant of `x` and the cross product of `w` followed by
`x'` is `det Gram(w)`. -/
theorem gram_cross {m : ℕ} (w : Fin m → Fin (m + 2) → ℝ) (x x' : Fin (m + 2) → ℝ)
    (hwx : ∀ k, ∑ i, w k i * x i = 0) (hxx' : ∑ i, x i * x' i = 1) (hw : LinearIndependent ℝ w) :
    (∑ i, x i * x i) * (∑ i, cross (Fin.lastCases x' w) i * cross (Fin.lastCases x' w) i) -
      (∑ i, x i * cross (Fin.lastCases x' w) i) ^ 2 = (gramMat w).det := by
  set u : Fin (m + 1) → Fin (m + 2) → ℝ := Fin.lastCases x' w
  set a : Fin (m + 1) → Fin (m + 2) → ℝ := Fin.lastCases x w
  set z := cross u
  set c := cross a
  have hx0 : ∑ i, x i * x i ≠ 0 := by
    intro h0
    have : x = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h0 i
        (Finset.mem_univ i)
      simpa using mul_self_eq_zero.mp h
    rw [this] at hxx'; simp at hxx'
  have ha : LinearIndependent ℝ a := by
    simp only [a]
    rw [lastCases_eq_snoc, linearIndependent_finSnoc]
    refine ⟨hw, fun hmem => hx0 ?_⟩
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    calc ∑ i, x i * x i = ∑ i, (∑ k, cc k * w k i) * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcc]; simp [Finset.sum_apply]
      _ = ∑ k, cc k * ∑ i, w k i * x i := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hwx]
  have hwc : ∀ k, ∑ i, w k i * c i = 0 := fun k => by
    have := cross_dot_self a k.castSucc; simpa [a] using this
  have hxc : ∑ i, x i * c i = 0 := by
    have := cross_dot_self a (Fin.last m); simpa [a] using this
  have hwz : ∀ k, ∑ i, w k i * z i = 0 := fun k => by
    have := cross_dot_self u k.castSucc; simpa [u] using this
  have hc2 := cross_sq_ne_zero ha
  -- |c|² = |x|² det G
  have hcc : ∑ i, c i * c i = (∑ i, x i * x i) * (gramMat w).det := by
    rw [cross_dot_cross a a hc2, det_last_row_corner]
    · congr 1
      · simp [a]
      · congr 1; ext i k; simp [a, gramMat]
    · intro j; simp only [Matrix.of_apply]; simpa [a, mul_comm] using hwx j
  -- c · z = det G
  have hzc : ∑ i, z i * c i = (gramMat w).det := by
    rw [cross_dot_cross u a hc2, ← Matrix.det_transpose, det_last_row_corner]
    · have e1 : (Matrix.of fun i k => ∑ j, u i j * a k j)ᵀ (Fin.last m) (Fin.last m) = 1 := by
        rw [Matrix.transpose_apply, Matrix.of_apply]
        simp only [u, a, Fin.lastCases_last]
        rw [← hxx']; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, one_mul]
      congr 1; ext i k
      rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
      simp only [u, a, Fin.lastCases_castSucc, gramMat, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · intro j; simp only [Matrix.transpose_apply, Matrix.of_apply]; simpa [u, a] using hwx j
  have hG : (gramMat w).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcc; exact hc2 hcc
  -- decomposition of z
  set α := (∑ i, z i * x i) / (∑ i, x i * x i)
  set β := (∑ i, z i * c i) / (∑ i, c i * c i)
  have hdec : z = fun i => α * x i + β * c i := by
    have h0 := eq_zero_of_perp ha (r := fun i => z i - α * x i - β * c i) (fun k => by
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [a, Fin.lastCases_last]
        have e : ∑ i, x i * (z i - α * x i - β * c i) =
            ∑ i, z i * x i - α * ∑ i, x i * x i - β * ∑ i, x i * c i := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · exact Finset.sum_congr rfl fun i _ => by ring
            · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, hxc, show α * ∑ i, x i * x i = ∑ i, z i * x i from div_mul_cancel₀ _ hx0]; ring
      · simp only [a, Fin.lastCases_castSucc]
        have e : ∑ i, w k i * (z i - α * x i - β * c i) =
            ∑ i, w k i * z i - α * ∑ i, w k i * x i - β * ∑ i, w k i * c i := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, hwz, hwx, hwc]; ring) (by
      have e : ∑ i, (z i - α * x i - β * c i) * c i =
          ∑ i, z i * c i - α * ∑ i, x i * c i - β * ∑ i, c i * c i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hxc, show β * ∑ i, c i * c i = ∑ i, z i * c i from div_mul_cancel₀ _ hc2]; ring)
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    linarith
  -- the computation
  have hz2 : ∑ i, z i * z i = α ^ 2 * ∑ i, x i * x i + β ^ 2 * ∑ i, c i * c i := by
    rw [hdec]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ i, α * x i * (α * x i) = α ^ 2 * ∑ i, x i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, α * x i * (β * c i) = α * β * ∑ i, x i * c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, β * c i * (α * x i) = α * β * ∑ i, x i * c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∑ i, β * c i * (β * c i) = β ^ 2 * ∑ i, c i * c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, e4, hxc]; ring
  have hxz : ∑ i, x i * z i = α * ∑ i, x i * x i := by
    rw [hdec]
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ i, x i * (α * x i) = α * ∑ i, x i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, x i * (β * c i) = β * ∑ i, x i * c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, hxc]; ring
  rw [hz2, hxz]
  have hβ : β = (gramMat w).det / ((∑ i, x i * x i) * (gramMat w).det) := by
    simp only [β]; rw [hzc, hcc]
  rw [hβ, hcc]
  have hx0' : ∑ i, x i ^ 2 ≠ 0 := by simpa [sq] using hx0
  field_simp
  ring

/-- The Gram determinant of `m` independent real vectors in dimension `m + 2` orthogonal to a
nonzero vector `x` is positive. -/
theorem gramMat_det_pos {m : ℕ} (w : Fin m → Fin (m + 2) → ℝ) (x : Fin (m + 2) → ℝ)
    (hx0 : ∑ i, x i * x i ≠ 0) (hwx : ∀ k, ∑ i, w k i * x i = 0) (hw : LinearIndependent ℝ w) :
    0 < (gramMat w).det := by
  set a : Fin (m + 1) → Fin (m + 2) → ℝ := Fin.lastCases x w
  have ha : LinearIndependent ℝ a := by
    simp only [a]
    rw [lastCases_eq_snoc, linearIndependent_finSnoc]
    refine ⟨hw, fun hmem => hx0 ?_⟩
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    calc ∑ i, x i * x i = ∑ i, (∑ k, cc k * w k i) * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcc]; simp [Finset.sum_apply]
      _ = ∑ k, cc k * ∑ i, w k i * x i := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hwx]
  have hc2 := cross_sq_ne_zero ha
  have hcc : ∑ i, cross a i * cross a i = (∑ i, x i * x i) * (gramMat w).det := by
    rw [cross_dot_cross a a hc2, det_last_row_corner]
    · congr 1
      · simp [a]
      · congr 1; ext i k; simp [a, gramMat]
    · intro j; simp only [Matrix.of_apply]; simpa [a, mul_comm] using hwx j
  have hpos : 0 < ∑ i, cross a i * cross a i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hc2)
  have hxpos : 0 < ∑ i, x i * x i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hx0)
  rw [hcc] at hpos
  exact pos_of_mul_pos_right hpos hxpos.le

end Gram

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoCross
