/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.SimplexVolumeDeterminant
public import MathlibExt.Analysis.Convex.MaximumVolumeSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cayley–Menger determinant and simplex volume

`SimplexCM.formula` computes the determinant from the Lebesgue volume, including the
singular case. The Schur complement at the border and the first vertex reduces the
determinant to that of the edge Gram matrix. No inverse of the edge matrix is needed.
-/

open Matrix MeasureTheory MathlibExt.Analysis.Convex.MaximumVolumeSimplex

noncomputable section

namespace SimplexCM

variable {n : ℕ}

/-- An ordered family of $n+1$ points in real coordinate $n$-space. -/
public abbrev Points (n : ℕ) := Fin (n + 1) → Fin n → ℝ

/-- Squared Euclidean distance between vertices $i$ and $j$, using the $\ell^2$ norm. -/
@[expose] public def distSq (p : Points n) (i j : Fin (n + 1)) : ℝ :=
  ‖(WithLp.toLp 2 (p i) : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 (p j)‖ ^ 2

/-- The squared-distance matrix bordered by ones, with zero at the border's corner.
The index `none` denotes the border, and `some i` denotes vertex $i$. -/
@[expose] public def full (p : Points n) : Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => 0
    | some a, some b => distSq p a b
    | _, _ => 1

/-- The Cayley–Menger determinant of the ordered points $p$. -/
@[expose] public def cm (p : Points n) : ℝ := (full p).det

/-- Real-valued Lebesgue measure of the convex hull of the points. -/
@[expose] public def vol (p : Points n) : ℝ := (volume (convexHull ℝ (Set.range p))).toReal

/-- The matrix with entries $u_i+u_j-D_{ij}$ for a vector $u$ and a square matrix $D$. -/
@[expose] public def polarBlock (u : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u i + u j - D i j

/-- The matrix $H$ of squared-distance differences $d_{0i}^2+d_{0j}^2-d_{ij}^2$,
indexed by the vertices after vertex zero. -/
@[expose] public def polar (p : Points n) : Matrix (Fin n) (Fin n) ℝ :=
  polarBlock (fun i ↦ distSq p 0 i.succ) (Matrix.of fun i j ↦ distSq p i.succ j.succ)

private def corner : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private def strip (u : Fin n → ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else u j

private theorem schur (u : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    (fromBlocks corner (strip u) (strip u)ᵀ D).det = (-1 : ℝ) ^ (n + 1) * (polarBlock u D).det := by
  have hinv : corner * corner = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [corner, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  let : Invertible corner := ⟨corner, hinv, hinv⟩
  have hdet : corner.det = -1 := by norm_num [det_fin_two, corner]
  have hblock : D - (strip u)ᵀ * corner * strip u = -polarBlock u D := by
    ext i j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, strip, corner, polarBlock]
  rw [det_fromBlocks₁₁, invOf_eq_left_inv hinv, hdet, hblock, det_neg, Fintype.card_fin, pow_succ]
  ring

private def vertex : Fin 2 ⊕ Fin n ≃ Option (Fin (n + 1)) where
  toFun := Sum.elim (fun i ↦ if i = 0 then none else some 0) (fun i ↦ some i.succ)
  invFun := fun o ↦ o.elim (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr)
  left_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · simp
  right_inv := by
    rintro (_ | i)
    · rfl
    · cases i using Fin.cases <;> simp

/-- The bordered determinant is $(-1)^{n+1}\det H$ for any family of points. -/
public theorem cm_eq (p : Points n) : cm p = (-1 : ℝ) ^ (n + 1) * (polar p).det := by
  let u := fun i : Fin n ↦ distSq p 0 i.succ
  let D := Matrix.of fun i j : Fin n ↦ distSq p i.succ j.succ
  have h : fromBlocks corner (strip u) (strip u)ᵀ D = (full p).submatrix vertex vertex := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [full, vertex, corner, distSq]
    · fin_cases i <;> simp [full, vertex, strip, u]
    · fin_cases j <;> simp [full, vertex, strip, u, distSq, norm_sub_rev]
    · rfl
  rw [cm, ← det_submatrix_equiv_self vertex, ← h, schur]
  rfl

/-- $H$ equals twice the Gram matrix of the edge vectors $p_i-p_0$, even for dependent edges. -/
public theorem gram (p : Points n) : polar p = (2 : ℝ) • ((edgeMat p)ᵀ * edgeMat p) := by
  ext i j
  simp only [polar, polarBlock, distSq, edgeMat, of_apply, EuclideanSpace.real_norm_sq_eq,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, PiLp.sub_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem volume_and_zero (hn : 1 ≤ n) (p : Points n) :
    vol p = |(edgeMat p).det| / (n.factorial : ℝ) ∧
    ((edgeMat p).det = 0 ↔ ¬AffineIndependent ℝ p) := by
  obtain ⟨hv, _, hz⟩ := volume_convexHull_fin_succ_eq_det_and_eq_zero_iff hn p
  constructor
  · rw [vol, hv, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  · simpa [edgeMat, ENNReal.div_eq_zero_iff, ENNReal.ofReal_eq_zero] using hz

/-- **Cayley–Menger volume formula.** For $n \ge 1$ and any $n+1$ points in $\mathbb R^n$,
let $V$ be the Lebesgue measure of their convex hull. Border the matrix of squared Euclidean
distances by a row and a column of ones with zero at their intersection. The determinant
is $(-1)^{n+1} 2^n (n!)^2 V^2$. It vanishes exactly for affinely dependent points. Otherwise
multiplying it by $(-1)^{n+1}$ gives a strictly positive number.

Source: [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (Theorem 34.5, proof in
§41.6)][pak2010geometry] (not read; unverified).

Source: Wikipedia, *Cayley–Menger determinant*, revision 1368189119 (7 August 2026),
section Definition (not read; unverified).

Source: [F. Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*
(2025–26, Exercise E.14(7)(i)–(iv), pp. 52, 67–68)][paulin2025agregation] (not read; unverified). -/
public theorem formula (hn : 1 ≤ n) (p : Points n) :
    cm p = (-1 : ℝ) ^ (n + 1) * 2 ^ n * (n.factorial : ℝ) ^ 2 * vol p ^ 2 ∧
    (cm p = 0 ↔ ¬AffineIndependent ℝ p) ∧
    (AffineIndependent ℝ p → 0 < (-1 : ℝ) ^ (n + 1) * cm p) := by
  obtain ⟨hv, hz⟩ := volume_and_zero hn p
  have hcm : cm p = (-1 : ℝ) ^ (n + 1) * 2 ^ n * (edgeMat p).det ^ 2 := by
    rw [cm_eq, gram, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_transpose]
    ring
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨?_, ?_, ?_⟩
  · rw [hcm, hv, div_pow, sq_abs]
    field_simp
  · rw [hcm, ← hz]
    simp
  · intro ha
    have hne : (edgeMat p).det ≠ 0 := fun h ↦ hz.mp h ha
    rw [hcm, ← mul_assoc, ← mul_assoc, ← sq, ← pow_mul, mul_comm (n + 1), pow_mul]
    positivity

/-- For the matrices $A,B$ with rows $(p_i,1)$ and $(p_i,0)$, respectively, the absolute
value of $\det A$ is $n!$ times the convex hull volume when $n \ge 1$. The entries of
$AA^T$ are those of $BB^T$ plus one. Writing $C=BB^T$, the squared distance between
vertices $i,j$ in the Cayley–Menger matrix is $C_{ii}+C_{jj}-2C_{ij}$. -/
public theorem homogeneous (hn : 1 ≤ n) (p : Points n) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i ↦ Fin.snoc (p i) 1
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i ↦ Fin.snoc (p i) 0
    |A.det| = (n.factorial : ℝ) * vol p ∧
    ∀ i j, (A * Aᵀ) i j = (B * Bᵀ) i j + 1 ∧
      full p (some i) (some j) = (B * Bᵀ) i i + (B * Bᵀ) j j - 2 * (B * Bᵀ) i j := by
  intro A B
  constructor
  · have hA : A = (homMat p)ᵀ.submatrix (Equiv.refl _) (finRotate (n + 1)) := by
      ext i j
      simp only [A, of_apply, Fin.snoc_eq_cons_rotate]
      rfl
    rw [hA, abs_det_submatrix_equiv_equiv, det_transpose, det_homMat_eq_det_edgeMat,
      (volume_and_zero hn p).1]
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    field_simp
  · intro i j
    constructor
    · simp only [A, B, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one, mul_zero, add_zero]
    · simp only [B, full, of_apply, distSq, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
        Matrix.mul_apply, transpose_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Permuting vertices preserves the Cayley–Menger determinant. -/
public theorem relabel (p : Points n) (σ : Equiv.Perm (Fin (n + 1))) : cm (p ∘ σ) = cm p := by
  have h : full (p ∘ σ) = (full p).submatrix (Equiv.optionCongr σ) (Equiv.optionCongr σ) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [cm, cm, h, det_submatrix_equiv_self]

/-- **Heron's formula in coordinates.** For three planar points, let $a^2,b^2,c^2$ be their
squared distances in the order $01,02,12$. With $s=(a+b+c)/2$, their convex hull has area
$\sqrt{s(s-a)(s-b)(s-c)}$. This includes collinear points and requires no choice of signs
for $a,b,c$. The identity for this measure is derived here.

Source: [The Mathlib Community, *Mathlib* (Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub,
Mathlib/Geometry/Euclidean/Volume/Triangle.lean, line 76, nondegenerate case)][mathlib-v4-36-0]
(not read; unverified). -/
public theorem heron (p : Points 2) (a b c : ℝ) (ha : distSq p 0 1 = a ^ 2)
    (hb : distSq p 0 2 = b ^ 2) (hc : distSq p 1 2 = c ^ 2) :
    let s := (a + b + c) / 2
    vol p = Real.sqrt (s * (s - a) * (s - b) * (s - c)) := by
  intro s
  have h := (formula (n := 2) (by decide) p).1
  have hdiag (i : Fin 3) : distSq p i i = 0 := by simp [distSq]
  have hrev : distSq p 2 1 = c ^ 2 := by rw [← hc, distSq, distSq, norm_sub_rev]
  rw [cm_eq, det_fin_two] at h
  norm_num [polar, polarBlock, ha, hb, hc, hdiag, hrev, Nat.factorial] at h
  have hs : s * (s - a) * (s - b) * (s - c) = vol p ^ 2 := by
    dsimp only [s]
    linarith
  rw [hs, Real.sqrt_sq (show 0 ≤ vol p from ENNReal.toReal_nonneg)]

/-- The polar matrix $H$ for six tetrahedron edge lengths in the order $01,02,03,12,13,23$. -/
@[expose] public def tetra (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  polarBlock ![a ^ 2, b ^ 2, c ^ 2]
    !![0, d ^ 2, e ^ 2; d ^ 2, 0, f ^ 2; e ^ 2, f ^ 2, 0]

/-- For four points in three dimensions with squared lengths $a^2,b^2,c^2,d^2,e^2,f^2$
on edges $01,02,03,12,13,23$, respectively, the determinant of the resulting polar matrix
is $288$ times the square of their convex hull volume. -/
public theorem tetrahedron (p : Points 3) (a b c d e f : ℝ)
    (h01 : distSq p 0 1 = a ^ 2) (h02 : distSq p 0 2 = b ^ 2) (h03 : distSq p 0 3 = c ^ 2)
    (h12 : distSq p 1 2 = d ^ 2) (h13 : distSq p 1 3 = e ^ 2) (h23 : distSq p 2 3 = f ^ 2) :
    (tetra a b c d e f).det = 288 * vol p ^ 2 := by
  have hdiag (i : Fin 4) : distSq p i i = 0 := by simp [distSq]
  have hrev (i j : Fin 4) : distSq p i j = distSq p j i := by rw [distSq, distSq, norm_sub_rev]
  have heq : polar p = tetra a b c d e f := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [polar, tetra, polarBlock, hdiag, hrev 2 1, hrev 3 1, hrev 3 2,
        h01, h02, h03, h12, h13, h23]
  have h := (formula (n := 3) (by decide) p).1
  rw [cm_eq, heq] at h
  norm_num [Nat.factorial] at h
  exact h

/-- Two edges of length two and four of length three give $\det H=846$ when the short edges
are $01,02$ but $\det H=896$ when they are $01,23$. -/
public theorem examples : (tetra 2 2 3 3 3 3).det = 846 ∧ (tetra 2 3 3 3 3 2).det = 896 := by
  norm_num [tetra, polarBlock, det_fin_three]

end SimplexCM
