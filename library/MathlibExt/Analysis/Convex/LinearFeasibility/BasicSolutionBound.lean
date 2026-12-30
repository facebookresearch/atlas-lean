/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded rational basic solutions of integer systems in standard form

Let $M$ be an integer $p \times q$ matrix and $d$ an integer vector whose entries all have
absolute value at most $K$. If the system $M y = d$, $y \ge 0$ has a real solution, then it has a
rational solution whose coordinates are at most $(q (p K^2 + 1))^q$
(`exists_rat_nonneg_eq_bounded`, and `exists_rat_nonneg_eq_bounded'` for rows and columns indexed
by arbitrary finite sets).

The proof takes a basic solution $y$, that is, one for which every vector in the kernel of $M$
that vanishes outside the support $S$ of $y$ is zero (`exists_basic_optimal`, applied with the
zero objective); such a solution is rational. Let $D$ be the diagonal $0/1$ matrix of $S$. Then
the integer matrix $G = D M^\top M D + (I - D)$ is nonsingular and $G y = D M^\top d$. By Cramer's
rule each coordinate is $y_j = \det G_j / \det G$, where $G_j$ is $G$ with column $j$ replaced by
$D M^\top d$. Since $\det G$ is a nonzero integer, $y_j \le |\det G_j|$, and the Leibniz expansion
of the determinant (Mathlib's `Matrix.det_le`) bounds $|\det G_j|$ by
$q! \, (p K^2 + 1)^q \le (q (p K^2 + 1))^q$.

This is the Cramer's rule argument by which Grötschel, Lovász and Schrijver bound the vertices of a
polyhedron $\{x : C x \le d\}$ with integer data (Lemma (3.1.33)), here applied to basic solutions
of a system in standard form through the nonsingular Gram system above.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.1, Lemma (3.1.33) and its proof, pp. 76–77; §6.2, Lemma (6.2.4)(a) and its proof,
  p. 164)][grotschel1988geometric]
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LinearFeasibility

open scoped Matrix
open Matrix MathlibExt.Analysis.Convex.LPBasic

/-! ### The masked Gram system -/

section Gram

variable {κ ι R : Type*} [Fintype κ] [CommRing R]

-- The Gram matrix `Aᵀ A` on the coordinates satisfying `P`, padded by the identity elsewhere.
private def maskedGram [DecidableEq ι] (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P] :
    Matrix ι ι R :=
  fun s t ↦ if P s ∧ P t then (Aᵀ * A) s t else if s = t then 1 else 0

-- The right-hand side `Aᵀ b` on the coordinates satisfying `P`, and `0` elsewhere.
private def maskedRhs (A : Matrix κ ι R) (b : κ → R) (P : ι → Prop) [DecidablePred P] :
    ι → R :=
  fun s ↦ if P s then (Aᵀ *ᵥ b) s else 0

private theorem maskedGram_map [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P] :
    (maskedGram A P).map f = maskedGram (A.map f) P := by
  ext s t
  have hm : ((A.map f)ᵀ * A.map f) s t = f ((Aᵀ * A) s t) := by
    rw [← transpose_map, ← Matrix.map_mul, map_apply]
  simp only [maskedGram, map_apply, hm]
  split_ifs <;> simp

private theorem maskedRhs_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix κ ι R)
    (b : κ → R) (P : ι → Prop) [DecidablePred P] :
    f ∘ maskedRhs A b P = maskedRhs (A.map f) (f ∘ b) P := by
  funext s
  have hm : ((A.map f)ᵀ *ᵥ (f ∘ b)) s = f ((Aᵀ *ᵥ b) s) := by
    rw [← transpose_map]
    exact (RingHom.map_mulVec f Aᵀ b s).symm
  simp only [Function.comp_apply, maskedRhs, hm]
  split_ifs <;> simp

-- A solution of `A y = b` that vanishes off `P` solves the masked Gram system.
private theorem maskedGram_mulVec [Fintype ι] [DecidableEq ι] (A : Matrix κ ι R) (b : κ → R)
    (P : ι → Prop) [DecidablePred P] {y : ι → R} (hy : A *ᵥ y = b)
    (hP : ∀ t, ¬ P t → y t = 0) :
    maskedGram A P *ᵥ y = maskedRhs A b P := by
  funext s
  by_cases hs : P s
  · simp only [maskedRhs, hs, ↓reduceIte]
    rw [← hy, mulVec_mulVec]
    simp only [mulVec, dotProduct, maskedGram, hs, true_and]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : P t
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, hP t ht, mul_zero]
  · simp [mulVec, dotProduct, maskedGram, maskedRhs, hs, hP s hs]

-- Over an ordered ring, a kernel vector of the masked Gram matrix vanishes off `P` and lies in
-- the kernel of `A`.
private theorem maskedGram_mulVec_eq_zero [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P]
    {v : ι → R} (hv : maskedGram A P *ᵥ v = 0) : (∀ t, ¬ P t → v t = 0) ∧ A *ᵥ v = 0 := by
  have hoff : ∀ t, ¬ P t → v t = 0 := by
    intro t ht
    simpa [mulVec, dotProduct, maskedGram, ht] using congrFun hv t
  refine ⟨hoff, ?_⟩
  have hon : ∀ s, P s → ((Aᵀ * A) *ᵥ v) s = 0 := by
    intro s hs
    have h : (maskedGram A P *ᵥ v) s = 0 := by rw [hv]; rfl
    rw [← h]
    simp only [mulVec, dotProduct, maskedGram, hs, true_and]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : P t
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, hoff t ht, mul_zero]
  have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    have e : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose]
    rw [e]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : P s
    · rw [hon s hs, mul_zero]
    · rw [hoff s hs, zero_mul]
  exact dotProduct_self_eq_zero.mp hdot

end Gram

/-! ### Bounded rational basic solutions -/

-- Integer entries of absolute value at most `K` give Gram entries of absolute value at most
-- `card κ * K ^ 2`.
private theorem abs_sum_mul_le {κ ι : Type*} [Fintype κ] (A : Matrix κ ι ℤ) (b : κ → ℤ) (K : ℕ)
    (hA : ∀ k j, |A k j| ≤ K) (hb : ∀ k, |b k| ≤ K) (s : ι) :
    |∑ k, A k s * b k| ≤ Fintype.card κ * K ^ 2 := by
  calc |∑ k, A k s * b k| ≤ ∑ k, |A k s * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, (K : ℤ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, sq]
        exact mul_le_mul (hA k s) (hb k) (abs_nonneg _) (by positivity)
    _ = Fintype.card κ * K ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Bounded rational basic solution, general finite index sets.** Let $M$ be an integer matrix
whose rows are indexed by a finite set with $p$ elements and whose columns are indexed by a finite
set with $q$ elements, and let $d$ be an integer vector indexed by the rows. Suppose that all
entries of $M$ and $d$ have absolute value at most $K$. If the system $M x = d$ has a real solution
$x \ge 0$, then it has a rational solution $y \ge 0$ with $y_j \le (q (p K^2 + 1))^q$ for every
column $j$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, Lemma (3.1.33) and its proof, pp. 76–77)][grotschel1988geometric] for bounding
the coordinates of a vertex by Cramer's rule, and [M. Grötschel, L. Lovász, A. Schrijver, *Geometric
Algorithms and Combinatorial Optimization* (§6.2, proof of Lemma (6.2.4)(a),
p. 164)][grotschel1988geometric] for the coordinates of vertices as quotients of subdeterminants;
the bound for basic solutions in standard form is derived here. -/
theorem exists_rat_nonneg_eq_bounded' {κ ι : Type*} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℤ) (d : κ → ℤ) (K : ℕ) (hM : ∀ i j, |M i j| ≤ K) (hd : ∀ i, |d i| ≤ K)
    {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hMx : ∀ i, ∑ j, (M i j : ℝ) * x j = d i) :
    ∃ y : ι → ℚ, (∀ j, 0 ≤ y j) ∧ (∀ i, ∑ j, (M i j : ℚ) * y j = d i) ∧
      ∀ j, y j ≤
        (((Fintype.card ι * (Fintype.card κ * K ^ 2 + 1)) ^ Fintype.card ι : ℕ) : ℚ) := by
  classical
  set Mq : Matrix κ ι ℚ := M.map (Int.cast : ℤ → ℚ) with hMq
  set dq : κ → ℚ := fun i ↦ (d i : ℚ) with hdq
  have hMr : Mq.map ((↑) : ℚ → ℝ) = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [hMq]
  have hMx' : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (d i : ℝ) := by
    funext i
    simpa [mulVec, dotProduct] using hMx i
  -- a basic nonnegative solution, which is rational
  obtain ⟨z, hz, hMz, -, hbasic⟩ := exists_basic_optimal (Mq.map ((↑) : ℚ → ℝ)).mulVecLin
    (0 : (ι → ℝ) →ₗ[ℝ] ℝ) (fun i ↦ ((dq i : ℚ) : ℝ)) (show 0 ≤ x from hx)
    (by rw [Matrix.mulVecLin_apply, hMr, hMx']; funext i; simp [hdq]) (fun _ _ _ ↦ le_rfl)
  obtain ⟨y, hyz, hMy⟩ := hbasic.exists_rat_of_mulVec_eq Mq dq hMz
  have hy0 : ∀ j, 0 ≤ y j := fun j ↦ by exact_mod_cast (hyz j ▸ hz j : (0 : ℝ) ≤ y j)
  refine ⟨y, hy0, fun i ↦ by simpa [mulVec, dotProduct, hMq, hdq] using congrFun hMy i, ?_⟩
  -- the masked Gram system on the support of `y`
  let P : ι → Prop := fun t ↦ y t ≠ 0
  have hPoff : ∀ t, ¬ P t → y t = 0 := fun t ht ↦ not_not.mp ht
  set G : Matrix ι ι ℤ := maskedGram M P with hG
  set c : ι → ℤ := maskedRhs M d P with hc
  have hGq : G.map (Int.castRingHom ℚ) = maskedGram Mq P := by
    rw [hG, maskedGram_map]
    rfl
  have hcq : (Int.castRingHom ℚ) ∘ c = maskedRhs Mq dq P := by
    rw [hc, maskedRhs_map]
    rfl
  have hsys : G.map (Int.castRingHom ℚ) *ᵥ y = (Int.castRingHom ℚ) ∘ c := by
    rw [hGq, hcq]
    exact maskedGram_mulVec Mq dq P hMy hPoff
  -- the masked Gram matrix is nonsingular
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨hvoff, hMv⟩ := maskedGram_mulVec_eq_zero M P hv
    apply hv0
    have hd := hbasic (fun j ↦ (v j : ℝ)) (by
      funext i
      have hi := congrFun hMv i
      simp only [mulVec, dotProduct, Pi.zero_apply] at hi
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, map_apply, hMq, Pi.zero_apply]
      have := congrArg (Int.cast : ℤ → ℝ) hi
      push_cast at this
      simpa using this) (fun j hj ↦ by
        have hyj : y j = 0 := by
          have : ((y j : ℚ) : ℝ) = 0 := (hyz j).trans hj
          exact_mod_cast this
        simp [hvoff j (not_not.mpr hyj)])
    funext j
    simpa using congrFun hd j
  -- Cramer's rule
  have hcramer : ∀ j, ((G.det : ℤ) : ℚ) * y j = (((G.updateCol j c).det : ℤ) : ℚ) := by
    intro j
    have h1 : (G.map (Int.castRingHom ℚ)).cramer ((Int.castRingHom ℚ) ∘ c) =
        (G.map (Int.castRingHom ℚ)).det • y := by
      rw [← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have h2 := congrFun h1 j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, ← map_updateCol] at h2
    have e1 : ((G.det : ℤ) : ℚ) = (G.map (Int.castRingHom ℚ)).det := by rw [Int.cast_det]; rfl
    have e2 : (((G.updateCol j c).det : ℤ) : ℚ) =
        ((G.updateCol j c).map (Int.castRingHom ℚ)).det := by rw [Int.cast_det]; rfl
    rw [e1, e2, h2]
  -- the entry bounds
  set H : ℕ := Fintype.card κ * K ^ 2 + 1 with hH
  have hentry : ∀ s t, |G s t| ≤ (H : ℤ) := by
    intro s t
    simp only [hG, maskedGram, hH]
    split_ifs
    · have h1 : |(Mᵀ * M) s t| ≤ Fintype.card κ * K ^ 2 := by
        rw [Matrix.mul_apply]
        simpa only [transpose_apply] using
          abs_sum_mul_le M (fun i ↦ M i t) K hM (fun i ↦ hM i t) s
      push_cast
      linarith
    · rw [abs_one]
      push_cast
      linarith [show (0 : ℤ) ≤ Fintype.card κ * K ^ 2 by positivity]
    · rw [abs_zero]
      positivity
  have hrhs : ∀ s, |c s| ≤ (H : ℤ) := by
    intro s
    simp only [hc, maskedRhs, hH]
    split_ifs
    · have := abs_sum_mul_le M d K hM hd s
      simp only [mulVec, dotProduct, transpose_apply]
      push_cast
      linarith
    · rw [abs_zero]
      positivity
  set n : ℕ := Fintype.card ι with hn
  have hnum : ∀ j, |(G.updateCol j c).det| ≤ ((n.factorial * H ^ n : ℕ) : ℤ) := by
    intro j
    have := Matrix.det_le (A := G.updateCol j c) (abv := AbsoluteValue.abs) (x := (H : ℤ))
      (fun s t ↦ by
        rw [updateCol_apply]
        split_ifs
        · exact hrhs s
        · exact hentry s t)
    simpa [hn, nsmul_eq_mul] using this
  have hFle : n.factorial * H ^ n ≤ (n * H) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
  intro j
  have hD : (1 : ℚ) ≤ |((G.det : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hdet
  calc y j ≤ |y j| := le_abs_self _
    _ ≤ |((G.det : ℤ) : ℚ)| * |y j| := le_mul_of_one_le_left (abs_nonneg _) hD
    _ = (((|(G.updateCol j c).det| : ℤ)) : ℚ) := by rw [← abs_mul, hcramer j, Int.cast_abs]
    _ ≤ (((n.factorial * H ^ n : ℕ) : ℤ) : ℚ) := by exact_mod_cast hnum j
    _ ≤ (((n * H) ^ n : ℕ) : ℚ) := by exact_mod_cast hFle

/-- **Bounded rational basic solution.** Let $M \in \mathbb{Z}^{p \times q}$ and
$d \in \mathbb{Z}^p$ have all entries of absolute value at most $K$. If the system
$\sum_j M_{ij} y_j = d_i$ for $i = 1, \dots, p$ has a real solution $y \ge 0$, then it has a
rational solution $y \ge 0$ with $y_j \le (q (p K^2 + 1))^q$ for every $j$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, Lemma (3.1.33) and its proof, pp. 76–77)][grotschel1988geometric] for bounding
the coordinates of a vertex by Cramer's rule, and [M. Grötschel, L. Lovász, A. Schrijver, *Geometric
Algorithms and Combinatorial Optimization* (§6.2, proof of Lemma (6.2.4)(a),
p. 164)][grotschel1988geometric] for the coordinates of vertices as quotients of subdeterminants;
the bound for basic solutions in standard form is derived here. -/
theorem exists_rat_nonneg_eq_bounded {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (d : Fin p → ℤ)
    (K : ℕ) (hM : ∀ i j, |M i j| ≤ K) (hd : ∀ i, |d i| ≤ K)
    (h : ∃ y : Fin q → ℝ, (∀ j, 0 ≤ y j) ∧ ∀ i, ∑ j, (M i j : ℝ) * y j = d i) :
    ∃ y : Fin q → ℚ, (∀ j, 0 ≤ y j) ∧ (∀ i, ∑ j, (M i j : ℚ) * y j = d i) ∧
      ∀ j, y j ≤ (((q * (p * K ^ 2 + 1)) ^ q : ℕ) : ℚ) := by
  obtain ⟨y, hy0, hy⟩ := h
  simpa only [Fintype.card_fin] using exists_rat_nonneg_eq_bounded' M d K hM hd hy0 hy

end MathlibExt.Analysis.Convex.LinearFeasibility
