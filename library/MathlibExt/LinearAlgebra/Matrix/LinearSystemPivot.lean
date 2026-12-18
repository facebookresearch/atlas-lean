/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pivots preserve the solutions of a linear system

This file defines the two elementary row operations on a real system of linear equations
$Ax = b$, the matrix of the pivot on a nonzero entry $a_{rs}$, and the system that adds the
objective of a linear program as one more equation. It proves that elementary row operations and
pivots leave the set of solutions unchanged, and that a pivot that also transforms the objective
equation leaves the feasible region and the objective values of a linear program unchanged.

## References

* [M. Goemans, *Linear programming* (§2.1, pp. LP-5–LP-6; §2.2, pp. LP-7–LP-9)]
  [goemans2013linearprogramming]
-/

@[expose] public section

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot

variable {m n : Type*}

/-- **Scaling an equation of a linear system.** A system of linear equations $Ax = b$ is given
as the pair $(A, b)$ of a real matrix $A$, with rows indexed by $m$ and columns indexed by $n$,
and a vector $b \in \mathbb{R}^m$; its equation $E_k$ is $\sum_j a_{kj} x_j = b_k$. For a row
$i$ and a real $\alpha$, `scaleRow (A, b) i α` replaces $E_i$ by $\alpha E_i$: row $i$ of $A$
becomes $\alpha$ times row $i$, $b_i$ becomes $\alpha b_i$, and every other equation is unchanged.
This is the multiplication of $A$ and $b$ on the left by the diagonal matrix with the entry
$\alpha$ at $(i, i)$ and $1$ elsewhere on the diagonal. The definition allows every real
$\alpha$, $\alpha = 0$ included.

Source: [M. Goemans, *Linear programming* (§2.1, pp. LP-5–LP-6)][goemans2013linearprogramming],
where this replacement with $\alpha \ne 0$ is an elementary row operation and corresponds to
this matrix. -/
def scaleRow [Fintype m] [DecidableEq m] (S : Matrix m n ℝ × (m → ℝ)) (i : m) (α : ℝ) :
    Matrix m n ℝ × (m → ℝ) :=
  (Matrix.rowScale i α * S.1, Matrix.rowScale i α *ᵥ S.2)

/-- Scaling equation $E_i$ of $Ax = b$ by $\alpha$ replaces row $i$ of $A$ by $\alpha$ times
row $i$ and $b_i$ by $\alpha b_i$, and leaves every other equation unchanged. -/
theorem scaleRow_eq_updateRow [Fintype m] [DecidableEq m] (S : Matrix m n ℝ × (m → ℝ)) (i : m)
    (α : ℝ) :
    scaleRow S i α = (S.1.updateRow i (α • S.1 i), Function.update S.2 i (α * S.2 i)) := by
  ext k j
  · simp [scaleRow, Matrix.rowScale_mul, Matrix.updateRow_apply]
  · by_cases h : k = i
    · subst h
      simp [scaleRow, Matrix.rowScale, Matrix.mulVec_diagonal]
    · simp [scaleRow, Matrix.rowScale, Matrix.mulVec_diagonal, h]

/-- **Adding a multiple of one equation to another.** A system of linear equations $Ax = b$ is
given as the pair $(A, b)$ of a real matrix $A$, with rows indexed by $m$ and columns indexed by
$n$, and a vector $b \in \mathbb{R}^m$; its equation $E_k$ is $\sum_j a_{kj} x_j = b_k$. For rows
$i$ and $k$ and a real $\beta$, `addRow (A, b) i k β` replaces $E_i$ by $E_i + \beta E_k$: row
$i$ of $A$ becomes row $i$ plus $\beta$ times row $k$, $b_i$ becomes $b_i + \beta b_k$, and every
other equation is unchanged. This is the multiplication of $A$ and $b$ on the left by the identity
matrix with the entry $\beta$ added at $(i, k)$. The definition allows $k = i$.

Source: [M. Goemans, *Linear programming* (§2.1, pp. LP-5–LP-6)][goemans2013linearprogramming],
where this replacement with $k \ne i$ is an elementary row operation and corresponds to this
matrix. -/
def addRow [Fintype m] [DecidableEq m] (S : Matrix m n ℝ × (m → ℝ)) (i k : m) (β : ℝ) :
    Matrix m n ℝ × (m → ℝ) :=
  (Matrix.transvection i k β * S.1, Matrix.transvection i k β *ᵥ S.2)

/-- Adding $\beta E_k$ to equation $E_i$ of $Ax = b$ replaces row $i$ of $A$ by row $i$ plus
$\beta$ times row $k$ and $b_i$ by $b_i + \beta b_k$, and leaves every other equation
unchanged. -/
theorem addRow_eq_updateRow [Fintype m] [DecidableEq m] (S : Matrix m n ℝ × (m → ℝ)) (i k : m)
    (β : ℝ) :
    addRow S i k β =
      (S.1.updateRow i (S.1 i + β • S.1 k), Function.update S.2 i (S.2 i + β * S.2 k)) := by
  ext l j
  · by_cases h : l = i
    · subst h
      simp [addRow, Matrix.transvection_mul_apply_same]
    · simp [addRow, h]
  · by_cases h : l = i
    · subst h
      simp [addRow, Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec]
    · simp [addRow, h, Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec]

/-- **The matrix of a pivot.** For a real matrix $A$ with rows indexed by $m$ and columns
indexed by $n$, a row $r$ and a column $s$, `pivotMatrix A r s` is the square matrix $P$ with
rows and columns indexed by $m$ that agrees with the identity matrix outside column $r$ and has
the entries $P_{rr} = 1/a_{rs}$ and $P_{ir} = -a_{is}/a_{rs}$ for $i \ne r$. When $a_{rs} = 0$
these entries are $0$, by the convention $1/0 = 0$.

Source: [M. Goemans, *Linear programming* (§2.1, p. LP-6)][goemans2013linearprogramming]. -/
noncomputable def pivotMatrix [DecidableEq m] (A : Matrix m n ℝ) (r : m) (s : n) : Matrix m m ℝ :=
  Matrix.of fun i k => if k = r then (if i = r then (A r s)⁻¹ else -A i s / A r s)
    else if i = k then 1 else 0

/-- **A linear program's objective as one more equation.** For a real matrix $A$ with rows
indexed by $m$ and columns indexed by $n$, a vector $b \in \mathbb{R}^m$, a vector
$c \in \mathbb{R}^n$ and a real $c_0$, the objective $z = c_0 + c^\top x$ of the linear program of
maximizing $z$ subject to $Ax = b$ and $x \ge 0$ is written as the equation
$-z + c^\top x = -c_0$ in the variables $(z, x)$. `objectiveSystem A b c c₀` is the system of
this equation together with the equations of $Ax = b$, in which $z$ has the coefficient $0$. Its
rows are indexed by $m$ together with one extra index for the objective equation, and its columns
by $n$ together with one extra index for the variable $z$.

Source: [M. Goemans, *Linear programming* (§2.2, p. LP-7)][goemans2013linearprogramming]. -/
def objectiveSystem (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (c₀ : ℝ) :
    Matrix (Option m) (Option n) ℝ × (Option m → ℝ) :=
  (Matrix.of fun i j => i.elim (j.elim (-1) c) fun i => j.elim 0 (A i),
    fun i => i.elim (-c₀) b)

private theorem pivotMatrix_mul_apply [Fintype m] [DecidableEq m] {o : Type*}
    (A : Matrix m n ℝ) (r : m) (s : n) (M : Matrix m o ℝ) (i : m) (j : o) :
    (pivotMatrix A r s * M) i j =
      if i = r then M r j / A r s else M i j - A i s / A r s * M r j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hsum : ∑ k ∈ Finset.univ.erase r, pivotMatrix A r s i k * M k j =
      ∑ k ∈ Finset.univ.erase r, if i = k then M k j else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≠ r := Finset.ne_of_mem_erase hk
    by_cases hik : i = k <;> simp [pivotMatrix, hkr, hik]
  rw [hsum, Finset.sum_ite_eq]
  by_cases hir : i = r
  · subst hir
    simp [pivotMatrix, div_eq_inv_mul]
  · simp [pivotMatrix, hir]
    ring

private theorem pivotMatrix_mulVec_apply [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (r : m) (s : n) (v : m → ℝ) (i : m) :
    (pivotMatrix A r s *ᵥ v) i = if i = r then v r / A r s else v i - A i s / A r s * v r := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hsum : ∑ k ∈ Finset.univ.erase r, pivotMatrix A r s i k * v k =
      ∑ k ∈ Finset.univ.erase r, if i = k then v k else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≠ r := Finset.ne_of_mem_erase hk
    by_cases hik : i = k <;> simp [pivotMatrix, hkr, hik]
  rw [hsum, Finset.sum_ite_eq]
  by_cases hir : i = r
  · subst hir
    simp [pivotMatrix, div_eq_inv_mul]
  · simp [pivotMatrix, hir]
    ring

private theorem foldl_addRow [Fintype m] [DecidableEq m] (c : m → ℝ) (r : m) :
    ∀ (l : List m) (S : Matrix m n ℝ × (m → ℝ)), l.Nodup → r ∉ l →
      l.foldl (fun S i => addRow S i r (c i)) S =
        (Matrix.of fun k => if k ∈ l then S.1 k + c k • S.1 r else S.1 k,
          fun k => if k ∈ l then S.2 k + c k * S.2 r else S.2 k)
  | [], S, _, _ => by
    ext <;> simp
  | i :: l, S, hnd, hr => by
    obtain ⟨hil, hnd'⟩ := List.nodup_cons.mp hnd
    have hrl : r ∉ l := fun h => hr (List.mem_cons_of_mem _ h)
    have hir : r ≠ i := fun h => hr (h ▸ List.mem_cons_self)
    rw [List.foldl_cons, foldl_addRow c r l _ hnd' hrl]
    ext k
    · by_cases hk : k ∈ l
      · have hki : k ≠ i := fun h => hil (h ▸ hk)
        simp [addRow_eq_updateRow, hk, hki, hir]
      · by_cases hki : k = i
        · subst hki
          simp [addRow_eq_updateRow, Matrix.updateRow_apply, hk, hir]
        · simp [addRow_eq_updateRow, Matrix.updateRow_apply, hk, hki]
    · by_cases hk : k ∈ l
      · have hki : k ≠ i := fun h => hil (h ▸ hk)
        simp [addRow_eq_updateRow, hk, hki, hir]
      · by_cases hki : k = i
        · subst hki
          simp [addRow_eq_updateRow, hk]
        · simp [addRow_eq_updateRow, hk, hki]

/-- **Elementary row operations and pivots preserve the solutions of a linear system.** Let $m$
and $n$ be finite sets, $m$ with decidable equality, which index the rows and the columns; either
may be empty, and when $m$ or $n$ is empty there is no entry $a_{rs}$, so items 3 and 4 below hold
vacuously. A real system of linear equations $Ax = b$, with $A$ a real matrix with entries $a_{ij}$
($i \in m$, $j \in n$) and $b \in \mathbb{R}^m$, is given as the pair $(A, b)$, and its equation
$E_i$ is $\sum_j a_{ij} x_j = b_i$; its solutions are the $x \in \mathbb{R}^n$ with $Ax = b$.

1. For every system, every row $i$ and every real $\alpha \ne 0$, replacing $E_i$ by
   $\alpha E_i$ gives a system with the same solutions.
2. For every system, all rows $i \ne k$ and every real $\beta$, replacing $E_i$ by
   $E_i + \beta E_k$ gives a system with the same solutions.
3. Let $a_{rs} \ne 0$ and let $P$ be the matrix of the pivot on $a_{rs}$: the $m \times m$ matrix
   that agrees with the identity matrix outside column $r$, with $P_{rr} = 1/a_{rs}$ and
   $P_{ir} = -a_{is}/a_{rs}$ for $i \ne r$. Then:
   - the pivot on $a_{rs}$, the sequence of elementary row operations that first replaces $E_r$
     by $\bar E_r = \frac{1}{a_{rs}} E_r$ and then, for each $i \ne r$ in any order (once each),
     replaces $E_i$ by $E_i - a_{is} \bar E_r$, gives the system $(PA, Pb)$;
   - $P$ is invertible;
   - the system $PAx = Pb$ has the same solutions as $Ax = b$;
   - column $s$ of $PA$ is the unit vector of row $r$: $(PA)_{rs} = 1$ and $(PA)_{is} = 0$ for
     $i \ne r$.
4. Let $a_{rs} \ne 0$, let $c \in \mathbb{R}^n$ and $c_0 \in \mathbb{R}$, and consider the
   linear program of maximizing $c_0 + c^\top x$ subject to $Ax = b$ and $x \ge 0$
   (componentwise). Write its objective as the equation $-z + c^\top x = -c_0$ in the variables
   $(z, x)$, beside the equations of $Ax = b$, in which $z$ has the coefficient $0$, and
   multiply this system of equations on the left by the matrix $Q$ of the pivot on its entry
   $a_{rs}$. Let $\bar c_j$ be the coefficient of $x_j$ and $-\bar c_0$ the right-hand side in
   the transformed objective equation. Then the transformed objective equation is
   $-z + \bar c^\top x = -\bar c_0$ (the coefficient of $z$ stays $-1$), the other transformed
   equations are those of $PAx = Pb$, with $z$ again having the coefficient $0$, the linear
   program of maximizing $\bar c_0 + \bar c^\top x$ subject to $PAx = Pb$ and $x \ge 0$ has the
   same feasible region as the original one, and $\bar c_0 + \bar c^\top x = c_0 + c^\top x$ at
   every feasible point $x$.

Source: [M. Goemans, *Linear programming* (§2.1, pp. LP-5–LP-6)][goemans2013linearprogramming]
for items 1 to 3, where the equivalence after an elementary row operation is left as an exercise
and the pivot is presented as premultiplication by $P$, and (§2.2, pp. LP-7–LP-9) for item 4,
where the objective row is pivoted like the other rows and a pivot is noted not to change the
feasible region. The invertibility of $P$, the independence of the order of the operations and
all proofs are derived here. -/
theorem pivot_preserves_solutions [Fintype m] [Fintype n] [DecidableEq m] :
    (∀ (S : Matrix m n ℝ × (m → ℝ)) (i : m) (α : ℝ), α ≠ 0 →
      {x | (scaleRow S i α).1 *ᵥ x = (scaleRow S i α).2} = {x | S.1 *ᵥ x = S.2}) ∧
    (∀ (S : Matrix m n ℝ × (m → ℝ)) (i k : m) (β : ℝ), k ≠ i →
      {x | (addRow S i k β).1 *ᵥ x = (addRow S i k β).2} = {x | S.1 *ᵥ x = S.2}) ∧
    (∀ (A : Matrix m n ℝ) (b : m → ℝ) (r : m) (s : n), A r s ≠ 0 →
      let P := pivotMatrix A r s
      (∀ l : List m, l.Nodup → (∀ i, i ∈ l ↔ i ≠ r) →
        l.foldl (fun S i => addRow S i r (-A i s)) (scaleRow (A, b) r (A r s)⁻¹) =
          (P * A, P *ᵥ b)) ∧
      IsUnit P ∧
      {x | (P * A) *ᵥ x = P *ᵥ b} = {x | A *ᵥ x = b} ∧
      (P * A) r s = 1 ∧ ∀ i, i ≠ r → (P * A) i s = 0) ∧
    (∀ (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (c₀ : ℝ) (r : m) (s : n), A r s ≠ 0 →
      let P := pivotMatrix A r s
      let T := objectiveSystem A b c c₀
      let Q := pivotMatrix T.1 (some r) (some s)
      let cbar : n → ℝ := fun j => (Q * T.1) none (some j)
      let cbar₀ : ℝ := -(Q *ᵥ T.2) none
      (Q * T.1) none none = -1 ∧
      (∀ i, (Q * T.1) (some i) none = 0) ∧
      (∀ i j, (Q * T.1) (some i) (some j) = (P * A) i j) ∧
      (∀ i, (Q *ᵥ T.2) (some i) = (P *ᵥ b) i) ∧
      {x | (P * A) *ᵥ x = P *ᵥ b ∧ 0 ≤ x} = {x | A *ᵥ x = b ∧ 0 ≤ x} ∧
      ∀ x, A *ᵥ x = b → 0 ≤ x → cbar₀ + cbar ⬝ᵥ x = c₀ + c ⬝ᵥ x) := by
  -- The pivot keeps the solutions of every system it is applied to.
  have hpivot : ∀ (A : Matrix m n ℝ) (b : m → ℝ) (r : m) (s : n), A r s ≠ 0 →
      IsUnit (pivotMatrix A r s) ∧
      {x | (pivotMatrix A r s * A) *ᵥ x = pivotMatrix A r s *ᵥ b} = {x | A *ᵥ x = b} := by
    intro A b r s hrs
    let Q : Matrix m m ℝ := Matrix.of fun i k => if k = r then A i s else if i = k then 1 else 0
    have hPQ : pivotMatrix A r s * Q = 1 := by
      ext i k
      rw [pivotMatrix_mul_apply, Matrix.one_apply]
      by_cases hk : k = r
      · subst hk
        by_cases hi : i = k
        · subst hi
          simp [Q, hrs]
        · simp [Q, hi]
          field_simp
          ring
      · by_cases hi : i = r
        · subst hi
          simp [Q, hk, Ne.symm hk]
        · simp [Q, hk, Ne.symm hk, hi]
    have hunit : IsUnit (pivotMatrix A r s) :=
      ⟨⟨pivotMatrix A r s, Q, hPQ, mul_eq_one_comm.mp hPQ⟩, rfl⟩
    refine ⟨hunit, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ← Matrix.mulVec_mulVec]
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit).eq_iff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S i α hα
    ext x
    simp only [Set.mem_ofPred_eq, scaleRow_eq_updateRow, Matrix.updateRow_mulVec]
    conv_rhs => rw [← Function.update_eq_self i (S.1 *ᵥ x)]
    simp +contextual only [Function.update_eq_iff, Function.update_self, ne_eq,
      Function.update_of_ne, not_false_eq_true, smul_dotProduct, smul_eq_mul, Matrix.mulVec,
      mul_right_inj' hα]
  · intro S i k β hki
    ext x
    simp only [Set.mem_ofPred_eq, addRow_eq_updateRow, Matrix.updateRow_mulVec]
    conv_rhs => rw [← Function.update_eq_self i (S.1 *ᵥ x)]
    simp +contextual only [Function.update_eq_iff, Function.update_self, ne_eq,
      Function.update_of_ne, not_false_eq_true, add_dotProduct, smul_dotProduct, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2⟩
      have hk := h2 k hki
      simp only [Matrix.mulVec] at hk h1 ⊢
      exact ⟨by linarith [hk ▸ h1], h2⟩
    · rintro ⟨h1, h2⟩
      have hk := h2 k hki
      simp only [Matrix.mulVec] at hk h1 ⊢
      exact ⟨by rw [h1, hk], h2⟩
  · intro A b r s hrs
    obtain ⟨hunit, hsol⟩ := hpivot A b r s hrs
    refine ⟨?_, hunit, hsol, ?_, ?_⟩
    · intro l hnd hl
      have hrl : r ∉ l := fun h => (hl r).mp h rfl
      rw [foldl_addRow _ r l _ hnd hrl]
      ext k j
      · dsimp only [Matrix.of_apply]
        rw [pivotMatrix_mul_apply]
        by_cases hk : k = r
        · subst hk
          simp [scaleRow_eq_updateRow, hrl, div_eq_inv_mul]
        · have hkl : k ∈ l := (hl k).mpr hk
          simp [scaleRow_eq_updateRow, hkl, hk]
          ring
      · dsimp only
        rw [pivotMatrix_mulVec_apply]
        by_cases hk : k = r
        · subst hk
          simp [scaleRow_eq_updateRow, hrl, div_eq_inv_mul]
        · have hkl : k ∈ l := (hl k).mpr hk
          simp [scaleRow_eq_updateRow, hkl, hk]
          ring
    · rw [pivotMatrix_mul_apply]
      simp [hrs]
    · intro i hi
      rw [pivotMatrix_mul_apply]
      simp [hi, hrs]
  · intro A b c c₀ r s hrs
    obtain ⟨-, hsol⟩ := hpivot A b r s hrs
    have hT : (objectiveSystem A b c c₀).1 (some r) (some s) = A r s := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pivotMatrix_mul_apply]
      simp [objectiveSystem]
    · intro i
      rw [pivotMatrix_mul_apply]
      by_cases hi : i = r <;> simp [objectiveSystem, hi]
    · intro i j
      rw [pivotMatrix_mul_apply, pivotMatrix_mul_apply]
      by_cases hi : i = r <;> simp [objectiveSystem, hi]
    · intro i
      rw [pivotMatrix_mulVec_apply, pivotMatrix_mulVec_apply]
      by_cases hi : i = r <;> simp [objectiveSystem, hi]
    · ext x
      simp only [Set.mem_ofPred_eq]
      exact and_congr_left fun _ => Set.ext_iff.mp hsol x
    · intro x hx _
      have hcbar : (fun j => (pivotMatrix (objectiveSystem A b c c₀).1 (some r) (some s) *
          (objectiveSystem A b c c₀).1) none (some j)) = c - (c s / A r s) • A r := by
        funext j
        rw [pivotMatrix_mul_apply]
        simp [objectiveSystem]
      have hrow : A r ⬝ᵥ x = b r := congrFun hx r
      rw [hcbar, pivotMatrix_mulVec_apply]
      simp [objectiveSystem, sub_dotProduct, smul_dotProduct, hrow]
      ring

end MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot
