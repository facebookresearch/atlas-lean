/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
public import MathlibExt.Logic.SumOfSquaresCertificate

/-!
# Boolean blocks and repeated squaring

Each block has twice as many coordinates as there are blocks. The centered sums form a
chain of squares ending at zero. We use the same polynomial indexing as sum-of-squares
certificates, with the Boolean equations first and the chain equations last.
-/

@[expose] public section

namespace BooleanBlockSystem

open MvPolynomial MathlibExt.Logic.SumOfSquaresCertificateWanted

variable {n : ℕ}

local notation "P[" n "]" => MvPolynomial (Fin (n * (2 * n))) ℝ

/-- The polynomial $Y_i$ sums the $2n$ variables of block $i$ and subtracts $n$.
The pair $(i,j)$ has zero-based index $2ni+j$ among the $2n^2$ variables. -/
noncomputable def centeredSum (i : Fin n) : P[n] :=
  (∑ j : Fin (2 * n), X (finProdFinEquiv (i, j))) - C (n : ℝ)

/-- The equations of the Boolean block system in $n$ blocks of $2n$ real variables.
Set each polynomial to zero. The first $2n^2$ impose $w^2-w=0$ on every variable.
The remaining $n$ impose $Y_i^2-Y_{i+1}=0$ before the last block and $Y_n^2=0$
at the last block. There are no inequalities. The block size $2n$ and the constant
$1/4$ in the objective are fixed here.

Source: [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares
Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80),
ICALP 2017, article 80, §§5.1–5.2, pp. 80:10–11 (not read; unverified). -/
noncomputable def equations (n : ℕ) : Fin (n * (2 * n) + n) → P[n] :=
  Fin.append (booleanAxiom ℝ) fun i ↦
    if h : i.val + 1 < n then centeredSum i ^ 2 - centeredSum ⟨i.val + 1, h⟩
    else centeredSum i ^ 2

/-- For positive $n$, the objective is one quarter minus the first centered block sum. -/
noncomputable def objective (n : ℕ) [NeZero n] : P[n] :=
  C (1 / 4 : ℝ) - centeredSum (0 : Fin n)

/-- Evaluating a centered sum gives the real block sum minus $n$. This follows
directly from `MvPolynomial.eval_sum`, `MvPolynomial.eval_X`, and `MvPolynomial.eval_C`. -/
theorem eval_centeredSum (w : Fin (n * (2 * n)) → ℝ) (i : Fin n) :
    eval w (centeredSum i) = (∑ j : Fin (2 * n), w (finProdFinEquiv (i, j))) - n := by
  simp [centeredSum]

private theorem chain_iff (y : Fin n → ℝ) :
    (∀ i : Fin n, (if h : i.val + 1 < n then y i ^ 2 - y ⟨i.val + 1, h⟩
                    else y i ^ 2) = 0) ↔ ∀ i, y i = 0 := by
  constructor
  · intro h i
    cases n with
    | zero => exact i.elim0
    | succ k =>
      induction i using Fin.reverseInduction with
      | last => simpa using h (Fin.last k)
      | cast i ih =>
        have hi := h i.castSucc
        rw [dite_eq_left (show i.castSucc.val + 1 < k + 1 from i.succ.isLt)] at hi
        exact sq_eq_zero_iff.mp ((sub_eq_zero.mp hi).trans ih)
  · intro h i
    simp [h]

private theorem eval_equations_iff (w : Fin (n * (2 * n)) → ℝ) :
    (∀ t, eval w (equations n t) = 0) ↔
      (∀ k, w k ^ 2 = w k) ∧ ∀ i : Fin n, eval w (centeredSum i) = 0 := by
  rw [Fin.forall_fin_add, ← chain_iff (fun i ↦ eval w (centeredSum i))]
  simp only [equations, Fin.append_left, Fin.append_right, booleanAxiom, map_sub, map_pow,
    eval_X, sub_eq_zero, apply_dite (eval w)]

/-- For positive $n$, each polynomial in the equation list has total degree two. -/
theorem totalDegree_equations [NeZero n] (t : Fin (n * (2 * n) + n)) :
    (equations n t).totalDegree = 2 := by
  have linear (i : Fin n) : (centeredSum i).totalDegree = 1 := by
    have upper : (centeredSum i).totalDegree ≤ 1 := by
      apply (totalDegree_sub_C_le ..).trans
      exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_X _).le
    refine upper.eq_or_lt.resolve_right fun h ↦ ?_
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    have he : eval (fun _ ↦ (0 : ℝ)) (centeredSum i) = eval (fun _ ↦ 1) (centeredSum i) := by
      rw [hc, eval_C, eval_C]
    rw [eval_centeredSum, eval_centeredSum, sub_left_inj] at he
    simp [NeZero.ne n] at he
  have quad (i : Fin n) : (centeredSum i ^ 2).totalDegree = 2 := by
    have hn : centeredSum i ≠ 0 := fun h ↦ by simpa [h] using linear i
    rw [sq, totalDegree_mul_of_isDomain hn hn, linear]
  unfold equations
  induction t using Fin.addCases with
  | left k =>
    rw [Fin.append_left, booleanAxiom, sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt,
      totalDegree_X_pow]
    simp
  | right i =>
    rw [Fin.append_right]
    split
    · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, quad]
      rw [totalDegree_neg, linear, quad]
      decide
    · exact quad i

open scoped Classical in
/-- For $n>0$, a real assignment to $n$ blocks of $2n$ variables solves the system
if and only if each coordinate is zero or one and each block has exactly $n$ ones. -/
theorem solutions_iff [NeZero n] (w : Fin (n * (2 * n)) → ℝ) :
    (∀ t, eval w (equations n t) = 0) ↔
      (∀ k, w k = 0 ∨ w k = 1) ∧
        ∀ i : Fin n, (Finset.univ.filter fun j : Fin (2 * n) ↦
          w (finProdFinEquiv (i, j)) = 1).card = n := by
  have count (hb : ∀ k, w k = 0 ∨ w k = 1) (i : Fin n) :
      eval w (centeredSum i) = 0 ↔
        (Finset.univ.filter fun j : Fin (2 * n) ↦ w (finProdFinEquiv (i, j)) = 1).card = n := by
    rw [eval_centeredSum, sub_eq_zero]
    have entries (k) : w k = if w k = 1 then 1 else 0 := by
      rcases hb k with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ ↦ entries (finProdFinEquiv (i, j))), Finset.sum_boole]
    exact Nat.cast_inj
  rw [eval_equations_iff]
  constructor
  · rintro ⟨hsq, hy⟩
    have hb := fun k ↦ eq_zero_or_one_of_sq_eq_self (hsq k)
    exact ⟨hb, fun i ↦ (count hb i).mp (hy i)⟩
  · rintro ⟨hb, hc⟩
    refine ⟨fun k ↦ ?_, fun i ↦ (count hb i).mpr (hc i)⟩
    rcases hb k with h | h <;> simp [h]

/-- Every real solution with at least one block has objective value $1/4$. -/
theorem eval_objective_of_solution [NeZero n] (w : Fin (n * (2 * n)) → ℝ)
    (hw : ∀ t, eval w (equations n t) = 0) : eval w (objective n) = 1 / 4 := by
  rw [objective, map_sub, eval_C, ((eval_equations_iff w).mp hw).2 0, sub_zero]

/-- For positive $n$, a degree-at-most-$d$ sum-of-squares certificate of nonnegativity
of the objective from these equations and no inequalities consists of squares and
polynomial multiples of the equations. Each nonzero summand has degree at most $d$.
This is the no-inequalities corollary of `sum_of_squares_certificate`'s `.property`
with `P = equations n`, `r = objective n`, and `t = 0`. -/
theorem certificate_iff (n d : ℕ) [NeZero n] :
    (sum_of_squares_certificate _ _ 0 (equations n) Fin.elim0).val d (objective n) ↔
      ∃ (a : ℕ) (h : Fin a → P[n]) (m : Fin (n * (2 * n) + n) → P[n]),
        objective n = (∑ k, h k ^ 2) + ∑ t, m t * equations n t ∧
        (∀ k, h k ^ 2 ≠ 0 → (h k ^ 2).totalDegree ≤ d) ∧
        (∀ t, m t * equations n t ≠ 0 → (m t * equations n t).totalDegree ≤ d) := by
  rw [(sum_of_squares_certificate _ _ 0 (equations n) Fin.elim0).property]
  constructor
  · rintro ⟨a, h, b, s, m, he, hh, _, hm⟩
    exact ⟨a, h, m, by simpa using he, hh, hm⟩
  · rintro ⟨a, h, m, he, hh, hm⟩
    exact ⟨a, h, Fin.elim0, fun j ↦ j.elim0, m, by simpa using he, hh, fun j ↦ j.elim0, hm⟩

end BooleanBlockSystem
