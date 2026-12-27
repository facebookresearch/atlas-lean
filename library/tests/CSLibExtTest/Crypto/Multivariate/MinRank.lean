/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Multivariate.MinRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests for the MinRank problem

Over the field with two elements, an inhomogeneous instance with a solution, a homogeneous instance
without one, and the solution seen as a common zero of the minors. Then the degenerate cases that
the docstrings name, for $r \ge \min(m, n)$ and for $k = 0$.
-/

namespace CSLibExtTest.Crypto.Multivariate.MinRank

open Cslib.Crypto.Multivariate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over the field with two elements, $I_2 + 1 \cdot I_2 = 0$, so $x = 1$ solves inhomogeneous
MinRank with $M_0 = M_1 = I_2$ and $r = 0$. -/
theorem one_mem_inhomogeneousSolutions :
    (fun _ => 1 : Fin 1 → ZMod 2) ∈
      inhomogeneousSolutions (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ => 1) 0 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + ∑ i : Fin 1,
      (fun _ => (1 : ZMod 2)) i • (fun _ => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) i = 0 := by
    rw [Fin.sum_univ_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  simp only [inhomogeneousSolutions, Set.mem_ofPred_eq, h, Matrix.rank_zero, le_refl]

example : InhomogeneousMinRank (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ : Fin 1 => 1) 0 :=
  ⟨_, one_mem_inhomogeneousSolutions⟩

/-- The same solution is a common zero of the $1 \times 1$ minors of $I_2 + x_1 I_2$. -/
example : (fun _ => 1 : Fin 1 → ZMod 2) ∈ MvPolynomial.zeroLocus (ZMod 2)
    (minorIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ : Fin 1 => 1) 0) := by
  rw [← inhomogeneousSolutions_eq_zeroLocus]
  exact one_mem_inhomogeneousSolutions

/-- The only nonzero multiple of $I_2$ over the field with two elements is $I_2$, of rank $2$, so
homogeneous MinRank with $M_1 = I_2$ and $r = 1$ has no solution. -/
example : ¬ HomogeneousMinRank (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 := by
  rintro ⟨x, hx, hr⟩
  have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
  have h1 : x 0 = 1 := by
    have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact key _ hx0
  rw [Fin.sum_univ_one, h1, one_smul, Matrix.rank_one, Fintype.card_fin] at hr
  omega

/-! ### The degenerate cases the docstrings name -/

section Degenerate

variable {F : Type*} [Field F] {m n k : ℕ}

private theorem rank_le_of_min_le (A : Matrix (Fin m) (Fin n) F) {r : ℕ} (hr : min m n ≤ r) :
    A.rank ≤ r :=
  (le_min A.rank_le_height A.rank_le_width).trans hr

/-- For $r \ge \min(m, n)$, every nonzero vector solves homogeneous MinRank. -/
example (M : Fin k → Matrix (Fin m) (Fin n) F) {r : ℕ} (hr : min m n ≤ r) :
    homogeneousSolutions M r = {x | x ≠ 0} := by
  ext x
  simp only [homogeneousSolutions, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun _ => rank_le_of_min_le _ hr

/-- For $k = 0$, homogeneous MinRank has no solution. -/
example (M : Fin 0 → Matrix (Fin m) (Fin n) F) (r : ℕ) : homogeneousSolutions M r = ∅ := by
  ext x
  simp only [homogeneousSolutions, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx => absurd (Subsingleton.elim x 0) hx

/-- For $k \ge 1$ and $r \ge \min(m, n)$, every instance of homogeneous MinRank is a
yes-instance. -/
example (M : Fin (k + 1) → Matrix (Fin m) (Fin n) F) {r : ℕ} (hr : min m n ≤ r) :
    HomogeneousMinRank M r :=
  ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, rank_le_of_min_le _ hr⟩

/-- For $r \ge \min(m, n)$, every vector solves inhomogeneous MinRank, so every instance is a
yes-instance. -/
example (M₀ : Matrix (Fin m) (Fin n) F) (M : Fin k → Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hr : min m n ≤ r) :
    inhomogeneousSolutions M₀ M r = Set.univ ∧ InhomogeneousMinRank M₀ M r := by
  have h : inhomogeneousSolutions M₀ M r = Set.univ :=
    Set.eq_univ_of_forall fun _ => rank_le_of_min_le _ hr
  exact ⟨h, ⟨0, h ▸ Set.mem_univ 0⟩⟩

/-- For $k = 0$, an instance of inhomogeneous MinRank is a yes-instance exactly when
$\operatorname{rank} M_0 \le r$. -/
example (M₀ : Matrix (Fin m) (Fin n) F) (M : Fin 0 → Matrix (Fin m) (Fin n) F) (r : ℕ) :
    InhomogeneousMinRank M₀ M r ↔ M₀.rank ≤ r := by
  simp [InhomogeneousMinRank, inhomogeneousSolutions, Set.Nonempty]

/-- For $k = 0$, the pencil is $M_0$ with constant entries. -/
example (M₀ : Matrix (Fin m) (Fin n) F) (M : Fin 0 → Matrix (Fin m) (Fin n) F) :
    pencil M₀ M = M₀.map MvPolynomial.C := by
  simp [pencil]

/-- For $r \ge \min(m, n)$, there is no minor of order $r + 1$: the ideal of minors is $0$, and its
zero locus is all of $F^k$. -/
example (M₀ : Matrix (Fin m) (Fin n) F) (M : Fin k → Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hr : min m n ≤ r) :
    minorIdeal M₀ M r = ⊥ ∧ MvPolynomial.zeroLocus F (minorIdeal M₀ M r) = Set.univ := by
  have : IsEmpty ((Fin (r + 1) ↪ Fin m) × (Fin (r + 1) ↪ Fin n)) := by
    rcases le_total m n with h | h
    · have : IsEmpty (Fin (r + 1) ↪ Fin m) := by
        rw [← not_nonempty_iff, Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
          Fintype.card_fin]
        omega
      infer_instance
    · have : IsEmpty (Fin (r + 1) ↪ Fin n) := by
        rw [← not_nonempty_iff, Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
          Fintype.card_fin]
        omega
      infer_instance
  have h : minorIdeal M₀ M r = ⊥ := by
    rw [minorIdeal, Set.range_eq_empty, Ideal.span_empty]
  exact ⟨h, by rw [h, MvPolynomial.zeroLocus_bot]; rfl⟩

end Degenerate

end CSLibExtTest.Crypto.Multivariate.MinRank
