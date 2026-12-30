/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
public import CSLibExt.Complexity.Algebraic.StothersDavieBound.Valuation
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# A valuation bound for the Coppersmith–Winograd tensor

`TensorValuation.v_le_log_card` bounds every valuation of a tensor $A$ by $\log |I|$ when
$\sum_{i \in I} x_i(a)\,y_i(b)\,z_i(c) = X^d f$ for polynomials, with $f(0) = A_{abc}$.
`TensorValuation.v_cwTensor_le` states that every valuation of the Coppersmith–Winograd tensor
`cwTensor` with five middle coordinates is at most $\log 7$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.LaserMethod

open Real

universe u

noncomputable section

variable {F : Type u} [Field F]

/-! ### The Coppersmith–Winograd tensor -/

/-- The coefficients of `coppersmithWinogradTensor F 5` (`cwTensor_t`): on `Fin 7`, coefficient $1$
at $(0, i, i)$, $(i, 0, i)$ and $(i, i, 0)$ for $1 \le i \le 5$ and at $(6, 0, 0)$, $(0, 6, 0)$ and
$(0, 0, 6)$, and $0$ elsewhere. -/
abbrev cwTensor (F : Type u) [Field F] : NonzeroTensor F where
  X := Fin 7
  Y := Fin 7
  Z := Fin 7
  t i j k := if (i = 0 ∧ j = k ∧ j ≠ 0 ∧ j ≠ 6) ∨
      (j = 0 ∧ k = i ∧ k ≠ 0 ∧ k ≠ 6) ∨ (k = 0 ∧ i = j ∧ i ≠ 0 ∧ i ≠ 6) ∨
      (i = 6 ∧ j = 0 ∧ k = 0) ∨ (j = 6 ∧ k = 0 ∧ i = 0) ∨
      (k = 6 ∧ i = 0 ∧ j = 0) then 1 else 0
  live := ⟨6, 0, 0, ite_eq_left (by decide)⟩

/-- The coefficients of `cwTensor F` are those of the Coppersmith–Winograd tensor
`coppersmithWinogradTensor F 5`. -/
theorem cwTensor_t (F : Type u) [Field F] :
    (cwTensor F).t = MatrixMultiplicationExponent.trilinearTensorCoefficients F _ _ _
      (coppersmithWinogradTensor F 5 (by norm_num)) := by
  funext a b c
  rw [coppersmithWinogradTensor_coefficients]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

/-! ### Products and polynomial sums -/

/-- The product of a family $T$ of tensors indexed by `Fin n`: its coordinates are the dependent
functions, and its coefficient at $(a, b, c)$ is $\prod_i (T_i)_{a_i b_i c_i}$. -/
abbrev piTensor {n : ℕ} (T : Fin n → NonzeroTensor F) : NonzeroTensor F where
  X := ∀ i, (T i).X
  Y := ∀ i, (T i).Y
  Z := ∀ i, (T i).Z
  t x y z := ∏ i, (T i).t (x i) (y i) (z i)
  live := by
    choose x y z h using fun i => (T i).live
    exact ⟨x, y, z, by simp [h]⟩

/-- The valuation of the product of a family is the sum of the valuations of its members. -/
theorem TensorValuation.v_piTensor (p : TensorValuation F) {n : ℕ}
    (T : Fin n → NonzeroTensor F) :
    p.v (piTensor T) = ∑ i, p.v (T i) := by
  induction n with
  | zero =>
    have h : p.v (piTensor T) = p.v (diagonalTensor F 1 one_pos) := by
      refine p.v_eq_of_equiv (Equiv.ofUnique (∀ i, (T i).X) (Fin 1))
        (Equiv.ofUnique (∀ i, (T i).Y) (Fin 1)) (Equiv.ofUnique (∀ i, (T i).Z) (Fin 1)) ?_
      intro a b c; simp [piTensor, diagonalTensor]
    rw [h, p.diagVal]; simp
  | succ n ih =>
    have h : p.v (piTensor T) = p.v (T 0 * piTensor (fun i : Fin n => T i.succ)) := by
      refine p.v_eq_of_equiv (Fin.consEquiv (fun i => (T i).X)).symm
        (Fin.consEquiv (fun i => (T i).Y)).symm (Fin.consEquiv (fun i => (T i).Z)).symm ?_
      intro a b c
      exact Fin.prod_univ_succ (fun i => (T i).t (a i) (b i) (c i))
    rw [h, p.mul, ih, Fin.sum_univ_succ]

open Polynomial

/-- The coefficient of $X^d$ in $xyz$ is the sum over $i, j \le d$ of $x_i y_j z_{d-i-j}$ for
$i + j \le d$, and of $0$ for $i + j > d$. -/
private theorem coeff_mul_mul_eq_sum (x y z : F[X]) (d : ℕ) :
    (x * y * z).coeff d = ∑ ij : Fin (d + 1) × Fin (d + 1),
      x.coeff ij.1 * y.coeff ij.2 *
        (if (ij.1 : ℕ) + ij.2 ≤ d then z.coeff (d - ij.1 - ij.2) else 0) := by
  rw [mul_assoc, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  simp only [← mul_assoc, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun j hj => ⟨j, by have := Finset.mem_range.mp hj; omega⟩)
    (fun j _ => j.val) ?_ ?_ (by simp) (by simp) (by simp)
  · intro j hj; have := Finset.mem_range.mp hj; simp; omega
  · intro j hj; simp at hj ⊢; omega

/-- If every coefficient $A_{abc}$ is the coefficient of $X^d$ in
$\sum_{i \in I} x_i(a)\,y_i(b)\,z_i(c)$ for polynomials $x_i(a)$, $y_i(b)$, $z_i(c)$, the rank of
$A$ is at most $|I|(d+1)^2$. -/
private theorem rank_le_of_coeff {I : Type} [Fintype I] (A : NonzeroTensor F) (d : ℕ)
    (x : I → A.X → F[X]) (y : I → A.Y → F[X]) (z : I → A.Z → F[X])
    (h : ∀ a b c, A.t a b c = (∑ i, x i a * y i b * z i c).coeff d) :
    A.rank ≤ Fintype.card I * ((d + 1) * (d + 1)) := by
  let J := I × Fin (d + 1) × Fin (d + 1)
  suffices A.rank ≤ Fintype.card J by simpa [J]
  refine NonzeroTensor.rank_le_of_sum (A := A) (I := J) (fun i a => (x i.1 a).coeff i.2.1)
    (fun i b => (y i.1 b).coeff i.2.2) (fun i c => if i.2.1.val + i.2.2.val ≤ d
      then (z i.1 c).coeff (d - i.2.1.val - i.2.2.val) else 0) ?_
  intro a b c
  rw [h, Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => coeff_mul_mul_eq_sum _ _ _ _

/-- If $\sum_{i \in I} x_i(a)\,y_i(b)\,z_i(c) = X^d f$ for a polynomial $f$ with $f(0) = A_{abc}$,
for all coordinates, then the product of $n$ copies of $A$ has rank at most $|I|^n (dn + 1)^2$. -/
private theorem rank_piTensor_le {I : Type} [Fintype I] (A : NonzeroTensor F) (d : ℕ)
    (x : I → A.X → F[X]) (y : I → A.Y → F[X]) (z : I → A.Z → F[X])
    (h : ∀ a b c, ∃ f : F[X], (∑ i, x i a * y i b * z i c) = X ^ d * f ∧ f.eval 0 = A.t a b c)
    (n : ℕ) :
    (piTensor fun _ : Fin n => A).rank ≤ Fintype.card I ^ n * ((d * n + 1) * (d * n + 1)) := by
  classical
  refine (rank_le_of_coeff (I := Fin n → I) (piTensor fun _ : Fin n => A) (d * n)
    (fun i a => ∏ j, x (i j) (a j)) (fun i b => ∏ j, y (i j) (b j)) (fun i c => ∏ j, z (i j) (c j))
    ?_).trans_eq (by simp only [Fintype.card_fun, Fintype.card_fin])
  intro a b c
  choose f hf he using fun j => h (a j) (b j) (c j)
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (i : I) => x i (a j) * y i (b j) * z i (c j))]
  simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, tsub_self, coeff_zero_eq_eval_zero, eval_prod]
  simp_rw [he]

open Filter

/-- If $I$ is nonempty and $\sum_{i \in I} x_i(a)\,y_i(b)\,z_i(c) = X^d f$ for a polynomial $f$ with
$f(0) = A_{abc}$, for all coordinates, then every valuation of $A$ is at most $\log |I|$. -/
private theorem TensorValuation.v_le_log_card {I : Type} [Fintype I] [Nonempty I]
    (p : TensorValuation F) (A : NonzeroTensor F) (d : ℕ)
    (x : I → A.X → F[X]) (y : I → A.Y → F[X]) (z : I → A.Z → F[X])
    (h : ∀ a b c, ∃ f : F[X], (∑ i, x i a * y i b * z i c) = X ^ d * f ∧ f.eval 0 = A.t a b c) :
    p.v A ≤ log (Fintype.card I) := by
  by_contra! hh
  let e := (p.v A - log (Fintype.card I)) / (4 * (d + 1 : ℝ))
  have he : 0 < e := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : Tendsto (fun n : ℕ => ((d + 1 : ℝ) * n)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually (isLittleO_log_id_atTop.bound he)).and
    (eventually_ge_atTop 1)).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (d + 1 : ℝ) *
    n by positivity)] at hn
  have h₁ := (log_le_log (show 0 < (d : ℝ) * n + 1 by positivity)
    (show (d : ℝ) * n + 1 ≤ (d + 1 : ℝ) * n by linarith)).trans ((le_abs_self _).trans hn)
  have k : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h₂ := (p.rank (piTensor fun _ : Fin n => A)).trans
    (log_le_log (by exact_mod_cast NonzeroTensor.rank_pos _)
    (Nat.cast_le.mpr (rank_piTensor_le A d x y z h n)))
  simp only [TensorValuation.v_piTensor, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h₂
  push_cast at h₂
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity)] at h₂
  have h₃ : e * ((d + 1 : ℝ) * n) = (p.v A - log (Fintype.card I)) * n / 4 := by
    unfold e; field_simp
  rw [h₃] at h₁
  linarith only [h₁, h₂, mul_lt_mul_of_pos_left hh (show 0 < (n : ℝ) by linarith)]

/-! ### A polynomial sum for the Coppersmith–Winograd tensor -/

/-- The five middle coordinates $1, \dots, 5$ of `Fin 7`. -/
private abbrev MidCoord := {i : Fin 7 // i ≠ 0 ∧ i ≠ 6}
/-- Seven indices: `none`, `some none`, and `some (some i)` for the five middle coordinates $i$. -/
private abbrev DegenerationIndex := Option (Option MidCoord)

/-- The constant polynomial $1$ at the coordinate $0$ of `Fin 7`, and $0$ elsewhere. -/
private def indicator0 (a : Fin 7) : F[X] := if a = 0 then 1 else 0
/-- The constant polynomial $1$ at the coordinate $6$ of `Fin 7`, and $0$ elsewhere. -/
private def indicator6 (a : Fin 7) : F[X] := if a = 6 then 1 else 0
/-- The constant polynomial $1$ at the middle coordinate $i$, and $0$ elsewhere. -/
private def indicatorMid (i : MidCoord) (a : Fin 7) : F[X] := if a = i.val then 1 else 0
/-- The constant polynomial $1$ at the middle coordinates, and $0$ at $0$ and $6$. -/
private def midSum (a : Fin 7) : F[X] := ∑ i : MidCoord, indicatorMid i a
/-- The constant polynomial $1$ at $(a, a)$ for each middle coordinate $a$, and $0$ elsewhere. -/
private def midPairs (a b : Fin 7) : F[X] := ∑ i : MidCoord, indicatorMid i a * indicatorMid i b

/-- The vectors $e_0 + X^4 e_6$ at `none`, $e_0 + X^3 \sum_i e_i$ at `some none`, and $e_0 + X e_i$
at `some (some i)`, where $e_j$ is the indicator of the coordinate $j$ and $i$ runs over the middle
coordinates. -/
private def degenerationVector : DegenerationIndex → Fin 7 → F[X]
  | none, a => indicator0 a + X ^ 4 * indicator6 a
  | some none, a => indicator0 a + X ^ 3 * midSum a
  | some (some i), a => indicator0 a + X * indicatorMid i a

/-- The weights $1 - 5X^2$ at `none`, $-1$ at `some none`, and $X^2$ at `some (some i)`. -/
private def degenerationWeight : DegenerationIndex → F[X]
  | none => 1 - 5 * X ^ 2
  | some none => -1
  | some (some _) => X ^ 2

/-- At $0$, `midPairs a b` is $1$ if $a = b$, $a \ne 0$ and $a \ne 6$, and $0$ otherwise. -/
private theorem eval_midPairs (a b : Fin 7) : (midPairs (F := F) a b).eval 0 =
    if a = b ∧ a ≠ 0 ∧ a ≠ 6 then 1 else 0 := by
  by_cases ha : a ≠ 0 ∧ a ≠ 6
  · unfold midPairs
    rw [Finset.sum_eq_single (⟨a, ha⟩ : MidCoord)]
    · simp [indicatorMid, ha.1, ha.2, eq_comm, apply_ite (Polynomial.eval (0 : F))]
    · intro i _ hi
      have h : a ≠ i.val := fun e => hi (Subtype.ext e.symm)
      simp [indicatorMid, h]
    · simp
  · have h (i : MidCoord) : a ≠ i.val := fun e => ha (e.symm ▸ i.property)
    simp [midPairs, indicatorMid, h, ha]

/-- At $0$, $e_0(a) P(b, c) + e_0(b) P(c, a) + e_0(c) P(a, b) + e_6(a) e_0(b) e_0(c) + e_6(b) e_0(c)
e_0(a) + e_6(c) e_0(a) e_0(b)$ is the coefficient of `cwTensor F` at $(a, b, c)$, where $P$ is
`midPairs` and $e_j$ the indicator of the coordinate $j$. -/
private theorem eval_cwCore (a b c : Fin 7) :
    (indicator0 a * midPairs b c + indicator0 b * midPairs c a + indicator0 c * midPairs a b +
      (indicator6 a * indicator0 b * indicator0 c + indicator6 b * indicator0 c * indicator0 a +
        indicator6 c * indicator0 a * indicator0 b) : F[X]).eval 0 =
      (cwTensor F).t a b c := by
  simp only [eval_add, eval_mul, eval_midPairs, indicator0, indicator6, apply_ite
    (Polynomial.eval (0 : F)),
    eval_one, eval_zero, ite_zero_mul_ite_zero, one_mul]
  grind (splits := 24)

/-- The sum over the middle coordinates $i$ of
$(e_0(a) + X e_i(a))(e_0(b) + X e_i(b))(e_0(c) + X e_i(c))$ is $5 e_0(a) e_0(b) e_0(c) + X (s(a)
e_0(b) e_0(c) + s(b) e_0(c) e_0(a) + s(c) e_0(a) e_0(b)) + X^2 (e_0(a) P(b, c) + e_0(b) P(c, a) +
e_0(c) P(a, b)) + X^3 \sum_i e_i(a) e_i(b) e_i(c)$, where $e_j$ is the indicator of the coordinate
$j$, $s$ is `midSum` and $P$ is `midPairs`. -/
private theorem sum_midCoord_eq (a b c : Fin 7) :
    (∑ i : MidCoord, (indicator0 a + X * indicatorMid i a) * (indicator0 b + X * indicatorMid i b) *
      (indicator0 c + X * indicatorMid i c) : F[X]) =
    5 * indicator0 a * indicator0 b * indicator0 c + X * (midSum a * indicator0 b * indicator0 c +
      midSum b * indicator0 c * indicator0 a +
      midSum c * indicator0 a * indicator0 b) + X ^ 2 * (indicator0 a * midPairs b c +
        indicator0 b * midPairs c a + indicator0 c * midPairs a b) +
      X ^ 3 * ∑ i : MidCoord, indicatorMid i a * indicatorMid i b * indicatorMid i c := by
  have hm : Fintype.card MidCoord = 5 := by decide
  have hh : (5 : F[X]) = ∑ _ : MidCoord, (1 : F[X]) := by simp [hm]
  rw [hh]
  unfold midSum midPairs
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- $\sum_j w_j v_j(a) v_j(b) v_j(c) = X^4 f$ for a polynomial $f$ whose value at $0$ is the
coefficient of `cwTensor F` at $(a, b, c)$, where $w$ is `degenerationWeight` and $v$ is
`degenerationVector`. -/
private theorem degeneration_eq (a b c : Fin 7) :
    ∃ f : F[X], (∑ i : DegenerationIndex, degenerationWeight i * degenerationVector i a *
      degenerationVector i b * degenerationVector i c) = X ^ 4 * f ∧
      f.eval 0 = (cwTensor F).t a b c := by
  let H : F[X] := indicator6 a * indicator0 b * indicator0 c + indicator6 b * indicator0 c *
    indicator0 a + indicator6 c * indicator0 a * indicator0 b
  let L (u : Fin 7 → F[X]) := u a * u b * indicator0 c + u b * u c * indicator0 a + u c * u a *
    indicator0 b
  refine ⟨indicator0 a * midPairs b c + indicator0 b * midPairs c a + indicator0 c * midPairs a b +
    H +
      X * (∑ i : MidCoord, indicatorMid i a * indicatorMid i b * indicatorMid i c) - X ^ 2 *
        L midSum -
      X ^ 5 * midSum a * midSum b * midSum c - 5 * X ^ 2 * H +
      (1 - 5 * X ^ 2) * (X ^ 4 * L indicator6 + X ^ 8 * indicator6 a * indicator6 b * indicator6 c),
        ?_, ?_⟩
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [degenerationWeight, degenerationVector, mul_assoc]
    simp_rw [← mul_assoc (indicator0 a + X * indicatorMid _ a), ← Finset.mul_sum, sum_midCoord_eq]
    unfold L H
    ring_nf
  · simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 8 ≠ 0),
      mul_zero, zero_mul, add_zero, sub_zero, H] using eval_cwCore (F := F) a b c

/-- Every valuation of `cwTensor F` is at most $\log 7$. -/
theorem TensorValuation.v_cwTensor_le (p : TensorValuation F) : p.v (cwTensor F) ≤ log 7 := by
  have h : Fintype.card DegenerationIndex = 7 := by decide
  simpa only [h, Nat.cast_ofNat] using TensorValuation.v_le_log_card (I := DegenerationIndex) p
    (cwTensor F) 4
    (fun i a => degenerationWeight i * degenerationVector i a) degenerationVector degenerationVector
      degeneration_eq

end

end Cslib.Complexity.Algebraic.LaserMethod
