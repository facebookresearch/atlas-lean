/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.FourConjugates
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Arithmetic size of the selected two-unit interpolation determinant

At each of the other three real evaluations the same factorial row majorant bounds the determinant.
The four-evaluation inequality then gives a lower bound at the specified positive units.
-/

namespace MetaMathlibExt.StarkHeegner

open Matrix MvPolynomial

/-- **Permutation bound for a determinant.** If the entries in row $i$ have absolute value at
most $c_i$, the absolute determinant is at most $N!\prod_i c_i$ for an $N$ by $N$ real matrix.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§7, (6.15))][openmaths2026twologsi]. -/
public theorem det_abs_le_rows {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (c : I → ℝ) (hb : ∀ i j, |A i j| ≤ c i) : |A.det| ≤ (Fintype.card I).factorial * ∏ i, c i := by
  rw [det_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ∏ j, c j := Finset.sum_le_sum fun σ _ ↦ by
      have hs : |Equiv.Perm.sign σ • ∏ j, A (σ j) j| = |∏ j, A (σ j) j| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, Finset.abs_prod, ← Equiv.prod_comp σ c]
      exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ hb _ _
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_perm]

private noncomputable def arithMatrix {I : Type*} (x r s k l : I → ℕ) (u v : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ (x j : ℝ) ^ k i * (u ^ r j * v ^ s j) ^ l i

private lemma conjugate_majorant {I : Type*} [Fintype I] [DecidableEq I] (x r s k l : I → ℕ)
    {R S W : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) (hx : ∀ j, x j ≤ W)
    {u v a b : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 0 ≤ a) (ha' : a ≤ u) (hb : 0 ≤ b)
    (hb' : b ≤ v) : |(arithMatrix x r s k l a b).det| ≤ (Fintype.card I).factorial *
      ∏ i, (W : ℝ) ^ k i * (u ^ R * v ^ S) ^ l i := by
  apply det_abs_le_rows
  intro i j
  change |(x j : ℝ) ^ k i * (a ^ r j * b ^ s j) ^ l i| ≤ _
  rw [abs_of_nonneg (by positivity)]
  gcongr
  · exact_mod_cast hx j
  · exact (pow_le_pow_left₀ ha ha' _).trans (pow_le_pow_right₀ hu (hr j))
  · exact (pow_le_pow_left₀ hb hb' _).trans (pow_le_pow_right₀ hv (hs j))

/-- **Arithmetic lower bound for the two-unit minor.** Let $u,v\ge1$ have integral traces and
let $D$ be the determinant of entries $x_j^{k_i}(u^{r_j}v^{s_j})^{l_i}$ with nonnegative
integer indices $x_j\le W,r_j\le R,s_j\le S$. Put
$M=N!\prod_i W^{k_i}(u^R v^S)^{l_i}$ for $N$ rows. If $W\ge1$ and $D\ne0$, then
$1\le24|D|M^3$.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§7, (6.14)–(6.16))][openmaths2026twologsi]. The displayed bound uses the power basis. -/
public theorem minor_arithmetic_lower {I : Type*} [Fintype I] [DecidableEq I] (x r s k l : I → ℕ)
    {R S W : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) (hx : ∀ j, x j ≤ W) (hW : 0 < W)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) {t z : ℤ} (hT : u + u⁻¹ = t) (hZ : v + v⁻¹ = z) :
    let D := (Matrix.of fun i j ↦ (x j : ℝ) ^ k i * (u ^ r j * v ^ s j) ^ l i).det
    let M := (Fintype.card I).factorial * ∏ i, (W : ℝ) ^ k i * (u ^ R * v ^ S) ^ l i
    D ≠ 0 → 1 ≤ 24 * |D| * M ^ 3 := by
  intro D M hD
  let A : Matrix I I (MvPolynomial (Fin 2) ℤ) := Matrix.of fun i j ↦
    C ((x j : ℤ) ^ k i) * (X 0 ^ r j * X 1 ^ s j) ^ l i
  have he (a b : ℝ) : evalPair a b A.det = (arithMatrix x r s k l a b).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    delta evalPair arithMatrix
    simp [A]
  have hup := zero_lt_one.trans_le hu
  have hvp := zero_lt_one.trans_le hv
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (Fintype.card I).factorial_pos) (Finset.one_le_prod₀ fun i _ ↦
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hW)) (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hv))))
  have hui : u⁻¹ ≤ u := (inv_le_one_of_one_le₀ hu).trans hu
  have hvi : v⁻¹ ≤ v := (inv_le_one_of_one_le₀ hv).trans hv
  change 1 ≤ 24 * |(arithMatrix x r s k l u v).det| * M ^ 3
  rw [← he]
  apply polynomial_four_conjugate_bound hup hvp hT hZ _ (by rwa [he]) hM
  · rw [he]; exact conjugate_majorant x r s k l hr hs hx hu hv hup.le le_rfl (by positivity) hvi
  · rw [he]; exact conjugate_majorant x r s k l hr hs hx hu hv (by positivity) hui hvp.le le_rfl
  · rw [he]
    exact conjugate_majorant x r s k l hr hs hx hu hv (by positivity) hui (by positivity) hvi

end MetaMathlibExt.StarkHeegner
