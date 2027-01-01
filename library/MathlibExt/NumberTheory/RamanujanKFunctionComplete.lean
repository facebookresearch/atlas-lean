/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamanujanKFunction
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductDifference
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability

/-!
# Eta-quotient expressions for Ramanujan's function $k$ and level-10 theta identities

This file proves the three eta-quotient identities for Ramanujan's function $k(q)$
(`ramanujanK_eta_quotients`) and deduces Ramanujan's level-10 theta function identities
(`ramanujan_theta_level_ten`) from them together with the degree-2 modular equation
`ramanujanK_sq_relation`.

## References

* Russelle Guadalupe, *New Proofs of Certain Theta Function Identities via Ramanujan's Function*,
  INTEGERS 26 (2026), Article A41, pp. 1–7, Lemma 2 (Equations (5)–(7)) and Theorem 1
  (Equations (3)–(4)).
-/

namespace MetaMathlibExt

@[expose] public section

open MetaMathlibExt.QPochhammer

namespace ramanujanK_eta_quotients_aux

local notation "P" => qPochhammerInfRaw
local notation "θ" => ramanujanThetaRaw

private lemma norm_pow_lt {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

private lemma poch_ne_zero {a Q : ℂ} (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) : P a Q ≠ 0 := by
  simp only [qPochhammerInfRaw_eq_tprod, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n h
    have heq : a * Q ^ n = 1 := by linear_combination -h
    have hlt : ‖a * Q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg a)
        (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt ha
    simp [heq] at hlt
  · simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ‖a‖

private lemma poch1_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : P q q ≠ 0 :=
  poch_ne_zero hq hq

private lemma diag_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    P (q ^ n) (q ^ n) ≠ 0 :=
  poch_ne_zero (norm_pow_lt hq hn) (norm_pow_lt hq hn)

private lemma poch_pair {Q : ℂ} (hQ : ‖Q‖ < 1) (a : ℂ) :
    P a Q * P (-a) Q = P (a ^ 2) (Q ^ 2) := by
  apply ((hasProd_qPochhammerInf a Q hQ).mul (hasProd_qPochhammerInf (-a) Q hQ)).unique
  exact (hasProd_qPochhammerInf (a ^ 2) (Q ^ 2) (norm_pow_lt hQ two_ne_zero)).congr_fun
    fun n => by ring

private noncomputable def minusTheta (q : ℂ) (i : ℕ) : ℂ := θ (-q ^ i) (-q ^ (10 - i))

private lemma minus_eq {q : ℂ} (hq : ‖q‖ < 1) {i : ℕ} (hi : i ≤ 10) :
    minusTheta q i = P (q ^ 10) (q ^ 10) * (P (q ^ i) (q ^ 10) * P (q ^ (10 - i)) (q ^ 10)) := by
  have hm : (-q ^ i) * (-q ^ (10 - i)) = q ^ 10 := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_of_le hi]
  have h10 : ‖(-q ^ i) * (-q ^ (10 - i))‖ < 1 := hm ▸ norm_pow_lt hq (by decide)
  simp only [minusTheta, ramanujanThetaRaw_eq_qPochhammerInfRaw h10, hm, neg_neg, mul_assoc]

private lemma minus_ne_zero {q : ℂ} (hq : ‖q‖ < 1)
    (i : ℕ) (hi : 0 < i := by decide) (hi' : i < 10 := by decide) : minusTheta q i ≠ 0 := by
  rw [minus_eq hq hi'.le]
  have h10 := norm_pow_lt (n := 10) hq (by decide)
  exact mul_ne_zero (diag_ne_zero hq (by decide))
    (mul_ne_zero (poch_ne_zero (norm_pow_lt hq hi.ne') h10)
      (poch_ne_zero (norm_pow_lt hq (by omega)) h10))

private lemma k_eq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanK q = q * minusTheta q 1 * minusTheta q 2 / (minusTheta q 3 * minusTheta q 4) := by
  simp (disch := decide) only [minus_eq hq, ramanujanK, pow_one]
  field_simp [diag_ne_zero hq (n := 10) (by decide)]

private lemma ramanujanK_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ramanujanK q ≠ 0 := by
  rw [k_eq hq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hq0 (minus_ne_zero hq 1)) (minus_ne_zero hq 2))
    (mul_ne_zero (minus_ne_zero hq 3) (minus_ne_zero hq 4))

private lemma euler_split_five {q : ℂ} (hq : ‖q‖ < 1) :
    P q q = P (q ^ 5) (q ^ 5) *
      (P q (q ^ 5) * P (q ^ 2) (q ^ 5) * P (q ^ 3) (q ^ 5) * P (q ^ 4) (q ^ 5)) := by
  rw [qPochhammerInfRaw_split q q hq 5]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd, mul_one, ← pow_succ', pow_one]
  ring

private lemma euler_split_ten {q : ℂ} (hq : ‖q‖ < 1) :
    P q q * P (q ^ 10) (q ^ 10) ^ 4 =
      P (q ^ 5) (q ^ 5) * (minusTheta q 1 * minusTheta q 2 * minusTheta q 3 * minusTheta q 4) := by
  have hsplit10 := qPochhammerInfRaw_split q q hq 10
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd, mul_one, ← pow_succ', pow_one] at hsplit10
  have hsplit52 : P (q ^ 5) (q ^ 5) = P (q ^ 5) (q ^ 10) * P (q ^ 10) (q ^ 10) := by
    have h := qPochhammerInfRaw_split (q ^ 5) (q ^ 5) (norm_pow_lt hq (by decide)) 2
    simpa only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      ← pow_mul, Nat.reduceMul, ← pow_add] using h
  simp (disch := decide) only [minus_eq hq, pow_one, Nat.reduceSub]
  rw [hsplit10, hsplit52]
  ring

/-- For `‖q‖ < 1` and `a * b = q ^ 5`, expand the theta function at base `q ^ 5`. -/
private lemma theta_five {q : ℂ} (hq : ‖q‖ < 1) (a b : ℂ) (he : a * b = q ^ 5) :
    θ a b = P (q ^ 5) (q ^ 5) * P (-a) (q ^ 5) * P (-b) (q ^ 5) := by
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (he ▸ h5), he]

/-- For `‖q‖ < 1`, split the Euler product at `q ^ 2` into pairs of opposite arguments. -/
private lemma euler_split_paired {q : ℂ} (hq : ‖q‖ < 1) :
    P (q ^ 2) (q ^ 2) = P (q ^ 10) (q ^ 10) *
      ((P q (q ^ 5) * P (-q) (q ^ 5)) * (P (q ^ 2) (q ^ 5) * P (-q ^ 2) (q ^ 5)) *
        (P (q ^ 3) (q ^ 5) * P (-q ^ 3) (q ^ 5)) * (P (q ^ 4) (q ^ 5) * P (-q ^ 4) (q ^ 5))) := by
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
  simp only [poch_pair h5, ← pow_mul, Nat.reduceMul]
  simpa only [← pow_mul, Nat.reduceMul] using euler_split_five (norm_pow_lt hq two_ne_zero)

private lemma minusTheta_sq_diff {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (minusTheta q 3 * minusTheta q 4) ^ 2 - (q * minusTheta q 1 * minusTheta q 2) ^ 2 =
      P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 4 / P (q ^ 10) (q ^ 10) := by
  let S := θ q (q ^ 4) * θ (-q ^ 3) (-q ^ 2)
  let T := θ (-q) (-q ^ 4) * θ (q ^ 3) (q ^ 2)
  let C := minusTheta q 3 * minusTheta q 4
  let D := q * minusTheta q 1 * minusTheta q 2
  have hab : q * q ^ 4 = (-q ^ 3) * (-q ^ 2) := by ring
  have hn : ‖q * q ^ 4‖ < 1 := by
    rw [show q * q ^ 4 = q ^ 5 by ring]
    exact norm_pow_lt hq (by decide)
  have hsum : S + T = 2 * C := by
    have h := ramanujanTheta_mul_add_mul_neg hab hn
    simp only [neg_neg] at h
    have he1 : q * -q ^ 3 = -q ^ 4 := by ring
    have he2 : q ^ 4 * -q ^ 2 = -q ^ 6 := by ring
    have he3 : q * -q ^ 2 = -q ^ 3 := by ring
    have he4 : q ^ 4 * -q ^ 3 = -q ^ 7 := by ring
    rw [he1, he2, he3, he4] at h
    dsimp only [S, T, C, minusTheta]
    simp only [Nat.reduceSub]
    linear_combination h
  have hsub : S - T = 2 * D := by
    have h := ramanujanTheta_mul_sub_mul_neg hab hn
      (neg_ne_zero.mpr (pow_ne_zero 3 hq0)) (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
    simp only [neg_neg] at h
    have hd1 : q ^ 4 / -q ^ 3 = -q := by field_simp
    have hd2 : q * (-q ^ 3) ^ 2 * -q ^ 2 = -q ^ 9 := by ring
    have hd3 : q ^ 4 / -q ^ 2 = -q ^ 2 := by field_simp
    have hd4 : q * -q ^ 3 * (-q ^ 2) ^ 2 = -q ^ 8 := by ring
    rw [hd1, hd2, hd3, hd4] at h
    dsimp only [S, T, D, minusTheta]
    simp only [Nat.reduceSub, pow_one]
    linear_combination h
  have hC2 : C = (S + T) / 2 := by linear_combination -hsum / 2
  have hD2 : D = (S - T) / 2 := by linear_combination -hsub / 2
  have hCD : C ^ 2 - D ^ 2 = S * T := by rw [hC2, hD2]; ring
  change C ^ 2 - D ^ 2 = _
  rw [hCD, eq_div_iff (diag_ne_zero hq (n := 10) (by decide)), euler_split_paired hq]
  dsimp only [S, T]
  rw [theta_five hq q (q ^ 4) (by ring), theta_five hq (-q ^ 3) (-q ^ 2) (by ring),
    theta_five hq (-q) (-q ^ 4) (by ring), theta_five hq (q ^ 3) (q ^ 2) (by ring)]
  simp only [neg_neg]
  ring

/-- Equation (5) of Guadalupe (2026), Lemma 2. -/
private lemma eta_eq_five {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 5 / (q * P q q * P (q ^ 10) (q ^ 10) ^ 5) =
      1 / ramanujanK q - ramanujanK q := by
  let C := minusTheta q 3 * minusTheta q 4
  let D := q * minusTheta q 1 * minusTheta q 2
  have hC : C ≠ 0 := mul_ne_zero (minus_ne_zero hq 3) (minus_ne_zero hq 4)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hq0 (minus_ne_zero hq 1)) (minus_ne_zero hq 2)
  have hk : ramanujanK q = D / C := k_eq hq
  have hCD : C * D = q * P q q * P (q ^ 10) (q ^ 10) ^ 4 / P (q ^ 5) (q ^ 5) := by
    rw [eq_div_iff (diag_ne_zero hq (n := 5) (by decide))]
    have h10 := euler_split_ten hq
    dsimp only [C, D]
    linear_combination -q * h10
  have hdiff : C ^ 2 - D ^ 2 = P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 4 / P (q ^ 10) (q ^ 10) :=
    minusTheta_sq_diff hq hq0
  rw [hk]
  calc
    P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 5 / (q * P q q * P (q ^ 10) (q ^ 10) ^ 5)
      = (C ^ 2 - D ^ 2) / (C * D) := by
        rw [hdiff, hCD]
        field_simp [hq0, poch1_ne_zero hq,
          diag_ne_zero hq (n := 5) (by decide), diag_ne_zero hq (n := 10) (by decide)]
    _ = 1 / (D / C) - D / C := by field_simp [hC, hD]

/-- For nonzero `q` with `‖q‖ < 1`, the first eta quotient does not vanish. -/
private lemma eta_five_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1 / ramanujanK q - ramanujanK q ≠ 0 := by
  rw [← eta_eq_five hq hq0]
  exact div_ne_zero (mul_ne_zero (diag_ne_zero hq two_ne_zero)
    (pow_ne_zero 5 (diag_ne_zero hq (by decide))))
    (mul_ne_zero (mul_ne_zero hq0 (poch1_ne_zero hq))
      (pow_ne_zero 5 (diag_ne_zero hq (by decide))))

/-- Equation (7) of Guadalupe (2026), Lemma 2, deduced from Equation (5), `ramanujanK_sq_relation`,
and `ramanujanK_div_sub_div_sq`. -/
private lemma eta_eq_seven {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    P q q ^ 3 * P (q ^ 5) (q ^ 5) / (q * P (q ^ 2) (q ^ 2) * P (q ^ 10) (q ^ 10) ^ 3) =
      1 / ramanujanK q - 4 - ramanujanK q := by
  have hq₂ : ‖q ^ 2‖ < 1 := norm_pow_lt hq two_ne_zero
  have hX : ramanujanK q ≠ 0 := ramanujanK_ne_zero hq hq0
  have hY : ramanujanK (q ^ 2) ≠ 0 := ramanujanK_ne_zero hq₂ (pow_ne_zero 2 hq0)
  have hrel := ramanujanK_sq_relation q hq
  have hdiv := ramanujanK_div_sub_div_sq q hq hq0
  have h5 := eta_eq_five hq hq0
  set X := ramanujanK q
  set Y := ramanujanK (q ^ 2)
  have hsum : X / Y + Y / X = 1 / X - 2 - X := by
    field_simp [hX, hY]
    linear_combination hrel
  have hprod : (1 / X - X) * (1 / X - 4 - X) =
      (P q q * P (q ^ 5) (q ^ 5) ^ 3 / (q * P (q ^ 10) (q ^ 10) ^ 4)) ^ 2 := by
    rw [← hdiv]
    have h4 : (X / Y + Y / X) ^ 2 - (X / Y - Y / X) ^ 2 = 4 := by
      field_simp [hX, hY]
      ring
    linear_combination (1 / X - 2 - X + (X / Y + Y / X)) * hsum.symm + h4
  apply mul_left_cancel₀ (eta_five_ne_zero hq hq0)
  rw [hprod, ← h5]
  field_simp [hq0, poch1_ne_zero hq, diag_ne_zero hq two_ne_zero,
    diag_ne_zero hq (n := 5) (by decide), diag_ne_zero hq (n := 10) (by decide)]

/-! ### Explicit bijection for $\psi(q)^2 = q\psi(q^5)^2 + f(q, q^4) f(q^2, q^3)$ -/

private def psiSplitFwd : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | .inl (u, v) =>
      let U := 4 * u - 1
      let V := 4 * v - 1
      ((2 * U - V + 1) / 4, (-U - 2 * V + 1) / 4)
  | .inr (a, b) =>
      let A := 10 * a - 3
      let B := 10 * b - 1
      let x0 := (2 * A - B) / 5
      let y0 := (A + 2 * B) / 5
      if x0 % 4 = 1 ∧ y0 % 4 = 1 then ((-y0 + 1) / 4, (-x0 + 1) / 4)
      else if x0 % 4 = 3 ∧ y0 % 4 = 1 then ((x0 + 1) / 4, (-y0 + 1) / 4)
      else if x0 % 4 = 1 ∧ y0 % 4 = 3 then ((-x0 + 1) / 4, (y0 + 1) / 4)
      else ((y0 + 1) / 4, (x0 + 1) / 4)

private def psiSplitInv (p : ℤ × ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) :=
  let X := 4 * p.1 - 1
  let Y := 4 * p.2 - 1
  let u := 2 * X - Y
  let v := X + 2 * Y
  let r := u % 5
  if r = 0 then .inl ((u / 5 + 1) / 4, (-v / 5 + 1) / 4)
  else if r = 1 then .inr ((-v + 3) / 10, (-u + 1) / 10)
  else if r = 2 then .inr ((u + 3) / 10, (-v + 1) / 10)
  else if r = 3 then .inr ((-u + 3) / 10, (v + 1) / 10)
  else .inr ((v + 3) / 10, (u + 1) / 10)

private def psiSplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := psiSplitFwd
  invFun := psiSplitInv
  left_inv := by
    rintro (⟨u, v⟩ | ⟨a, b⟩)
    · dsimp only [psiSplitFwd, psiSplitInv]
      have h0 : (2 * (4 * ((2 * (4 * u - 1) - (4 * v - 1) + 1) / 4) - 1) -
          (4 * ((-(4 * u - 1) - 2 * (4 * v - 1) + 1) / 4) - 1)) % 5 = 0 := by omega
      simp only [h0, ↓reduceIte]
      congr 1; ext <;> omega
    · dsimp only [psiSplitFwd]
      set A : ℤ := 10 * a - 3
      set B : ℤ := 10 * b - 1
      set x0 : ℤ := (2 * A - B) / 5
      set y0 : ℤ := (A + 2 * B) / 5
      have hx0 : 5 * x0 = 2 * A - B := by omega
      have hy0 : 5 * y0 = A + 2 * B := by omega
      have hodd : x0 % 2 = 1 ∧ y0 % 2 = 1 := by omega
      split_ifs with h1 h2 h3
      · dsimp only [psiSplitInv]
        have hr0 : (2 * (4 * ((-y0 + 1) / 4) - 1) - (4 * ((-x0 + 1) / 4) - 1)) % 5 = 1 := by omega
        simp only [hr0, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
        congr 1; ext <;> omega
      · dsimp only [psiSplitInv]
        have hr0 : (2 * (4 * ((x0 + 1) / 4) - 1) - (4 * ((-y0 + 1) / 4) - 1)) % 5 = 2 := by omega
        simp only [hr0, show (2 : ℤ) ≠ 0 by decide,
          show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
        congr 1; ext <;> omega
      · dsimp only [psiSplitInv]
        have hr0 : (2 * (4 * ((-x0 + 1) / 4) - 1) - (4 * ((y0 + 1) / 4) - 1)) % 5 = 3 := by omega
        simp only [hr0, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
          show (3 : ℤ) ≠ 2 by decide, ↓reduceIte]
        congr 1; ext <;> omega
      · dsimp only [psiSplitInv]
        have hr0 : (2 * (4 * ((y0 + 1) / 4) - 1) - (4 * ((x0 + 1) / 4) - 1)) % 5 = 4 := by omega
        simp only [hr0, show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ 1 by decide,
          show (4 : ℤ) ≠ 2 by decide, show (4 : ℤ) ≠ 3 by decide, ↓reduceIte]
        congr 1; ext <;> omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only [psiSplitInv]
    set X : ℤ := 4 * m - 1
    set Y : ℤ := 4 * n - 1
    set u : ℤ := 2 * X - Y
    set v : ℤ := X + 2 * Y
    split_ifs with h0 h1 h2 h3
    · dsimp only [psiSplitFwd]
      ext <;> omega
    · dsimp only [psiSplitFwd]
      have hx : (2 * (10 * ((-v + 3) / 10) - 3) - (10 * ((-u + 1) / 10) - 1)) / 5 % 4 = 1 := by
        omega
      have hy : (10 * ((-v + 3) / 10) - 3 + 2 * (10 * ((-u + 1) / 10) - 1)) / 5 % 4 = 1 := by
        omega
      simp only [hx, hy, and_self, ↓reduceIte]
      ext <;> omega
    · dsimp only [psiSplitFwd]
      have hx : (2 * (10 * ((u + 3) / 10) - 3) - (10 * ((-v + 1) / 10) - 1)) / 5 % 4 = 3 := by
        omega
      have hy : (10 * ((u + 3) / 10) - 3 + 2 * (10 * ((-v + 1) / 10) - 1)) / 5 % 4 = 1 := by
        omega
      simp only [hx, hy, show (3 : ℤ) ≠ 1 by decide, false_and, and_self, ↓reduceIte]
      ext <;> omega
    · dsimp only [psiSplitFwd]
      have hx : (2 * (10 * ((-u + 3) / 10) - 3) - (10 * ((v + 1) / 10) - 1)) / 5 % 4 = 1 := by
        omega
      have hy : (10 * ((-u + 3) / 10) - 3 + 2 * (10 * ((v + 1) / 10) - 1)) / 5 % 4 = 3 := by
        omega
      simp only [hx, hy, show (1 : ℤ) ≠ 3 by decide, show (3 : ℤ) ≠ 1 by decide,
        and_false, and_self, ↓reduceIte]
      ext <;> omega
    · dsimp only [psiSplitFwd]
      have hx : (2 * (10 * ((v + 3) / 10) - 3) - (10 * ((u + 1) / 10) - 1)) / 5 % 4 = 3 := by
        omega
      have hy : (10 * ((v + 3) / 10) - 3 + 2 * (10 * ((u + 1) / 10) - 1)) / 5 % 4 = 3 := by
        omega
      simp only [hx, hy, show (3 : ℤ) ≠ 1 by decide, and_false, false_and, ↓reduceIte]
      ext <;> omega

private lemma twice_tri_pos (n : ℤ) :
    2 * (((n * (n + 1) / 2).toNat : ℕ) : ℤ) = n * (n + 1) := by
  have hn : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn (by decide))]
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)

private lemma twice_tri_neg (n : ℤ) :
    2 * (((n * (n - 1) / 2).toNat : ℕ) : ℤ) = n * (n - 1) := by
  have he : (-n) * (-n + 1) = n * (n - 1) := by ring
  simpa only [he] using twice_tri_pos (-n)

/-- Write each theta term at natural powers of `q` as a single power, recording twice
its exponent to avoid integer division. -/
private lemma theta_term_pow (q : ℂ) (r s : ℕ) (n : ℤ) :
    ∃ k : ℕ, ramanujanThetaTerm (q ^ r) (q ^ s) n = q ^ k ∧
      2 * (k : ℤ) = r * (n * (n + 1)) + s * (n * (n - 1)) := by
  unfold ramanujanThetaTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  refine ⟨_, rfl, ?_⟩
  push_cast
  linear_combination (r : ℤ) * twice_tri_pos n + (s : ℤ) * twice_tri_neg n

/-- The exponent of a pair of ψ terms is determined by a sum of two odd squares. -/
private lemma psi_pair_pow (q : ℂ) (m n : ℤ) :
    ∃ k : ℕ, ramanujanThetaTerm q (q ^ 3) m * ramanujanThetaTerm q (q ^ 3) n = q ^ k ∧
      8 * (k : ℤ) + 2 = (4 * m - 1) ^ 2 + (4 * n - 1) ^ 2 := by
  obtain ⟨i, hi, hmi⟩ := theta_term_pow q 1 3 m
  obtain ⟨j, hj, hnj⟩ := theta_term_pow q 1 3 n
  refine ⟨i + j, ?_, ?_⟩
  · simpa only [pow_one, pow_add] using congrArg₂ (· * ·) hi hj
  · push_cast at hmi hnj ⊢
    linear_combination 4 * hmi + 4 * hnj

/-- The product of two theta series is a double sum when both argument products
have norm less than one. -/
private lemma theta_mul_hasSum {a b c d : ℂ} (hab : ‖a * b‖ < 1) (hcd : ‖c * d‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ramanujanThetaTerm a b p.1 * ramanujanThetaTerm c d p.2)
      (θ a b * θ c d) := by
  have hf := ramanujanTheta_summable a b hab
  have hg := ramanujanTheta_summable c d hcd
  exact hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)

/-- On the right summand, the signed coordinate permutations preserve the scaled sum
of squares of the shifted indices. -/
private lemma psiSplitFwd_inr_sq (a b : ℤ) :
    let p := psiSplitFwd (.inr (a, b))
    5 * ((4 * p.1 - 1) ^ 2 + (4 * p.2 - 1) ^ 2) = (10 * a - 3) ^ 2 + (10 * b - 1) ^ 2 := by
  dsimp only [psiSplitFwd]
  set A : ℤ := 10 * a - 3
  set B : ℤ := 10 * b - 1
  set x0 : ℤ := (2 * A - B) / 5
  set y0 : ℤ := (A + 2 * B) / 5
  have hx0 : 5 * x0 = 2 * A - B := by omega
  have hy0 : 5 * y0 = A + 2 * B := by omega
  have hxy : 5 * (x0 ^ 2 + y0 ^ 2) = A ^ 2 + B ^ 2 := by
    have h : 25 * (x0 ^ 2 + y0 ^ 2) = 5 * (A ^ 2 + B ^ 2) := by
      calc
        25 * (x0 ^ 2 + y0 ^ 2) = (5 * x0) ^ 2 + (5 * y0) ^ 2 := by ring
        _ = (2 * A - B) ^ 2 + (A + 2 * B) ^ 2 := by rw [hx0, hy0]
        _ = 5 * (A ^ 2 + B ^ 2) := by ring
    linarith
  rw [← hxy]
  congr 1
  split_ifs with h1 h2 h3 <;> dsimp only
  · have hm : 4 * ((-y0 + 1) / 4) - 1 = -y0 := by omega
    have hn : 4 * ((-x0 + 1) / 4) - 1 = -x0 := by omega
    rw [hm, hn]; ring
  · have hm : 4 * ((x0 + 1) / 4) - 1 = x0 := by omega
    have hn : 4 * ((-y0 + 1) / 4) - 1 = -y0 := by omega
    rw [hm, hn]; ring
  · have hm : 4 * ((-x0 + 1) / 4) - 1 = -x0 := by omega
    have hn : 4 * ((y0 + 1) / 4) - 1 = y0 := by omega
    rw [hm, hn]; ring
  · have hodd_x : x0 % 2 = 1 := by omega
    have hodd_y : y0 % 2 = 1 := by omega
    have hm : 4 * ((y0 + 1) / 4) - 1 = y0 := by omega
    have hn : 4 * ((x0 + 1) / 4) - 1 = x0 := by omega
    rw [hm, hn]; ring

private lemma psiSplitFwd_inl_term (q : ℂ) (u v : ℤ) :
    let p := psiSplitFwd (.inl (u, v))
    ramanujanThetaTerm q (q ^ 3) p.1 * ramanujanThetaTerm q (q ^ 3) p.2 =
      q * (ramanujanThetaTerm (q ^ 5) ((q ^ 5) ^ 3) u *
        ramanujanThetaTerm (q ^ 5) ((q ^ 5) ^ 3) v) := by
  dsimp only [psiSplitFwd]
  set m : ℤ := (2 * (4 * u - 1) - (4 * v - 1) + 1) / 4
  set n : ℤ := (-(4 * u - 1) - 2 * (4 * v - 1) + 1) / 4
  have hm : 4 * m - 1 = 2 * (4 * u - 1) - (4 * v - 1) := by omega
  have hn : 4 * n - 1 = -(4 * u - 1) - 2 * (4 * v - 1) := by omega
  have hsq : (4 * m - 1) ^ 2 + (4 * n - 1) ^ 2 = 5 * ((4 * u - 1) ^ 2 + (4 * v - 1) ^ 2) := by
    rw [hm, hn]; ring
  obtain ⟨i, hi, hui⟩ := psi_pair_pow (q ^ 5) u v
  obtain ⟨j, hj, hmj⟩ := psi_pair_pow q m n
  rw [hi, hj, ← pow_mul, ← pow_succ']
  congr 1
  apply Int.ofNat_inj.mp
  push_cast
  linarith only [hsq, hui, hmj]

private lemma psiSplitFwd_inr_term (q : ℂ) (a b : ℤ) :
    let p := psiSplitFwd (.inr (a, b))
    ramanujanThetaTerm q (q ^ 3) p.1 * ramanujanThetaTerm q (q ^ 3) p.2 =
      ramanujanThetaTerm q (q ^ 4) a * ramanujanThetaTerm (q ^ 2) (q ^ 3) b := by
  intro p
  obtain ⟨i, hi, hai⟩ := theta_term_pow q 1 4 a
  obtain ⟨j, hj, hbj⟩ := theta_term_pow q 2 3 b
  obtain ⟨k, hk, hmk⟩ := psi_pair_pow q p.1 p.2
  rw [pow_one] at hi
  rw [hk, hi, hj, ← pow_add]
  congr 1
  apply Int.ofNat_inj.mp
  push_cast at hai hbj ⊢
  have hsq : 5 * ((4 * p.1 - 1) ^ 2 + (4 * p.2 - 1) ^ 2) =
      (10 * a - 3) ^ 2 + (10 * b - 1) ^ 2 := psiSplitFwd_inr_sq a b
  linarith only [hai, hbj, hmk, hsq]

private lemma psi_sq_split {q : ℂ} (hq : ‖q‖ < 1) :
    θ q (q ^ 3) ^ 2 = q * θ (q ^ 5) ((q ^ 5) ^ 3) ^ 2 + θ q (q ^ 4) * θ (q ^ 2) (q ^ 3) := by
  have h4 : ‖q * q ^ 3‖ < 1 := by
    rw [show q * q ^ 3 = q ^ 4 by ring]
    exact norm_pow_lt hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
  have h20 : ‖q ^ 5 * (q ^ 5) ^ 3‖ < 1 := by
    rw [show q ^ 5 * (q ^ 5) ^ 3 = q ^ 20 by ring]
    exact norm_pow_lt hq (by decide)
  have h14 : ‖q * q ^ 4‖ < 1 := by
    rw [show q * q ^ 4 = q ^ 5 by ring]
    exact h5
  have h23 : ‖q ^ 2 * q ^ 3‖ < 1 := by
    rw [show q ^ 2 * q ^ 3 = q ^ 5 by ring]
    exact h5
  rw [sq, sq]
  have hL := psiSplitEquiv.hasSum_iff.mpr (theta_mul_hasSum h4 h4)
  refine hL.unique (HasSum.sum ?_ ?_)
  · exact ((theta_mul_hasSum h20 h20).mul_left q).congr_fun fun ⟨u, v⟩ =>
      psiSplitFwd_inl_term q u v
  · exact (theta_mul_hasSum h14 h23).congr_fun fun ⟨a, b⟩ => psiSplitFwd_inr_term q a b

/-- Equation (6) of Guadalupe (2026), Lemma 2, deduced from `psi_sq_split` and Equation (5). -/
private lemma eta_eq_six {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    P (q ^ 2) (q ^ 2) ^ 4 * P (q ^ 5) (q ^ 5) ^ 2 /
        (q * P q q ^ 2 * P (q ^ 10) (q ^ 10) ^ 4) =
      1 / ramanujanK q + 1 - ramanujanK q := by
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
  have hpsi1 := (ramanujan_psi_f_chi_eq_qPochhammer q hq).1
  have hpsi5 : θ (q ^ 5) ((q ^ 5) ^ 3) = P (q ^ 10) (q ^ 10) ^ 2 / P (q ^ 5) (q ^ 5) := by
    simpa only [← pow_mul, Nat.reduceMul] using (ramanujan_psi_f_chi_eq_qPochhammer (q ^ 5) h5).1
  have hprod : θ q (q ^ 4) * θ (q ^ 2) (q ^ 3) =
      P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 3 / (P q q * P (q ^ 10) (q ^ 10)) := by
    rw [theta_five hq q (q ^ 4) (by ring), theta_five hq (q ^ 2) (q ^ 3) (by ring),
      eq_div_iff (mul_ne_zero (poch1_ne_zero hq) (diag_ne_zero hq (n := 10) (by decide))),
      euler_split_five hq, euler_split_paired hq]
    ring
  have hsplit := psi_sq_split hq
  rw [hpsi1, hpsi5, hprod] at hsplit
  have h5eq := eta_eq_five hq hq0
  have hdiff : P (q ^ 2) (q ^ 2) ^ 4 * P (q ^ 5) (q ^ 5) ^ 2 /
      (q * P q q ^ 2 * P (q ^ 10) (q ^ 10) ^ 4) -
      P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 5 /
      (q * P q q * P (q ^ 10) (q ^ 10) ^ 5) = 1 := by
    field_simp [hq0, poch1_ne_zero hq, diag_ne_zero hq (n := 5) (by decide),
      diag_ne_zero hq (n := 10) (by decide)] at hsplit ⊢
    linear_combination hsplit
  linear_combination hdiff + h5eq

/-- For nonzero `q` with `‖q‖ < 1`, the three eta quotients and the two factors obtained
by clearing the denominator in the last two are nonzero. -/
private lemma eta_factors_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let X := ramanujanK q
    1 / X - X ≠ 0 ∧ 1 / X + 1 - X ≠ 0 ∧ 1 / X - 4 - X ≠ 0 ∧
      1 + X - X ^ 2 ≠ 0 ∧ 1 - 4 * X - X ^ 2 ≠ 0 := by
  let X := ramanujanK q
  have hX : X ≠ 0 := ramanujanK_ne_zero hq hq0
  obtain ⟨h6, h7⟩ : 1 / X + 1 - X ≠ 0 ∧ 1 / X - 4 - X ≠ 0 := by
    dsimp only [X]
    rw [← eta_eq_six hq hq0, ← eta_eq_seven hq hq0]
    simp [hq0, poch1_ne_zero hq, diag_ne_zero hq two_ne_zero,
      diag_ne_zero hq (n := 5) (by decide), diag_ne_zero hq (n := 10) (by decide)]
  exact ⟨eta_five_ne_zero hq hq0, h6, h7,
    fun h => h6 (by field_simp [hX]; linear_combination h),
    fun h => h7 (by field_simp [hX]; linear_combination h)⟩

/-- For nonzero `X`, clear the reciprocal in both combinations of eta quotients. -/
private lemma eta_ratios (X : ℂ) (hX : X ≠ 0) :
    (1 / X + 1 - X) / (1 / X - 4 - X) = (1 + X - X ^ 2) / (1 - 4 * X - X ^ 2) ∧
    (1 / X - X) * (1 / X - 4 - X) / (1 / X + 1 - X) =
      (1 - X ^ 2) * (1 - 4 * X - X ^ 2) / (X * (1 + X - X ^ 2)) := by
  have h5 : X * (1 / X - X) = 1 - X ^ 2 := by field_simp
  have h6 : X * (1 / X + 1 - X) = 1 + X - X ^ 2 := by field_simp
  have h7 : X * (1 / X - 4 - X) = 1 - 4 * X - X ^ 2 := by field_simp
  rw [← h5, ← h6, ← h7, mul_div_mul_left _ _ hX, mul_mul_mul_comm X _ X _,
    ← mul_assoc X X, mul_div_mul_left _ _ (mul_ne_zero hX hX)]
  exact ⟨rfl, rfl⟩

/-! ### Product forms for $\varphi$, $\psi$, and $f$ -/

private lemma phi_neg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    θ (-q) (-q) = P q q ^ 2 / P (q ^ 2) (q ^ 2) := by
  have h2 : ‖(-q) * (-q)‖ < 1 := by
    rw [neg_mul_neg, ← sq]
    exact norm_pow_lt hq two_ne_zero
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h2, neg_mul_neg, ← sq, neg_neg]
  have hchi := (ramanujan_psi_f_chi_eq_qPochhammer q hq).2.2.2
  rw [hchi]
  field_simp [diag_ne_zero hq two_ne_zero]

private lemma phi_pos_eq {q : ℂ} (hq : ‖q‖ < 1) :
    θ q q = P (q ^ 2) (q ^ 2) ^ 5 / (P q q ^ 2 * P (q ^ 4) (q ^ 4) ^ 2) := by
  have h2 : ‖q * q‖ < 1 := by
    rw [← sq]
    exact norm_pow_lt hq two_ne_zero
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h2, ← sq]
  have hchi := (ramanujan_psi_f_chi_eq_qPochhammer q hq).2.2.1
  rw [hchi]
  field_simp [poch1_ne_zero hq, diag_ne_zero hq (n := 4) (by decide)]

private lemma f_pos_eq {q : ℂ} (hq : ‖q‖ < 1) :
    P (-q) (-q) = P (q ^ 2) (q ^ 2) ^ 3 / (P q q * P (q ^ 4) (q ^ 4)) := by
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hs := qPochhammerInfRaw_split (-q) (-q) hneg 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    neg_sq, ← sq] at hs
  rw [hs, (ramanujan_psi_f_chi_eq_qPochhammer q hq).2.2.1]
  field_simp [poch1_ne_zero hq, diag_ne_zero hq (n := 4) (by decide)]

private lemma theta_zero_zero : θ 0 0 = 1 := by
  simpa using ramanujanThetaRaw_zero_left 0

private lemma poch_zero_zero : P 0 0 = 1 := by
  rw [qPochhammerInfRaw_eq_tprod]
  simp

end ramanujanK_eta_quotients_aux

open ramanujanK_eta_quotients_aux

/-! Notation of the source, on the open unit disk `‖q‖ < 1`:
* `f(-q^m) = (q^m; q^m)_∞` is `qPochhammerInfRaw (q ^ m) (q ^ m)`, and `f(q^m) = f(-(-q^m))` is
  `qPochhammerInfRaw (-q ^ m) (-q ^ m)` (Euler: `f(-x) = f(-x, -x²) = (x; x)_∞`);
* `φ(q) = f(q, q) = ∑_{n ∈ ℤ} q^{n²}` is `ramanujanThetaRaw q q`;
* `ψ(q) = f(q, q³) = ∑_{n ≥ 0} q^{n(n+1)/2}` is `ramanujanThetaRaw q (q ^ 3)`.
All raw sums and products converge on the disk, where they equal the canonical values. -/

/-- **Eta-quotient expressions for Ramanujan's function $k$.** Let $q$ be a complex number with
$0 < |q| < 1$, write $f_m = (q^m;q^m)_\infty = \prod_{n \ge 1} (1 - q^{mn})$ for $m \ge 1$, and let
$k = k(q)$ be the value of Ramanujan's function. Then
$$
\frac{f_2 f_5^5}{q f_1 f_{10}^5} = \frac{1}{k} - k, \qquad
\frac{f_2^4 f_5^2}{q f_1^2 f_{10}^4} = \frac{1}{k} + 1 - k, \qquad
\frac{f_1^3 f_5}{q f_2 f_{10}^3} = \frac{1}{k} - 4 - k.
$$

Source: Russelle Guadalupe, *New Proofs of Certain Theta Function Identities via Ramanujan's
Function*, INTEGERS 26 (2026), Article A41, Lemma 2, Equations (5)-(7)
(`integers-2026-A41-lem-2`). -/
public theorem ramanujanK_eta_quotients (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 5 /
        (q * qPochhammerInfRaw q q * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 5) =
      1 / ramanujanK q - ramanujanK q ∧
    qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 4 * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 2 /
        (q * qPochhammerInfRaw q q ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 4) =
      1 / ramanujanK q + 1 - ramanujanK q ∧
    qPochhammerInfRaw q q ^ 3 * qPochhammerInfRaw (q ^ 5) (q ^ 5) /
        (q * qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 3) =
      1 / ramanujanK q - 4 - ramanujanK q :=
  ⟨eta_eq_five hq hq0, eta_eq_six hq hq0, eta_eq_seven hq hq0⟩

/-- **Ramanujan's level-10 theta function identities.** For complex $x$ with $|x| < 1$, let
$\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$, $\psi(x) = \sum_{n \ge 0} x^{n(n+1)/2}$ and
$f(-x) = \prod_{n \ge 1} (1 - x^n)$, so that $f(x) = \prod_{n \ge 1} (1 - (-x)^n)$. Then for
every complex number $q$ with $|q| < 1$,
$$
\frac{\varphi(q)^5}{\varphi(q^5)} + \frac{\varphi(-q^2)^5}{\varphi(-q^{10})} +
2\,\frac{f(q)^5}{f(q^5)} = 4\,\frac{\psi(q)^5}{\psi(q^5)}
$$
and
$$
\varphi(q)^2 \varphi(q^5)^2 - \varphi(-q)^2 \varphi(-q^5)^2 - 16 q^3 \psi(q^2)^2 \psi(q^{10})^2 =
8 q\, f(-q^2)^2 f(-q^{10})^2.
$$

Source: Russelle Guadalupe, *New Proofs of Certain Theta Function Identities via Ramanujan's
Function*, INTEGERS 26 (2026), Article A41, Theorem 1, Equations (3) and (4)
(`integers-2026-A41-thm-1`). -/
public theorem ramanujan_theta_level_ten (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanThetaRaw q q ^ 5 / ramanujanThetaRaw (q ^ 5) (q ^ 5) +
        ramanujanThetaRaw (-q ^ 2) (-q ^ 2) ^ 5 / ramanujanThetaRaw (-q ^ 10) (-q ^ 10) +
        2 * (qPochhammerInfRaw (-q) (-q) ^ 5 / qPochhammerInfRaw (-q ^ 5) (-q ^ 5)) =
      4 * (ramanujanThetaRaw q (q ^ 3) ^ 5 / ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3)) ∧
    ramanujanThetaRaw q q ^ 2 * ramanujanThetaRaw (q ^ 5) (q ^ 5) ^ 2 -
        ramanujanThetaRaw (-q) (-q) ^ 2 * ramanujanThetaRaw (-q ^ 5) (-q ^ 5) ^ 2 -
        16 * q ^ 3 * ramanujanThetaRaw (q ^ 2) ((q ^ 2) ^ 3) ^ 2 *
          ramanujanThetaRaw (q ^ 10) ((q ^ 10) ^ 3) ^ 2 =
      8 * q * qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 2 := by
  by_cases hq0 : q = 0
  · subst q
    simp [theta_zero_zero, poch_zero_zero]
    norm_num
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt hq two_ne_zero
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
  have h10 : ‖q ^ 10‖ < 1 := norm_pow_lt hq (by decide)
  have hf1 : qPochhammerInfRaw q q ≠ 0 := poch1_ne_zero hq
  have hf2 : qPochhammerInfRaw (q ^ 2) (q ^ 2) ≠ 0 := diag_ne_zero hq two_ne_zero
  have hf4 : qPochhammerInfRaw (q ^ 4) (q ^ 4) ≠ 0 := diag_ne_zero hq (by decide)
  have hf5 : qPochhammerInfRaw (q ^ 5) (q ^ 5) ≠ 0 := diag_ne_zero hq (by decide)
  have hf10 : qPochhammerInfRaw (q ^ 10) (q ^ 10) ≠ 0 := diag_ne_zero hq (by decide)
  have hf20 : qPochhammerInfRaw (q ^ 20) (q ^ 20) ≠ 0 := diag_ne_zero hq (by decide)
  obtain ⟨h5q, h6q, h7q⟩ := ramanujanK_eta_quotients q hq hq0
  obtain ⟨h5q2, h6q2, h7q2⟩ := ramanujanK_eta_quotients (q ^ 2) h2 (pow_ne_zero 2 hq0)
  simp only [← pow_mul, Nat.reduceMul] at h5q2 h6q2 h7q2
  obtain ⟨hE5X, hE6X, hE7X, hE6Xp, hE7Xp⟩ := eta_factors_ne_zero hq hq0
  obtain ⟨hE5Y, hE6Y, hE7Y, hE6Yp, hE7Yp⟩ := eta_factors_ne_zero h2 (pow_ne_zero 2 hq0)
  have hrel := ramanujanK_sq_relation q hq
  set X := ramanujanK q
  set Y := ramanujanK (q ^ 2)
  have hX : X ≠ 0 := ramanujanK_ne_zero hq hq0
  have hY : Y ≠ 0 := ramanujanK_ne_zero h2 (pow_ne_zero 2 hq0)
  set f1 := qPochhammerInfRaw q q
  set f2 := qPochhammerInfRaw (q ^ 2) (q ^ 2)
  set f4 := qPochhammerInfRaw (q ^ 4) (q ^ 4)
  set f5 := qPochhammerInfRaw (q ^ 5) (q ^ 5)
  set f10 := qPochhammerInfRaw (q ^ 10) (q ^ 10)
  set f20 := qPochhammerInfRaw (q ^ 20) (q ^ 20)
  -- Rewrite all theta and Euler factors in terms of f1, f2, f4, f5, f10, f20.
  have hphi1 : ramanujanThetaRaw q q = f2 ^ 5 / (f1 ^ 2 * f4 ^ 2) := phi_pos_eq hq
  have hphi5 : ramanujanThetaRaw (q ^ 5) (q ^ 5) = f10 ^ 5 / (f5 ^ 2 * f20 ^ 2) := by
    simpa only [← pow_mul, Nat.reduceMul] using phi_pos_eq h5
  have hphin1 : ramanujanThetaRaw (-q) (-q) = f1 ^ 2 / f2 := phi_neg_eq hq
  have hphin5 : ramanujanThetaRaw (-q ^ 5) (-q ^ 5) = f5 ^ 2 / f10 := by
    simpa only [← pow_mul, Nat.reduceMul] using phi_neg_eq h5
  have hphin2 : ramanujanThetaRaw (-q ^ 2) (-q ^ 2) = f2 ^ 2 / f4 := by
    simpa only [← pow_mul, Nat.reduceMul] using phi_neg_eq h2
  have hphin10 : ramanujanThetaRaw (-q ^ 10) (-q ^ 10) = f10 ^ 2 / f20 := by
    simpa only [← pow_mul, Nat.reduceMul] using phi_neg_eq h10
  have hpsi1 : ramanujanThetaRaw q (q ^ 3) = f2 ^ 2 / f1 :=
    (ramanujan_psi_f_chi_eq_qPochhammer q hq).1
  have hpsi5 : ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3) = f10 ^ 2 / f5 := by
    simpa only [← pow_mul, Nat.reduceMul] using (ramanujan_psi_f_chi_eq_qPochhammer (q ^ 5) h5).1
  have hpsi2 : ramanujanThetaRaw (q ^ 2) ((q ^ 2) ^ 3) = f4 ^ 2 / f2 := by
    simpa only [← pow_mul, Nat.reduceMul] using (ramanujan_psi_f_chi_eq_qPochhammer (q ^ 2) h2).1
  have hpsi10 : ramanujanThetaRaw (q ^ 10) ((q ^ 10) ^ 3) = f20 ^ 2 / f10 := by
    simpa only [← pow_mul, Nat.reduceMul] using
      (ramanujan_psi_f_chi_eq_qPochhammer (q ^ 10) h10).1
  have hfpos1 : qPochhammerInfRaw (-q) (-q) = f2 ^ 3 / (f1 * f4) := f_pos_eq hq
  have hfpos5 : qPochhammerInfRaw (-q ^ 5) (-q ^ 5) = f10 ^ 3 / (f5 * f20) := by
    simpa only [← pow_mul, Nat.reduceMul] using f_pos_eq h5
  constructor
  · -- Equation (3): divide by φ(-q²)⁵ / φ(-q¹⁰) = f2¹⁰ * f20 / (f4⁵ * f10²).
    set A := (1 / X + 1 - X) / (1 / X - 4 - X)
    set B := (1 / Y + 1 - Y) / (1 / Y - 4 - Y)
    have hA : f2 ^ 5 * f5 / (f1 ^ 5 * f10) = A := by
      dsimp only [A]
      rw [← h6q, ← h7q]
      field_simp [hq0, hf1, hf2, hf5, hf10]
    have hB : f4 ^ 5 * f10 / (f2 ^ 5 * f20) = B := by
      dsimp only [B]
      rw [← h6q2, ← h7q2]
      field_simp [hq0, hf2, hf4, hf10, hf20]
    have hAB : A ^ 2 + B + 2 * A * B = 4 * A * B ^ 2 := by
      dsimp only [A, B]
      rw [(eta_ratios X hX).1, (eta_ratios Y hY).1]
      set dX := 1 - 4 * X - X ^ 2
      set dY := 1 - 4 * Y - Y ^ 2
      field_simp [hE7Xp, hE7Yp]
      dsimp only [dX, dY]
      linear_combination
        (25 * X ^ 2 * Y ^ 2 - 25 * X ^ 2 * Y - 50 * X * Y + 25 * Y + 25) * hrel
    have hBne : B ≠ 0 := div_ne_zero hE6Y hE7Y
    rw [hphi1, hphi5, hphin2, hphin10, hfpos1, hfpos5, hpsi1, hpsi5]
    have hscale : f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero 10 hf2) hf20)
        (mul_ne_zero (pow_ne_zero 5 hf4) (pow_ne_zero 2 hf10))
    have h1 : (f2 ^ 5 / (f1 ^ 2 * f4 ^ 2)) ^ 5 / (f10 ^ 5 / (f5 ^ 2 * f20 ^ 2)) =
        (f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2)) * (A ^ 2 / B) := by
      rw [← hA, ← hB]
      field_simp [hf1, hf2, hf4, hf5, hf10, hf20]
    have h2' : (f2 ^ 2 / f4) ^ 5 / (f10 ^ 2 / f20) =
        (f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2)) * 1 := by
      field_simp [hf2, hf4, hf10, hf20]
    have h3 : (f2 ^ 3 / (f1 * f4)) ^ 5 / (f10 ^ 3 / (f5 * f20)) =
        (f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2)) * A := by
      rw [← hA]
      field_simp [hf1, hf2, hf4, hf5, hf10, hf20]
    have h4' : (f2 ^ 2 / f1) ^ 5 / (f10 ^ 2 / f5) =
        (f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2)) * (A * B) := by
      rw [← hA, ← hB]
      field_simp [hf1, hf2, hf4, hf5, hf10, hf20]
    rw [h1, h2', h3, h4']
    have hAB' : A ^ 2 / B + 1 + 2 * A = 4 * (A * B) := by
      field_simp [hBne]
      linear_combination hAB
    linear_combination (f2 ^ 10 * f20 / (f4 ^ 5 * f10 ^ 2)) * hAB'
  · -- Equation (4): divide by q * f2² * f10².
    set U := (1 / X - X) * (1 / X - 4 - X) / (1 / X + 1 - X)
    set V := (1 / Y - Y) * (1 / Y - 4 - Y) / (1 / Y + 1 - Y)
    have hU : f1 ^ 4 * f5 ^ 4 / (q * f2 ^ 4 * f10 ^ 4) = U := by
      dsimp only [U]
      rw [← h5q, ← h6q, ← h7q]
      field_simp [hq0, hf1, hf2, hf5, hf10]
    have hV : f2 ^ 4 * f10 ^ 4 / (q ^ 2 * f4 ^ 4 * f20 ^ 4) = V := by
      dsimp only [V]
      rw [← h5q2, ← h6q2, ← h7q2]
      field_simp [hq0, hf2, hf4, hf10, hf20]
    have hUne : U ≠ 0 := div_ne_zero (mul_ne_zero hE5X hE7X) hE6X
    have hVne : V ≠ 0 := div_ne_zero (mul_ne_zero hE5Y hE7Y) hE6Y
    have hUV : V / U = U + 16 / V + 8 := by
      have hUV0 : V ^ 2 = U ^ 2 * V + 16 * U + 8 * U * V := by
        dsimp only [U, V]
        rw [(eta_ratios X hX).2, (eta_ratios Y hY).2]
        field_simp [hX, hY, hE6Xp, hE6Yp]
        linear_combination
          ((1 + 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) +
            (-2 + 14 * X - 8 * X ^ 2 - 16 * X ^ 3 + 3 * X ^ 4 - X ^ 6) * Y +
            (-9 + 28 * X - 30 * X ^ 3 + 20 * X ^ 4 + 18 * X ^ 5 + 4 * X ^ 6) * Y ^ 2 +
            (-3 + 6 * X + 15 * X ^ 2 - 40 * X ^ 3 - 15 * X ^ 4 + 6 * X ^ 5 + 3 * X ^ 6) * Y ^ 3 +
            (4 - 18 * X + 20 * X ^ 2 + 30 * X ^ 3 - 28 * X ^ 5 - 9 * X ^ 6) * Y ^ 4 +
            (1 - 3 * X ^ 2 - 16 * X ^ 3 + 8 * X ^ 4 + 14 * X ^ 5 + 2 * X ^ 6) * Y ^ 5 +
            (X ^ 2 + 2 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + X ^ 6) * Y ^ 6) * hrel
      field_simp [hUne, hVne]
      linear_combination hUV0
    rw [hphi1, hphi5, hphin1, hphin5, hpsi2, hpsi10]
    have h1 : (f2 ^ 5 / (f1 ^ 2 * f4 ^ 2)) ^ 2 * (f10 ^ 5 / (f5 ^ 2 * f20 ^ 2)) ^ 2 =
        (q * f2 ^ 2 * f10 ^ 2) * (V / U) := by
      rw [← hU, ← hV]
      field_simp [hq0, hf1, hf2, hf4, hf5, hf10, hf20]
    have h2' : (f1 ^ 2 / f2) ^ 2 * (f5 ^ 2 / f10) ^ 2 = (q * f2 ^ 2 * f10 ^ 2) * U := by
      rw [← hU]
      field_simp [hq0, hf1, hf2, hf5, hf10]
    have h3 : 16 * q ^ 3 * (f4 ^ 2 / f2) ^ 2 * (f20 ^ 2 / f10) ^ 2 =
        (q * f2 ^ 2 * f10 ^ 2) * (16 / V) := by
      rw [← hV]
      field_simp [hq0, hf2, hf4, hf10, hf20]
    rw [h1, h2', h3]
    linear_combination (q * f2 ^ 2 * f10 ^ 2) * hUV

end

end MetaMathlibExt
