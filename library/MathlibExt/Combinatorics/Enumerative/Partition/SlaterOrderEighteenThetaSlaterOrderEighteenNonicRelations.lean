/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct

/-!
# Relations between the order-eighteen and nonic Rogers–Ramanujan functions

The seven relations in `slaterOrderEighteen_nonic_relations` hold for complex `q` with
`‖q‖ < 1`. The proof uses the theta product identity, the Jacobi triple product,
residue-class splitting, and nonvanishing of the denominators on the open unit disk.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 2, Equations (21)-(27).
-/

namespace MetaMathlibExt

@[expose] public section

open QPochhammer

private noncomputable def eta (q : ℂ) (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)
private noncomputable def theta (q : ℂ) (a b : ℕ) : ℂ :=
  ramanujanThetaRaw (-q ^ a) (-q ^ b)

private lemma pochhammer_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    qPochhammerInfRaw a b ≠ 0 := by
  simp only [qPochhammerInfRaw_eq_tprod, sub_eq_add_neg, ← neg_mul]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have hn : ‖a * b ^ n‖ < 1 := calc
      ‖a * b ^ n‖ = ‖a‖ * ‖b‖ ^ n := by rw [norm_mul, norm_pow]
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg _) hb.le) (norm_nonneg _)
      _ < 1 := by simpa using ha
    have hz : a * b ^ n = 1 := by linear_combination -he
    simp only [hz, norm_one, lt_self_iff_false] at hn
  · simpa only [norm_mul, norm_neg, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left ‖a‖

private lemma eta_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    eta q k ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  exact pochhammer_ne_zero h h

private lemma theta_product {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (hab : a + b ≠ 0) :
    theta q a b = eta q (a + b) * qPochhammerInfRaw (q ^ a) (q ^ (a + b)) *
      qPochhammerInfRaw (q ^ b) (q ^ (a + b)) := by
  have hp : (-q ^ a) * (-q ^ b) = q ^ (a + b) := by rw [neg_mul_neg, pow_add]
  have hn : ‖(-q ^ a) * (-q ^ b)‖ < 1 := by
    rw [hp, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hab
  simpa only [theta, eta, hp, neg_neg] using ramanujanThetaRaw_eq_qPochhammerInfRaw hn

private lemma theta_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) : theta q a b ≠ 0 := by
  have hab : a + b ≠ 0 := by omega
  have hn (n : ℕ) (h : n ≠ 0) : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq h
  rw [theta_product hq a b hab]
  exact mul_ne_zero (mul_ne_zero (eta_ne_zero hq hab)
    (pochhammer_ne_zero (hn a ha) (hn (a + b) hab)))
    (pochhammer_ne_zero (hn b hb) (hn (a + b) hab))

private lemma split_power {q : ℂ} (hq : ‖q‖ < 1) (a b d : ℕ) (hb : b ≠ 0)
    [NeZero d] :
    qPochhammerInfRaw (q ^ a) (q ^ b) =
      ∏ i : Fin d, qPochhammerInfRaw (q ^ (a + b * i.val)) (q ^ (b * d)) := by
  have hn : ‖q ^ b‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hb
  simpa only [pow_add, pow_mul] using qPochhammerInfRaw_split (q ^ a) (q ^ b) hn d

private lemma doubled_product {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ)
    (hab : a + b = 9) :
    theta q a b * eta q 18 ^ 2 = theta q a (a + 2 * b) *
      theta q b (2 * a + b) * eta q 9 := by
  rw [theta_product hq a b (by omega), theta_product hq a (a + 2 * b) (by omega),
    theta_product hq b (2 * a + b) (by omega)]
  have h₁ : a + (a + 2 * b) = 18 := by omega
  have h₂ : b + (2 * a + b) = 18 := by omega
  have h₃ : a + 9 = 2 * a + b := by omega
  have h₄ : b + 9 = a + 2 * b := by omega
  rw [hab, h₁, h₂, split_power hq a 9 2 (by decide), split_power hq b 9 2 (by decide)]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one,
    Nat.add_zero, h₃, h₄]
  ring

private lemma order_eighteen_product {q : ℂ} (hq : ‖q‖ < 1) :
    theta q 7 11 * theta q 5 13 * theta q 1 17 *
        qPochhammerInfRaw (q ^ 3) (q ^ 6) =
      qPochhammerInfRaw q (q ^ 2) * eta q 18 ^ 3 := by
  rw [theta_product hq 7 11 (by decide), theta_product hq 5 13 (by decide),
    theta_product hq 1 17 (by decide)]
  have h₁ := split_power hq 1 2 9 (by decide)
  have h₃ := split_power hq 3 6 3 (by decide)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.mul_zero, Nat.mul_succ, Nat.add_zero, Nat.reduceAdd, mul_one,
    pow_one] at h₁ h₃
  simp only [Nat.reduceAdd, pow_one]
  rw [h₁, h₃]
  ring

private lemma theta_one_two_eta {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanThetaRaw (q ^ 3) (q ^ 6) * eta q 3 * eta q 18 =
      eta q 9 ^ 2 * eta q 6 := by
  have h₃ : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h₉ : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have ht := ramanujanTheta_one_two h₃
  have he := (ramanujanTheta_eta_quotients h₉).2.2.1
  have hc := (ramanujanTheta_eta_quotients h₃).2.2.2.2.2.2
  simp only [← pow_mul, Nat.reduceMul] at ht he hc
  apply mul_right_cancel₀ (pochhammer_ne_zero h₃ (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide) : ‖q ^ 6‖ < 1))
  dsimp only [eta]
  calc
    _ = (ramanujanThetaRaw (q ^ 3) (q ^ 6) * qPochhammerInfRaw (q ^ 3) (q ^ 6)) *
        qPochhammerInfRaw (q ^ 3) (q ^ 3) * qPochhammerInfRaw (q ^ 18) (q ^ 18) := by ring
    _ = qPochhammerInfRaw (q ^ 3) (q ^ 3) *
        (ramanujanThetaRaw (-q ^ 9) (-q ^ 9) * qPochhammerInfRaw (q ^ 18) (q ^ 18)) := by
      rw [ht]
      ring
    _ = qPochhammerInfRaw (q ^ 3) (q ^ 3) * qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 2 := by
      rw [he]
    _ = _ := by rw [← hc]; ring

private lemma nonic_products {q : ℂ} (hq : ‖q‖ < 1) :
    theta q 7 11 * theta q 8 10 + q ^ 3 * theta q 1 17 * theta q 2 16 =
        theta q 4 5 * ramanujanThetaRaw (q ^ 3) (q ^ 6) ∧
      theta q 5 13 * theta q 8 10 - q ^ 2 * theta q 1 17 * theta q 4 14 =
        theta q 2 7 * ramanujanThetaRaw (q ^ 3) (q ^ 6) ∧
      theta q 7 11 * theta q 4 14 - q * theta q 5 13 * theta q 2 16 =
        theta q 1 8 * ramanujanThetaRaw (q ^ 3) (q ^ 6) := by
  by_cases hzero : q = 0
  · subst q
    simp [theta, ramanujanThetaRaw_zero_left]
  · have hn : ‖q ^ 9‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
    have hA := ramanujanTheta_mul_of_mul_eq (a := q ^ 3) (b := q ^ 6)
      (c := -q ^ 4) (d := -q ^ 5) (pow_ne_zero _ hzero)
      (by simpa only [← pow_add] using hn) (by ring)
    have hB := ramanujanTheta_mul_of_mul_eq (a := -q ^ 2) (b := -q ^ 7)
      (c := q ^ 3) (d := q ^ 6) (neg_ne_zero.mpr (pow_ne_zero _ hzero))
      (by simpa only [neg_mul_neg, ← pow_add] using hn) (by ring)
    have hC := ramanujanTheta_mul_of_mul_eq (a := -q) (b := -q ^ 8)
      (c := q ^ 3) (d := q ^ 6) (neg_ne_zero.mpr hzero)
      (by simpa only [neg_mul_neg, ← pow_succ'] using hn) (by ring)
    have hdiv₁ : -q ^ 4 / q ^ 3 = -q := by field_simp
    have hdiv₂ : -q ^ 5 / q ^ 3 = -q ^ 2 := by field_simp
    have hdiv₃ : q ^ 3 / (-q ^ 2) = -q := by field_simp
    have hdiv₄ : q ^ 6 / (-q ^ 2) = -q ^ 4 := by field_simp
    have hdiv₅ : q ^ 3 / (-q) = -q ^ 2 := by field_simp
    have hdiv₆ : q ^ 6 / (-q) = -q ^ 5 := by field_simp
    simp only [hdiv₁, hdiv₂] at hA
    simp only [hdiv₃, hdiv₄] at hB
    simp only [hdiv₅, hdiv₆] at hC
    ring_nf at hA hB hC
    simp only [theta, pow_one]
    exact ⟨by linear_combination -hA, by linear_combination -hB, by linear_combination -hC⟩

/-- **Relations between the order-eighteen and the nonic Rogers–Ramanujan functions.** Let $q$
be a complex number with $|q| < 1$. Write $(a;q)_\infty = \prod_{n \ge 0} (1 - a q^n)$ and
$f_k = (q^k;q^k)_\infty$, let $f(a,b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$ be
Ramanujan's theta function, and set $P_n = f(-q^{7n},-q^{11n})/f_{6n}$,
$Q_n = f(-q^{5n},-q^{13n})/f_{6n}$, $R_n = f(-q^n,-q^{17n})/f_{6n}$,
$A_n = f(-q^{4n},-q^{5n})/f_{3n}$, $B_n = f(-q^{2n},-q^{7n})/f_{3n}$ and
$C_n = f(-q^n,-q^{8n})/f_{3n}$. Then

$$P_1 Q_1 R_1 = \frac{(q;q^2)_\infty \, f_{18}^3}{(q^3;q^6)_\infty \, f_6^3},$$

$$\frac{P_1 A_2 + q^3 R_1 C_2}{A_1} = \frac{Q_1 A_2 - q^2 R_1 B_2}{B_1} =
\frac{P_1 B_2 - q Q_1 C_2}{C_1} = \frac{f_9^2}{f_6 f_{18}}$$

and

$$\frac{P_1 A_2 + Q_1 B_2 + q^3 R_1 C_2}{A_1} = \frac{Q_1 A_2 - q^2 R_1 B_2 + P_1 C_2}{B_1} =
\frac{R_1 A_2 + P_1 B_2 - q Q_1 C_2}{C_1} = \frac{f_9^2}{f_6 f_{18}} +
\frac{f_3 f_{18}^2}{f_6^2 f_9}.$$

These are the source's relations (21)–(27). Here $P_n$, $Q_n$, $R_n$ are the order-eighteen
functions of Theorem 1 and $A_n$, $B_n$, $C_n$ the nonic Rogers–Ramanujan functions
$A(q) = f(-q^4,-q^5)/f(-q^3)$, $B(q) = f(-q^2,-q^7)/f(-q^3)$, $C(q) = f(-q,-q^8)/f(-q^3)$
evaluated at $q^n$, with $f(-q^3) = f_3$; the first relation reads
$P_1 Q_1 R_1 = \chi(-q) f_{18}^3 / (\chi(-q^3) f_6^3)$ with $\chi(-q) = (q;q^2)_\infty$.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 2, Equations (21)-(27) (`integers-2024-A103-thm-2`). -/
public theorem slaterOrderEighteen_nonic_relations {q : ℂ} (hq : ‖q‖ < 1) :
    let f : ℕ → ℂ := fun k => qPochhammerInfRaw (q ^ k) (q ^ k)
    let P : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) / f (6 * n)
    let Q : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) / f (6 * n)
    let R : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) / f (6 * n)
    let A : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 4) (-(q ^ n) ^ 5) / f (3 * n)
    let B : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 2) (-(q ^ n) ^ 7) / f (3 * n)
    let C : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 8) / f (3 * n)
    P 1 * Q 1 * R 1 =
        qPochhammerInfRaw q (q ^ 2) * f 18 ^ 3 / (qPochhammerInfRaw (q ^ 3) (q ^ 6) * f 6 ^ 3) ∧
      (P 1 * A 2 + q ^ 3 * R 1 * C 2) / A 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (Q 1 * A 2 - q ^ 2 * R 1 * B 2) / B 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (P 1 * B 2 - q * Q 1 * C 2) / C 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (P 1 * A 2 + Q 1 * B 2 + q ^ 3 * R 1 * C 2) / A 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) ∧
      (Q 1 * A 2 - q ^ 2 * R 1 * B 2 + P 1 * C 2) / B 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) ∧
      (R 1 * A 2 + P 1 * B 2 - q * Q 1 * C 2) / C 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9)
    := by
  dsimp only
  simp only [pow_one, ← pow_mul, Nat.reduceMul]
  let x := theta q 7 11
  let y := theta q 5 13
  let z := theta q 1 17
  let a := theta q 4 5
  let b := theta q 2 7
  let c := theta q 1 8
  let u := theta q 8 10
  let v := theta q 4 14
  let w := theta q 2 16
  let e₃ := eta q 3
  let e₆ := eta q 6
  let e₉ := eta q 9
  let e₁₈ := eta q 18
  let χ := qPochhammerInfRaw (q ^ 3) (q ^ 6)
  let τ := ramanujanThetaRaw (q ^ 3) (q ^ 6)
  have hz : theta q 1 17 = ramanujanThetaRaw (-q) (-q ^ 17) := by
    simp only [theta, pow_one]
  have hc : theta q 1 8 = ramanujanThetaRaw (-q) (-q ^ 8) := by
    simp only [theta, pow_one]
  rw [← hz, ← hc]
  change x / e₆ * (y / e₆) * (z / e₆) =
      qPochhammerInfRaw q (q ^ 2) * e₁₈ ^ 3 / (χ * e₆ ^ 3) ∧
    (x / e₆ * (u / e₆) + q ^ 3 * (z / e₆) * (w / e₆)) / (a / e₃) =
      e₉ ^ 2 / (e₆ * e₁₈) ∧
    (y / e₆ * (u / e₆) - q ^ 2 * (z / e₆) * (v / e₆)) / (b / e₃) =
      e₉ ^ 2 / (e₆ * e₁₈) ∧
    (x / e₆ * (v / e₆) - q * (y / e₆) * (w / e₆)) / (c / e₃) =
      e₉ ^ 2 / (e₆ * e₁₈) ∧
    (x / e₆ * (u / e₆) + y / e₆ * (v / e₆) + q ^ 3 * (z / e₆) * (w / e₆)) /
      (a / e₃) = e₉ ^ 2 / (e₆ * e₁₈) + e₃ * e₁₈ ^ 2 / (e₆ ^ 2 * e₉) ∧
    (y / e₆ * (u / e₆) - q ^ 2 * (z / e₆) * (v / e₆) + x / e₆ * (w / e₆)) /
      (b / e₃) = e₉ ^ 2 / (e₆ * e₁₈) + e₃ * e₁₈ ^ 2 / (e₆ ^ 2 * e₉) ∧
    (z / e₆ * (u / e₆) + x / e₆ * (v / e₆) - q * (y / e₆) * (w / e₆)) /
      (c / e₃) = e₉ ^ 2 / (e₆ * e₁₈) + e₃ * e₁₈ ^ 2 / (e₆ ^ 2 * e₉)
  have n₃ : e₃ ≠ 0 := eta_ne_zero hq (by decide)
  have n₆ : e₆ ≠ 0 := eta_ne_zero hq (by decide)
  have n₉ : e₉ ≠ 0 := eta_ne_zero hq (by decide)
  have n₁₈ : e₁₈ ≠ 0 := eta_ne_zero hq (by decide)
  have na : a ≠ 0 := theta_ne_zero hq (by decide) (by decide)
  have nb : b ≠ 0 := theta_ne_zero hq (by decide) (by decide)
  have nc : c ≠ 0 := theta_ne_zero hq (by decide) (by decide)
  have nχ : χ ≠ 0 := pochhammer_ne_zero (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)) (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide))
  have ht : τ * e₃ * e₁₈ = e₉ ^ 2 * e₆ := theta_one_two_eta hq
  have hp : x * y * z * χ = qPochhammerInfRaw q (q ^ 2) * e₁₈ ^ 3 :=
    order_eighteen_product hq
  have hA : x * u + q ^ 3 * z * w = a * τ := (nonic_products hq).1
  have hB : y * u - q ^ 2 * z * v = b * τ := (nonic_products hq).2.1
  have hC : x * v - q * y * w = c * τ := (nonic_products hq).2.2
  have hdA : a * e₁₈ ^ 2 = v * y * e₉ := doubled_product hq 4 5 (by decide)
  have hdB : b * e₁₈ ^ 2 = w * x * e₉ := doubled_product hq 2 7 (by decide)
  have hdC : c * e₁₈ ^ 2 = z * u * e₉ := doubled_product hq 1 8 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [n₆, nχ]
    linear_combination hp
  · field_simp [n₃, n₆, n₁₈, na]
    linear_combination e₃ * e₁₈ * hA + a * ht
  · field_simp [n₃, n₆, n₁₈, nb]
    linear_combination e₃ * e₁₈ * hB + b * ht
  · field_simp [n₃, n₆, n₁₈, nc]
    linear_combination e₃ * e₁₈ * hC + c * ht
  · field_simp [n₃, n₆, n₉, n₁₈, na]
    linear_combination e₃ * e₁₈ * e₉ * hA + a * e₉ * ht - e₃ * e₁₈ * hdA
  · field_simp [n₃, n₆, n₉, n₁₈, nb]
    linear_combination e₃ * e₁₈ * e₉ * hB + b * e₉ * ht - e₃ * e₁₈ * hdB
  · field_simp [n₃, n₆, n₉, n₁₈, nc]
    linear_combination e₃ * e₁₈ * e₉ * hC + c * e₉ * ht - e₃ * e₁₈ * hdC

end

end MetaMathlibExt
