/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence

/-!
# Binomial parity sums with upper argument `n + 5 * k`

We prove the run length transform identities for lower arguments `2 * n + 2 * k` and `2 * k`.
In both cases the run weights `S` satisfy `S (m + 4) = S (m + 3) + S (m + 2) - S (m + 1) + S m`
for every natural `m`. Their initial values are `1, 1, 1, 1` in the first case and `1, 2, 2, 3`
in the second. We use Lucas's theorem on the low binary digits of both binomial coefficients
and derive the carry transitions directly instead of computing them with Walnut.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Theorems 10 and 11
  (pp. 10–11). The reset and shift of the run weights follow the companion-matrix argument
  of Lemma 1 and Theorem 1 in the same article.
* The proof for `2 * k` reuses the binary Lucas step and sum splitting of
  `runLengthTransform_choose_add_five_mul_two_mul_add_two_mul` in this module,
  `MathlibExt.NumberTheory.BinomialParitySumFive`, with a different carry invariant.
  Both proofs use `runLengthTransform_linearRecurrence_eq_linearRep` from
  `MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence`.
-/

namespace MetaMathlibExt
namespace BinomialParitySumFive

-- The carries a and b are added to the upper and lower arguments of the first binomial.
-- Its lower argument is p * n + 2 * k before adding the carry.
private def term (p a b n k : ℕ) : ℤ :=
  (((n + 5 * k + a).choose (p * n + 2 * k + b) * n.choose k) % 2 : ℕ)

private def count (p a b n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), term p a b n k

private theorem choose_step (x y a b : ℕ) :
    (2 * x + a).choose (2 * y + b) ≡
      (a % 2).choose (b % 2) * (x + a / 2).choose (y + b / 2) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  convert! Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := 2) (n := 2 * x + a) (k := 2 * y + b) using 2 <;> congr 1 <;> omega

private theorem choose_digit {r s : ℕ} (hr : r < 2) (hs : s < 2) :
    r.choose s = if s ≤ r then 1 else 0 := by
  interval_cases r <;> interval_cases s <;> decide

-- Each surviving pair of low digits contributes exactly the term for the next two carries.
private theorem term_step (p a b n k d e : ℕ) (hd : d < 2) (he : e < 2) :
    term p a b (2 * n + d) (2 * k + e) =
      if e ≤ d ∧ (p * d + 2 * e + b) % 2 ≤ (d + 5 * e + a) % 2 then
        term p ((d + 5 * e + a) / 2) ((p * d + 2 * e + b) / 2) n k else 0 := by
  let u := d + 5 * e + a
  let v := p * d + 2 * e + b
  have h := (choose_step (n + 5 * k) (p * n + 2 * k) u v).mul (choose_step n k d e)
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he,
    add_zero, add_zero, choose_digit hd he, choose_digit (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))] at h
  have htop : 2 * n + d + 5 * (2 * k + e) + a = 2 * (n + 5 * k) + u := by dsimp [u]; omega
  have hbot : p * (2 * n + d) + 2 * (2 * k + e) + b = 2 * (p * n + 2 * k) + v := by
    simp only [v, Nat.mul_add, Nat.mul_left_comm p 2]
    omega
  unfold term
  rw [htop, hbot, h]
  by_cases h₁ : e ≤ d <;> by_cases h₂ : v % 2 ≤ u % 2 <;>
    dsimp only [v, u] at h₂ ⊢ <;> simp [h₁, h₂]

private theorem sum_pairs (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k =
      ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private def branch (p a b n d e : ℕ) : ℤ :=
  if e ≤ d ∧ (p * d + 2 * e + b) % 2 ≤ (d + 5 * e + a) % 2 then
    count p ((d + 5 * e + a) / 2) ((p * d + 2 * e + b) / 2) n else 0

private theorem count_step (p a b n d : ℕ) (hd : d < 2) :
    count p a b (2 * n + d) = branch p a b n d 0 + branch p a b n d 1 := by
  have pad : count p a b (2 * n + d) =
      ∑ k ∈ Finset.range (2 * (n + 1)), term p a b (2 * n + d) k := by
    unfold count
    rw [Nat.mul_succ]
    interval_cases d
    · simp only [add_zero, Finset.sum_range_succ (n := 2 * n + 1)]
      simp [term]
    · rfl
  rw [pad, sum_pairs, Finset.sum_add_distrib]
  have evenTerm (k : ℕ) := term_step p a b n k d 0 hd (by decide)
  simp only [add_zero] at evenTerm
  simp only [evenTerm, term_step p a b n _ d 1 hd (by decide)]
  simp [branch, count, Finset.sum_ite_irrel]

open Matrix

private def recurrenceCoeffs : Fin 4 → ℤ := ![1, 1, -1, 1]

private def advance : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if (i : ℕ) < 3 then (if (j : ℕ) = i + 1 then 1 else 0)
    else recurrenceCoeffs (Fin.rev j)

private def digitMatrix (S : ℕ → ℤ) (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if d = 0 then vecMulVec (fun i => S i) (Pi.single 0 1) else advance

private theorem advance_mulVec (x : Fin 4 → ℤ) :
    advance *ᵥ x = ![x 1, x 2, x 3, x 3 + x 2 - x 1 + x 0] := by
  funext i
  fin_cases i <;>
    norm_num [advance, mulVec_apply_eq_sum, Fin.sum_univ_succ, recurrenceCoeffs, Fin.rev]
  omega

-- The first matrix factor uses the least significant digit, as in the carry recursion.
private def weight (S : ℕ → ℤ) (bs : List ℕ) : Fin 4 → ℤ :=
  (bs.map (digitMatrix S)).prod *ᵥ (fun i => S i)

private theorem weight_nil (S : ℕ → ℤ) (i : Fin 4) : weight S [] i = S i := by
  simp [weight]

private theorem weight_cons_zero (S : ℕ → ℤ) (bs : List ℕ) (i : Fin 4) :
    weight S (0 :: bs) i = S i * weight S bs 0 := by
  simp [weight, digitMatrix, ← mulVec_mulVec, vecMulVec_mulVec]

private theorem weight_cons_one (S : ℕ → ℤ) (bs : List ℕ) :
    weight S (1 :: bs) =
      ![weight S bs 1, weight S bs 2, weight S bs 3,
        weight S bs 3 + weight S bs 2 - weight S bs 1 + weight S bs 0] := by
  simp [weight, digitMatrix, ← mulVec_mulVec, advance_mulVec]

-- The scalar output is independent of the direction in which the digits are read.
-- Powers at both ends let the induction absorb a one; a zero splits off a scalar factor.
private theorem digitProduct_reverse (S : ℕ → ℤ) (bs : List ℕ) (a b : ℕ) :
    ((advance ^ a * (bs.map (digitMatrix S)).prod * advance ^ b) *ᵥ (fun i => S i)) 0 =
      ((advance ^ b * (bs.reverse.map (digitMatrix S)).prod * advance ^ a) *ᵥ
        (fun i => S i)) 0 := by
  induction bs generalizing a b with
  | nil => simp [← pow_add, Nat.add_comm]
  | cons d bs ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.map_nil, List.prod_nil, List.prod_append, mul_one]
    by_cases hd : d = 0
    · subst d
      simp only [digitMatrix, ↓reduceIte, mul_assoc, ← mulVec_mulVec,
        vecMulVec_mulVec, single_one_dotProduct, mulVec_smul, Pi.smul_apply, op_smul_eq_mul]
      have h := ih 0 b
      simp only [pow_zero, one_mul, mul_one, ← mulVec_mulVec] at h
      rw [h, mul_comm]
    · have he : digitMatrix S d = advance := ite_eq_right hd
      simp only [he]
      specialize ih (a + 1) b
      conv at ih =>
        lhs
        rw [pow_succ]
      conv at ih =>
        rhs
        rw [pow_succ']
      simpa only [mul_assoc] using ih

-- Only eight carry pairs are reachable from (0, 0). The first four equations combine their
-- counts to give the weights for zero through three pending ones. The last four relations
-- ensure that a zero resets these weights and a one advances them by the recurrence.
private def Matches (n : ℕ) (f : Fin 4 → ℤ) : Prop :=
  count 2 0 0 n = f 0 ∧
  count 2 3 2 n = f 1 ∧
  count 2 2 2 n + count 2 4 3 n = f 2 ∧
  count 2 1 2 n + count 2 2 2 n + count 2 4 3 n = f 3 ∧
  count 2 0 1 n = 0 ∧
  count 2 1 1 n = count 2 0 0 n ∧
  count 2 3 3 n + count 2 4 3 n = count 2 3 2 n ∧
  count 2 1 2 n + count 2 3 3 n + count 2 3 2 n = count 2 4 3 n + count 2 2 2 n + count 2 0 0 n

private theorem matches_digits (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = 1)
    (h2 : S 2 = 1) (h3 : S 3 = 1) (bs : List ℕ) (hbs : ∀ d ∈ bs, d < 2) :
    Matches (Nat.ofDigits 2 bs) (weight S bs) := by
  induction bs with
  | nil => norm_num [Matches, count, term, weight_nil, h0, h1, h2, h3, Nat.choose]
  | cons d bs ih =>
    let n := Nat.ofDigits 2 bs
    have hd := hbs d List.mem_cons_self
    have htail := ih (fun t ht => hbs t (List.mem_cons_of_mem d ht))
    change Matches n (weight S bs) at htail
    obtain ⟨ha, hb, hc, he, hf, hg, hh, hi⟩ := htail
    rw [Nat.ofDigits_cons, Nat.add_comm]
    change Matches (2 * n + d) (weight S (d :: bs))
    unfold Matches
    simp only [count_step _ _ _ n d hd, branch]
    interval_cases d
    · norm_num [weight_cons_zero, h0, h1, h2, h3]
      omega
    · norm_num [weight_cons_one]
      omega

-- With lower argument 2 * k, the reachable carry pairs are (0,0), (1,0), (2,0), (3,1), (4,1).
-- Reading 0 resets their counts to (A, A, A, A, 0) whenever the first two counts agree.
-- Reading 1 shifts the four pending-run weights; equality of the first two counts supplies
-- the fourth-order relation for the last weight.
private def MatchesTwoK (n : ℕ) (f : Fin 4 → ℤ) : Prop :=
  let A := count 0 0 0 n
  let B := count 0 1 0 n
  let C := count 0 2 0 n
  let D := count 0 3 1 n
  let E := count 0 4 1 n
  A = f 0 ∧ A + D = f 1 ∧ A + D + E = f 2 ∧ A + D + E + C = f 3 ∧ A = B

private theorem matchesTwoK_digits (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = 2)
    (h2 : S 2 = 2) (h3 : S 3 = 3) (bs : List ℕ) (hbs : ∀ d ∈ bs, d < 2) :
    MatchesTwoK (Nat.ofDigits 2 bs) (weight S bs) := by
  induction bs with
  | nil => norm_num [MatchesTwoK, count, term, weight_nil, h0, h1, h2, h3, Nat.choose]
  | cons d bs ih =>
    let n := Nat.ofDigits 2 bs
    have hd := hbs d List.mem_cons_self
    have htail : MatchesTwoK n (weight S bs) :=
      ih (fun t ht => hbs t (List.mem_cons_of_mem d ht))
    obtain ⟨ha, hb, hc, hd', he⟩ := htail
    rw [Nat.ofDigits_cons, Nat.add_comm]
    change MatchesTwoK (2 * n + d) (weight S (d :: bs))
    unfold MatchesTwoK
    simp only [count_step _ _ _ n d hd, branch]
    interval_cases d
    · norm_num [weight_cons_zero, h0, h1, h2, h3]
      omega
    · norm_num [weight_cons_one]
      omega

-- Use the first coordinate of the companion-matrix model to evaluate the zero-carry count.
private theorem sum_eq_runLengthTransform (p : ℕ) (S : ℕ → ℤ) (h0 : S 0 = 1)
    (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4)) (n : ℕ)
    (hcount : count p 0 0 (Nat.ofDigits 2 (Nat.digits 2 n)) = weight S (Nat.digits 2 n) 0) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 5 * k).choose (p * n + 2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S n := by
  have hrec' (m : ℕ) (hm : 3 ≤ m) : S (m + 1) = ∑ i : Fin 4, recurrenceCoeffs i * S (m - i) := by
    have h := hrec (m + 1) (by omega)
    rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega,
      show m + 1 - 4 = m - 3 by omega] at h
    simpa [Fin.sum_univ_succ, recurrenceCoeffs, sub_eq_add_neg, add_assoc] using h
  have reset : vecMulVec (fun i : Fin 4 => S i) (Pi.single (0 : Fin 4) (1 : ℤ)) =
      Matrix.of fun i j : Fin 4 => if j = 0 then S i else 0 := by
    ext i j
    simp [vecMulVec_apply, Pi.single_apply]
  have h := runLengthTransform_linearRecurrence_eq_linearRep 3 recurrenceCoeffs S h0 hrec' n
  simp only [single_one_dotProduct, ← reset] at h
  change runLengthTransform S n = weight S (Nat.digits 2 n).reverse 0 at h
  have hrev : weight S (Nat.digits 2 n) 0 = weight S (Nat.digits 2 n).reverse 0 := by
    simpa only [weight, pow_zero, one_mul, mul_one] using
      digitProduct_reverse S (Nat.digits 2 n) 0 0
  rw [h, ← hrev]
  simpa only [Nat.ofDigits_digits, count, term, add_zero, Nat.cast_sum] using hcount

end BinomialParitySumFive

open BinomialParitySumFive in
/-- **Sum of $\binom{n+5k}{2n+2k}\binom{n}{k} \bmod 2$ as a run length transform.** Let
$S : \mathbb{N} \to \mathbb{Z}$ satisfy $S(0) = S(1) = S(2) = S(3) = 1$ and
$S(m) = S(m - 1) + S(m - 2) - S(m - 3) + S(m - 4)$ for every $m \ge 4$. Then for every natural
number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+5k}{2n+2k}\binom{n}{k} \bmod 2\bigr)$ equals
the value at $n$ of the run length transform of $S$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 10. -/
public theorem runLengthTransform_choose_add_five_mul_two_mul_add_two_mul (S : ℕ → ℤ)
    (h0 : S 0 = 1) (h1 : S 1 = 1) (h2 : S 2 = 1)
    (h3 : S 3 = 1) (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4))
        (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 5 * k).choose (2 * n + 2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S n := by
  exact sum_eq_runLengthTransform 2 S h0 hrec n
    ((matches_digits S h0 h1 h2 h3 (Nat.digits 2 n)
      (fun _ hd => Nat.digits_lt_base (by decide) hd)).1)

open BinomialParitySumFive in
/-- **Sum of $\binom{n+5k}{2k}\binom{n}{k} \bmod 2$ as a run length transform.** Let
$S : \mathbb{N} \to \mathbb{Z}$ satisfy $S(0) = 1$, $S(1) = S(2) = 2$, $S(3) = 3$ and
$S(m) = S(m - 1) + S(m - 2) - S(m - 3) + S(m - 4)$ for every $m \ge 4$. Then for every natural
number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+5k}{2k}\binom{n}{k} \bmod 2\bigr)$ equals the
value at $n$ of the run length transform of $S$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 11. -/
public theorem runLengthTransform_choose_add_five_mul_two_mul (S : ℕ → ℤ) (h0 : S 0 = 1)
    (h1 : S 1 = 2) (h2 : S 2 = 2)
    (h3 : S 3 = 3) (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4))
        (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 5 * k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S n := by
  simpa only [zero_mul, zero_add] using sum_eq_runLengthTransform 0 S h0 hrec n
    ((matchesTwoK_digits S h0 h1 h2 h3 (Nat.digits 2 n)
      (fun _ hd => Nat.digits_lt_base (by decide) hd)).1)

end MetaMathlibExt
