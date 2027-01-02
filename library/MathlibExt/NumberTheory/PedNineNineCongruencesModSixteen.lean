/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs
import MathlibExt.NumberTheory.PedOverpartitionsDissectionsPedNineNineMoreCongruencesModSixteen

/-!
# Congruences modulo 16 for overpartitions with even parts distinct

`MetaMathlibExt.pedNineNine_congruences_mod_sixteen` gives infinite families of congruences modulo
16 for the values of `ped_{9,9}` in arithmetic progressions. Further such families are in
`MathlibExt.NumberTheory.PedOverpartitionsDissectionsPedNineNineMoreCongruencesModSixteen`.
-/

open PowerSeries

namespace MetaMathlibExt

open pedNineNine_more_congruences_mod_sixteen

local notation "𝔣" => qEulerProduct
local notation "E" => expand 3 (by decide : 3 ≠ 0)

private lemma outer_parts : part 3 0 V = U ∧ part 3 2 T = 8 * F 2 * F 6 ^ 3 := by
  have p := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) pair
  have r := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) ratio
  simp only [map_mul, map_add, map_pow, map_ofNat, map_X, red] at p r
  constructor
  · have h : E (F 1 ^ 2 * F 6 ^ 2 * F 2 * F 3 ^ 2) * V =
        E (4 * F 4 * F 2 ^ 2 * F 3 ^ 6) +
        X * E (-(4 * F 4 * F 3 ^ 3 * F 6 ^ 3 * F 1 * F 2)) +
        X ^ 2 * E (-(8 * F 4 * F 1 ^ 2 * F 6 ^ 6)) := by
      simp only [map_mul, map_pow, map_ofNat, map_neg, expF 3 1 _ (by decide),
        expF 3 2 _ (by decide), expF 3 3 _ (by decide), expF 3 4 _ (by decide),
        expF 3 6 _ (by decide)]
      linear_combination F 3 * F 18 ^ 2 * F 6 * F 9 ^ 2 * branches.2 + 4 * F 12 * p
    apply ((((unitF 1 (by decide)).pow 2).mul ((unitF 6 (by decide)).pow 2)).mul
      ((unitF 2 (by decide)).mul ((unitF 3 (by decide)).pow 2))).mul_left_cancel
    linear_combination (triple h).1 - F 6 ^ 2 * F 2 * F 3 ^ 2 * branches.1 +
      F 4 * F 2 ^ 2 * F 3 ^ 2 * fourth 3 (by decide)
  · have h : E (F 1 ^ 3 * F 12 ^ 2 * F 6 ^ 2) * T =
        E (4 * F 2 * F 4 * F 6 ^ 6 * F 1) +
        X * E (4 * F 2 ^ 3 * F 3 ^ 3 * F 12 ^ 3) +
        X ^ 2 * E (8 * F 2 ^ 2 * F 6 ^ 3 * F 12 ^ 3 * F 1) := by
      apply (unitF 1 (by decide)).mul_left_cancel
      simp only [map_mul, map_pow, map_ofNat, expF 3 1 _ (by decide), expF 3 2 _ (by decide),
        expF 3 3 _ (by decide), expF 3 4 _ (by decide), expF 3 6 _ (by decide),
        expF 3 12 _ (by decide)]
      linear_combination F 3 ^ 3 * F 36 ^ 2 * F 18 ^ 2 * second + 4 * F 6 * r
    apply ((((unitF 1 (by decide)).pow 3).mul ((unitF 12 (by decide)).pow 2)).mul
      ((unitF 6 (by decide)).pow 2)).mul_left_cancel
    linear_combination (triple h).2.2 -
      F 1 * F 2 * F 12 ^ 2 * F 6 ^ 5 * sqPow 1 1 (by decide) -
      F 1 * F 2 ^ 2 * F 12 ^ 2 * F 6 ^ 3 * sqPow 6 1 (by decide)

private lemma coeff_three_mul_add_one (k : ℕ) (hk : k % 3 ≠ 1) :
    coeff (3 * k + 1) T = coeff k T := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 2 := ⟨k / 3, by omega⟩
  · simpa only [V, U, cp, add_zero] using congrArg (coeff m) outer_parts.1
  · simpa only [V, cp] using congrArg (coeff m) (cycle.2.trans outer_parts.2.symm)

private lemma coeff_six_mul_add_five (n : ℕ) : coeff (6 * n + 5) T = 0 := by
  have e : 8 * F 2 * F 6 ^ 3 = expand 2 two_ne_zero (8 * F 1 * F 3 ^ 3) := by
    simp only [map_mul, map_pow, map_ofNat, expF 2 1 _ (by decide), expF 2 3 _ (by decide)]
  rw [show 6 * n + 5 = 3 * (2 * n + 1) + 2 by ring, ← cp, outer_parts.2, e,
    coeff_expand_of_not_dvd _ _ _ (by omega)]

/-- `ped_{9,9}((3^(2j+2) (2k+1) - 1) / 2)` is `(-1)^j` times coefficient `k` of `T` modulo 16. -/
private lemma pedNineNine_eq_coeff (j k a b : ℕ)
    (h : 2 * a + b = 3 ^ (2 * j + 2) * (2 * k + 1)) :
    (pedNineNine (a + (b - 1) / 2) : ZMod 16) = (-1) ^ j * coeff k T := by
  induction j generalizing k with
  | zero => simpa using index 0 k _ (by norm_num at h ⊢; omega)
  | succ j ih => rw [ih (9 * k + 4) (by rw [h]; ring), negStep, pow_succ, mul_neg_one, neg_mul_comm]

/-- `ped_{9,9}((3^(2j+3) N - 1) / 2) ≡ ped_{9,9}((3^(2j+2) N - 1) / 2)` modulo 16 for `N` prime
to 6. -/
private lemma pedNineNine_three_mul_modEq (j N : ℕ) (hN : N % 6 = 1 ∨ N % 6 = 5) {a b c d : ℕ}
    (h : 2 * a + b = 3 ^ (2 * j + 3) * N) (h' : 2 * c + d = 3 ^ (2 * j + 2) * N) :
    pedNineNine (a + (b - 1) / 2) ≡ pedNineNine (c + (d - 1) / 2) [ZMOD 16] := by
  obtain ⟨k, rfl, hk⟩ : ∃ k, N = 2 * k + 1 ∧ k % 3 ≠ 1 := ⟨N / 2, by omega, by omega⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
  rw [pedNineNine_eq_coeff j (3 * k + 1) a b (by rw [h]; ring), pedNineNine_eq_coeff j k c d h',
    coeff_three_mul_add_one k hk]

/-- `ped_{9,9}((3^e (12n + 11) - 1) / 2) ≡ 0` modulo 16 for `e ≥ 2`. -/
private lemma pedNineNine_modEq_zero (e n : ℕ) {a b : ℕ}
    (h : 2 * a + b = 3 ^ (e + 2) * (12 * n + 11)) :
    pedNineNine (a + (b - 1) / 2) ≡ 0 [ZMOD 16] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
  obtain ⟨j, rfl | rfl⟩ := e.even_or_odd'
  · rw [pedNineNine_eq_coeff j (6 * n + 5) a b (by rw [h]; ring), coeff_six_mul_add_five, mul_zero,
      Int.cast_zero]
  · rw [pedNineNine_eq_coeff j (3 * (6 * n + 5) + 1) a b (by rw [h]; ring),
      coeff_three_mul_add_one _ (by omega), coeff_six_mul_add_five, mul_zero, Int.cast_zero]

/-- **Congruences modulo 16 for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then for all
natural numbers $\alpha$, $\beta$, $\gamma$ and $n$ the following congruences modulo $16$ hold,
where every division is exact.

(49) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+6} n + (13 \cdot 3^{4\alpha+5} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} n + (13 \cdot 3^{4\alpha+3} - 1)/2) \equiv 0$.

(50) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+6} n + (7 \cdot 3^{4\alpha+5} - 1)/2) \equiv
\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} n + (7 \cdot 3^{4\alpha+3} - 1)/2)$.

(51) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+5} n + (11 \cdot 3^{4\alpha+4} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+3} n + (11 \cdot 3^{4\alpha+2} - 1)/2) \equiv 0$.

(52) $\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+6} n + (11 \cdot 3^{4\alpha+5} - 1)/2) \equiv 0$ and
$\mathrm{ped}_{9,9}(2 \cdot 3^{4\alpha+4} n + (11 \cdot 3^{4\alpha+3} - 1)/2) \equiv 0$.

(53) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta} n +
(7 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^7$.

(54) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+4} \cdot 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+3} \cdot 5^{2\beta+1} - 1)/2) \equiv 0$ for $i \in \{0, 2, 3, 4\}$.

(55) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma} n +
(5 \cdot 3^{4\alpha+2} \cdot 7^{2\gamma} - 1)/2)$ is congruent to the coefficient of $q^n$ in
$8 f_1^5$.

(56) $\mathrm{ped}_{9,9}(4 \cdot 3^{4\alpha+3} \cdot 7^{2\gamma+1} (7n + j) +
(11 \cdot 3^{4\alpha+2} \cdot 7^{2\gamma+1} - 1)/2) \equiv 0$ for $j \in \{0, 2, 3, 4, 5, 6\}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 2 (`integers-2025-A69-thm-2`). -/
public theorem pedNineNine_congruences_mod_sixteen (α β γ n : ℕ) :
    pedNineNine (4 * 3 ^ (4 * α + 6) * n + (13 * 3 ^ (4 * α + 5) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * n + (13 * 3 ^ (4 * α + 3) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 6) * n + (7 * 3 ^ (4 * α + 5) - 1) / 2) ≡
      pedNineNine (4 * 3 ^ (4 * α + 4) * n + (7 * 3 ^ (4 * α + 3) - 1) / 2) [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 5) * n + (11 * 3 ^ (4 * α + 4) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 3) * n + (11 * 3 ^ (4 * α + 2) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 6) * n + (11 * 3 ^ (4 * α + 5) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (2 * 3 ^ (4 * α + 4) * n + (11 * 3 ^ (4 * α + 3) - 1) / 2) ≡ 0 [ZMOD 16] ∧
    pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β) * n +
      (7 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 7) [ZMOD 16] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 4) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) - 1) / 2) ≡ 0 [ZMOD 16]) ∧
    pedNineNine (4 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ) * n +
      (5 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ) - 1) / 2)
      ≡ coeff n (8 * 𝔣 1 ^ 5) [ZMOD 16] ∧
    ∀ j ∈ ({0, 2, 3, 4, 5, 6} : Finset ℕ),
      pedNineNine (4 * 3 ^ (4 * α + 3) * 7 ^ (2 * γ + 1) * (7 * n + j) +
        (11 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ + 1) - 1) / 2) ≡ 0 [ZMOD 16] := by
  -- The names give the numbers of the congruences in the docstring of the theorem used.
  obtain ⟨h58, -, h60, h61, h62, -, h64, h65⟩ := pedNineNine_more_congruences_mod_sixteen α β γ n
  have h63 := (pedNineNine_more_congruences_mod_sixteen α 0 0 (2 * n)).2.2.2.2.2.1
  have h5 : 5 ^ (2 * β) % 6 = 1 := by simp [pow_mul, Nat.pow_mod]
  have h7 : 7 ^ (2 * γ) % 6 = 1 := by simp [Nat.pow_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · exact (pedNineNine_three_mul_modEq (2 * α + 1) (24 * n + 13) (by omega) (by ring)
      (by ring)).trans h62
  · exact (pedNineNine_three_mul_modEq (2 * α) (24 * n + 13) (by omega) (by ring)
      (by ring)).trans h58
  · exact ((pedNineNine_three_mul_modEq (2 * α + 1) (24 * n + 7) (by omega) (by ring)
      (by ring)).trans h63).trans
        (pedNineNine_three_mul_modEq (2 * α) (24 * n + 7) (by omega) (by ring) (by ring)).symm
  · exact pedNineNine_modEq_zero (4 * α + 2) n (by ring)
  · exact pedNineNine_modEq_zero (4 * α) n (by ring)
  · exact pedNineNine_modEq_zero (4 * α + 3) n (by ring)
  · exact pedNineNine_modEq_zero (4 * α + 1) n (by ring)
  · exact (pedNineNine_three_mul_modEq (2 * α) (5 ^ (2 * β) * (24 * n + 7))
      (by rw [Nat.mul_mod, h5]; omega) (by ring) (by ring)).trans h60
  · exact (pedNineNine_three_mul_modEq (2 * α) (5 ^ (2 * β + 1) * (24 * (5 * n + i) + 11))
      (by rw [pow_succ, mul_assoc, Nat.mul_mod, h5]; omega) (by ring) (by ring)).trans (h61 i hi)
  · exact (pedNineNine_three_mul_modEq (2 * α) (7 ^ (2 * γ) * (24 * n + 5))
      (by rw [Nat.mul_mod, h7]; omega) (by ring) (by ring)).symm.trans h64
  · exact (pedNineNine_three_mul_modEq (2 * α) (7 ^ (2 * γ + 1) * (24 * (7 * n + j) + 11))
      (by rw [pow_succ, mul_assoc, Nat.mul_mod, h7]; omega) (by ring) (by ring)).symm.trans
        (h65 j hj)

end MetaMathlibExt
