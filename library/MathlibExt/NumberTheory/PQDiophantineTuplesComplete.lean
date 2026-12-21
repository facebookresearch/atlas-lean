/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.PQDiophantineTuples
public import MathlibExt.NumberTheory.PadicValuationMinTwice
public import MathlibExt.NumberTheory.SDiophantineSystemFour
public import MathlibExt.NumberTheory.SDiophantineTuples
public import MathlibExt.NumberTheory.PQDiophantineTuplesNotExistsSDiophantineQuintuple
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `{p, q}`-Diophantine quadruples and quintuples

Complete proofs of Lemma 5 (`sDiophantine_quadruple_exponent_cases`), Proposition 1
(`sDiophantine_quadruple_fourteen_cases`), and Theorem 1
(`not_exists_sDiophantine_quadruple_of_mod_four_eq_three`) from Volker Ziegler,
*On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*, INTEGERS 25 (2025),
Article A92.

All three theorems are proved by elementary number theory:
* Proposition 1 follows from the repeated-minimum valuation lemma (`padicValNat_two_smallest_eq`),
  the non-divisibility lemma (`not_mul_add_one_dvd_mul_add_one`), ordering of the six products
  `s₁, …, s₆`, and a short elimination of the single extra rank pattern.
* Lemma 5 follows from Proposition 1 by ruling out triangles divisible by `p ≡ 3 (mod 4)` and
  eliminating the six remaining non-Table-1 cases.
* Theorem 1 follows from Lemma 5 by eliminating all four Table 1 cases via elementary divisibility
  and quotient bounds (plus `not_exists_sDiophantine_system_four` for Case III with `β₁ = 0`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$(1, 3)$ is a $\{2\}$-Diophantine pair.** The set $\{1, 3\}$ is a $\{2\}$-Diophantine
tuple, since $1 \cdot 3 + 1 = 2^2$.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Section 1 (definition of `S`-Diophantine `m`-tuples). -/
theorem isSDiophantineTuple_two_one_three : IsSDiophantineTuple {2} {1, 3} := by
  refine ⟨by decide, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rw [show 1 * 3 + 1 = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  · rw [show 3 * 1 + 1 = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  · exact absurd rfl hab

/-- **$(1, 3, 8)$ is a $\{2, 3, 5\}$-Diophantine triple.** The set $\{1, 3, 8\}$ is a
$\{2, 3, 5\}$-Diophantine tuple, since $1 \cdot 3 + 1 = 2^2$, $1 \cdot 8 + 1 = 3^2$ and
$3 \cdot 8 + 1 = 5^2$.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Section 1 (definition of `S`-Diophantine `m`-tuples). -/
theorem isSDiophantineTuple_two_three_five_one_three_eight :
    IsSDiophantineTuple {2, 3, 5} {1, 3, 8} := by
  refine ⟨by decide, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have h4 : (4 : ℕ).primeFactors ⊆ {2, 3, 5} := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
    simp
  have h9 : (9 : ℕ).primeFactors ⊆ {2, 3, 5} := by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    simp
  have h25 : (25 : ℕ).primeFactors ⊆ {2, 3, 5} := by
    rw [show (25 : ℕ) = 5 ^ 2 from rfl,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five]
    simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact h4 | exact h9 | exact h25

namespace PQDiophantineTuplesCompleteHelpers

/-! ### Part 1: Factorization, divisibility, and valuation-minimum helpers -/

private theorem eq_pow_padicValNat_mul_pow_padicValNat {p q n : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hn : n ≠ 0) (hs : n.primeFactors ⊆ {p, q}) :
    n = p ^ padicValNat p n * q ^ padicValNat q n := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hq]
  calc
    n = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hn).symm
    _ = ∏ r ∈ ({p, q} : Finset ℕ), r ^ n.factorization r :=
      n.factorization.prod_of_support_subset hs (· ^ ·) (fun _ _ ↦ pow_zero _)
    _ = _ := Finset.prod_pair hpq

private theorem factor_of_mem {p q a b c d x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hx : x ∈ ({a, b, c, d} : Finset ℕ)) (hy : y ∈ ({a, b, c, d} : Finset ℕ)) (hxy : x ≠ y) :
    x * y + 1 = p ^ padicValNat p (x * y + 1) * q ^ padicValNat q (x * y + 1) :=
  eq_pow_padicValNat_mul_pow_padicValNat hp hq hpq (Nat.succ_ne_zero _) (hS.2 x hx y hy hxy)

private theorem dvd_sub_of_dvd_mul_add_one {m x y z : ℕ} (_hxy : x < y)
    (hx : m ∣ x * z + 1) (hy : m ∣ y * z + 1) : m ∣ y - x := by
  have hcop : m.Coprime z := Nat.Coprime.of_dvd_left hx (by simp)
  apply hcop.dvd_of_dvd_mul_right
  rw [Nat.sub_mul]
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hy hx

private theorem lt_of_dvd_mul_add_one {m x y z : ℕ} (hx_pos : 0 < x) (hxy : x < y)
    (hx : m ∣ x * z + 1) (hy : m ∣ y * z + 1) : m < y := by
  have hd := dvd_sub_of_dvd_mul_add_one hxy hx hy
  have hle := Nat.le_of_dvd (by omega) hd
  omega

private theorem not_ge_ge_of_lt {p q s₁ s₂ α₁ β₁ α₂ β₂ : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h₁ : s₁ = p ^ α₁ * q ^ β₁) (h₂ : s₂ = p ^ α₂ * q ^ β₂) (hlt : s₁ < s₂) :
    α₁ < α₂ ∨ β₁ < β₂ := by
  by_contra h
  push Not at h
  have hle : s₂ ≤ s₁ := by
    rw [h₁, h₂]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp h.1) (Nat.pow_le_pow_right hq h.2)
  omega

private theorem lt_opp_of_ndvd {p q s₁ s₂ α₁ β₁ α₂ β₂ : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h₁ : s₁ = p ^ α₁ * q ^ β₁) (h₂ : s₂ = p ^ α₂ * q ^ β₂) (hlt : s₁ < s₂)
    (hndvd : ¬ s₁ ∣ s₂) :
    (α₁ < α₂ ∧ β₂ < β₁) ∨ (α₂ < α₁ ∧ β₁ < β₂) := by
  have h1 := not_ge_ge_of_lt hp hq h₁ h₂ hlt
  have h2 : ¬ (α₁ ≤ α₂ ∧ β₁ ≤ β₂) := by
    rintro ⟨hα, hβ⟩
    apply hndvd
    rw [h₁, h₂]
    exact Nat.mul_dvd_mul (pow_dvd_pow p hα) (pow_dvd_pow q hβ)
  omega

private theorem minTwice_expand {x₀ x₁ x₂ x₃ : ℕ}
    (h : ∃ i j : Fin 4, i ≠ j ∧ (![x₀, x₁, x₂, x₃] : Fin 4 → ℕ) i = ![x₀, x₁, x₂, x₃] j ∧
      ∀ k, ![x₀, x₁, x₂, x₃] i ≤ ![x₀, x₁, x₂, x₃] k) :
    (x₀ = x₁ ∧ x₀ ≤ x₂ ∧ x₀ ≤ x₃) ∨
    (x₀ = x₂ ∧ x₀ ≤ x₁ ∧ x₀ ≤ x₃) ∨
    (x₀ = x₃ ∧ x₀ ≤ x₁ ∧ x₀ ≤ x₂) ∨
    (x₁ = x₂ ∧ x₁ ≤ x₀ ∧ x₁ ≤ x₃) ∨
    (x₁ = x₃ ∧ x₁ ≤ x₀ ∧ x₁ ≤ x₂) ∨
    (x₂ = x₃ ∧ x₂ ≤ x₀ ∧ x₂ ≤ x₁) := by
  obtain ⟨i, j, hij, heq, hmin⟩ := h
  have h0 := hmin 0
  have h1 := hmin 1
  have h2 := hmin 2
  have h3 := hmin 3
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val]

private theorem minTwice_six_expand {ℓ a b c d : ℕ} (hℓ : ℓ.Prime) :
    let v₁ := padicValNat ℓ (a * b + 1)
    let v₂ := padicValNat ℓ (a * c + 1)
    let v₃ := padicValNat ℓ (a * d + 1)
    let v₄ := padicValNat ℓ (b * c + 1)
    let v₅ := padicValNat ℓ (b * d + 1)
    let v₆ := padicValNat ℓ (c * d + 1)
    ((v₂ = v₃ ∧ v₂ ≤ v₄ ∧ v₂ ≤ v₅) ∨ (v₂ = v₄ ∧ v₂ ≤ v₃ ∧ v₂ ≤ v₅) ∨
      (v₂ = v₅ ∧ v₂ ≤ v₃ ∧ v₂ ≤ v₄) ∨ (v₃ = v₄ ∧ v₃ ≤ v₂ ∧ v₃ ≤ v₅) ∨
      (v₃ = v₅ ∧ v₃ ≤ v₂ ∧ v₃ ≤ v₄) ∨ (v₄ = v₅ ∧ v₄ ≤ v₂ ∧ v₄ ≤ v₃)) ∧
    ((v₁ = v₂ ∧ v₁ ≤ v₅ ∧ v₁ ≤ v₆) ∨ (v₁ = v₅ ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₆) ∨
      (v₁ = v₆ ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₅) ∨ (v₂ = v₅ ∧ v₂ ≤ v₁ ∧ v₂ ≤ v₆) ∨
      (v₂ = v₆ ∧ v₂ ≤ v₁ ∧ v₂ ≤ v₅) ∨ (v₅ = v₆ ∧ v₅ ≤ v₁ ∧ v₅ ≤ v₂)) ∧
    ((v₁ = v₃ ∧ v₁ ≤ v₄ ∧ v₁ ≤ v₆) ∨ (v₁ = v₄ ∧ v₁ ≤ v₃ ∧ v₁ ≤ v₆) ∨
      (v₁ = v₆ ∧ v₁ ≤ v₃ ∧ v₁ ≤ v₄) ∨ (v₃ = v₄ ∧ v₃ ≤ v₁ ∧ v₃ ≤ v₆) ∨
      (v₃ = v₆ ∧ v₃ ≤ v₁ ∧ v₃ ≤ v₄) ∨ (v₄ = v₆ ∧ v₄ ≤ v₁ ∧ v₄ ≤ v₃)) := by
  obtain ⟨hA, hB, hC⟩ := padicValNat_two_smallest_eq hℓ a b c d
  exact ⟨minTwice_expand hA, minTwice_expand hB, minTwice_expand hC⟩

/-! ### Part 2: Order-type classification for Proposition 1 (Table 2) -/

/-- The single rank pattern outside Table 2 (`α = (1,0,1,1,0,2)`, `β = (0,2,1,1,3,0)`) is
impossible because `ab + 1 ∣ bc + 1` gives `b < q^(β₃ - β₁) ≤ q^β₃`, while `q^β₃ ∣ ac + 1` and
`q^β₃ ∣ bc + 1` give `q^β₃ ∣ b - a` and hence `q^β₃ < b`. -/
private theorem extra_pattern_impossible {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hab : a < b) (hbc : b < c) (_hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hα₁₄ : padicValNat p (a * b + 1) = padicValNat p (b * c + 1))
    (hβ₁₄ : padicValNat q (a * b + 1) < padicValNat q (b * c + 1))
    (hβ₄₂ : padicValNat q (b * c + 1) < padicValNat q (a * c + 1)) : False := by
  have ha : 0 < a := hS.1 a (by simp)
  have h₁ := factor_of_mem hp hq hpq hS (by simp) (by simp) hab.ne
  have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
  have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
  set α₁ := padicValNat p (a * b + 1)
  set β₁ := padicValNat q (a * b + 1)
  set β₂ := padicValNat q (a * c + 1)
  set β₄ := padicValNat q (b * c + 1)
  have hq4_bc : q ^ β₄ ∣ b * c + 1 := h₄ ▸ dvd_mul_left _ _
  have hq4_ac : q ^ β₄ ∣ a * c + 1 :=
    h₂ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q hβ₄₂.le) _
  have hqb : q ^ β₄ < b := lt_of_dvd_mul_add_one ha hab hq4_ac hq4_bc
  have hs14 : a * b + 1 ∣ b * c + 1 := by
    rw [h₁, h₄, ← hα₁₄]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow q hβ₁₄.le)
  have hca : a * b + 1 ∣ c - a := by
    have h1 : a * b + 1 ∣ a * b + 1 := dvd_rfl
    have h2 : a * b + 1 ∣ c * b + 1 := by rwa [mul_comm c b]
    exact dvd_sub_of_dvd_mul_add_one (hab.trans hbc) h1 h2
  obtain ⟨v, hv⟩ := hca
  have hvpos : 0 < v := by
    by_contra! h0
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  have hc_eq : c = a + (a * b + 1) * v := by omega
  have hqsplit : b * c + 1 = (a * b + 1) * q ^ (β₄ - β₁) := by
    rw [h₁, h₄, ← hα₁₄, mul_assoc, ← pow_add, Nat.add_sub_of_le hβ₁₄.le]
  have hbv : b * v + 1 = q ^ (β₄ - β₁) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (a * b))
    calc (a * b + 1) * (b * v + 1) = b * (a + (a * b + 1) * v) + 1 := by ring
      _ = b * c + 1 := by rw [← hc_eq]
      _ = (a * b + 1) * q ^ (β₄ - β₁) := hqsplit
  have hble : b < q ^ (β₄ - β₁) := by
    have : b ≤ b * v := Nat.le_mul_of_pos_right b hvpos
    omega
  have hqle : q ^ (β₄ - β₁) ≤ q ^ β₄ := Nat.pow_le_pow_right hq.one_lt.le (Nat.sub_le _ _)
  omega

/-- Pure arithmetic half of Proposition 1 on 12 natural numbers `α₁..α₆, β₁..β₆`:
given `α₂ < α₄`, `β₄ < β₂`, the product-ordering inequalities, the 3 remaining `ndvd`
inequalities, and the 6 `minTwice` conditions, one of Cases I–VII or the extra pattern holds. -/
private theorem fourteen_cases_nat {α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : ℕ}
    (hα₂₄ : α₂ < α₄) (hβ₄₂ : β₄ < β₂)
    (hlt12 : α₁ < α₂ ∨ β₁ < β₂) (hlt13 : α₁ < α₃ ∨ β₁ < β₃)
    (hlt14 : α₁ < α₄ ∨ β₁ < β₄) (hlt15 : α₁ < α₅ ∨ β₁ < β₅)
    (hlt16 : α₁ < α₆ ∨ β₁ < β₆) (hlt23 : α₂ < α₃ ∨ β₂ < β₃)
    (hlt25 : α₂ < α₅ ∨ β₂ < β₅) (hlt26 : α₂ < α₆ ∨ β₂ < β₆)
    (hlt45 : α₄ < α₅ ∨ β₄ < β₅) (hlt46 : α₄ < α₆ ∨ β₄ < β₆)
    (hnd35 : (α₃ < α₅ ∧ β₅ < β₃) ∨ (α₅ < α₃ ∧ β₃ < β₅))
    (hnd36 : (α₃ < α₆ ∧ β₆ < β₃) ∨ (α₆ < α₃ ∧ β₃ < β₆))
    (hnd56 : (α₅ < α₆ ∧ β₆ < β₅) ∨ (α₆ < α₅ ∧ β₅ < β₆))
    (hpA : (α₂ = α₃ ∧ α₂ ≤ α₄ ∧ α₂ ≤ α₅) ∨ (α₂ = α₄ ∧ α₂ ≤ α₃ ∧ α₂ ≤ α₅) ∨
      (α₂ = α₅ ∧ α₂ ≤ α₃ ∧ α₂ ≤ α₄) ∨ (α₃ = α₄ ∧ α₃ ≤ α₂ ∧ α₃ ≤ α₅) ∨
      (α₃ = α₅ ∧ α₃ ≤ α₂ ∧ α₃ ≤ α₄) ∨ (α₄ = α₅ ∧ α₄ ≤ α₂ ∧ α₄ ≤ α₃))
    (hpB : (α₁ = α₂ ∧ α₁ ≤ α₅ ∧ α₁ ≤ α₆) ∨ (α₁ = α₅ ∧ α₁ ≤ α₂ ∧ α₁ ≤ α₆) ∨
      (α₁ = α₆ ∧ α₁ ≤ α₂ ∧ α₁ ≤ α₅) ∨ (α₂ = α₅ ∧ α₂ ≤ α₁ ∧ α₂ ≤ α₆) ∨
      (α₂ = α₆ ∧ α₂ ≤ α₁ ∧ α₂ ≤ α₅) ∨ (α₅ = α₆ ∧ α₅ ≤ α₁ ∧ α₅ ≤ α₂))
    (hpC : (α₁ = α₃ ∧ α₁ ≤ α₄ ∧ α₁ ≤ α₆) ∨ (α₁ = α₄ ∧ α₁ ≤ α₃ ∧ α₁ ≤ α₆) ∨
      (α₁ = α₆ ∧ α₁ ≤ α₃ ∧ α₁ ≤ α₄) ∨ (α₃ = α₄ ∧ α₃ ≤ α₁ ∧ α₃ ≤ α₆) ∨
      (α₃ = α₆ ∧ α₃ ≤ α₁ ∧ α₃ ≤ α₄) ∨ (α₄ = α₆ ∧ α₄ ≤ α₁ ∧ α₄ ≤ α₃))
    (hqA : (β₂ = β₃ ∧ β₂ ≤ β₄ ∧ β₂ ≤ β₅) ∨ (β₂ = β₄ ∧ β₂ ≤ β₃ ∧ β₂ ≤ β₅) ∨
      (β₂ = β₅ ∧ β₂ ≤ β₃ ∧ β₂ ≤ β₄) ∨ (β₃ = β₄ ∧ β₃ ≤ β₂ ∧ β₃ ≤ β₅) ∨
      (β₃ = β₅ ∧ β₃ ≤ β₂ ∧ β₃ ≤ β₄) ∨ (β₄ = β₅ ∧ β₄ ≤ β₂ ∧ β₄ ≤ β₃))
    (hqB : (β₁ = β₂ ∧ β₁ ≤ β₅ ∧ β₁ ≤ β₆) ∨ (β₁ = β₅ ∧ β₁ ≤ β₂ ∧ β₁ ≤ β₆) ∨
      (β₁ = β₆ ∧ β₁ ≤ β₂ ∧ β₁ ≤ β₅) ∨ (β₂ = β₅ ∧ β₂ ≤ β₁ ∧ β₂ ≤ β₆) ∨
      (β₂ = β₆ ∧ β₂ ≤ β₁ ∧ β₂ ≤ β₅) ∨ (β₅ = β₆ ∧ β₅ ≤ β₁ ∧ β₅ ≤ β₂))
    (hqC : (β₁ = β₃ ∧ β₁ ≤ β₄ ∧ β₁ ≤ β₆) ∨ (β₁ = β₄ ∧ β₁ ≤ β₃ ∧ β₁ ≤ β₆) ∨
      (β₁ = β₆ ∧ β₁ ≤ β₃ ∧ β₁ ≤ β₄) ∨ (β₃ = β₄ ∧ β₃ ≤ β₁ ∧ β₃ ≤ β₆) ∨
      (β₃ = β₆ ∧ β₃ ≤ β₁ ∧ β₃ ≤ β₄) ∨ (β₄ = β₆ ∧ β₄ ≤ β₁ ∧ β₄ ≤ β₃)) :
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₃ < α₆ ∧ α₄ < α₅ ∧ α₆ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₅ < β₆ ∧ β₂ < β₃ ∧ β₆ < β₃) ∨
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₂ < β₃) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧ β₂ < β₃ ∧
      β₃ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₄ ∧ α₄ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧
      β₅ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₁ = α₄ ∧ β₁ < β₄ ∧ β₄ < β₂) := by
  rcases hnd35 with ⟨hα35, hβ53⟩ | ⟨hα53, hβ35⟩
  · rcases hnd36 with ⟨hα36, hβ63⟩ | ⟨hα63, hβ36⟩
    · rcases hnd56 with ⟨hα56, hβ65⟩ | ⟨hα65, hβ56⟩
      · refine Or.inr (Or.inl ?_)
        rcases hpA with h | h | h | h | h | h <;> omega
      · refine Or.inl ?_
        rcases hpA with h | h | h | h | h | h <;> omega
    · rcases hnd56 with ⟨hα56, hβ65⟩ | ⟨hα65, hβ56⟩
      · omega
      · refine Or.inr (Or.inr (Or.inl ?_))
        rcases hpA with h | h | h | h | h | h <;> omega
  · rcases hnd36 with ⟨hα36, hβ63⟩ | ⟨hα63, hβ36⟩
    · rcases hnd56 with ⟨hα56, hβ65⟩ | ⟨hα65, hβ56⟩
      · have hcore : α₂ = α₅ ∧ α₅ < α₁ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧ α₁ < α₆ ∧ α₄ < α₆ ∧
            β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧ β₂ < β₅ := by
          rcases hpA with h | h | h | h | h | h <;> omega
        rcases hpC with h4 | h4 | h4 | h4 | h4 | h4 <;> omega
      · omega
    · rcases hnd56 with ⟨hα56, hβ65⟩ | ⟨hα65, hβ56⟩
      · exfalso
        rcases hpA with h | h | h | h | h | h <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        rcases hpA with h | h | h | h | h | h <;> omega

/-- Half of Proposition 1: assuming `α₂ < α₄` and `β₄ < β₂`, one of Cases I–VII of Table 2
holds. -/
private theorem fourteen_cases_half {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hα₂₄ : padicValNat p (a * c + 1) < padicValNat p (b * c + 1))
    (hβ₄₂ : padicValNat q (b * c + 1) < padicValNat q (a * c + 1)) :
    let α₁ := padicValNat p (a * b + 1)
    let α₂ := padicValNat p (a * c + 1)
    let α₃ := padicValNat p (a * d + 1)
    let α₄ := padicValNat p (b * c + 1)
    let α₅ := padicValNat p (b * d + 1)
    let α₆ := padicValNat p (c * d + 1)
    let β₁ := padicValNat q (a * b + 1)
    let β₂ := padicValNat q (a * c + 1)
    let β₃ := padicValNat q (a * d + 1)
    let β₄ := padicValNat q (b * c + 1)
    let β₅ := padicValNat q (b * d + 1)
    let β₆ := padicValNat q (c * d + 1)
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₃ < α₆ ∧ α₄ < α₅ ∧ α₆ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₅ < β₆ ∧ β₂ < β₃ ∧ β₆ < β₃) ∨
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₂ < β₃) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧ β₂ < β₃ ∧
      β₃ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₄ ∧ α₄ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧
      β₅ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) := by
  dsimp only
  have ha : 0 < a := hS.1 a (by simp)
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have h₁ := factor_of_mem hp hq hpq hS (by simp) (by simp) hab.ne
  have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
  have h₃ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans (hbc.trans hcd)).ne
  have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
  have h₅ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hbc.trans hcd).ne
  have h₆ := factor_of_mem hp hq hpq hS (by simp) (by simp) hcd.ne
  have hlt12 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₁ h₂ (by nlinarith only [ha, hbc])
  have hlt13 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₁ h₃ (by nlinarith only [ha, hbc, hcd])
  have hlt14 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₁ h₄
    (by nlinarith only [ha, hb, hab, hbc])
  have hlt15 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₁ h₅
    (by nlinarith only [ha, hb, hab, hbc, hcd])
  have hlt16 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₁ h₆
    (by nlinarith only [ha, hb, hab, hbc, hcd])
  have hlt23 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₂ h₃ (by nlinarith only [ha, hcd])
  have hlt25 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₂ h₅
    (by nlinarith only [ha, hc, hab, hcd])
  have hlt26 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₂ h₆
    (by nlinarith only [ha, hc, hab, hbc, hcd])
  have hlt45 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₄ h₅ (by nlinarith only [hb, hcd])
  have hlt46 := not_ge_ge_of_lt hp.one_lt.le hq.one_lt.le h₄ h₆
    (by nlinarith only [hb, hc, hbc, hcd])
  have hnd35 := lt_opp_of_ndvd hp.one_lt.le hq.one_lt.le h₃ h₅
    (by nlinarith only [ha, hb, hc, hab, hbc, hcd])
    (not_mul_add_one_dvd_mul_add_one ha hab (hbc.trans hcd))
  have hnd36 := lt_opp_of_ndvd hp.one_lt.le hq.one_lt.le h₃ h₆
    (by nlinarith only [ha, hb, hc, hab, hbc, hcd])
    (not_mul_add_one_dvd_mul_add_one ha (hab.trans hbc) hcd)
  have hnd56 := lt_opp_of_ndvd hp.one_lt.le hq.one_lt.le h₅ h₆
    (by nlinarith only [hb, hc, hbc, hcd])
    (not_mul_add_one_dvd_mul_add_one hb hbc hcd)
  obtain ⟨hpA, hpB, hpC⟩ := minTwice_six_expand (a := a) (b := b) (c := c) (d := d) hp
  obtain ⟨hqA, hqB, hqC⟩ := minTwice_six_expand (a := a) (b := b) (c := c) (d := d) hq
  rcases fourteen_cases_nat hα₂₄ hβ₄₂ hlt12 hlt13 hlt14 hlt15 hlt16 hlt23 hlt25 hlt26 hlt45 hlt46
      hnd35 hnd36 hnd56 hpA hpB hpC hqA hqB hqC with
    h | h | h | h | h | h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact (extra_pattern_impossible hp hq hpq hab hbc hcd hS h1 h2 h3).elim

/-! ### Part 3: Helpers for `p ≡ 3 (mod 4)` and case eliminations -/

private theorem not_sq_add_one_dvd_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (x : ℕ) : ¬ p ∣ x ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have h0 : ((x : ZMod p) ^ 2 + 1 : ZMod p) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) p).2 hdvd
    simpa using this
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨(x : ZMod p), by rw [← sq]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 hsq
  exact hne hp3

private theorem not_all_dvd_triangle {p x y z : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hxy : p ∣ x * y + 1) (hxz : p ∣ x * z + 1) (hyz : p ∣ y * z + 1) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (x : ZMod p) * y = -1 := eq_neg_of_add_eq_zero_left (by
    simpa using (ZMod.natCast_eq_zero_iff (x * y + 1) p).2 hxy)
  have h2 : (x : ZMod p) * z = -1 := eq_neg_of_add_eq_zero_left (by
    simpa using (ZMod.natCast_eq_zero_iff (x * z + 1) p).2 hxz)
  have h3 : (y : ZMod p) * z = -1 := eq_neg_of_add_eq_zero_left (by
    simpa using (ZMod.natCast_eq_zero_iff (y * z + 1) p).2 hyz)
  have hsq : ((x : ZMod p) * y * z) ^ 2 = -1 := by
    calc ((x : ZMod p) * y * z) ^ 2 = ((x : ZMod p) * y) * ((x : ZMod p) * z) *
          ((y : ZMod p) * z) := by ring
      _ = (-1) * (-1) * (-1) := by rw [h1, h2, h3]
      _ = -1 := by ring
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).1
    ⟨(x : ZMod p) * y * z, by rw [← sq]; exact hsq.symm⟩ hp3

private theorem prime_dvd_of_padicValNat_pos {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpos : 0 < padicValNat p n) : p ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ^ 1 ∣ n := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn]
    rwa [← Nat.padicValNat_def]
  simpa using h1

/-- Eliminates any case where `ab + 1 ∣ ac + 1` and `ab + 1 ∣ bc + 1` (Table 1 Case I,
Table 2 Case III). -/
private theorem impossible_of_s1_dvd_s2_s4 {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h12 : a * b + 1 ∣ a * c + 1) (h14 : a * b + 1 ∣ b * c + 1) : False := by
  have hcb : a * b + 1 ∣ c - b := by
    have h1 : a * b + 1 ∣ b * a + 1 := by rw [mul_comm]
    have h2 : a * b + 1 ∣ c * a + 1 := by rwa [mul_comm c a]
    exact dvd_sub_of_dvd_mul_add_one hbc h1 h2
  have hca : a * b + 1 ∣ c - a := by
    have h1 : a * b + 1 ∣ a * b + 1 := dvd_rfl
    have h2 : a * b + 1 ∣ c * b + 1 := by rwa [mul_comm c b]
    exact dvd_sub_of_dvd_mul_add_one (hab.trans hbc) h1 h2
  have hba : a * b + 1 ∣ b - a := by
    have heq : (c - a) - (c - b) = b - a := by omega
    rw [← heq]
    exact Nat.dvd_sub hca hcb
  have hle := Nat.le_of_dvd (by omega) hba
  have : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  omega

/-- Eliminates Table 2 Case V (`ab + 1 ∣ bc + 1`, quotient `K` also divides `b - a`). -/
private theorem caseV_impossible {a b c K : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h4 : b * c + 1 = (a * b + 1) * K) (hK_ac : K ∣ a * c + 1) (hK_bc : K ∣ b * c + 1) :
    False := by
  have hKb : K < b := lt_of_dvd_mul_add_one ha hab hK_ac hK_bc
  have hca : a * b + 1 ∣ c - a := by
    have h2 : a * b + 1 ∣ c * b + 1 := by rw [mul_comm c b, h4]; exact dvd_mul_right _ _
    exact dvd_sub_of_dvd_mul_add_one (hab.trans hbc) dvd_rfl h2
  obtain ⟨v, hv⟩ := hca
  have hvpos : 0 < v := by
    by_contra! h0
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  have hc : c = a + (a * b + 1) * v := by omega
  have hbv : b * v + 1 = K := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (a * b))
    calc (a * b + 1) * (b * v + 1) = b * (a + (a * b + 1) * v) + 1 := by ring
      _ = b * c + 1 := by rw [← hc]
      _ = (a * b + 1) * K := h4
  have : b ≤ b * v := Nat.le_mul_of_pos_right b hvpos
  omega

/-- Eliminates Table 2 Cases VII and XIV (`bc + 1 = X * Y` with `X < b` and `Y < c`). -/
private theorem impossible_of_bc_factor_lt {b c X Y : ℕ}
    (hbc : b * c + 1 = X * Y) (hX : X < b) (hY : Y < c) : False := by
  have := Nat.mul_le_mul hX.le hY.le
  omega

/-- Eliminates Table 2 Case XI when `p % 4 = 3`:
`α₁ = α₆ = 0 < α₃ = α₄ < α₂ < α₅` and `β₂ = β₅ < β₁ = β₃ < β₄ < β₆`. -/
private theorem caseXI_impossible {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : p % 4 = 3) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hα₁ : padicValNat p (a * b + 1) = 0) (hα₆ : padicValNat p (c * d + 1) = 0)
    (_hα₃_pos : 0 < padicValNat p (a * d + 1))
    (hα₃₄ : padicValNat p (a * d + 1) = padicValNat p (b * c + 1))
    (hα₄₂ : padicValNat p (b * c + 1) < padicValNat p (a * c + 1))
    (hβ₁₃ : padicValNat q (a * b + 1) = padicValNat q (a * d + 1))
    (hβ₃₄ : padicValNat q (a * d + 1) < padicValNat q (b * c + 1))
    (hβ₄₆ : padicValNat q (b * c + 1) < padicValNat q (c * d + 1)) : False := by
  have ha : 0 < a := hS.1 a (by simp)
  have h₁ := factor_of_mem hp hq hpq hS (by simp) (by simp) hab.ne
  have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
  have h₃ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans (hbc.trans hcd)).ne
  have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
  have h₆ := factor_of_mem hp hq hpq hS (by simp) (by simp) hcd.ne
  set α₃ := padicValNat p (a * d + 1)
  set β₁ := padicValNat q (a * b + 1)
  set β₄ := padicValNat q (b * c + 1)
  set β₆ := padicValNat q (c * d + 1)
  set P := p ^ α₃
  set B := q ^ β₁
  set K := q ^ (β₄ - β₁)
  set L := q ^ (β₆ - β₄)
  have hs₁ : a * b + 1 = B := by simpa [B, hα₁] using h₁
  have hs₃ : a * d + 1 = P * B := by simpa [P, B, ← hβ₁₃] using h₃
  have hs₄ : b * c + 1 = P * B * K := by
    rw [h₄, ← hα₃₄]
    have : q ^ β₄ = B * K := by
      dsimp only [B, K]; rw [← pow_add, Nat.add_sub_of_le (hβ₁₃.trans_lt hβ₃₄).le]
    rw [this]; ring
  have hs₆ : c * d + 1 = B * K * L := by
    rw [h₆, hα₆, pow_zero, one_mul]
    have h1 : q ^ β₄ = B * K := by
      dsimp only [B, K]; rw [← pow_add, Nat.add_sub_of_le (hβ₁₃.trans_lt hβ₃₄).le]
    have h2 : q ^ β₆ = q ^ β₄ * L := by
      dsimp only [L]; rw [← pow_add, Nat.add_sub_of_le hβ₄₆.le]
    rw [h2, h1]
  have hBpos : 0 < B := hs₁ ▸ Nat.succ_pos _
  -- `B = ab + 1` divides `c - a` and `d - b`
  have hca : B ∣ c - a := by
    have h1 : B ∣ a * b + 1 := hs₁ ▸ dvd_rfl
    have h2 : B ∣ c * b + 1 := by rw [mul_comm c b, hs₄]; exact ⟨P * K, by ring⟩
    exact dvd_sub_of_dvd_mul_add_one (hab.trans hbc) h1 h2
  have hdb : B ∣ d - b := by
    have h1 : B ∣ b * a + 1 := by rw [mul_comm b a, hs₁]
    have h2 : B ∣ d * a + 1 := by rw [mul_comm d a, hs₃]; exact dvd_mul_left B P
    exact dvd_sub_of_dvd_mul_add_one (hbc.trans hcd) h1 h2
  obtain ⟨v, hv⟩ := hca
  obtain ⟨w, hw⟩ := hdb
  have hvpos : 0 < v := by
    by_contra! h0; have : v = 0 := by omega
    rw [this, mul_zero] at hv; omega
  have hwpos : 0 < w := by
    by_contra! h0; have : w = 0 := by omega
    rw [this, mul_zero] at hw; omega
  have hc_eq : c = a + B * v := by omega
  have hd_eq : d = b + B * w := by omega
  have haw : a * w + 1 = P := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    calc B * (a * w + 1) = a * (b + B * w) + 1 := by rw [← hs₁]; ring
      _ = a * d + 1 := by rw [← hd_eq]
      _ = B * P := by rw [hs₃, mul_comm]
  have hbv : b * v + 1 = P * K := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    calc B * (b * v + 1) = b * (a + B * v) + 1 := by rw [← hs₁]; ring
      _ = b * c + 1 := by rw [← hc_eq]
      _ = B * (P * K) := by rw [hs₄]; ring
  -- `c < d` and `b - a < B` imply `v ≤ w`
  have hvw_le : v ≤ w := by
    have hba_lt : b - a < B := by
      have : b ≤ a * b := Nat.le_mul_of_pos_left b ha
      omega
    have : B * v < (b - a) + B * w := by omega
    have : B * v < B + B * w := by omega
    have : B * v < B * (w + 1) := by linarith
    have : v < w + 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  -- `P ∣ b - a` (from `P ∣ ac + 1` and `P ∣ bc + 1`)
  have hP_ac : P ∣ a * c + 1 :=
    h₂ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (hα₃₄.trans_lt hα₄₂).le) _
  have hP_bc : P ∣ b * c + 1 := hs₄ ▸ dvd_mul_of_dvd_left (dvd_mul_right P B) K
  obtain ⟨u, hu⟩ := dvd_sub_of_dvd_mul_add_one hab hP_ac hP_bc
  have hupos : 0 < u := by
    by_contra! h0; have : u = 0 := by omega
    rw [this, mul_zero] at hu; omega
  have hb_eq : b = a + P * u := by omega
  -- `a * c + 1 ≡ (a^2 + 1)(a * v + 1) (mod P)` and `p ∤ a^2 + 1` force `P ∣ a * v + 1`
  have hP_prod : P ∣ (a ^ 2 + 1) * (a * v + 1) := by
    have hid : (a ^ 2 + 1) * (a * v + 1) + P * (a ^ 2 * u * v) = a * c + 1 := by
      rw [hc_eq, ← hs₁, hb_eq]; ring
    exact (Nat.dvd_add_iff_left (dvd_mul_right P _)).2 (hid ▸ hP_ac)
  have hcop : P.Coprime (a ^ 2 + 1) := by
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.2 (not_sq_add_one_dvd_of_mod_four_eq_three hp hp3 a)
  have hP_av : P ∣ a * v + 1 := hcop.dvd_of_dvd_mul_left hP_prod
  have hveqw : v = w := by
    have hle : P ≤ a * v + 1 := Nat.le_of_dvd (Nat.succ_pos _) hP_av
    have : a * w + 1 ≤ a * v + 1 := haw.symm ▸ hle
    have : w ≤ v := Nat.le_of_mul_le_mul_left (by omega) ha
    omega
  subst hveqw
  -- Plug `b = a + P * u` into `b * v + 1 = P * K` to get `K = 1 + u * v`
  have hK_eq : K = 1 + u * v := by
    have hPpos : 0 < P := pow_pos hp.pos _
    apply Nat.eq_of_mul_eq_mul_left hPpos
    calc P * K = (a + P * u) * v + 1 := by rw [← hb_eq, hbv]
      _ = (a * v + 1) + P * (u * v) := by ring
      _ = P + P * (u * v) := by rw [haw]
      _ = P * (1 + u * v) := by ring
  -- From `(ab + 1)(cd + 1) - (ad + 1)(bc + 1) = (d - b)(c - a) = B^2 v^2`, `K ∣ v^2`
  have hdiff : B ^ 2 * (v * v) + B ^ 2 * (P ^ 2 * K) = B ^ 2 * (K * L) := by
    have h1 : (a * b + 1) * (c * d + 1) = (a * d + 1) * (b * c + 1) + (d - b) * (c - a) := by
      have hbd : b ≤ d := (hbc.trans hcd).le
      have hac : a ≤ c := (hab.trans hbc).le
      zify [hbd, hac]; ring
    rw [hs₁, hs₃, hs₄, hs₆, hv, hw] at h1
    linarith
  have hK_dvd_v2 : K ∣ v * v := by
    have h2 : v * v + P ^ 2 * K = K * L :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hBpos 2) (by linarith)
    exact (Nat.dvd_add_iff_left (dvd_mul_left K (P ^ 2))).2 (h2 ▸ dvd_mul_right K L)
  have hcop_Kv : K.Coprime v := by
    rw [hK_eq, Nat.coprime_comm]
    simp [Nat.coprime_add_mul_right_right]
  have hK1 : K ∣ 1 := (hcop_Kv.mul_right hcop_Kv).dvd_of_dvd_mul_left (by simpa using hK_dvd_v2)
  have : K = 1 := Nat.eq_one_of_dvd_one hK1
  have : 1 ≤ u * v := Nat.mul_pos hupos hvpos
  omega

/-- Eliminates both Table 1 Case II and Table 1 Case IV (for all `p ≠ q` and all `β₁ ≥ 0`). -/
private theorem caseII_IV_impossible_of_products {a b c d P T M U : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hT : 2 ≤ T) (hM : 2 ≤ M) (hcop : M.Coprime T)
    (h₁ : a * b + 1 = P) (h₂ : a * c + 1 = P * T)
    (h₃ : T ∣ a * d + 1) (h₄ : T ∣ b * c + 1)
    (h₅ : b * d + 1 = P * M * T) (h₆ : c * d + 1 = P * M * U) : False := by
  have hPpos : 0 < P := h₁ ▸ Nat.succ_pos _
  have hTpos : 0 < T := by omega
  -- `c = b + P * v` with `a * v + 1 = T`, hence `a < T`
  have hcb : P ∣ c - b := by
    have h1 : P ∣ b * a + 1 := by rw [mul_comm, h₁]
    have h2 : P ∣ c * a + 1 := by rw [mul_comm, h₂]; exact dvd_mul_right P T
    exact dvd_sub_of_dvd_mul_add_one hbc h1 h2
  obtain ⟨v, hv⟩ := hcb
  have hvpos : 0 < v := by
    by_contra! h0; have : v = 0 := by omega
    rw [this, mul_zero] at hv; omega
  have hc_eq : c = b + P * v := by omega
  have hav : a * v + 1 = T := by
    apply Nat.eq_of_mul_eq_mul_left hPpos
    calc P * (a * v + 1) = a * (b + P * v) + 1 := by rw [← h₁]; ring
      _ = a * c + 1 := by rw [← hc_eq]
      _ = P * T := h₂
  have haT : a < T := by
    have : a ≤ a * v := Nat.le_mul_of_pos_right a hvpos
    omega
  -- `d = a + P * w` with `b * w + 1 = M * T`
  have hda : P ∣ d - a := by
    have h1 : P ∣ a * b + 1 := h₁ ▸ dvd_rfl
    have h2 : P ∣ d * b + 1 := by rw [mul_comm, h₅]; exact ⟨M * T, by ring⟩
    exact dvd_sub_of_dvd_mul_add_one (hab.trans (hbc.trans hcd)) h1 h2
  obtain ⟨w, hw⟩ := hda
  have hd_eq : d = a + P * w := by omega
  have hbw : b * w + 1 = M * T := by
    apply Nat.eq_of_mul_eq_mul_left hPpos
    calc P * (b * w + 1) = b * (a + P * w) + 1 := by rw [← h₁]; ring
      _ = b * d + 1 := by rw [← hd_eq]
      _ = P * (M * T) := by rw [h₅, mul_assoc]
  -- `d < U` and `b * U < c * T`, giving `a * b * w < T^2` and hence `a * M ≤ T`
  have hUT : T < U := by
    have h : b * d + 1 < c * d + 1 := by nlinarith
    rw [h₅, h₆] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hdU : d < U := by
    have hcop_d : d.Coprime (P * M) :=
      Nat.Coprime.of_dvd_right (h₅ ▸ dvd_mul_right (P * M) T) (by simp)
    have hdvd : d ∣ U - T := by
      apply hcop_d.dvd_of_dvd_mul_left
      rw [Nat.mul_sub, ← h₆, ← h₅, Nat.add_sub_add_right, ← Nat.sub_mul]
      exact dvd_mul_left d (c - b)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hUT) hdvd
    omega
  have hbU : b * U < c * T := by
    apply Nat.lt_of_mul_lt_mul_left (a := P * M)
    calc P * M * (b * U) = b * (P * M * U) := by ring
      _ = b * (c * d + 1) := by rw [h₆]
      _ < c * (b * d + 1) := by nlinarith only [hbc]
      _ = c * (P * M * T) := by rw [h₅]
      _ = P * M * (c * T) := by ring
  have habw : a * b * w < T ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := P)
    calc P * (a * b * w) = a * b * (P * w) := by ring
      _ < a * b * d := Nat.mul_lt_mul_of_pos_left (by omega : P * w < d)
          (Nat.mul_pos ha (ha.trans hab))
      _ < a * b * U := Nat.mul_lt_mul_of_pos_left hdU (Nat.mul_pos ha (ha.trans hab))
      _ < a * (c * T) := by
        have := Nat.mul_lt_mul_of_pos_left hbU ha
        linarith
      _ < (a * c + 1) * T := by nlinarith only [hTpos]
      _ = P * T ^ 2 := by rw [h₂]; ring
  have haMT : a * M ≤ T := by
    have h1 : a * (M * T - 1) < T ^ 2 := by
      have : a * (b * w) < T ^ 2 := by linarith
      have : b * w = M * T - 1 := by omega
      rwa [← this]
    have h2 : a * (M * T) = a * (M * T - 1) + a := by
      have : 1 ≤ M * T := Nat.mul_pos (by omega) hTpos
      zify [this]; ring
    have h3 : a * M * T < T * (T + 1) := by nlinarith only [h1, h2, haT]
    have : a * M < T + 1 := Nat.lt_of_mul_lt_mul_right (show a * M * T < (T + 1) * T by linarith)
    omega
  -- `T ∣ b - a`, write `b = a + T * u`; from `ad + 1 = T * N` we get `b ∣ a * M + u`
  have hT_ac : T ∣ a * c + 1 := h₂ ▸ dvd_mul_left T P
  obtain ⟨u, hu⟩ := dvd_sub_of_dvd_mul_add_one hab hT_ac h₄
  have hupos : 0 < u := by
    by_contra! h0; have : u = 0 := by omega
    rw [this, mul_zero] at hu; omega
  have hb_eq : b = a + T * u := by omega
  obtain ⟨N, hN⟩ := h₃
  have hbN : b * N = b * (a ^ 2 * M) + (a * M + u) := by
    apply Nat.eq_of_mul_eq_mul_left hTpos
    have hdiff : b * (a * d + 1) = a * (b * d + 1) + (b - a) := by
      zify [hab.le]; ring
    rw [hN, h₅, hu, ← h₁] at hdiff
    linarith
  have hb_dvd : b ∣ a * M + u :=
    (Nat.dvd_add_iff_right (dvd_mul_right b (a ^ 2 * M))).2 (hbN ▸ dvd_mul_right b N)
  have hble : b ≤ a * M + u := Nat.le_of_dvd (by omega) hb_dvd
  -- `a + T * u = b ≤ a * M + u ≤ T + u` forces `u = 1`, `a = 1`, `M = T`, contradicting `Coprime`
  have hu1 : u = 1 := by nlinarith only [hb_eq, hble, haMT, hT, hupos, ha]
  subst hu1
  have ha1 : a = 1 := by omega
  subst ha1
  have hMT : M = T := by omega
  subst hMT
  have := (Nat.coprime_self M).1 hcop
  omega

/-- Eliminates Table 1 Case III with `β₁ > 0` (elementary, all primes `p ≠ q`). -/
private theorem caseIII_pos_impossible {a b c d P B K M L : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hP : 0 < P) (hB : 2 ≤ B)
    (h₁ : a * b + 1 = P * B) (h₂ : a * c + 1 = B * K * L)
    (h₃ : a * d + 1 = P * B * K) (h₄ : b * c + 1 = B * K * (P * M))
    (h₆ : P * M * B ∣ c * d + 1) : False := by
  have hc : 0 < c := ha.trans (hab.trans hbc)
  have hpb : 0 < P * B := Nat.mul_pos hP (by omega)
  have hcD : c < P * M := by
    have hlt : L < P * M := by
      have h : a * c + 1 < b * c + 1 := by nlinarith
      rw [h₂, h₄] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have hcop : c.Coprime (B * K) :=
      Nat.Coprime.of_dvd_right (h₂ ▸ dvd_mul_right (B * K) L) (by simp)
    have hdvd : c ∣ P * M - L := by
      apply hcop.dvd_of_dvd_mul_left
      rw [Nat.mul_sub, ← h₄, ← h₂, Nat.add_sub_add_right, ← Nat.sub_mul]
      exact dvd_mul_left c (b - a)
    have hLpos : 0 < L := by
      cases L with
      | zero => simp at h₂
      | succ _ => exact Nat.succ_pos _
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  have hBK : B * K ≤ b := by
    by_contra! h
    have hle := Nat.mul_le_mul (show b + 1 ≤ B * K by omega) (show c + 1 ≤ P * M by omega)
    rw [← h₄] at hle
    nlinarith
  have hca : P * B ∣ c - a := by
    have h2 : P * B ∣ c * b + 1 := by rw [mul_comm c b, h₄]; exact ⟨M * K, by ring⟩
    exact dvd_sub_of_dvd_mul_add_one (hab.trans hbc) (h₁ ▸ dvd_rfl) h2
  obtain ⟨w, hw⟩ := hca
  have hwpos : 0 < w := by
    by_contra! h0; have : w = 0 := by omega
    rw [this, mul_zero] at hw; omega
  have hc_eq : c = a + P * B * w := by omega
  have hbw : b * w + 1 = M * K := by
    apply Nat.eq_of_mul_eq_mul_left hpb
    calc P * B * (b * w + 1) = b * (a + P * B * w) + 1 := by rw [← h₁]; ring
      _ = b * c + 1 := by rw [← hc_eq]
      _ = P * B * (M * K) := by rw [h₄]; ring
  have hwM : B * w < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    calc K * (B * w) = B * K * w := by ring
      _ ≤ b * w := Nat.mul_le_mul_right w hBK
      _ < M * K := by omega
      _ = K * M := mul_comm M K
  have hdb : P * M * B ∣ d - b := by
    have h1 : P * M * B ∣ b * c + 1 := ⟨K, by rw [h₄]; ring⟩
    have h2 : P * M * B ∣ d * c + 1 := by rwa [mul_comm d c]
    exact dvd_sub_of_dvd_mul_add_one (hbc.trans hcd) h1 h2
  obtain ⟨z, hz⟩ := hdb
  have hzpos : 0 < z := by
    by_contra! h0; have : z = 0 := by omega
    rw [this, mul_zero] at hz; omega
  have hd_eq : d = b + P * M * B * z := by omega
  have haz : a * M * z + 1 = K := by
    apply Nat.eq_of_mul_eq_mul_left hpb
    calc P * B * (a * M * z + 1) = (P * B) + a * (P * B) * M * z := by ring
      _ = (a * b + 1) + a * (P * B) * M * z := by rw [← h₁]
      _ = a * (b + P * M * B * z) + 1 := by ring
      _ = a * d + 1 := by rw [← hd_eq]
      _ = P * B * K := h₃
  have haMK : a * M < K := by
    have : a * M ≤ a * M * z := Nat.le_mul_of_pos_right _ hzpos
    omega
  have hcform : c = a * M * K + w := calc
    c = a + P * B * w := hc_eq
    _ = a + (a * b + 1) * w := by rw [← h₁]
    _ = a * (b * w + 1) + w := by ring
    _ = a * M * K + w := by rw [hbw]; ring
  have hKac : K ∣ a * c + 1 := h₂ ▸ dvd_mul_of_dvd_left (dvd_mul_left K B) L
  have hKaw : K ∣ a * w + 1 := by
    have heq : a * c + 1 = a * (a * M) * K + (a * w + 1) := by rw [hcform]; ring
    exact (Nat.dvd_add_iff_right (dvd_mul_left K (a * (a * M)))).2 (heq ▸ hKac)
  have hlt : a * w + 1 < K := by
    have h1 : w + 1 ≤ B * w := by nlinarith
    have h2 : a * w + 1 ≤ a * (B * w) := by nlinarith
    have h3 : a * (B * w) < a * M := Nat.mul_lt_mul_of_pos_left hwM ha
    omega
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos _) hKaw)) hlt

end PQDiophantineTuplesCompleteHelpers

open PQDiophantineTuplesCompleteHelpers in
/-- **The fourteen exponent cases for $\{p, q\}$-Diophantine quadruples.** Let $p \ne q$ be
primes and let $a < b < c < d$ be natural numbers such that $\{a, b, c, d\}$ is a
$\{p, q\}$-Diophantine tuple. Write $s_1, \dots, s_6$ for
$ab + 1, ac + 1, ad + 1, bc + 1, bd + 1, cd + 1$, and let $\alpha_i$ and $\beta_i$ be the
exponents of $p$ and $q$ in the prime factorization of $s_i$. Then one of the following
fourteen cases holds:
(I) $\alpha_1 = \alpha_2 = \alpha_3 < \alpha_4 < \alpha_5$, $\alpha_3 < \alpha_6 < \alpha_5$,
$\beta_1 = \beta_4 = \beta_5 < \beta_2 < \beta_3$ and $\beta_5 < \beta_6 < \beta_3$;
(II) $\alpha_1 = \alpha_2 = \alpha_3 < \alpha_4 < \alpha_5 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_4 = \beta_5 < \beta_2 < \beta_3$;
(III) $\alpha_1 = \alpha_6 < \alpha_2 = \alpha_3 < \alpha_4 < \alpha_5$ and
$\beta_1 = \beta_4 = \beta_5 < \beta_2 < \beta_3 < \beta_6$;
(IV) $\alpha_2 = \alpha_5 < \alpha_1 = \alpha_3 < \alpha_4 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_3 = \beta_4 < \beta_2 < \beta_5$;
(V) $\alpha_2 = \alpha_5 < \alpha_1 = \alpha_4 < \alpha_3 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_3 = \beta_4 < \beta_2 < \beta_5$;
(VI) $\alpha_1 = \alpha_6 < \alpha_2 = \alpha_5$, $\alpha_5 < \alpha_3$, $\alpha_5 < \alpha_4$ and
$\beta_3 = \beta_4 < \beta_1 = \beta_2 < \beta_5 < \beta_6$;
(VII) $\alpha_2 = \alpha_5 < \alpha_3 = \alpha_4 < \alpha_1 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_3 = \beta_4 < \beta_2 < \beta_5$;
(VIII)-(XIV) the conditions of (I)-(VII) with $\alpha_i$ and $\beta_i$ exchanged for every $i$.

These are the cases of Table 2 of the source.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Proposition 1 and Table 2 (`integers-2025-A92-prop-1`). -/
public theorem sDiophantine_quadruple_fourteen_cases {p q a b c d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d}) :
    let α₁ := padicValNat p (a * b + 1)
    let α₂ := padicValNat p (a * c + 1)
    let α₃ := padicValNat p (a * d + 1)
    let α₄ := padicValNat p (b * c + 1)
    let α₅ := padicValNat p (b * d + 1)
    let α₆ := padicValNat p (c * d + 1)
    let β₁ := padicValNat q (a * b + 1)
    let β₂ := padicValNat q (a * c + 1)
    let β₃ := padicValNat q (a * d + 1)
    let β₄ := padicValNat q (b * c + 1)
    let β₅ := padicValNat q (b * d + 1)
    let β₆ := padicValNat q (c * d + 1)
    -- Case I
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₃ < α₆ ∧ α₄ < α₅ ∧ α₆ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₅ < β₆ ∧ β₂ < β₃ ∧ β₆ < β₃) ∨
    -- Case II
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₂ < β₃) ∨
    -- Case III
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧ β₂ < β₃ ∧
      β₃ < β₆) ∨
    -- Case IV
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    -- Case V
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₄ ∧ α₄ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    -- Case VI
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧
      β₅ < β₆) ∨
    -- Case VII
    (α₂ = α₅ ∧ α₅ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    -- Case VIII
    (α₁ = α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₅ < α₆ ∧ α₂ < α₃ ∧ α₆ < α₃ ∧ β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧
      β₃ < β₆ ∧ β₄ < β₅ ∧ β₆ < β₅) ∨
    -- Case IX
    (α₁ = α₆ ∧ α₆ < α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧ β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧ β₄ < β₅ ∧
      β₅ < β₆) ∨
    -- Case X
    (α₁ = α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧
      β₄ < β₅) ∨
    -- Case XI
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₁ ∧ β₁ = β₃ ∧ β₃ < β₄ ∧
      β₄ < β₆) ∨
    -- Case XII
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₁ ∧ β₁ = β₄ ∧ β₄ < β₃ ∧
      β₃ < β₆) ∨
    -- Case XIII
    (α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ = α₂ ∧ α₂ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧
      β₅ < β₄) ∨
    -- Case XIV
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧
      β₁ < β₆) := by
  dsimp only
  have ha : 0 < a := hS.1 a (by simp)
  have hc : 0 < c := ha.trans (hab.trans hbc)
  have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
  have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
  have hs₂₄ : a * c + 1 < b * c + 1 := by nlinarith
  have hnd24 := lt_opp_of_ndvd hp.one_lt.le hq.one_lt.le h₂ h₄ hs₂₄
    (not_mul_add_one_dvd_mul_add_one ha hab hbc)
  rcases hnd24 with ⟨hα24, hβ42⟩ | ⟨hα42, hβ24⟩
  · rcases fourteen_cases_half hp hq hpq hab hbc hcd hS hα24 hβ42 with
      h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · have hS' : IsSDiophantineTuple {q, p} {a, b, c, d} := by
      simpa only [Finset.pair_comm] using hS
    rcases fourteen_cases_half hq hp hpq.symm hab hbc hcd hS' hβ24 hα42 with
      h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by omega)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by omega))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by omega)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (by omega))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (by omega)))))))))))))

open PQDiophantineTuplesCompleteHelpers in
/-- **Exponent cases for $\{p, q\}$-Diophantine quadruples with $p \equiv 3 \pmod 4$.** Let
$p \ne q$ be primes with $p \equiv 3 \pmod 4$, and let $a < b < c < d$ be natural numbers such
that $\{a, b, c, d\}$ is a $\{p, q\}$-Diophantine tuple. Write $s_1, \dots, s_6$ for
$ab + 1, ac + 1, ad + 1, bc + 1, bd + 1, cd + 1$, and let $\alpha_i$ and $\beta_i$ be the
exponents of $p$ and $q$ in the prime factorization of $s_i$. Then one of the following holds:
(I) $0 = \alpha_1 = \alpha_6 < \alpha_4 = \alpha_5 < \alpha_2 < \alpha_3$ and
$\beta_1 = \beta_2 = \beta_3 < \beta_4 < \beta_5 < \beta_6$;
(II) $0 = \alpha_1 = \alpha_6 < \alpha_2 = \alpha_5$, $\alpha_5 < \alpha_3$, $\alpha_5 < \alpha_4$
and $\beta_3 = \beta_4 < \beta_1 = \beta_2 < \beta_5 < \beta_6$;
(III) $0 = \alpha_2 = \alpha_5 < \alpha_1 = \alpha_3 \le \alpha_4 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_3 = \beta_4 < \beta_2 < \beta_5$;
(IV) $0 = \alpha_3 = \alpha_4 < \alpha_1 = \alpha_2 < \alpha_5 < \alpha_6$ and
$\beta_1 = \beta_6 < \beta_2 = \beta_5$, $\beta_5 < \beta_3$, $\beta_5 < \beta_4$.

These are the four cases of Table 1 of the source.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Lemma 5 and Table 1, quoting Ziegler, Glas. Mat. 54 (2019),
Proposition 5.1 (`integers-2025-A92-lem-5`). -/
public theorem sDiophantine_quadruple_exponent_cases {p q a b c d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp3 : p % 4 = 3) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d}) :
    let α₁ := padicValNat p (a * b + 1)
    let α₂ := padicValNat p (a * c + 1)
    let α₃ := padicValNat p (a * d + 1)
    let α₄ := padicValNat p (b * c + 1)
    let α₅ := padicValNat p (b * d + 1)
    let α₆ := padicValNat p (c * d + 1)
    let β₁ := padicValNat q (a * b + 1)
    let β₂ := padicValNat q (a * c + 1)
    let β₃ := padicValNat q (a * d + 1)
    let β₄ := padicValNat q (b * c + 1)
    let β₅ := padicValNat q (b * d + 1)
    let β₆ := padicValNat q (c * d + 1)
    (α₁ = 0 ∧ α₆ = 0 ∧ 0 < α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧
        β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧ β₄ < β₅ ∧ β₅ < β₆) ∨
      (α₁ = 0 ∧ α₆ = 0 ∧ 0 < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧
        β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧ β₅ < β₆) ∨
      (α₂ = 0 ∧ α₅ = 0 ∧ 0 < α₁ ∧ α₁ = α₃ ∧ α₃ ≤ α₄ ∧ α₄ < α₆ ∧
        β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧ β₂ < β₅) ∨
      (α₃ = 0 ∧ α₄ = 0 ∧ 0 < α₁ ∧ α₁ = α₂ ∧ α₂ < α₅ ∧ α₅ < α₆ ∧
        β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧ β₅ < β₄) := by
  dsimp only
  have ha : 0 < a := hS.1 a (by simp)
  have h₁ := factor_of_mem hp hq hpq hS (by simp) (by simp) hab.ne
  have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
  have h₃ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans (hbc.trans hcd)).ne
  have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
  have h₅ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hbc.trans hcd).ne
  have h₆ := factor_of_mem hp hq hpq hS (by simp) (by simp) hcd.ne
  have htri_bcd : ¬ (0 < padicValNat p (b * c + 1) ∧ 0 < padicValNat p (b * d + 1) ∧
      0 < padicValNat p (c * d + 1)) := fun ⟨h4, h5, h6⟩ =>
    not_all_dvd_triangle hp hp3
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h4)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h5)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h6)
  have htri_acd : ¬ (0 < padicValNat p (a * c + 1) ∧ 0 < padicValNat p (a * d + 1) ∧
      0 < padicValNat p (c * d + 1)) := fun ⟨h2, h3, h6⟩ =>
    not_all_dvd_triangle hp hp3
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h2)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h3)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h6)
  have htri_abc : ¬ (0 < padicValNat p (a * b + 1) ∧ 0 < padicValNat p (a * c + 1) ∧
      0 < padicValNat p (b * c + 1)) := fun ⟨h1, h2, h4⟩ =>
    not_all_dvd_triangle hp hp3
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h1)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h2)
      (prime_dvd_of_padicValNat_pos hp (Nat.succ_ne_zero _) h4)
  rcases sDiophantine_quadruple_fourteen_cases hp hq hpq hab hbc hcd hS with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- Case I: triangle `(b, c, d)`
    exfalso; exact htri_bcd ⟨by omega, by omega, by omega⟩
  · -- Case II: triangle `(b, c, d)`
    exfalso; exact htri_bcd ⟨by omega, by omega, by omega⟩
  · -- Case III: `ab + 1 ∣ ac + 1` and `ab + 1 ∣ bc + 1`
    exfalso
    have h12 : a * b + 1 ∣ a * c + 1 := by
      rw [h₁, h₂]; exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega))
    have h14 : a * b + 1 ∣ b * c + 1 := by
      rw [h₁, h₄]; exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega))
    exact impossible_of_s1_dvd_s2_s4 ha hab hbc h12 h14
  · -- Case IV -> Table 1 Case III
    have hα₂0 : padicValNat p (a * c + 1) = 0 := by
      by_contra hpos; exact htri_abc ⟨by omega, by omega, by omega⟩
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · -- Case V: eliminated by `caseV_impossible`
    exfalso
    set β₁ := padicValNat q (a * b + 1)
    set β₄ := padicValNat q (b * c + 1)
    have h4' : b * c + 1 = (a * b + 1) * q ^ (β₄ - β₁) := by
      rw [h₁, h₄, ← h.2.2.1, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    have hK_ac : q ^ (β₄ - β₁) ∣ a * c + 1 :=
      h₂ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
    have hK_bc : q ^ (β₄ - β₁) ∣ b * c + 1 := h4' ▸ dvd_mul_left _ _
    exact caseV_impossible ha hab hbc h4' hK_ac hK_bc
  · -- Case VI -> Table 1 Case II
    have hα₁0 : padicValNat p (a * b + 1) = 0 := by
      by_contra hpos; exact htri_abc ⟨by omega, by omega, by omega⟩
    exact Or.inr (Or.inl (by omega))
  · -- Case VII: `bc + 1 = p^α₄ * q^β₄` with `p^α₄ < c` and `q^β₄ < b`
    exfalso
    have hp4_ab : p ^ padicValNat p (b * c + 1) ∣ a * b + 1 :=
      h₁ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have hp4_bc : p ^ padicValNat p (b * c + 1) ∣ c * b + 1 := by
      rw [mul_comm c b]
      conv_rhs => rw [h₄]
      exact dvd_mul_right _ _
    have hp4_c : p ^ padicValNat p (b * c + 1) < c :=
      lt_of_dvd_mul_add_one ha (hab.trans hbc) hp4_ab hp4_bc
    have hq4_ac : q ^ padicValNat q (b * c + 1) ∣ a * c + 1 :=
      h₂ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
    have hq4_bc : q ^ padicValNat q (b * c + 1) ∣ b * c + 1 := by
      conv_rhs => rw [h₄]
      exact dvd_mul_left _ _
    have hq4_b : q ^ padicValNat q (b * c + 1) < b := lt_of_dvd_mul_add_one ha hab hq4_ac hq4_bc
    exact impossible_of_bc_factor_lt (h₄.trans (mul_comm _ _)) hq4_b hp4_c
  · -- Case VIII: triangle `(a, c, d)`
    exfalso; exact htri_acd ⟨by omega, by omega, by omega⟩
  · -- Case IX -> Table 1 Case I
    have hα₁0 : padicValNat p (a * b + 1) = 0 := by
      by_contra hpos; exact htri_abc ⟨by omega, by omega, by omega⟩
    exact Or.inl (by omega)
  · -- Case X: triangle `(a, c, d)`
    exfalso; exact htri_acd ⟨by omega, by omega, by omega⟩
  · -- Case XI: eliminated by `caseXI_impossible`
    exfalso
    have hα₁0 : padicValNat p (a * b + 1) = 0 := by
      by_contra hpos; exact htri_abc ⟨by omega, by omega, by omega⟩
    exact caseXI_impossible hp hq hpq hp3 hab hbc hcd hS hα₁0 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- Case XII: `ab + 1 ∣ bc + 1` with quotient `p^(α₄ - α₁)` dividing `b - a`
    exfalso
    set α₁ := padicValNat p (a * b + 1)
    set α₄ := padicValNat p (b * c + 1)
    have h4' : b * c + 1 = (a * b + 1) * p ^ (α₄ - α₁) := by
      rw [h₁, h₄, ← h.2.2.2.2.2.2.2.1]
      have : p ^ α₄ = p ^ α₁ * p ^ (α₄ - α₁) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [this]; ring
    have hK_ac : p ^ (α₄ - α₁) ∣ a * c + 1 :=
      h₂ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have hK_bc : p ^ (α₄ - α₁) ∣ b * c + 1 := h4' ▸ dvd_mul_left _ _
    exact caseV_impossible ha hab hbc h4' hK_ac hK_bc
  · -- Case XIII -> Table 1 Case IV
    have hα₃0 : padicValNat p (a * d + 1) = 0 := by
      by_contra hpos; exact htri_acd ⟨by omega, by omega, by omega⟩
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · -- Case XIV: `bc + 1 = p^α₄ * q^β₄` with `p^α₄ < b` and `q^β₄ < c`
    exfalso
    have hp4_ac : p ^ padicValNat p (b * c + 1) ∣ a * c + 1 :=
      h₂ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have hp4_bc : p ^ padicValNat p (b * c + 1) ∣ b * c + 1 := by
      conv_rhs => rw [h₄]
      exact dvd_mul_right _ _
    have hp4_b : p ^ padicValNat p (b * c + 1) < b := lt_of_dvd_mul_add_one ha hab hp4_ac hp4_bc
    have hq4_ab : q ^ padicValNat q (b * c + 1) ∣ a * b + 1 :=
      h₁ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
    have hq4_bc : q ^ padicValNat q (b * c + 1) ∣ c * b + 1 := by
      rw [mul_comm c b]
      conv_rhs => rw [h₄]
      exact dvd_mul_left _ _
    have hq4_c : q ^ padicValNat q (b * c + 1) < c :=
      lt_of_dvd_mul_add_one ha (hab.trans hbc) hq4_ab hq4_bc
    exact impossible_of_bc_factor_lt h₄ hp4_b hq4_c

open PQDiophantineTuplesCompleteHelpers in
/-- **No $\{p, q\}$-Diophantine quadruple when $p$ or $q$ is $3$ modulo $4$.** Let $p \ne q$ be
primes with $p \equiv 3 \pmod 4$ or $q \equiv 3 \pmod 4$. Then no four-element set of natural
numbers is a $\{p, q\}$-Diophantine tuple; that is, there is no $\{p, q\}$-Diophantine quadruple.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Theorem 1 (`integers-2025-A92-thm-1`). -/
public theorem not_exists_sDiophantine_quadruple_of_mod_four_eq_three {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h3 : p % 4 = 3 ∨ q % 4 = 3) :
    ¬∃ s : Finset ℕ, s.card = 4 ∧ IsSDiophantineTuple {p, q} s := by
  -- Reduce to `p % 4 = 3` by swapping `p` and `q` if necessary
  suffices hmain : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → p % 4 = 3 →
      ¬∃ s : Finset ℕ, s.card = 4 ∧ IsSDiophantineTuple {p, q} s by
    rcases h3 with hp3 | hq3
    · exact hmain hp hq hpq hp3
    · rintro ⟨s, hcard, hS⟩
      have hS' : IsSDiophantineTuple {q, p} s := by simpa only [Finset.pair_comm] using hS
      exact hmain hq hp hpq.symm hq3 ⟨s, hcard, hS'⟩
  clear hp hq hpq h3 p q
  intro p q hp hq hpq hp3
  rintro ⟨s, hcard, hS⟩
  -- Extract the four sorted elements `a < b < c < d`
  let l := s.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd : l.Nodup := s.sort_nodup (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hlt_list : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hle := hsorted i j hi hj hij
    have hne : l[i] ≠ l[j] := (hnd.getElem_inj_iff).not.2 hij.ne
    exact lt_of_le_of_ne hle hne
  rcases hl : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp only [hl, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hlt_list
    obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd, _⟩ := hlt_list
    have hs_eq : s = {a, b, c, d} := by
      ext x
      have hx : x ∈ l ↔ x ∈ s := Finset.mem_sort (r := (· ≤ ·))
      rw [hl] at hx
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx.symm
    rw [hs_eq] at hS
    have ha : 0 < a := hS.1 a (by simp)
    have h₁ := factor_of_mem hp hq hpq hS (by simp) (by simp) hab.ne
    have h₂ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans hbc).ne
    have h₃ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hab.trans (hbc.trans hcd)).ne
    have h₄ := factor_of_mem hp hq hpq hS (by simp) (by simp) hbc.ne
    have h₅ := factor_of_mem hp hq hpq hS (by simp) (by simp) (hbc.trans hcd).ne
    have h₆ := factor_of_mem hp hq hpq hS (by simp) (by simp) hcd.ne
    rcases sDiophantine_quadruple_exponent_cases hp hq hpq hp3 hab hbc hcd hS with
      h | h | h | h
    · -- Table 1 Case I
      have h12 : a * b + 1 ∣ a * c + 1 := by
        rw [h₁, h₂]; exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega))
      have h14 : a * b + 1 ∣ b * c + 1 := by
        rw [h₁, h₄]; exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega))
      exact impossible_of_s1_dvd_s2_s4 ha hab hbc h12 h14
    · -- Table 1 Case II
      set α₂ := padicValNat p (a * c + 1)
      set β₁ := padicValNat q (a * b + 1)
      set β₅ := padicValNat q (b * d + 1)
      set β₆ := padicValNat q (c * d + 1)
      have hP : a * b + 1 = q ^ β₁ := by simpa [h.1] using h₁
      have hT : 2 ≤ p ^ α₂ := hp.two_le.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hp.one_lt.le h.2.2.1)
      have hM : 2 ≤ q ^ (β₅ - β₁) := hq.two_le.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le (show 1 ≤ β₅ - β₁ by omega))
      have hcop : (q ^ (β₅ - β₁)).Coprime (p ^ α₂) :=
        Nat.coprime_pow_primes _ _ hq hp hpq.symm
      have h2' : a * c + 1 = q ^ β₁ * p ^ α₂ := by
        rw [h₂, ← h.2.2.2.2.2.2.2.2.1, mul_comm]
      have h3' : p ^ α₂ ∣ a * d + 1 := h₃ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
      have h4' : p ^ α₂ ∣ b * c + 1 := h₄ ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
      have h5' : b * d + 1 = q ^ β₁ * q ^ (β₅ - β₁) * p ^ α₂ := by
        rw [h₅, ← h.2.2.2.1, ← pow_add, Nat.add_sub_of_le (by omega), mul_comm]
      have h6' : c * d + 1 = q ^ β₁ * q ^ (β₅ - β₁) * q ^ (β₆ - β₅) := by
        rw [h₆, h.2.1, pow_zero, one_mul, ← pow_add, ← pow_add]
        congr 1; omega
      exact caseII_IV_impossible_of_products ha hab hbc hcd hT hM hcop
        hP h2' h3' h4' h5' h6'
    · -- Table 1 Case III
      set α₁ := padicValNat p (a * b + 1)
      set α₄ := padicValNat p (b * c + 1)
      set α₆ := padicValNat p (c * d + 1)
      set β₁ := padicValNat q (a * b + 1)
      set β₂ := padicValNat q (a * c + 1)
      set β₃ := padicValNat q (a * d + 1)
      set β₅ := padicValNat q (b * d + 1)
      by_cases hβ₁ : 0 < β₁
      · -- `β₁ > 0`: `caseIII_pos_impossible`
        have hB : 2 ≤ q ^ β₁ := hq.two_le.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le hβ₁)
        have hqsplit : q ^ β₃ = q ^ β₁ * q ^ (β₃ - β₁) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hqsplit' : q ^ β₂ = q ^ β₁ * q ^ (β₃ - β₁) * q ^ (β₂ - β₃) := by
          rw [← hqsplit, ← pow_add, Nat.add_sub_of_le (by omega)]
        have hpsplit : p ^ α₄ = p ^ α₁ * p ^ (α₄ - α₁) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2' : a * c + 1 = q ^ β₁ * q ^ (β₃ - β₁) * q ^ (β₂ - β₃) := by
          rw [h₂, h.1, pow_zero, one_mul, hqsplit']
        have h3' : a * d + 1 = p ^ α₁ * q ^ β₁ * q ^ (β₃ - β₁) := by
          rw [h₃, ← h.2.2.2.1, hqsplit, mul_assoc]
        have h4' : b * c + 1 = q ^ β₁ * q ^ (β₃ - β₁) * (p ^ α₁ * p ^ (α₄ - α₁)) := by
          rw [h₄, ← h.2.2.2.2.2.2.2.2.1, hpsplit, hqsplit, mul_comm]
        have h6' : p ^ α₁ * p ^ (α₄ - α₁) * q ^ β₁ ∣ c * d + 1 := by
          rw [h₆, ← h.2.2.2.2.2.2.1, ← hpsplit]
          exact Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega)) _
        exact caseIII_pos_impossible ha hab hbc hcd (pow_pos hp.pos _) hB h₁ h2' h3' h4' h6'
      · -- `β₁ = 0`: either `q = 2` (parity) or `q ≠ 2` (System 4)
        have hβ₁0 : β₁ = 0 := by omega
        by_cases hq2 : q = 2
        · subst hq2
          have h2ac : 2 ∣ a * c + 1 :=
            h₂ ▸ dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 1 ≤ β₂)) _
          have h2bc : 2 ∣ b * c + 1 :=
            h₄ ▸ dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 1 ≤ padicValNat 2 (b * c + 1))) _
          have ha_odd : a % 2 = 1 := by
            have hmod : (a * c + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 h2ac
            rw [Nat.add_mod, Nat.mul_mod] at hmod
            rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
            · simp [ha0] at hmod
            · exact ha1
          have hb_odd : b % 2 = 1 := by
            have hmod : (b * c + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 h2bc
            rw [Nat.add_mod, Nat.mul_mod] at hmod
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
            · simp [hb0] at hmod
            · exact hb1
          have hab_even : (a * b + 1) % 2 = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, ha_odd, hb_odd]
          have h1odd : a * b + 1 = p ^ α₁ := by simpa [hβ₁0] using h₁
          have hp_odd : p % 2 = 1 := by omega
          have hpow_odd : p ^ α₁ % 2 = 1 := by
            rw [Nat.pow_mod, hp_odd, one_pow, Nat.one_mod]
          omega
        · have hp2 : p ≠ 2 := by omega
          refine not_exists_sDiophantine_system_four hq hp hq2 hp2 hpq.symm ha hab hbc hcd ?_
          refine ⟨α₁, β₃, α₄, β₂, β₅, β₃, α₁, α₆, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hβ₁0] using h₁
          · rw [h₄, ← h.2.2.2.2.2.2.2.2.1, mul_comm]
          · simpa [h.1] using h₂
          · simpa [h.2.1] using h₅
          · rw [h₃, ← h.2.2.2.1, mul_comm]
          · simpa [← h.2.2.2.2.2.2.1, hβ₁0] using h₆
    · -- Table 1 Case IV
      set α₁ := padicValNat p (a * b + 1)
      set α₅ := padicValNat p (b * d + 1)
      set α₆ := padicValNat p (c * d + 1)
      set β₁ := padicValNat q (a * b + 1)
      set β₂ := padicValNat q (a * c + 1)
      have hT : 2 ≤ q ^ (β₂ - β₁) := hq.two_le.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le (show 1 ≤ β₂ - β₁ by omega))
      have hM : 2 ≤ p ^ (α₅ - α₁) := hp.two_le.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ α₅ - α₁ by omega))
      have hcop : (p ^ (α₅ - α₁)).Coprime (q ^ (β₂ - β₁)) :=
        Nat.coprime_pow_primes _ _ hp hq hpq
      have h2' : a * c + 1 = (p ^ α₁ * q ^ β₁) * q ^ (β₂ - β₁) := by
        rw [h₂, ← h.2.2.2.1, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      have h3' : q ^ (β₂ - β₁) ∣ a * d + 1 :=
        h₃ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
      have h4' : q ^ (β₂ - β₁) ∣ b * c + 1 :=
        h₄ ▸ dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
      have h5' : b * d + 1 = (p ^ α₁ * q ^ β₁) * p ^ (α₅ - α₁) * q ^ (β₂ - β₁) := by
        rw [h₅, ← h.2.2.2.2.2.2.2.2.1]
        have hp5 : p ^ α₅ = p ^ α₁ * p ^ (α₅ - α₁) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hq2 : q ^ β₂ = q ^ β₁ * q ^ (β₂ - β₁) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp5, hq2]; ring
      have h6' : c * d + 1 = (p ^ α₁ * q ^ β₁) * p ^ (α₅ - α₁) * p ^ (α₆ - α₅) := by
        rw [h₆, ← h.2.2.2.2.2.2.1]
        have hp6 : p ^ α₆ = p ^ α₁ * p ^ (α₅ - α₁) * p ^ (α₆ - α₅) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hp6]; ring
      exact caseII_IV_impossible_of_products ha hab hbc hcd hT hM hcop
        h₁ h2' h3' h4' h5' h6'
  · simp [hl] at hlen

end

end MetaMathlibExt
