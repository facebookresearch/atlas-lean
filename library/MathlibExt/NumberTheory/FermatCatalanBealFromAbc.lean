/-
Copyright 2025–2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic

/-!
# Fermat–Catalan and Beal finiteness from the abc conjecture

We derive the Fermat–Catalan conjecture from the Masser–Oesterlé $abc$ conjecture:
there are finitely many distinct triples $(a^m,b^n,c^k)$ of positive coprime powers
satisfying $a^m+b^n=c^k$ and $1/m+1/n+1/k<1$.

Euler's theorem (Fermat's Last Theorem for exponent $3$, available in Mathlib as
`fermatLastTheoremThree`) implies that any counterexample to Beal's conjecture satisfies
the reciprocal-sum condition. Consequently, the set of distinct triples of powers
in Beal counterexamples is also finite under $abc$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FermatCatalanBealFromAbc

open UniqueFactorizationMonoid

/-- The Masser–Oesterlé $abc$ conjecture: for every $\varepsilon>0$, there exists a constant
$K$ such that $c\le K\operatorname{rad}(abc)^{1+\varepsilon}$ whenever $a+b=c$ and
$a,b$ are positive coprime naturals. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

private lemma reciprocal_sum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    (1 / m : ℝ) + 1 / n + 1 / k ≤ 41 / 42 := by
  -- Scaling by lcm(1, …, 7) makes the first seven reciprocals integral.
  let P (x : ℝ) :=
    0 < x ∧ (x ≤ 60 ∨ x = 70 ∨ x = 84 ∨ x = 105 ∨ x = 140 ∨ x = 210 ∨ x = 420)
  have classify (p : ℕ) (hp : 0 < p) : P (420 * (1 / p)) := by
    refine ⟨by positivity, ?_⟩
    by_cases h7 : 7 ≤ p
    · left
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith [show (7 : ℝ) ≤ p by exact_mod_cast h7]
    interval_cases p <;> norm_num
  have gap (x y z : ℝ) (hx : P x) (hy : P y) (hz : P z) (hs : x + y + z < 420) :
      x + y + z ≤ 410 := by
    unfold P at *
    grind (splits := 24)
  linarith [gap _ _ _ (classify m hm) (classify n hn) (classify k hk) (by linarith)]

private lemma radical_le_rpow {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (heq : a ^ m + b ^ n = c ^ k)
    (hs : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    ((radical (a ^ m * b ^ n * c ^ k) : ℕ) : ℝ) ≤ (c ^ k : ℕ) ^ (41 / 42 : ℝ) := by
  have hrad : radical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    have h := Nat.radical_le_self_iff.mpr (show a * b * c ≠ 0 by positivity)
    rw [Nat.radical_eq_prod_primeFactors] at h ⊢
    simpa (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow] using h
  have hC : (0 : ℝ) < (c ^ k : ℕ) := by positivity
  have root (x p : ℕ) (hp : 0 < p) (hx : x ^ p ≤ c ^ k) :
      (x : ℝ) ≤ (c ^ k : ℕ) ^ (1 / p : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hC.le (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hx
  calc
    _ ≤ ((a * b * c : ℕ) : ℝ) := by exact_mod_cast hrad
    _ ≤ (c ^ k : ℕ) ^ ((1 / m : ℝ) + 1 / n + 1 / k) := by
      rw [Real.rpow_add hC, Real.rpow_add hC, Nat.cast_mul, Nat.cast_mul]
      gcongr
      · exact root a m hm (by omega)
      · exact root b n hn (by omega)
      · exact root c k hk le_rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pow_pos hc k)
      (reciprocal_sum_le hm hn hk hs)

/-- Assuming $abc$, only finitely many distinct triples of powers satisfy the
Fermat–Catalan conditions. Coprimality of the first two bases suffices, since the
equation implies pairwise coprimality. -/
theorem fermat_catalan_of_abc (habc : AbcConjecture) :
    {t : ℕ × ℕ × ℕ | ∃ a b c m n k : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧
      0 < m ∧ 0 < n ∧ 0 < k ∧ a ^ m + b ^ n = c ^ k ∧
      (1 / m : ℝ) + 1 / n + 1 / k < 1 ∧ t = (a ^ m, b ^ n, c ^ k)}.Finite := by
  obtain ⟨K, hK⟩ := habc (1 / 84) (by norm_num)
  let d : ℝ := 1 - 41 / 42 * (1 + 1 / 84)
  let M := ⌊|K| ^ d⁻¹⌋₊
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro _ ⟨a, b, c, m, n, k, ha, hb, hc, hab, hm, hn, hk, heq, hs, rfl⟩
  have hr := radical_le_rpow ha hb hc hm hn hk heq hs
  have bound : c ^ k ≤ M := by
    have hpos : (0 : ℝ) < (c ^ k : ℕ) := by positivity
    apply Nat.le_floor
    rw [Real.le_rpow_inv_iff_of_pos hpos.le (abs_nonneg K) (by unfold d; norm_num)]
    unfold d
    rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_mul hpos.le,
      div_le_iff₀ (by positivity)]
    refine (hK _ _ _ (by positivity) (by positivity) (hab.pow m n) heq).trans ?_
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) hr (by norm_num))
      (by positivity) (abs_nonneg _)
  change a ^ m ≤ M ∧ b ^ n ≤ M ∧ c ^ k ≤ M
  omega

/-- Assuming $abc$, only finitely many distinct triples of powers can occur in
counterexamples to Beal's conjecture. -/
theorem beal_finite_of_abc (habc : AbcConjecture) :
    {t : ℕ × ℕ × ℕ | ∃ a b c m n k : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧
      2 < m ∧ 2 < n ∧ 2 < k ∧ a ^ m + b ^ n = c ^ k ∧
      t = (a ^ m, b ^ n, c ^ k)}.Finite := by
  refine (fermat_catalan_of_abc habc).subset ?_
  rintro t ⟨a, b, c, m, n, k, ha, hb, hc, hab, hm, hn, hk, heq, ht⟩
  refine ⟨a, b, c, m, n, k, ha, hb, hc, hab, by omega, by omega, by omega, heq, ?_, ht⟩
  have hne : ¬ (m = 3 ∧ n = 3 ∧ k = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne' heq
  have reciprocal_le (p q : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
      (1 / q : ℝ) ≤ 1 / p :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hpq)
  have hm' := reciprocal_le 3 m (by decide) (by omega)
  have hn' := reciprocal_le 3 n (by decide) (by omega)
  have hk' := reciprocal_le 3 k (by decide) (by omega)
  have hlarge : 4 ≤ m ∨ 4 ≤ n ∨ 4 ≤ k := by omega
  rcases hlarge with h | h | h
  · linarith [reciprocal_le 4 m (by decide) h]
  · linarith [reciprocal_le 4 n (by decide) h]
  · linarith [reciprocal_le 4 k (by decide) h]

end MathlibExt.NumberTheory.FermatCatalanBealFromAbc
