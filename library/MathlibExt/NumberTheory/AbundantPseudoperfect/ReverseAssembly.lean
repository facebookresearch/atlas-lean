/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.DyadicMass
public import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

/-!
# Assembling blocks in decreasing order

For `u ≥ 2 ^ 20`, the lower endpoint constraint and the size condition for the next merge
hold after each step. The combined cost of the blocks beginning at scale
`u` is at most `2 / u` by a finite geometric estimate.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P : Finset ℕ} {u : ℕ}

/-- For `u ≥ 2 ^ 20` and a finite set of primes in `[u ^ 20, (2 ^ k * u) ^ 20)`,
some positive divisor `b` of their product admits an interval of proper-divisor
sums starting at most at `b / u ^ 20`. The width divided by `b` is at least the
reciprocal sum minus `2 / u`, and a positive width requires `b ≥ (u ^ 20) ^ 2`
for this choice. -/
public theorem assemble (k : ℕ) (hu : 2 ^ 20 ≤ u)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ u ^ 20 ≤ p ∧ p < (2 ^ k * u) ^ 20) :
    ∃ b l w : ℕ, b ∣ ∏ p ∈ P, p ∧ 0 < b ∧ Cover b.properDivisors l w ∧
      l * u ^ 20 ≤ b ∧ (w = 0 ∨ (u ^ 20) ^ 2 ≤ b) ∧
      (∑ p ∈ P, (1 : ℝ) / p) ≤ (w : ℝ) / b + 2 / u := by
  induction k generalizing u P with
  | zero =>
    have h : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p h ↦ by
      obtain ⟨_, hlo, hhi⟩ := hp p h
      simp only [pow_zero, one_mul] at hhi
      exact (not_lt_of_ge hlo) hhi
    refine ⟨1, 0, 0, one_dvd _, one_pos, ?_, by simp, Or.inl rfl, ?_⟩
    · intro j hj
      exact ⟨∅, Finset.empty_subset _, by simp [Nat.eq_zero_of_le_zero hj]⟩
    · simp only [h, Finset.sum_empty]
      positivity
  | succ k ih =>
    let Q := P.filter (fun p ↦ p < (2 * u) ^ 20)
    let R := P.filter (fun p ↦ ¬ p < (2 * u) ^ 20)
    have he : Q ∪ R = P := Finset.filter_union_filter_not_eq _ _
    have hn : Disjoint Q R := by
      refine Finset.disjoint_left.mpr fun p h h' ↦ ?_
      exact (Finset.mem_filter.mp h').2 (Finset.mem_filter.mp h).2
    have hr : ∀ p ∈ R, Nat.Prime p ∧ (2 * u) ^ 20 ≤ p ∧ p < (2 ^ k * (2 * u)) ^ 20 := by
      intro p h
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
      obtain ⟨h₃, _, h₄⟩ := hp p h₁
      rw [pow_succ 2 k, mul_assoc] at h₄
      exact ⟨h₃, le_of_not_gt h₂, h₄⟩
    obtain ⟨b, l, w, hd, hb, ht, hl, hs, hw⟩ := ih (P := R) (by omega) hr
    have hq : ∀ p ∈ Q, Nat.Prime p ∧ p.Coprime b ∧ u ^ 20 ≤ p ∧ p < (2 * u) ^ 20 := by
      intro p h
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
      obtain ⟨h₃, h₄, _⟩ := hp p h₁
      refine ⟨h₃, Nat.Coprime.of_dvd_right hd (Nat.Coprime.prod_right ?_), h₄, h₂⟩
      intro q hq
      exact (Nat.coprime_primes h₃ (hr q hq).1).mpr (h₂.trans_le (hr q hq).2.1).ne
    obtain ⟨a, L, W, hdiv, ha, hcov, hL, hW, hsum⟩ := prepend hu hq hb ht hl hs
    refine ⟨a, L, W, ?_, ha, hcov, hL, hW, ?_⟩
    · rw [← he, Finset.prod_union hn]
      exact hdiv.trans (mul_dvd_mul_left _ hd)
    · rw [← he, Finset.sum_union hn]
      have hpos : 0 < u := by omega
      have hcost : (2 : ℝ) / ((2 * u : ℕ) : ℝ) = 1 / u := by
        push_cast
        field_simp
      rw [hcost] at hw
      rw [show (2 : ℝ) / u = 1 / u + 1 / u by ring]
      linarith only [hsum, hw]

/-- For `u ≥ 2 ^ 20`, if `P` consists of primes at least
`u ^ 20` and their reciprocal sum is at least `1 + 2/u`, a positive
pseudoperfect number divides their product. -/
public theorem pseudoperfect_factor (hu : 2 ^ 20 ≤ u)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ u ^ 20 ≤ p)
    (hm : 1 + 2 / (u : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    ∃ b : ℕ, b ∣ ∏ p ∈ P, p ∧ Nat.Pseudoperfect b := by
  let k := ∏ p ∈ P, p
  have hk : 0 < k := Finset.prod_pos fun p h ↦ (hp p h).1.pos
  have hu0 : 0 < u := by omega
  have hfin : k < (2 ^ k * u) ^ 20 :=
    Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right _ hu0).trans
      (Nat.le_self_pow (by decide) _))
  obtain ⟨b, l, w, hd, hb, ht, hl, _, hw⟩ := assemble k hu (P := P) (by
    intro p h
    exact ⟨(hp p h).1, (hp p h).2, (Nat.le_of_dvd hk
      (Finset.dvd_prod_of_mem (fun x ↦ x) h)).trans_lt hfin⟩)
  have h₁ : l ≤ b := (Nat.le_mul_of_pos_right _ (by positivity : 0 < u ^ 20)).trans hl
  have h₂ : (1 : ℝ) ≤ w / (b : ℝ) := le_of_add_le_add_right (hm.trans hw)
  rw [le_div_iff₀ (by positivity), one_mul] at h₂
  have hw' : b ≤ w := by exact_mod_cast h₂
  obtain ⟨s, hs, h⟩ := ht (b - l) (by omega)
  exact ⟨b, hd, hb, s, hs, h.trans (Nat.add_sub_of_le h₁)⟩

end MathlibExt.NumberTheory.AbundantPseudoperfect
