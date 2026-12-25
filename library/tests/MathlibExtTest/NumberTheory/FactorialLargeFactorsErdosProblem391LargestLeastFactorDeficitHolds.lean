/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391LargestLeastFactorDeficitHolds

/-!
# Concrete largest least factors and arbitrarily large deficit witnesses

The largest least factors of `3!` and `4!` are `1` and `2`. The deficit theorem supplies one
positive constant and qualifying indices beyond every prescribed bound, with positive
logarithms and denominators.

## References

* T. F. Bloom, *Erdős Problems*, Problem 391, second question,
  https://www.erdosproblems.com/391.
* B. Alexeev, E. Conway, M. Rosenfeld, A. Sutherland, T. Tao, M. Uhr and K. Ventullo,
  *Decomposing a factorial into large factors*, arXiv:2503.20170v4 (2026),
  Theorem 1.3(iv), eqs. (1.4)–(1.5), pp. 2–3, https://arxiv.org/abs/2503.20170v4.
-/

namespace MathlibExtTest.NumberTheory
namespace FactorialLargeFactorsErdosProblem391LargestLeastFactorDeficitHolds

open MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted

example : largestLeastFactor 4 = 2 := by
  let s := {t : ℕ | ∃ a : Fin 4 → ℕ, ∏ i, a i = Nat.factorial 4 ∧ ∀ i, t ≤ a i}
  change sSup s = 2
  have hmem : 2 ∈ s := by
    exact ⟨![2, 2, 2, 3], by norm_num [Fin.prod_univ_succ, Nat.factorial], by decide⟩
  have hupper : ∀ t ∈ s, t ≤ 2 := by
    rintro t ⟨a, hprod, ha⟩
    by_contra h
    have h3 : ∀ i, 3 ≤ a i := fun i => (by omega : 3 ≤ t).trans (ha i)
    have hbound : (3 : ℕ) ^ 4 ≤ ∏ i, a i := by
      calc
        3 ^ 4 = ∏ _i : Fin 4, 3 := by norm_num
        _ ≤ _ := Finset.prod_le_prod fun i _ => h3 i
    norm_num [Nat.factorial, hprod] at hbound
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hupper) (le_csSup ⟨2, hupper⟩ hmem)

example : largestLeastFactor 3 = 1 := by
  let s := {t : ℕ | ∃ a : Fin 3 → ℕ, ∏ i, a i = Nat.factorial 3 ∧ ∀ i, t ≤ a i}
  change sSup s = 1
  have hmem : 1 ∈ s := by
    exact ⟨![1, 2, 3], by norm_num [Fin.prod_univ_succ, Nat.factorial], by decide⟩
  have hupper : ∀ t ∈ s, t ≤ 1 := by
    rintro t ⟨a, hprod, ha⟩
    by_contra h
    have h2 : ∀ i, 2 ≤ a i := fun i => (by omega : 2 ≤ t).trans (ha i)
    have hbound : (2 : ℕ) ^ 3 ≤ ∏ i, a i := by
      calc
        2 ^ 3 = ∏ _i : Fin 3, 2 := by norm_num
        _ ≤ _ := Finset.prod_le_prod fun i _ => h2 i
    norm_num [Nat.factorial, hprod] at hbound
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hupper) (le_csSup ⟨1, hupper⟩ hmem)

example : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n ∧ 2 ≤ n ∧ 0 < Real.log n ∧
      (largestLeastFactor n : ℝ) / n ≤ 1 / Real.exp 1 - c / Real.log n := by
  obtain ⟨c, hc, hfrequent⟩ := largestLeastFactorDeficit_holds
  refine ⟨c, hc, ?_⟩
  intro N
  obtain ⟨n, hn, hdeficit⟩ := Filter.frequently_atTop.mp hfrequent (max N 2)
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  exact ⟨n, (le_max_left N 2).trans hn, hn2,
    Real.log_pos (by exact_mod_cast (by omega : 1 < n)), hdeficit⟩

end FactorialLargeFactorsErdosProblem391LargestLeastFactorDeficitHolds
end MathlibExtTest.NumberTheory
