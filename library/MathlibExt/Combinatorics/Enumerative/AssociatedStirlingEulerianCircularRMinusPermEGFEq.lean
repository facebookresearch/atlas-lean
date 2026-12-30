/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian

/-!
# Excedance generating function of bounded circular permutations

The circular-permutation generating function is expressed as a finite sum of
Eulerian weights.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 7.
-/

namespace MetaMathlibExt

/-- **Excedance sums grouped by the number of excedances.** Let $R$ be a semiring, let
$n \in \mathbb{N}$, let $s$ be a finite set of permutations of $\{0, \dots, n-1\}$ and let
$x \in R$. Writing $e(\sigma)$ for the number of excedances of $\sigma$ (points $i$ with
$\sigma(i) > i$),
$$\sum_{\sigma \in s} x^{e(\sigma)} = \sum_{m=0}^{n} \#\{\sigma \in s : e(\sigma) = m\}\, x^m.$$ -/
public theorem sum_pow_excedanceCount_eq_sum_card_mul_pow {R : Type*} [Semiring R]
    (n : ℕ) (s : Finset (Equiv.Perm (Fin n))) (x : R) :
    ∑ σ ∈ s, x ^ excedanceCount n σ =
      ∑ m ∈ Finset.range (n + 1),
        ((s.filter (fun σ => excedanceCount n σ = m)).card : R) * x ^ m := by
  classical
  symm
  calc
    _ = ∑ m ∈ Finset.range (n + 1),
        ∑ σ ∈ s.filter (fun σ => excedanceCount n σ = m), x ^ excedanceCount n σ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (g := excedanceCount n)
      (fun σ _ => Finset.mem_range.mpr (by
        have h := Finset.card_le_card
          (Finset.filter_subset (fun i : Fin n => i < σ i) Finset.univ)
        simpa [excedanceCount] using Nat.lt_succ_of_le h))
      (fun σ => x ^ excedanceCount n σ)

/-- **Excedance weight of circular permutations from a polynomial identity.** Let $R$ be a
commutative ring, let $n \ge 2$ and $x \in R$, and write $e(\sigma)$ for the number of excedances
of $\sigma$, $C_{n,m}$ for the circular Eulerian numbers and $A^{0}_{n-1,m}$ for the
$0$-associated Stirling Eulerian numbers. If
$\sum_{m=0}^{n} C_{n,m} X^m = X \sum_{m=0}^{n-1} A^{0}_{n-1,m} X^m$ in $\mathbb{Z}[X]$, then
$$\sum_{\sigma} x^{e(\sigma)} = x \sum_{\tau} x^{e(\tau)},$$
where $\sigma$ runs over the circular permutations of $\{0, \dots, n-1\}$ (those with a single
cycle through all points) and $\tau$ over all permutations of $\{0, \dots, n-2\}$. -/
public theorem sum_circular_pow_excedanceCount_eq_mul_of_polynomial {R : Type*} [CommRing R]
    (n : ℕ) (hn : 2 ≤ n) (x : R)
    (hp : (∑ m ∈ Finset.range (n + 1),
        (circularEulerian n m : Polynomial ℤ) * Polynomial.X ^ m) =
      Polynomial.X * ∑ m ∈ Finset.range n,
        (rAssociatedStirlingEulerian 0 (n - 1) m : Polynomial ℤ) * Polynomial.X ^ m) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        0 < n ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount n σ =
      x * ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ := by
  classical
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom R) x) hp
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_natCast] at heval
  have hperm (σ : Equiv.Perm (Fin (n - 1))) :
      IsRAssociatedCyclePerm 0 (n - 1) σ := by
    constructor
    · simp
    · intro m hm
      exact lt_trans Nat.zero_lt_one
        (Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hm))
  have hc := sum_pow_excedanceCount_eq_sum_card_mul_pow n
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      0 < n ∧ ∀ i j, σ.SameCycle i j)) x
  have ha := sum_pow_excedanceCount_eq_sum_card_mul_pow (n - 1) Finset.univ x
  have hs : n - 1 + 1 = n := by omega
  simp only [hs] at ha
  rw [hc, ha]
  simpa [circularEulerian, rAssociatedStirlingEulerian, hperm,
    Finset.filter_filter, and_assoc] using heval

private theorem circular_series_of_weights {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r)
    (hw : ∀ n : ℕ, 2 ≤ n →
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        0 < n ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount n σ =
      x * ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1 =
      PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1) := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [coeff_permExcedanceCycleEGF, one_pow, mul_one, map_add, map_sum,
    PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · have hall (σ : Equiv.Perm (Fin 1)) : ∀ i j, σ.SameCycle i j := by
      intro i j
      rw [Subsingleton.elim σ 1, Equiv.Perm.sameCycle_one]
      exact Subsingleton.elim _ _
    have he (σ : Equiv.Perm (Fin 1)) : excedanceCount 1 σ = 0 := by
      simp [excedanceCount, Subsingleton.elim σ 1]
    simp [hr, hall, he]
  · have hn : 2 ≤ n + 1 + 1 := by omega
    have hne : n + 1 + 1 ≠ 1 := by omega
    simp only [ite_eq_right hne, zero_add]
    by_cases hnr : n + 1 + 1 ≤ r
    · have hj : n + 1 ∈ Finset.Icc 1 (r - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (n + 1)]
      · have hweight := hw (n + 1 + 1) hn
        have hs : n + 1 + 1 - 1 = n + 1 := by omega
        rw [hs] at hweight
        simpa only [hnr, and_true, ite_true] using
          congrArg (fun a : R => (((n + 1 + 1).factorial : ℚ)⁻¹) • a) hweight
      · intro j _ hje
        rw [ite_eq_right (by omega)]
      · exact fun h => (h hj).elim
    · have hcut : ¬n < r - 1 := by omega
      simp [hnr, hcut]

@[expose] public section

/-- **Excedance generating function of circular permutations of at most $r$ objects.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 1$. For a permutation $\sigma$
let $e(\sigma)$ be its number of excedances (indices $i$ with $\sigma(i) > i$), and for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects. Then in $R[[u]]$
$\sum_{n=1}^{r} \sum_{\sigma} x^{e(\sigma)} u^n/n! =
u + x \sum_{j=1}^{r-1} A_j(x)\,u^{j+1}/(j+1)!$, where the inner sum on the left runs over the
circular permutations $\sigma$ of $n$ objects (those with a single cycle through all $n$
points).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 7 (`jis-2025-25.5.7-thm-7`). -/
public theorem circularRMinusPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1 =
      PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) * PowerSeries.X ^ (j + 1)
    := by
  apply circular_series_of_weights x r hr
  intro n hn
  exact sum_circular_pow_excedanceCount_eq_mul_of_polynomial n hn x
    (circularEulerian_eq_eulerian.2.2 n hn)

end

end MetaMathlibExt
