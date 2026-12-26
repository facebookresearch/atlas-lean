/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Excedance and cycle weights of fixed-point-free involutions -/

namespace MetaMathlibExt

private theorem twoCyclePerm_iff_replicate {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    IsRCyclePerm 2 (2 * n) σ ↔ σ.cycleType = Multiset.replicate n 2 := by
  classical
  rw [isRCyclePerm_iff]
  constructor
  · rintro ⟨hfix, hlen⟩
    have hs : σ.supportFinset = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_univ, iff_true]
      intro hi
      exact (by decide : (2 : ℕ) ≠ 1) (hfix i hi)
    have hr : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
      Multiset.eq_replicate.mpr ⟨rfl, hlen⟩
    have hsum := σ.sum_cycleType
    rw [hs, Finset.card_univ, Fintype.card_fin] at hsum
    rw [hr] at hsum
    simp [Multiset.sum_replicate, Nat.mul_comm] at hsum
    have hc : σ.cycleType.card = n := by omega
    simpa only [hc] using hr
  · intro ht
    have hs : σ.supportFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [← σ.sum_cycleType, ht]
      simp [Multiset.sum_replicate, Nat.mul_comm]
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · exact False.elim ((Equiv.Perm.mem_supportFinset_iff.mp (hs ▸ Finset.mem_univ i)) hi)
    · exact (Multiset.eq_replicate.mp ht).2 k hk

private theorem excedanceCount_twoCyclePerm {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (h : IsRCyclePerm 2 (2 * n) σ) : excedanceCount (2 * n) σ = n := by
  classical
  obtain ⟨hfix, hlen⟩ := (isRCyclePerm_iff σ).mp h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr hlen
  have hinv (i : Fin (2 * n)) : σ (σ i) = i := by
    simpa [pow_two] using congrArg (fun τ : Equiv.Perm (Fin (2 * n)) => τ i) hpow
  let f (i : Fin (2 * n)) : ℕ := if i < σ i then 1 else 0
  have hpair (i : Fin (2 * n)) : f i + f (σ i) = 1 := by
    dsimp only [f]
    rw [hinv]
    have hi : i ≠ σ i := fun he => (by decide : (2 : ℕ) ≠ 1) (hfix i he.symm)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  have hdouble : (∑ i, f i) + (∑ i, f (σ i)) = 2 * n := by
    rw [← Finset.sum_add_distrib]
    simp [hpair]
  rw [Equiv.sum_comp σ f] at hdouble
  rw [excedanceCount_eq_sum]
  change (∑ i, f i) = n
  omega

private theorem twoCyclePerm_multiplicityFactor (n : ℕ) :
    (∏ k ∈ (Multiset.replicate n (2 : ℕ)).toFinset,
      ((Multiset.replicate n (2 : ℕ)).count k).factorial) = n.factorial := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    have hs : (Multiset.replicate (n + 1) (2 : ℕ)).toFinset = {2} := by
      ext k
      rw [Multiset.mem_toFinset, Finset.mem_singleton]
      constructor
      · exact (Multiset.eq_replicate.mp
          (rfl : Multiset.replicate (n + 1) (2 : ℕ) = _)).2 k
      · rintro rfl
        simp [Multiset.replicate_succ]
    rw [hs]
    simp

private theorem twoCyclePerm_card_mul (n : ℕ) :
    (Finset.univ.filter (IsRCyclePerm 2 (2 * n))).card * (2 ^ n * n.factorial) =
      (2 * n).factorial := by
  classical
  let m := Multiset.replicate n (2 : ℕ)
  have hs : m.sum = 2 * n := by simp [m, Multiset.sum_replicate, Nat.mul_comm]
  have hp : m.prod = 2 ^ n := by simp [m, Multiset.prod_replicate]
  have hm : m.sum ≤ Fintype.card (Fin (2 * n)) ∧ ∀ k ∈ m, 2 ≤ k := by
    refine ⟨by simp [hs], fun k hk => ?_⟩
    exact le_of_eq ((Multiset.eq_replicate.mp (rfl : m = Multiset.replicate n 2)).2 k hk).symm
  have hf : Finset.univ.filter (IsRCyclePerm 2 (2 * n)) =
      ({σ | σ.cycleType = m} : Finset (Equiv.Perm (Fin (2 * n)))) := by
    ext σ
    simpa [m] using twoCyclePerm_iff_replicate σ
  rw [hf]
  have hc := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin (2 * n)) m
  have hfac : (∏ j ∈ m.toFinset, (m.count j).factorial) = n.factorial :=
    twoCyclePerm_multiplicityFactor n
  rw [ite_eq_left hm, hfac] at hc
  simpa only [Fintype.card_fin, hs, Nat.sub_self, Nat.factorial_zero, one_mul, hp] using hc

private theorem cycleQuotientCount_twoCyclePerm {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (h : IsRCyclePerm 2 (2 * n) σ) : cycleQuotientCount σ = n := by
  have ht := (twoCyclePerm_iff_replicate σ).mp h
  rw [cycleQuotientCount_eq, σ.card_fixedPoints, ht]
  simp [Multiset.sum_replicate, Nat.mul_comm]

/-- **Excedances and cycles of fixed-point-free involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $n \ge 0$. For a permutation $\sigma$ write $e(\sigma)$ for
the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points
included. Summing over the permutations $\sigma$ of $\{0, \dots, 2n-1\}$ all of whose cycles have
length exactly $2$,
$$\sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} = \frac{(2n)!}{2^n\, n!}\, q^n x^n.$$

The paper prints the right-hand side as a sum over $j = 0, \dots, n$ of a summand free of $j$,
which is $n + 1$ times too large (for $n = 1$ the only such involution, $(0\,1)$, has weight
$q x$); the single term is the reading forced by Corollary 41, $\exp(q x u^2/2)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 42 (`jis-2025-25.5.7-cor-42`). -/
public theorem fixedPointFreeInvolution_excedance_cycle_sum {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (n : ℕ) :
    ∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 (2 * n)),
        x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
      (((2 * n).factorial : ℚ) / (2 ^ n * n.factorial)) • (q ^ n * x ^ n) := by
  classical
  let F := Finset.univ.filter (IsRCyclePerm 2 (2 * n))
  have hc : (F.card : ℚ) = ((2 * n).factorial : ℚ) / (2 ^ n * n.factorial) := by
    apply (eq_div_iff (by positivity)).2
    exact_mod_cast twoCyclePerm_card_mul n
  calc
    ∑ σ ∈ F, x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
        ∑ _σ ∈ F, q ^ n * x ^ n := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have ht : IsRCyclePerm 2 (2 * n) σ := (Finset.mem_filter.mp hσ).2
      rw [excedanceCount_twoCyclePerm σ ht, cycleQuotientCount_twoCyclePerm σ ht, mul_comm]
    _ = (F.card : ℚ) • (q ^ n * x ^ n) := by
      simp [Algebra.smul_def]
    _ = _ := by rw [hc]

end MetaMathlibExt
