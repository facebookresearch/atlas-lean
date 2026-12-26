/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Excedance and cycle weights of involutions

This module proves the even and odd weighted enumeration formulas by grouping
involutions according to their number of two-cycles.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`).
-/

namespace MetaMathlibExt

private theorem involution_cycleType {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h : IsRMinusAssociatedCyclePerm 2 m σ) :
    σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨rfl, fun j hj => ?_⟩
  have hl := Equiv.Perm.two_le_of_mem_cycleType hj
  have hu := h.2 j (Multiset.mem_toFinset.mpr hj)
  omega

private theorem involution_weights {m t : ℕ} (σ : Equiv.Perm (Fin m))
    (ht : σ.cycleType = Multiset.replicate t 2) :
    excedanceCount m σ = t ∧ cycleQuotientCount σ = m - t ∧ 2 * t ≤ m := by
  classical
  have hs : σ.supportFinset.card = 2 * t := by
    rw [← σ.sum_cycleType, ht]
    simp [Multiset.sum_replicate, Nat.mul_comm]
  have hb : 2 * t ≤ m := by
    simpa [hs] using σ.supportFinset.card_le_univ
  have hlen : ∀ j ∈ σ.cycleType, j = 2 := (Multiset.eq_replicate.mp ht).2
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr hlen
  have hinv (i : Fin m) : σ (σ i) = i := by
    simpa [pow_two] using congrArg (fun τ : Equiv.Perm (Fin m) => τ i) hpow
  let f (i : Fin m) : ℕ := if i < σ i then 1 else 0
  have hpair (i : Fin m) : f i + f (σ i) = if i ∈ σ.supportFinset then 1 else 0 := by
    dsimp only [f]
    rw [hinv]
    by_cases hi : σ i = i
    · simp [hi]
    · rcases lt_or_gt_of_ne (Ne.symm hi) with hlt | hgt
      · simp [Equiv.Perm.mem_supportFinset_iff, hi, hlt, not_lt_of_gt hlt]
      · simp [Equiv.Perm.mem_supportFinset_iff, hi, hgt, not_lt_of_gt hgt]
  have hdouble : (∑ i, f i) + (∑ i, f (σ i)) = 2 * t := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair]
    rw [Finset.sum_boole]
    have hf : Finset.univ.filter (fun i => i ∈ σ.supportFinset) = σ.supportFinset := by
      ext i
      simp
    rw [hf]
    exact hs
  rw [Equiv.sum_comp σ f] at hdouble
  refine ⟨?_, ?_, hb⟩
  · rw [excedanceCount_eq_sum]
    change (∑ i, f i) = t
    omega
  · rw [cycleQuotientCount_eq, σ.card_fixedPoints, ht]
    simp only [Multiset.card_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, Fintype.card_fin]
    omega

private theorem involution_fiber_card (m t : ℕ) (h : 2 * t ≤ m) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      σ.cycleType = Multiset.replicate t 2)).card : ℚ) =
        (m.factorial : ℚ) / (2 ^ t * (m - 2 * t).factorial * t.factorial) := by
  classical
  have hm : (Multiset.replicate t (2 : ℕ)).sum ≤ Fintype.card (Fin m) ∧
      ∀ j ∈ Multiset.replicate t (2 : ℕ), 2 ≤ j := by
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [Multiset.sum_replicate, Nat.mul_comm] using h
    · exact le_of_eq ((Multiset.eq_replicate.mp
        (rfl : Multiset.replicate t (2 : ℕ) = _)).2 j hj).symm
  have hfac : (∏ j ∈ (Multiset.replicate t (2 : ℕ)).toFinset,
      ((Multiset.replicate t (2 : ℕ)).count j).factorial) = t.factorial := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [Multiset.toFinset_replicate, ite_eq_right ht]
      simp
  have hc := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin m)
    (Multiset.replicate t 2)
  rw [ite_eq_left hm, hfac] at hc
  apply (eq_div_iff (by positivity)).mpr
  have hc' : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      σ.cycleType = Multiset.replicate t 2)).card *
      (2 ^ t * (m - 2 * t).factorial * t.factorial) = m.factorial := by
    simpa [Multiset.sum_replicate, Multiset.prod_replicate, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using hc
  exact_mod_cast hc'

private theorem involution_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (m n : ℕ) (hlo : 2 * n ≤ m) (hhi : m ≤ 2 * n + 1) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 m),
      x ^ excedanceCount m σ * q ^ cycleQuotientCount σ) =
    ∑ k ∈ Finset.range (n + 1),
      ((m.factorial : ℚ) /
        (2 ^ (n - k) * (m - 2 * (n - k)).factorial * (n - k).factorial)) •
          (q ^ (m - (n - k)) * x ^ (n - k)) := by
  classical
  let F := Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 m)
  have hmap : ∀ σ ∈ F, n - σ.cycleType.card ∈ Finset.range (n + 1) := by
    intro σ _
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hf : F.filter (fun σ => n - σ.cycleType.card = k) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        σ.cycleType = Multiset.replicate (n - k) 2) := by
    ext σ
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hkσ⟩
      have ht := involution_cycleType σ hp
      have hb := (involution_weights σ ht).2.2
      have hc : σ.cycleType.card = n - k := by omega
      simpa only [hc] using ht
    · intro ht
      have hc : σ.cycleType.card = n - k := by
        rw [ht, Multiset.card_replicate]
      refine ⟨⟨fun _ _ => by decide, fun j hj => ?_⟩, by omega⟩
      exact le_of_eq ((Multiset.eq_replicate.mp ht).2 j
        (Multiset.mem_toFinset.mp hj))
  rw [hf]
  let G := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
    σ.cycleType = Multiset.replicate (n - k) 2)
  have hc : (G.card : ℚ) = (m.factorial : ℚ) /
      (2 ^ (n - k) * (m - 2 * (n - k)).factorial * (n - k).factorial) :=
    involution_fiber_card m (n - k) (by omega)
  calc
    (∑ σ ∈ G, x ^ excedanceCount m σ * q ^ cycleQuotientCount σ) =
        ∑ _σ ∈ G, q ^ (m - (n - k)) * x ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have hw := involution_weights σ (Finset.mem_filter.mp hσ).2
      rw [hw.1, hw.2.1, mul_comm]
    _ = (G.card : ℚ) • (q ^ (m - (n - k)) * x ^ (n - k)) := by
      simp [Algebra.smul_def]
    _ = _ := by rw [hc]

/-- **Excedances and cycles of involutions.** Let $R$ be a commutative $\mathbb{Q}$-algebra,
$x, q \in R$ and $n \ge 0$. For a permutation $\sigma$ write $e(\sigma)$ for the number of $i$ with
$\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included. For each $m$ let
$W(m) = \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, summed over the involutions $\sigma$ of
$\{0, \dots, m-1\}$ (permutations all of whose cycles have length at most $2$). Then
$$W(2n) = \sum_{k=0}^{n} \frac{(2n)!}{2^{n-k} (2k)! (n-k)!} q^{n+k} x^{n-k}$$
and
$$W(2n+1) = \sum_{k=0}^{n} \frac{(2n+1)!}{2^{n-k} (2k+1)! (n-k)!} q^{n+k+1} x^{n-k}.$$

The paper prints the summation index as $j$ while the summands use $k$; the sums are read over
$k$, as forced by Corollary 39: an involution of $2n$ (resp. $2n+1$) points with $n - k$
two-cycles has $2k$ (resp. $2k+1$) fixed points.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`). -/
public theorem involution_excedance_cycle_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n)),
        x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n).factorial : ℚ) / (2 ^ (n - k) * (2 * k).factorial * (n - k).factorial)) •
          (q ^ (n + k) * x ^ (n - k))) ∧
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n + 1)),
        x ^ excedanceCount (2 * n + 1) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n + 1).factorial : ℚ) /
            (2 ^ (n - k) * (2 * k + 1).factorial * (n - k).factorial)) •
          (q ^ (n + k + 1) * x ^ (n - k))
    := by
  constructor
  · rw [involution_sum x q (2 * n) n (by omega) (by omega)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    have hf : 2 * n - 2 * (n - k) = 2 * k := by omega
    have hc : 2 * n - (n - k) = n + k := by omega
    rw [hf, hc]
  · rw [involution_sum x q (2 * n + 1) n (by omega) (by omega)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    have hf : 2 * n + 1 - 2 * (n - k) = 2 * k + 1 := by omega
    have hc : 2 * n + 1 - (n - k) = n + k + 1 := by omega
    rw [hf, hc]


end MetaMathlibExt
