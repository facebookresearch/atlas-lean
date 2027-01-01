/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian

/-!
# Circular Eulerian numbers are shifted Eulerian numbers

The `0`-associated Stirling Eulerian numbers count all permutations by excedances.
Inserting a new smallest point into a permutation either fixes it or splices it into
a cycle; tracking excedances through this insertion gives matching recurrences for
circular and ordinary Eulerian numbers, hence the shift identity and its polynomial form.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5 (`jis-2025-25.5.7-thm-5`).
-/

namespace MetaMathlibExt

open Polynomial

private theorem isRAssociated_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm 0 n σ := by
  unfold IsRAssociatedCyclePerm
  refine ⟨fun _ _ => zero_lt_one, fun m hm => ?_⟩
  have hmem : m ∈ σ.cycleType := Multiset.mem_toFinset.mp hm
  have h2 := Equiv.Perm.two_le_of_mem_cycleType hmem
  omega

private theorem rAssociated_zero_eq_card (n m : ℕ) :
    rAssociatedStirlingEulerian 0 n m =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => excedanceCount n σ = m)).card := by
  unfold rAssociatedStirlingEulerian
  rw [Finset.filter_true_of_mem (fun σ _ => isRAssociated_zero n σ)]

private theorem excedanceCount_lt_of_pos (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    excedanceCount n σ < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [excedanceCount] using Finset.card_lt_card
    (Finset.filter_ssubset.mpr ⟨Fin.last k, Finset.mem_univ _, (Fin.le_last (σ _)).not_gt⟩)

private theorem cycleQuotientCount_pos_of_pos (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    0 < cycleQuotientCount σ := by
  rw [cycleQuotientCount]
  let _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ ⟨0, hn⟩⟩
  exact Nat.card_pos

private theorem circular_iff_cycleQuotientCount_eq_one (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hn : 0 < n) :
    (∀ i j : Fin n, σ.SameCycle i j) ↔ cycleQuotientCount σ = 1 := by
  rw [cycleQuotientCount, Nat.card_eq_one_iff_unique]
  constructor
  · intro hall
    refine ⟨?_, ⟨Quotient.mk _ ⟨0, hn⟩⟩⟩
    refine ⟨?_⟩
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    exact Quotient.sound (hall x y)
  · rintro ⟨hsub, -⟩ i j
    have h : (Quotient.mk _ i : Quotient (Equiv.Perm.SameCycle.setoid σ)) =
        Quotient.mk _ j := @Subsingleton.elim _ hsub _ _
    exact Quotient.exact h

private theorem circular_symm_succ (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n))
    (hn : 0 < n) :
    (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm (q.succ, e)).SameCycle i j) ↔
      (∀ i j : Fin n, e.SameCycle i j) := by
  rw [circular_iff_cycleQuotientCount_eq_one (n + 1) _ (by omega),
    circular_iff_cycleQuotientCount_eq_one n e hn, cycleQuotientCount_decomposeFin_succ]

private theorem not_circular_symm_zero (n : ℕ) (e : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ¬ (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm (0, e)).SameCycle i j) := by
  intro hall
  have h1 :=
    (circular_iff_cycleQuotientCount_eq_one (n + 1) _ (by omega)).mp hall
  rw [cycleQuotientCount_decomposeFin_zero] at h1
  have hpos := cycleQuotientCount_pos_of_pos n e hn
  omega

private theorem excedanceCount_symm_zero (n : ℕ) (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) = excedanceCount n e := by
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, lt_self_iff_false, ite_false, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Fin.succ_lt_succ_iff]

private theorem symm_succ_apply (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    Equiv.Perm.decomposeFin.symm (q.succ, e) x.succ =
      if e x = q then 0 else (e x).succ := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  by_cases h : e x = q
  · rw [ite_eq_left h]
    have hsucc : (e x).succ = q.succ := by rw [h]
    rw [hsucc, Equiv.swap_apply_right]
  · rw [ite_eq_right h]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective n).ne h)

private theorem excedanceCount_symm_succ (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) =
      excedanceCount n e + (if e.symm q < q then 0 else 1) := by
  -- Among the old points, splicing changes only the term at the predecessor of `q`.
  have h (x : Fin n) : (if x < e x then 1 else 0) =
      (if x.succ < if e x = q then 0 else (e x).succ then 1 else 0) +
        if x = e.symm q then if e.symm q < q then 1 else 0 else 0 := by
    by_cases hx : x = e.symm q
    · simp [hx]
    · simp [hx, mt (Equiv.eq_symm_apply e).mpr hx]
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    symm_succ_apply, Fin.succ_pos, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split <;> omega

-- Inserting a fixed point contributes the first term. At every other position,
-- the condition on the larger permutation reduces to the same test on the smaller one.
private theorem card_succ_fiber (n M : ℕ) (hM : 1 ≤ M)
    (P : Equiv.Perm (Fin n) → Prop) [decP : DecidablePred P]
    (Q : Equiv.Perm (Fin (n + 1)) → Prop) [decQ : DecidablePred Q]
    (hsucc : ∀ (q : Fin n) e, Q (Equiv.Perm.decomposeFin.symm (q.succ, e)) ↔ P e) :
    (Finset.univ.filter (fun σ => Q σ ∧ excedanceCount (n + 1) σ = M)).card =
      (Finset.univ.filter (fun e => Q (Equiv.Perm.decomposeFin.symm (0, e)) ∧
        excedanceCount n e = M)).card +
      ((n + 1 - M) * (Finset.univ.filter (fun e => P e ∧ excedanceCount n e = M - 1)).card +
        M * (Finset.univ.filter (fun e => P e ∧ excedanceCount n e = M)).card) := by
  rw [Finset.card_filter, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  simp only [excedanceCount_symm_zero, hsucc, Finset.card_filter]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  -- Reindex q by its predecessor i. Splicing after i leaves the count unchanged
  -- if i was an excedance and increases it by one otherwise.
  rw [← Equiv.sum_comp e]
  simp only [excedanceCount_symm_succ, Equiv.symm_apply_apply]
  let f := fun k : ℕ => if P e ∧ excedanceCount n e + k = M then (1 : ℕ) else 0
  change (∑ i, f (if i < e i then 0 else 1)) = _
  rw [Finset.sum_apply_ite, Finset.sum_const, Finset.sum_const, Finset.filter_not,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, add_comm]
  have hshift : excedanceCount n e + 1 = M ↔ excedanceCount n e = M - 1 := by omega
  rw [← excedanceCount]
  simp only [f, add_zero, hshift, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1 <;> split <;> omega

private theorem rAssociated_zero_succ (n M : ℕ) (hM1 : 1 ≤ M) :
    rAssociatedStirlingEulerian 0 (n + 1) M =
      (n + 1 - M) * rAssociatedStirlingEulerian 0 n (M - 1) +
      (M + 1) * rAssociatedStirlingEulerian 0 n M := by
  have h := card_succ_fiber n M hM1 (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [true_and] at h
  simp only [rAssociated_zero_eq_card]
  rw [h, add_mul, one_mul]
  ac_rfl

private theorem circularEulerian_eq_card (n m : ℕ) (hn : 0 < n) :
    circularEulerian n m = (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) =>
        (∀ i j : Fin n, σ.SameCycle i j) ∧ excedanceCount n σ = m)).card := by
  unfold circularEulerian
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h.1.2, h.2⟩
  · intro h
    exact ⟨⟨hn, h.1⟩, h.2⟩

private theorem circularEulerian_succ (n M : ℕ) (hn : 0 < n) (hM1 : 1 ≤ M) :
    circularEulerian (n + 1) M =
      (n + 1 - M) * circularEulerian n (M - 1) + M * circularEulerian n M := by
  rw [circularEulerian_eq_card (n + 1) M (by omega),
    circularEulerian_eq_card n (M - 1) hn, circularEulerian_eq_card n M hn]
  have h := card_succ_fiber n M hM1 (fun e => ∀ i j, e.SameCycle i j)
    (fun σ => ∀ i j, σ.SameCycle i j) (fun q e => circular_symm_succ n q e hn)
  simpa only [not_circular_symm_zero n _ hn, false_and, Finset.filter_false,
    Finset.card_empty, zero_add] using h

/-- A permutation `σ` of `Fin n` whose excedance count is `0` is the identity. -/
private theorem eq_one_of_excedanceCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : excedanceCount n σ = 0) : σ = 1 := by
  have hle : ∀ i ∈ Finset.univ, (σ i : ℕ) ≤ i := by
    simpa [excedanceCount, Finset.card_filter_eq_zero_iff] using h
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (Equiv.sum_comp σ fun i => (i : ℕ))
  exact Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i))

private theorem circularEulerian_zero_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    circularEulerian n 0 = 0 := by
  rw [circularEulerian_eq_card n 0 (by omega), Finset.card_filter_eq_zero_iff]
  rintro σ - ⟨hcirc, hexc⟩
  have h01 := hcirc ⟨0, by omega⟩ ⟨1, by omega⟩
  simp [eq_one_of_excedanceCount_eq_zero hexc] at h01

private theorem rAssociated_zero_zero (n : ℕ) : rAssociatedStirlingEulerian 0 n 0 = 1 := by
  rw [rAssociated_zero_eq_card, Finset.card_eq_one]
  exact ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [excedanceCount],
    fun σ hσ => eq_one_of_excedanceCount_eq_zero (Finset.mem_filter.mp hσ).2⟩⟩

private theorem circularEulerian_top (n : ℕ) : circularEulerian (n + 1) (n + 1) = 0 := by
  rw [circularEulerian_eq_card (n + 1) (n + 1) (by omega), Finset.card_filter_eq_zero_iff]
  exact fun σ _ h => (excedanceCount_lt_of_pos (n + 1) σ (by omega)).ne h.2

private theorem rAssociated_zero_top (n : ℕ) (hn : 0 < n) :
    rAssociatedStirlingEulerian 0 n n = 0 := by
  rw [rAssociated_zero_eq_card, Finset.card_filter_eq_zero_iff]
  exact fun σ _ => (excedanceCount_lt_of_pos n σ hn).ne

private theorem circular_eq_rAssociated (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) :
    circularEulerian n m = rAssociatedStirlingEulerian 0 (n - 1) (m - 1) := by
  induction n, hn using Nat.le_induction generalizing m with
  | base =>
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact (by decide : circularEulerian 2 1 = 1).trans (rAssociated_zero_zero 1).symm
    · exact (circularEulerian_top 1).trans (rAssociated_zero_top 1 one_pos).symm
  | succ n hn ih =>
    obtain rfl | hmn := hmn.eq_or_lt
    · exact (circularEulerian_top n).trans (rAssociated_zero_top n (by omega)).symm
    rw [circularEulerian_succ n m (by omega) hm1, ih m hm1 (by omega)]
    obtain rfl | hm2 := hm1.eq_or_lt
    · simp [circularEulerian_zero_of_two_le n hn, rAssociated_zero_zero]
    · have hA := rAssociated_zero_succ (n - 1) (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hm1] at hA
      rw [ih (m - 1) (by omega) (by omega), Nat.add_sub_cancel, hA,
        (by omega : n + 1 - m = n - (m - 1))]

private theorem poly_identity (n : ℕ) (hn : 2 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * X ^ m) =
      X * ∑ m ∈ Finset.range n,
        (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * X ^ m := by
  simp only [Finset.sum_range_succ']
  have hC0 : circularEulerian n 0 = 0 := circularEulerian_zero_of_two_le n hn
  rw [hC0]
  simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h1 : 1 ≤ k + 1 := by omega
  have h2 : k + 1 ≤ n := by
    have hkr := Finset.mem_range.mp hk
    omega
  have hpt := circular_eq_rAssociated n hn (k + 1) h1 h2
  rw [Nat.add_sub_cancel] at hpt
  rw [hpt, pow_succ']
  ring

/-- **Circular Eulerian numbers are shifted Eulerian numbers.** An excedance of a permutation
$\sigma$ of $n$ objects $1, \dots, n$ is an index $i$ with $\sigma(i) > i$. Let $C_{n,m}$ be the
number of circular permutations of $n$ objects (permutations with a single cycle through all
$n \ge 1$ points) with exactly $m$ excedances, and let $A_{n,m}$ be the number of permutations of
$n$ objects with exactly $m$ excedances (the $0$-associated Stirling Eulerian number, which
counts the permutations all of whose cycle lengths exceed $0$, that is, all permutations). Then
$C_{1,0} = 1$; for all $n \ge 2$ and $1 \le m \le n$ we have $C_{n,m} = A_{n-1,m-1}$; and for
every $n \ge 2$ the polynomial identity $C_n(x) = x\,A_{n-1}(x)$ holds in $\mathbb{Z}[x]$, where
$C_n(x) = \sum_{m=0}^{n} C_{n,m} x^m$ and $A_{n-1}(x) = \sum_{m=0}^{n-1} A_{n-1,m} x^m$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5 (`jis-2025-25.5.7-thm-5`). -/
public theorem circularEulerian_eq_eulerian :
    circularEulerian 1 0 = 1 ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n →
      circularEulerian n m = rAssociatedStirlingEulerian 0 (n - 1) (m - 1)) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * X ^ m) =
        X * ∑ m ∈ Finset.range n,
          (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * X ^ m := by
  refine ⟨?_, ?_, ?_⟩
  · exact circularEulerian_small.2.1
  · intro n m hn hm1 hmn
    exact circular_eq_rAssociated n hn m hm1 hmn
  · intro n hn
    exact poly_identity n hn

end MetaMathlibExt
