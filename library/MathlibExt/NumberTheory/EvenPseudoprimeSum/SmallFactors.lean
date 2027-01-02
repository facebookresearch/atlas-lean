/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Subsets
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.MiddleAudit
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Even pseudoprimes with only small odd factors

If `2m` is an even pseudoprime and every prime factor of `m` is below
1024, then `m` is a squarefree product of primes from the table.
The orders listed for these primes divide `2m - 1`. Thus the weighted
sublist estimate applies to every finite collection of such `m`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset MetaMathlibExt

variable {m p : ℕ}

/-- For an even pseudoprime `2m`, every prime factor of `m` is allowed
and its order of two divides `2m - 1`. This uses
`evenPseudoprime_mod_sixteen` and `evenPseudoprime_modEq_and_orderOf_odd`. -/
theorem factor_info (h : IsEvenPseudoprime (2 * m)) (hp : p ∈ m.primeFactors) :
    Allowed p ∧ orderOf (2 : ZMod p) ∣ 2 * m - 1 := by
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hn : p ≠ 2 := by
    intro e
    subst p
    have := evenPseudoprime_mod_sixteen h
    omega
  obtain ⟨he, ho, hr, _⟩ := evenPseudoprime_modEq_and_orderOf_odd h hpr hn
    (hd.trans (dvd_mul_left _ 2))
  have ha : Allowed p := ⟨hpr, hpr.two_le.lt_of_ne hn.symm, ho, hr⟩
  have h₁ : 1 ≡ p [MOD orderOf (2 : ZMod p)] := (Nat.modEq_iff_dvd' hpr.one_lt.le).mpr ha.dvd
  exact ⟨ha, (Nat.modEq_iff_dvd' (by have := h.two_lt; omega)).mp
    (h₁.trans (he.symm.of_dvd (dvd_mul_left _ _)))⟩

namespace Small

private theorem table_fits (h : IsEvenPseudoprime (2 * m))
    (hlt : ∀ p ∈ m.primeFactors, p < 1024) : Fits table 1 1 m := by
  have hm : 1 < m := by have := h.two_lt; omega
  have sf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hmem := Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_mul_right p p).trans hd, (show m ≠ 0 by omega)⟩
    have hsq : p ^ 2 ∣ 2 * m := (show p ^ 2 ∣ m by rwa [sq]).trans (dvd_mul_left _ _)
    have := (evenPseudoprime_wieferich_of_sq_dvd h hp hsq).2
    exact (hlt p hmem).not_ge (by omega)
  let r := table.filter fun q => decide (q.1 ∈ m.primeFactors)
  have hr : r.Sublist table := List.filter_sublist
  have he : (r.map Prod.fst).toFinset = m.primeFactors := by
    ext p
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hq).2
    intro hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (mem_primes (factor_info h hp).1 (hlt _ hp))
    exact ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hp⟩, rfl⟩
  refine ⟨hm, one_dvd _, r, hr, ?_, ?_⟩
  · have hp := Nat.prod_primeFactors_of_squarefree sf
    rw [← he, List.prod_toFinset _ (distinct.sublist (hr.map Prod.fst)), List.map_id'] at hp
    rw [one_mul]
    exact hp.symm
  intro q hq
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hq
  rw [(entry ha).2]
  exact (factor_info h (of_decide_eq_true hb)).2

/-- The total of `1/(2m)` over any finite collection of halves of
even pseudoprimes whose halves have all prime factors below 1024
is less than `27/100000`. -/
theorem reciprocal (s : Finset ℕ) (h : ∀ m ∈ s, IsEvenPseudoprime (2 * m))
    (hlt : ∀ m ∈ s, ∀ p ∈ m.primeFactors, p < 1024) :
    (∑ m ∈ s, 1 / (2 * (m : ℝ))) < 27 / 100000 := by
  have hl : ∀ q ∈ table, 1 < q.1 := fun _ hq => (entry hq).1.prime.one_lt
  have hw := weight_bound hl (by decide : 0 < 1) s
    (fun m hm => table_fits (h m hm) (hlt m hm)) 3
  have hn := weight_table
  have hden : 0 < denominator table := by omega
  have hd : (0 : ℝ) < denominator table := by exact_mod_cast hden
  have ht : (100000 : ℝ) * weight table 1 1 3 < 54 * denominator table := by exact_mod_cast hn
  rw [Nat.cast_one, one_mul] at hw
  have he : (∑ m ∈ s, 1 / (2 * (m : ℝ))) = (∑ m ∈ s, (1 : ℝ) / m) / 2 := by
    rw [sum_div]
    simp_rw [div_mul_eq_div_div_swap]
  rw [he, ← mul_lt_mul_iff_right₀ hd]
  linarith

end Small

end MathlibExt.NumberTheory.EvenPseudoprimeSum
