/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.SmoothNumberGaps.AvoidingPrime

/-!
# Adding one prime without introducing small coprime gaps

Both terms are odd. If the new prime divides one term, the other term
becomes the difference or its negative in the residue field. Its old
prime factors give a power representation, contradicting the test for
that difference.
-/

open Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

private theorem root_from_factors {F : Type} [Field F] {d n p x y : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpx : p ∣ x) (hxy : x.Coprime y) (hy : 0 < y)
    (hs : y.primeFactors ⊆ insert p S) (hd : d.Coprime y)
    (h : ∀ q ∈ S, d.Coprime q → ∃ b : F, b ^ n = (q : F)) :
    ∃ b : F, b ^ n = (y : F) := by
  have hr (q : y.primeFactors) : ∃ b : F, b ^ n = (q.val : F) := by
    have hq := Nat.dvd_of_mem_primeFactors q.property
    have hne : q.val ≠ p := by
      intro he
      rw [he] at hq
      exact hp.ne_one ((Nat.Coprime.of_dvd_left hpx hxy).eq_one_of_dvd hq)
    exact h _ ((mem_insert.mp (hs q.property)).resolve_left hne) (Nat.Coprime.of_dvd_right hq hd)
  choose b hb using hr
  refine ⟨∏ q : y.primeFactors, b q ^ y.factorization q.val, ?_⟩
  refine Eq.trans ?_ (congrArg (Nat.cast : ℕ → F)
    (Nat.prod_primeFactors_coe_pow_factorization hy.ne').symm)
  rw [← prod_pow, Nat.cast_prod]
  apply prod_congr rfl
  intro q _
  rw [pow_right_comm, hb, Nat.cast_pow]

/-- For any finite set of naturals `S` omitting two and any natural `B`,
one can choose a prime `p > B + 2` so that every pair of coprime positive
integers `x < y ≤ x + B` supported on `insert p S` is already supported on `S`. -/
public theorem extend_support (S : Finset ℕ) (hS : 2 ∉ S) (B : ℕ) :
    ∃ p > B + 2, p.Prime ∧ ∀ x y : ℕ, 0 < x → x < y → y ≤ x + B → x.Coprime y →
      x.primeFactors ⊆ insert p S → y.primeFactors ⊆ insert p S →
      x.primeFactors ⊆ S ∧ y.primeFactors ⊆ S := by
  let I := Icc 2 B
  have hd (i : I) : 1 < i.val := (mem_Icc.mp i.property).1
  obtain ⟨p, hB, hp, F, _, hpF, h⟩ := avoiding_prime (fun i : I => i.val) hd S (B + 2)
  refine ⟨p, hB, hp, fun x y hx hxy hh hc hs ht => ?_⟩
  have hy := hx.trans hxy
  have hodd (a : ℕ) (ha : 0 < a) (hu : a.primeFactors ⊆ insert p S) : ¬2 ∣ a := by
    intro h2
    have h := hu (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, ha.ne'⟩)
    exact hS ((mem_insert.mp h).resolve_left (by omega))
  have hgap : y - x ∈ I := mem_Icc.mpr (by
    have := hodd x hx hs
    have := hodd y hy ht
    omega)
  obtain ⟨n, hn, hbad, hgood⟩ := h ⟨y - x, hgap⟩
  have hz (a : ℕ) (ha : p ∣ a) : (a : F) = 0 := by
    have hd : (p : F) ∣ a := Nat.cast_dvd_cast ha
    rwa [hpF, zero_dvd_iff] at hd
  constructor
  · intro q hq
    rcases mem_insert.mp (hs hq) with rfl | hq'
    · have hpx := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨b, hb⟩ := root_from_factors hp hpx hc hy ht
        ((Nat.coprime_self_sub_left hxy.le).mpr hc) hgood
      apply (hbad b _).elim
      change b ^ n = ((y - x : ℕ) : F)
      rw [hb, Nat.cast_sub hxy.le, hz _ hpx, sub_zero]
    · exact hq'
  · intro q hq
    rcases mem_insert.mp (ht hq) with rfl | hq'
    · have hpy := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨b, hb⟩ := root_from_factors hp hpy hc.symm hx hs
        ((Nat.coprime_sub_self_left hxy.le).mpr hc.symm) hgood
      apply (hbad (-b) _).elim
      change (-b) ^ n = ((y - x : ℕ) : F)
      rw [hn.neg_pow, hb, Nat.cast_sub hxy.le, hz _ hpy, zero_sub]
    · exact hq'

end MathlibExt.NumberTheory.SmoothNumberGaps
