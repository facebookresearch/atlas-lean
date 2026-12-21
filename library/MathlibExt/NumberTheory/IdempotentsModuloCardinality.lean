/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# The number of idempotents modulo a positive integer

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 3](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset3sol/),
  MIT OpenCourseWare, Spring 2012, problem 3, p. 1.
-/

namespace ZMod

private abbrev Idem (n : ℕ) := {x : ZMod n // x ^ 2 = x}

private theorem prime_power_count (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    Nat.card (Idem (p ^ k)) = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero k := ⟨hk⟩
  let R := ZMod (p ^ k)
  let : Nontrivial R := nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt hk).ne'
  have only (x : R) (hx : x ^ 2 = x) : x = 0 ∨ x = 1 := by
    have hh : x * (1 - x) = 0 := by linear_combination -hx
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with H | H
    · right; have e : 1 - x = 0 := H.mul_right_inj.mp (by simpa using hh : x * (1 - x) = x * 0)
      exact (sub_eq_zero.mp e).symm
    · left; exact H.mul_left_inj.mp (by simpa using hh : x * (1 - x) = 0 * (1 - x))
  let t : Finset R := {0, 1}
  have E : Idem (p ^ k) ≃ ↥t := Equiv.subtypeEquivRight fun x ↦ by
    change x ^ 2 = x ↔ x ∈ ({0, 1} : Finset R)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨only x, by rintro (rfl | rfl) <;> simp⟩
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_pair zero_ne_one

private theorem count_mul {a b : ℕ} (h : a.Coprime b) :
    Nat.card (Idem (a * b)) = Nat.card (Idem a) * Nat.card (Idem b) := by
  let e := ZMod.chineseRemainder h
  let E : Idem (a * b) ≃ {v : ZMod a × ZMod b // v.1 ^ 2 = v.1 ∧ v.2 ^ 2 = v.2} :=
    e.toEquiv.subtypeEquiv fun x ↦ by
      rw [← e.injective.eq_iff, map_pow]; exact Prod.ext_iff
  rw [← Nat.card_prod]
  exact Nat.card_congr (E.trans (Equiv.subtypeProdEquivProd
    (p := fun x : ZMod a ↦ x ^ 2 = x) (q := fun x : ZMod b ↦ x ^ 2 = x)))

/-- **Count of idempotent residues.** For a positive modulus $m$, the number of residue classes
$x$ satisfying $x^2=x$ is $2^{\omega(m)}$, where $\omega(m)$ counts the distinct prime divisors
of $m$. This includes the single residue modulo $1$.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 3](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset3sol/),
MIT OCW, Spring 2012, problem 3, p. 1. -/
public theorem card_idempotent_residues (m : ℕ) (hm : 0 < m) :
    Nat.card {x : ZMod m // x ^ 2 = x} = 2 ^ m.primeFactors.card := by
  change Nat.card (Idem m) = _
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have h : Nat.card (Idem 1) = 1 := by
      let : Unique (Idem 1) := uniqueOfSubsingleton ⟨0, by simp⟩
      exact Nat.card_unique
    simpa using h
  | prime_pow p k hp hk =>
    simp [prime_power_count p k hp hk.ne', Nat.primeFactors_prime_pow hk.ne' hp]
  | coprime a b ha hb hc ih₁ ih₂ =>
    rw [count_mul hc, ih₁ (by omega), ih₂ (by omega), Nat.primeFactors_mul (by omega) (by omega),
      Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]

end ZMod
