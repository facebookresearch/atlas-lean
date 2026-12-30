/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.WeightValues
public import MathlibExt.NumberTheory.Kloosterman.OrbitDivisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A quadratic recurrence over the finite field extensions

Fix an injective complex additive character of a prime field and two nonzero
coefficients in that field. For each `j ≥ 0`, sum the orbit polynomial weights
over an extension of degree `j + 1`. Counting monic multiples in both orders
gives a convolution in which only the coefficients in degrees zero through two
of the inverse phase L-function can contribute.
-/

namespace MetaMathlibExt.Kloosterman

open Polynomial Finset Module

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

private theorem quadratic_recurrence (S A : ℕ → ℂ) (c r : ℂ) (h₀ : A 0 = 1)
    (h₁ : A 1 = c) (h₂ : A 2 = r) (hz : ∀ n, 3 ≤ n → A n = 0)
    (h : ∀ n, ∑ j ∈ range n, S j * A (n - (j + 1)) = n * A n) :
    S 0 = c ∧ S 1 = 2 * r - c ^ 2 ∧ ∀ j, S (j + 2) + c * S (j + 1) + r * S j = 0 := by
  have hzero : S 0 = c := by simpa [h₀, h₁] using h 1
  refine ⟨hzero, ?_, ?_⟩
  · have htwo := h 2
    norm_num [sum_range_succ, hzero, h₀, h₁, h₂] at htwo
    linear_combination htwo
  · intro j
    have htail : ∑ i ∈ range j, S i * A (j + 3 - (i + 1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [hz _ (by have := mem_range.mp hi; omega), mul_zero]
    have hthree := h (j + 3)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, htail, hz (j + 3) (by omega),
      show j + 3 - (j + 1) = 2 by omega, show j + 3 - (j + 1 + 1) = 1 by omega,
      show j + 3 - (j + 2 + 1) = 0 by omega, h₀, h₁, h₂] at hthree
    linear_combination hthree

variable (L : ℕ → Type*) [∀ j, Field (L j)] [∀ j, Fintype (L j)] [∀ j, Algebra (ZMod p) (L j)]

private theorem sum_orbit_weight (hL : ∀ j, finrank (ZMod p) (L j) = j + 1)
    (s : ℕ → Finset (ZMod p)[X]) (hs : ∀ n f, f ∈ s n ↔ f.Monic ∧ f.natDegree = n) (n : ℕ) :
    ∑ j ∈ range n, (∑ x : L j, weight ψ a b (orbitPoly (ZMod p) x)) *
      (∑ f ∈ s (n - (j + 1)), weight ψ a b f) = n * ∑ f ∈ s n, weight ψ a b f := by
  classical
  have hstep (j : ℕ) (hj : j ∈ range n) :
      (∑ x : L j, weight ψ a b (orbitPoly (ZMod p) x)) *
        (∑ f ∈ s (n - (j + 1)), weight ψ a b f) =
      ∑ f ∈ s n, (#{x : L j | orbitPoly (ZMod p) x ∣ f} : ℂ) * weight ψ a b f := by
    rw [sum_mul]
    trans ∑ x : L j, ∑ f ∈ s n, if orbitPoly (ZMod p) x ∣ f then weight ψ a b f else 0
    · refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, ← sum_filter]
      let P := orbitPoly (ZMod p) x
      have hP : P.Monic := orbitPoly_monic _
      have hd : P.natDegree = j + 1 := (orbitPoly_degree x).trans (hL j)
      refine sum_bij (fun g _ ↦ P * g) ?_ (fun _ _ _ _ ↦ mul_left_cancel₀ hP.ne_zero) ?_ ?_
      · intro g hg
        obtain ⟨hm, he⟩ := (hs _ _).mp hg
        refine mem_filter.mpr ⟨(hs _ _).mpr ⟨hP.mul hm, ?_⟩, dvd_mul_right _ _⟩
        rw [hP.natDegree_mul hm, hd, he, Nat.add_sub_of_le (mem_range.mp hj)]
      · intro f hf
        obtain ⟨hf', g, rfl⟩ := mem_filter.mp hf
        obtain ⟨hm, he⟩ := (hs _ _).mp hf'
        have hg := hP.of_mul_monic_left hm
        rw [hP.natDegree_mul hg, hd] at he
        exact ⟨g, (hs _ _).mpr ⟨hg, by omega⟩, rfl⟩
      · intro g hg
        exact (weight_mul ψ a b hP ((hs _ _).mp hg).1).symm
    · rw [sum_comm]
      refine sum_congr rfl fun f _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hstep, sum_comm, mul_sum]
  refine sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hm, hd⟩ := (hs _ _).mp hf
  have hcount := (count_orbitPoly_dvd L hL n hm hd.le).trans hd
  rw [← sum_mul, ← Nat.cast_sum]
  exact congrArg (fun k : ℕ ↦ (k : ℂ) * weight ψ a b f) hcount

/-- Let `p` be prime, `ψ` an injective complex additive character of `ZMod p`, and
`a` and `b` nonzero. If `L j` has degree `j+1` and `S j` sums the inverse phase
weight of `orbitPoly` over `L j`, then the first two terms are `K` and `2p-K²`
with `K = complete ψ a b`. Thereafter `S (j+2) + K S (j+1) + p S j = 0`. -/
public theorem weight_recurrence (hψ : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hL : ∀ j, finrank (ZMod p) (L j) = j + 1)
    (S : ℕ → ℂ) (hS : ∀ j, S j = ∑ x : L j, weight ψ a b (orbitPoly (ZMod p) x)) :
    S 0 = complete ψ a b ∧ S 1 = 2 * p - (complete ψ a b) ^ 2 ∧
      ∀ j, S (j + 2) + complete ψ a b * S (j + 1) + p * S j = 0 := by
  let e (n : ℕ) : {P : (ZMod p)[X] // P.Monic ∧ P.natDegree = n} ≃ (Fin n → ZMod p) :=
    (monicEquivDegreeLT _).trans (degreeLTEquiv _ _).toEquiv
  let s (n : ℕ) := univ.map ((e n).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have hs (n : ℕ) (f : (ZMod p)[X]) : f ∈ s n ↔ f.Monic ∧ f.natDegree = n := by
    constructor
    · intro h
      obtain ⟨x, _, rfl⟩ := mem_map.mp h
      exact ((e n).symm x).property
    · intro h
      exact mem_map.mpr ⟨e n ⟨f, h⟩, mem_univ _, congrArg Subtype.val ((e n).symm_apply_apply _)⟩
  have hc (n : ℕ) := weight_values ψ a b hψ ha hb n _ (hs n)
  apply quadratic_recurrence S (fun n ↦ ∑ f ∈ s n, weight ψ a b f) _ _
    (hc 0) (hc 1) (hc 2)
  · intro n hn
    simpa [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega] using hc n
  · intro n
    simp_rw [hS]
    exact sum_orbit_weight ψ a b L hL s hs n

end MetaMathlibExt.Kloosterman
