/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.RoughCounts
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Proper factorizations of rough integers

For positive `n`, the von Mangoldt weight on the first factor gives total mass
`log n - Λ n` on the proper factorizations of `n`. If `n` has no prime factor up
to a given cutoff, the same holds for each factor.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset ArithmeticFunction

variable {n : ℕ} {x : ℕ × ℕ} {s t : Finset ℕ} {z T : ℝ}

/-- Ordered factorizations of `n` into two natural numbers greater than one. -/
def proper (n : ℕ) := (n.divisorsAntidiagonal.erase (n, 1)).erase (1, n)

private theorem mem_proper : x ∈ proper n ↔ x.1 * x.2 = n ∧ 1 < x.1 ∧ 1 < x.2 := by
  rcases x with ⟨a, b⟩
  simp only [proper, mem_erase, Nat.mem_divisorsAntidiagonal, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, h', rfl, hn⟩
    have ha : a ≠ 0 := fun ha => hn (by rw [ha, zero_mul])
    have hb : b ≠ 0 := fun hb => hn (by rw [hb, mul_zero])
    have ha' : a ≠ 1 := fun e => h ⟨e, by rw [e, one_mul]⟩
    have hb' : b ≠ 1 := fun e => h' ⟨by rw [e, mul_one], e⟩
    omega
  · rintro ⟨rfl, ha, hb⟩
    exact ⟨fun he => ha.ne' he.1, fun he => hb.ne' he.2, rfl, by positivity⟩

private theorem proper_sum (hn : 0 < n) :
    ∑ x ∈ proper n, Λ x.1 = Real.log n - Λ n := by
  have he : (n, 1) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, hn.ne'⟩
  have h : ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 = Real.log n :=
    (Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)).trans vonMangoldt_sum
  rw [proper, sum_subset (erase_subset (1, n) _) (by
    intro x hx hn
    have he : x = (1, n) := Classical.byContradiction fun h => hn (mem_erase.mpr ⟨h, hx⟩)
    simp [he]), sum_erase_eq_sub he, h]

/-- All ordered proper factorizations of the elements of `s`. -/
def factors (s : Finset ℕ) := s.biUnion proper

/-- A pair belongs to `factors s` exactly when both entries exceed one and their product lies in
`s`. -/
theorem mem_factors : x ∈ factors s ↔ x.1 * x.2 ∈ s ∧ 1 < x.1 ∧ 1 < x.2 := by
  simp [factors, mem_biUnion, mem_proper]

private theorem sum_factors {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ × ℕ → M) :
    ∑ x ∈ factors s, f x = ∑ n ∈ s, ∑ x ∈ proper n, f x := by
  refine sum_biUnion ?_
  intro i _ j _ h
  exact disjoint_left.mpr fun x hi hj =>
    h ((mem_proper.mp hi).1.symm.trans (mem_proper.mp hj).1)

/-- Ordered proper factorizations of the integers in `sifted z ⌊T⌋₊`. -/
def pairs (z T : ℝ) := factors (sifted z ⌊T⌋₊)

/-- For `T ≥ 0`, membership in `pairs z T` means both factors exceed one, both are rough at
`⌊exp z⌋₊`, and their product is at most `T`. -/
theorem mem_pairs (hT : 0 ≤ T) :
    x ∈ pairs z T ↔ (x.1 : ℝ) * x.2 ≤ T ∧ x.1.IsRough ⌊Real.exp z⌋₊ ∧ x.2.IsRough ⌊Real.exp z⌋₊ ∧
      1 < x.1 ∧ 1 < x.2 := by
  rw [pairs, mem_factors, mem_sifted, Nat.le_floor_iff hT, Nat.cast_mul, Nat.isRough_mul]
  exact ⟨fun h => ⟨h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩,
    fun h => ⟨⟨⟨Nat.mul_pos (by have := h.2.2.2.1; omega)
      (by have := h.2.2.2.2; omega), h.1⟩, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

/-- The von Mangoldt weight of the first factor times the complex value of `f` at the product. -/
def pairWeight (f : ℕ → ℂ) (x : ℕ × ℕ) := (Λ x.1 : ℂ) * f (x.1 * x.2)

/-- Summing `pairWeight f` over `pairs z T` gives the difference between the logarithm-weighted
and von Mangoldt-weighted sums of `f` on `sifted z ⌊T⌋₊`. -/
theorem sum_pairs (z T : ℝ) (f : ℕ → ℂ) :
    (∑ x ∈ pairs z T, pairWeight f x) =
      (∑ n ∈ sifted z ⌊T⌋₊, (Real.log n : ℂ) * f n) -
        ∑ n ∈ sifted z ⌊T⌋₊, (Λ n : ℂ) * f n := by
  rw [pairs, sum_factors, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← sub_mul, ← Complex.ofReal_sub, ← proper_sum (mem_sifted.mp hn).1.1,
    Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun x hx => by rw [pairWeight, (mem_proper.mp hx).1]

/-- Suppose all elements of `s` are positive with logarithm at most `L`, and `‖f n‖ ≤ 1` for all
`n`. The norm of the sum of `pairWeight f` over any subset of `factors s` is at most
`s.card * L`. -/
theorem factor_mass {u : Finset (ℕ × ℕ)} {f : ℕ → ℂ} {L : ℝ}
    (hs : ∀ n ∈ s, 0 < n ∧ Real.log n ≤ L)
    (hu : u ⊆ factors s) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ x ∈ u, pairWeight f x‖ ≤ s.card * L := by
  calc
    _ ≤ ∑ x ∈ u, Λ x.1 := by
      refine norm_sum_le_of_le _ fun x _ => ?_
      rw [pairWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (hf _)
    _ ≤ ∑ x ∈ factors s, Λ x.1 :=
      sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [sum_factors, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n hn => ?_
      rw [proper_sum (hs n hn).1]
      exact (sub_le_self _ vonMangoldt_nonneg).trans (hs n hn).2

end MetaMathlibExt.SemigroupPrimes
