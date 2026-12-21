/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FixedVariableReedMullerRate
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

/-!
# Finite parameters and a growing-alphabet family

Quadratic bivariate polynomials over the five-element field give six independent monomials,
not the nine from bounding each exponent separately. At target distance one half, flooring
the degree gives relative distance three fifths at this alphabet size.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace FixedVariableReedMullerRateTest

open Cslib.CodingTheory Cslib.CodingTheory.FixedVariableReedMullerRate Module Filter Topology

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **The bivariate quadratic code over five letters.**
On the full grid over the field of five elements, the total-degree-two evaluation code has
length $25$, dimension $6$, and minimum distance $15$. Its rate is $6/25$, while its relative
minimum distance is $3/5$ rather than the unrounded design target $1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.5, Exercise 9.5, p. 185; the exercise asks for a tradeoff across alphabet sizes. Here
full-grid bivariate quadratics over five elements have parameters [25,6,15], so the actual
relative distance is 3/5 when the design target is 1/2. -/
theorem bivariate_five :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let C := ReedMuller.code (ZMod 5) (Fin 2) 2
    Fintype.card (Fin 2 → ZMod 5) = 25 ∧ finrank (ZMod 5) C = 6 ∧ C.minDist = 15 ∧
      (C.minDist.toNat : ℝ) / 25 = 3 / 5 := by
  intro C
  obtain ⟨hlen, hdim, hdist, _⟩ := parameters (F := ZMod 5) 2 2 (by decide) (by decide)
  rw [ZMod.card] at hlen hdist
  refine ⟨hlen, hdim, hdist, ?_⟩
  change ((ReedMuller.code (ZMod 5) (Fin 2) 2).minDist.toNat : ℝ) / 25 = _
  rw [hdist]; norm_num

-- One nonvacuous sequence: alphabets of order 2^(j+1), two variables, half-distance design.
private abbrev K (j : ℕ) := GaloisField 2 (j + 1)
private noncomputable instance (j : ℕ) : Fintype (K j) := Fintype.ofFinite _
private noncomputable instance (j : ℕ) : DecidableEq (K j) := Classical.decEq _

example : let q := fun j ↦ Fintype.card (K j)
    let C := fun j ↦ ReedMuller.code (K j) (Fin 2) ⌊(1 / 2 : ℝ) * q j⌋₊
    Tendsto (fun j ↦ (finrank (K j) (C j) : ℝ) / (q j) ^ 2) atTop (𝓝 (1 / 8)) ∧
      Tendsto (fun j ↦ ((C j).minDist.toNat : ℝ) / (q j) ^ 2) atTop (𝓝 (1 / 2)) := by
  have hg : Tendsto (fun j ↦ Fintype.card (K j)) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro j
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (j + 1) (by omega)]
    exact (Nat.lt_pow_self (by decide : 1 < 2) (n := j + 1)).le.trans' (by simp)
  have h := code_limits K hg 2 (by decide) (δ := 1 / 2) (by constructor <;> norm_num)
  dsimp only at h ⊢
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  simpa only [show (1 / 2 : ℝ) ^ 2 / (Nat.factorial 2 : ℝ) = 1 / 8 by norm_num] using h

end FixedVariableReedMullerRateTest
