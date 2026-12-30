/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SecantConjecture
import MathlibExt.AlgebraicGeometry.SecantConjecture.CalogeroMoser
import MathlibExt.AlgebraicGeometry.SecantConjecture.GeneralizedVandermonde
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the divisor form of the secant conjecture

The definitions are evaluated on small examples, and the theorem is applied to the smallest case
`m = p = 2`, once with four blocks in bounded intervals and once with a block in an arc through
infinity. Two of the auxiliary definitions are checked on small matrices and permutations.
-/

namespace MathlibExtTest.AlgebraicGeometry.SecantConjecture

open MathlibExt.AlgebraicGeometry.SecantConjectureDivisorFormAMR17Problem0002Wanted

example : momentCurve 3 2 = ![1, 2, 4] := by
  ext i
  fin_cases i <;> norm_num [momentCurve]

example (N : ℕ) : IsRealSubspace (⊤ : Submodule ℂ (Fin N → ℂ)) := fun _ _ => trivial

example (N : ℕ) : IsRealSubspace (⊥ : Submodule ℂ (Fin N → ℂ)) := by
  intro v hv
  rw [Submodule.mem_bot] at hv
  subst hv
  simp only [Pi.zero_apply, star_zero]
  exact Submodule.zero_mem _

-- A complex line which is not real.
example : ¬ IsRealSubspace (Submodule.span ℂ {![1, Complex.I]}) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h _ (Submodule.mem_span_singleton_self _))
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : c * Complex.I = -Complex.I := by simpa using congrFun hc 1
  rw [h0, one_mul] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

-- The case `m = p = 2`, with the blocks `{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}`.
example (Y : Submodule ℂ (Fin 4 → ℂ)) (hY : Module.finrank ℂ Y = 2)
    (h : ∀ j : Fin 4, Y ⊓ Submodule.span ℂ
      (Set.range fun k : Fin 2 => momentCurve 4 (2 * (j : ℝ) + (k : ℝ))) ≠ ⊥) :
    IsRealSubspace Y := by
  refine secantConjecture_holds 2 2 le_rfl le_rfl (fun j k => 2 * (j : ℝ) + (k : ℝ))
    (fun j k k' hk => ?_) ⟨fun j => Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 1),
      fun j => Or.inl Set.ordConnected_Icc, fun i j hij => ?_, fun j k => ?_⟩ Y hY h
  · have : (k : ℝ) = (k' : ℝ) := by simpa using hk
    exact Fin.ext (by exact_mod_cast this)
  · refine Set.disjoint_left.mpr fun t ht ht' => hij (Fin.ext ?_)
    have h1 : (2 * (i : ℕ) : ℝ) ≤ 2 * (j : ℕ) + 1 := ht.1.trans ht'.2
    have h2 : (2 * (j : ℕ) : ℝ) ≤ 2 * (i : ℕ) + 1 := ht'.1.trans ht.2
    have h3 : 2 * (i : ℕ) ≤ 2 * (j : ℕ) + 1 := by exact_mod_cast h1
    have h4 : 2 * (j : ℕ) ≤ 2 * (i : ℕ) + 1 := by exact_mod_cast h2
    omega
  · have hk : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    exact ⟨by simp, by linarith⟩

-- The case `m = p = 2`, with the block `{0, 7}` in an arc through infinity and the other blocks
-- `{1, 2}`, `{3, 4}`, `{5, 6}` in the bounded intervals between its two points.
example (Y : Submodule ℂ (Fin 4 → ℂ)) (hY : Module.finrank ℂ Y = 2)
    (h : ∀ j : Fin 4, Y ⊓ Submodule.span ℂ (Set.range fun k : Fin 2 =>
      momentCurve 4 ((![![0, 7], ![1, 2], ![3, 4], ![5, 6]] : Fin 4 → Fin 2 → ℝ) j k)) ≠ ⊥) :
    IsRealSubspace Y := by
  refine secantConjecture_holds 2 2 le_rfl le_rfl ![![0, 7], ![1, 2], ![3, 4], ![5, 6]]
    (fun j k k' hk => ?_) ⟨![Set.Iio 1 ∪ Set.Ioi 6, Set.Icc 1 2, Set.Icc 3 4, Set.Icc 5 6],
      fun j => ?_, fun i j hij => ?_, fun j k => ?_⟩ Y hY h
  · fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp_all
  · fin_cases j
    · refine Or.inr ?_
      have : (Set.Iio 1 ∪ Set.Ioi 6 : Set ℝ)ᶜ = Set.Icc 1 6 := by ext; simp
      simpa [this] using Set.ordConnected_Icc
    all_goals exact Or.inl Set.ordConnected_Icc
  · refine Set.disjoint_left.mpr fun t ht ht' => ?_
    fin_cases i <;> fin_cases j <;> simp at hij ht ht' <;>
      first
      | linarith
      | rcases ht with ht | ht <;> linarith
      | rcases ht' with ht' | ht' <;> linarith
  · fin_cases j <;> fin_cases k <;> norm_num

example : 0 < (Matrix.of fun i j : Fin 2 =>
    (![1, 2] : Fin 2 → ℝ) j ^ (![0, 3] : Fin 2 → ℕ) i).det := by
  refine SecantConjecture.det_pow_pos ![0, 3] ?_ ![1, 2] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

example : SecantConjecture.calogeroMoserMatrix ![0, 1] ![2, 3] = !![2, -1; 1, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [SecantConjecture.calogeroMoserMatrix]

-- The single point is either uncoloured, of weight `3`, or coloured, of weight `5`.
example : SecantConjecture.colouringWeight ![3] ![5] 1 = 3 + 5 := by
  rw [SecantConjecture.colouringWeight, Finset.sum_filter,
    ← (Equiv.funUnique (Fin 1) (Option (Fin 1))).symm.sum_comp]
  simp

end MathlibExtTest.AlgebraicGeometry.SecantConjecture
