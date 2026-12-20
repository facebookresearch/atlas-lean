/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KernelBoundaryValueProblem
import Mathlib.Data.Nat.Fib.Basic

/-!
# Tests for boundary-value problems for constant-coefficient recurrences

1. Every coordinate of the valley is at most $0$, the valley of $\{(-1, 2), (3, -2)\}$ is
   $(-1, -2)$, and the valley of $\{(1), (2)\}$ is $(0)$.
2. With no shifts, the kernel polynomial is $1$.
3. With $d = 1$, the shifts $E = \{(1), (2)\}$, the constants $c = 1$ and the boundary set
   $B = \{(0), (1)\}$, the Fibonacci numbers solve the boundary-value problem with the boundary
   values $b_r = F_r$ (`IsBoundaryValueSolution`).
4. For that problem, the boundary series has coefficient $1$ at $z^1$, and the known series has
   coefficient $1$ at $z^2$.
-/

open MetaMathlibExt.KernelMethod

namespace MathlibExtTest.Combinatorics.Enumerative.KernelBoundaryValueProblem

-- In dimension one, reading an array as `0` off `ℕ` is a case split on the sign.
private theorem extend_incl_fin_one (g : (Fin 1 → ℕ) → ℂ) (t : Fin 1 → ℤ) :
    Function.extend (fun q : Fin 1 → ℕ => fun j => (q j : ℤ)) g 0 t =
      if 0 ≤ t 0 then g (fun _ => (t 0).toNat) else 0 := by
  split_ifs with h
  · have ht : t = (fun q : Fin 1 → ℕ => fun j => (q j : ℤ)) (fun _ => (t 0).toNat) := by
      funext j
      fin_cases j
      simp [Int.toNat_of_nonneg h]
    conv_lhs => rw [ht]
    exact Nat.cast_injective.comp_left.extend_apply g 0 _
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨q, hq⟩
      apply h
      rw [← hq]
      simp

-- 1. Every coordinate of the valley is at most `0`.
example {d : ℕ} (E : Finset (Fin d → ℤ)) (j : Fin d) : valley E j ≤ 0 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

-- 1. The valley of `{(-1, 2), (3, -2)}` is `(-1, -2)`.
example : valley ({![-1, 2], ![3, -2]} : Finset (Fin 2 → ℤ)) = ![-1, -2] := by
  funext j
  fin_cases j
  · show valley _ 0 = -1
    exact le_antisymm (Finset.min'_le _ _ (by simp))
      (Finset.le_min' _ _ _ fun y hy => by simp at hy; omega)
  · show valley _ 1 = -2
    exact le_antisymm (Finset.min'_le _ _ (by simp))
      (Finset.le_min' _ _ _ fun y hy => by simp at hy; omega)

-- The Fibonacci shifts `E = {(1), (2)}` and their valley `(0)`.
private abbrev E₁ : Finset (Fin 1 → ℤ) := {![1], ![2]}

private theorem valley_E₁ : valley E₁ = 0 := by
  funext j
  fin_cases j
  show valley E₁ 0 = 0
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    (Finset.le_min' _ _ _ fun y hy => by simp at hy; omega)

-- 2. With no shifts, the kernel polynomial is `1`.
example (c : (Fin 2 → ℤ) → ℂ) : kernelPolynomial ∅ c = 1 := by
  have h : valley (∅ : Finset (Fin 2 → ℤ)) = 0 := by
    funext j
    simp [valley]
  have h0 : (Finsupp.equivFunOnFinite.symm fun j : Fin 2 => (-(0 : Fin 2 → ℤ) j).toNat) = 0 := by
    ext j
    simp
  rw [kernelPolynomial, h, h0, MvPolynomial.monomial_zero', Finset.sum_empty, sub_zero,
    MvPolynomial.C_1]

-- The boundary set `B = {(0), (1)}` and the Fibonacci array.
private abbrev B₁ : Set (Fin 1 → ℕ) := {q | q 0 ≤ 1}

private abbrev fibArr : (Fin 1 → ℕ) → ℂ := fun q => (Nat.fib (q 0) : ℂ)

-- 3. The Fibonacci numbers solve the boundary-value problem.
example : IsBoundaryValueSolution E₁ (fun _ => 1) B₁ fibArr fibArr := by
  refine ⟨le_rfl, fun _ _ hba ha => le_trans (hba 0) ha, fun r _ => rfl, fun r hr => ?_⟩
  have h2 : 2 ≤ r 0 := by
    simp only [Set.mem_ofPred_eq, not_le] at hr
    omega
  obtain ⟨n, hn⟩ : ∃ n, r 0 = n + 2 := ⟨r 0 - 2, by omega⟩
  rw [Finset.sum_pair (by decide), extend_incl_fin_one, extend_incl_fin_one]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, hn, one_mul]
  split_ifs with h₁ h₂ <;> try omega
  have e1 : ((n + 2 : ℕ) - 1 : ℤ).toNat = n + 1 := by omega
  have e2 : ((n + 2 : ℕ) - 2 : ℤ).toNat = n := by omega
  simp only [fibArr, hn, e1, e2, Nat.fib_add_two]
  push_cast
  ring

-- 4. The boundary series has coefficient `1` at `z^1`.
example : MvPowerSeries.coeff (Finsupp.single 0 1) (boundarySeries B₁ fibArr) = 1 := by
  rw [MvPowerSeries.coeff_apply, boundarySeries, Set.indicator_of_mem (by simp)]
  simp

-- 4. The known series has coefficient `1` at `z^2`.
example :
    MvPowerSeries.coeff (Finsupp.single 0 2) (knownSeries E₁ (fun _ => 1) B₁ fibArr) = 1 := by
  rw [MvPowerSeries.coeff_apply, knownSeries, valley_E₁, Set.indicator_of_mem]
  · rw [Finset.sum_pair (by decide), extend_incl_fin_one, extend_incl_fin_one]
    simp [fibArr]
  · refine ⟨fun _ => 2, by simp, ?_⟩
    funext j
    fin_cases j
    simp

end MathlibExtTest.Combinatorics.Enumerative.KernelBoundaryValueProblem
