/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public meta import Mathlib.Tactic

/-!
# Norm transfer from signed face-rotation identities

For n+1 faces, the first face wraps to the last and each successor
face moves back one position under signed rotation. Their finite
norm transfers the boundary omitting the last face to the full
alternating boundary. The proof uses an explicit finite-grid
bijection and does not assume rotation has finite order.

This is an operator identity. No chain complex or Hochschild model
is introduced by this module.
-/

@[expose] public noncomputable section

open scoped BigOperators

universe u v w

namespace MathlibExt.LinearAlgebra.SignedFaceNorm

variable {R : Type u} [CommRing R]
  {X : Type v} [AddCommGroup X] [Module R X]
  {Y : Type w} [AddCommGroup Y] [Module R Y]

/-- The face/power grid reindexing separates a wrapped face from an unwrapped face. -/
def grid (n : ℕ) : (Fin n × Fin (n + 1)) ≃ (Fin (n + 1) × Fin n) where
  toFun p := if h : p.2.val ≤ p.1.val then
    (⟨p.1.val - p.2.val, by have := p.1.isLt; omega⟩,
      ⟨p.2.val, by have := p.1.isLt; omega⟩)
    else
    (⟨n + 1 + p.1.val - p.2.val, by have := p.2.isLt; omega⟩,
      ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
  invFun p := if h : p.1.val + p.2.val < n then
    (⟨p.1.val + p.2.val, h⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩)
    else
    (⟨p.1.val + p.2.val - n, by have := p.1.isLt; have := p.2.isLt; omega⟩,
      ⟨p.2.val + 1, by have := p.2.isLt; omega⟩)
  left_inv p := by
    by_cases h : p.2.val ≤ p.1.val
    · have h' : p.1.val - p.2.val + p.2.val < n := by have := p.1.isLt; omega
      simp only [dite_eq_left h, dite_eq_left h']
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · have h' : ¬ n + 1 + p.1.val - p.2.val + (p.2.val - 1) < n := by omega
      simp only [dite_eq_right h, dite_eq_right h']
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv p := by
    by_cases h : p.1.val + p.2.val < n
    · have h' : p.2.val ≤ p.1.val + p.2.val := by omega
      simp only [dite_eq_left h, dite_eq_left h']
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · have h' : ¬ p.2.val + 1 ≤ p.1.val + p.2.val - n := by have := p.1.isLt; omega
      simp only [dite_eq_right h, dite_eq_right h']
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem sign_mul (a b c d : ℕ) (h : a + b = c + 2 * d) :
    (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ c := by
  rw [← pow_add, h, pow_add]
  have htwo : (-1 : R) ^ (2 * d) = 1 := by rw [pow_mul]; simp
  rw [htwo, mul_one]

/-- Iterating the two actual signed face laws gives the wrapped and unwrapped face formulas. -/
theorem power_face (n : ℕ) (τ : Module.End R X) (σ : Module.End R Y)
    (d : Fin (n + 1) → X →ₗ[R] Y)
    (hzero : (d 0).comp τ = (-1 : R) ^ n • d (Fin.last n))
    (hsucc : ∀ i : Fin n, (d i.succ).comp τ = -(σ.comp (d i.castSucc)))
    (j : ℕ) (hj : j ≤ n + 1) (i : Fin (n + 1)) :
    (d i).comp (τ ^ j) =
      if h : j ≤ i.val then
        (-1 : R) ^ j • ((σ ^ j).comp (d ⟨i.val - j, by have := i.isLt; omega⟩))
      else
        (-1 : R) ^ (n + j - 1) •
          ((σ ^ (j - 1)).comp (d ⟨n + 1 + i.val - j, by have := i.isLt; omega⟩)) := by
  induction j generalizing i with
  | zero => simp [Module.End.one_eq_id]
  | succ j ih =>
      rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hzero, LinearMap.smul_comp, ih (by omega) (Fin.last n)]
        have hjn : j ≤ n := by omega
        have hexp : n + (j + 1) - 1 = n + j := by omega
        have hind : n + 1 + 0 - (j + 1) = n - j := by omega
        simp only [Fin.val_zero, Fin.val_last, dite_eq_left hjn,
          dite_eq_right (show ¬ j + 1 ≤ 0 by omega), hexp, hind, smul_smul, ← pow_add]
        rfl
      · rw [hsucc i, LinearMap.neg_comp, LinearMap.comp_assoc, ih (by omega) i.castSucc]
        by_cases h : j ≤ i.val
        · have h' : j + 1 ≤ i.succ.val := by simpa using h
          have hind : i.succ.val - (j + 1) = i.val - j := by
            simp only [Fin.val_succ] <;> omega
          simp only [Fin.val_castSucc, dite_eq_left h, dite_eq_left h', hind]
          rw [LinearMap.comp_smul, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ']
          simp only [pow_succ, mul_neg_one, neg_smul]
        · have h' : ¬ j + 1 ≤ i.succ.val := by simpa using h
          have hjpos : 0 < j := by omega
          have hexp : n + (j + 1) - 1 = n + j := by omega
          have hind : n + 1 + i.succ.val - (j + 1) = n + 1 + i.val - j := by
            simp only [Fin.val_succ] <;> omega
          have hpow : j - 1 + 1 = j := by omega
          have hσ : j + 1 - 1 = j := Nat.add_sub_cancel j 1
          have hsigne : n + j - 1 + 1 = n + j := by omega
          simp only [Fin.val_castSucc, dite_eq_right h, dite_eq_right h', hexp, hind, hσ]
          rw [LinearMap.comp_smul, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
            ← pow_succ', hpow]
          have hsign : (-1 : R) ^ (n + j) = -((-1 : R) ^ (n + j - 1)) := by
            calc
              _ = (-1 : R) ^ (n + j - 1 + 1) :=
                congrArg (fun a : ℕ => (-1 : R) ^ a) hsigne.symm
              _ = _ := by rw [pow_succ, mul_neg_one]
          rw [hsign, neg_smul]

/-- A weighted face/power entry is its reindexed weighted target face and power. -/
theorem grid_entry (n : ℕ) (τ : Module.End R X) (σ : Module.End R Y)
    (d : Fin (n + 1) → X →ₗ[R] Y)
    (hzero : (d 0).comp τ = (-1 : R) ^ n • d (Fin.last n))
    (hsucc : ∀ i : Fin n, (d i.succ).comp τ = -(σ.comp (d i.castSucc)))
    (p : Fin n × Fin (n + 1)) :
    (-1 : R) ^ p.1.val • ((d p.1.castSucc).comp (τ ^ p.2.val)) =
      (-1 : R) ^ (grid n p).1.val •
        ((σ ^ (grid n p).2.val).comp (d (grid n p).1)) := by
  rw [power_face n τ σ d hzero hsucc p.2.val (by have := p.2.isLt; omega) p.1.castSucc]
  by_cases h : p.2.val ≤ p.1.val
  · have hgrid : grid n p =
        (⟨p.1.val - p.2.val, by have := p.1.isLt; omega⟩,
          ⟨p.2.val, by have := p.1.isLt; omega⟩) := by
      change (grid n).toFun p = _
      dsimp only [grid]
      exact dite_eq_left h
    simp only [Fin.val_castSucc, dite_eq_left h, hgrid, smul_smul]
    rw [sign_mul p.1.val p.2.val (p.1.val - p.2.val) p.2.val (by omega)]
  · have hgrid : grid n p =
        (⟨n + 1 + p.1.val - p.2.val, by have := p.2.isLt; omega⟩,
          ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) := by
      change (grid n).toFun p = _
      dsimp only [grid]
      exact dite_eq_right h
    simp only [Fin.val_castSucc, dite_eq_right h, hgrid, smul_smul]
    rw [sign_mul p.1.val (n + p.2.val - 1)
      (n + 1 + p.1.val - p.2.val) (p.2.val - 1) (by omega)]

/-- The finite cyclic norm transfers the omitted-last-face boundary to the full alternating boundary.
No finite-order or Cartan identity is an input. -/
theorem transfer (n : ℕ) (τ : Module.End R X) (σ : Module.End R Y)
    (d : Fin (n + 1) → X →ₗ[R] Y)
    (hzero : (d 0).comp τ = (-1 : R) ^ n • d (Fin.last n))
    (hsucc : ∀ i : Fin n, (d i.succ).comp τ = -(σ.comp (d i.castSucc))) :
    (∑ i : Fin n, (-1 : R) ^ i.val • d i.castSucc).comp
        (∑ j : Fin (n + 1), τ ^ j.val) =
      (∑ r : Fin n, σ ^ r.val).comp
        (∑ k : Fin (n + 1), (-1 : R) ^ k.val • d k) := by
  calc
    _ = ∑ p : Fin n × Fin (n + 1),
        (-1 : R) ^ p.1.val • ((d p.1.castSucc).comp (τ ^ p.2.val)) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Fintype.sum_prod_type, map_sum]
      exact Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1))))
        (t := (Finset.univ : Finset (Fin n))) (f := fun j i =>
          (-1 : R) ^ i.val • (d i.castSucc) ((τ ^ j.val) x))
    _ = ∑ p : Fin n × Fin (n + 1),
        (-1 : R) ^ (grid n p).1.val •
          ((σ ^ (grid n p).2.val).comp (d (grid n p).1)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact grid_entry n τ σ d hzero hsucc p
    _ = ∑ p : Fin (n + 1) × Fin n,
        (-1 : R) ^ p.1.val • ((σ ^ p.2.val).comp (d p.1)) :=
      Equiv.sum_comp (grid n) (fun p : Fin (n + 1) × Fin n =>
        ((-1 : R) ^ p.1.val • ((σ ^ p.2.val).comp (d p.1)) : X →ₗ[R] Y))
    _ = _ := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Fintype.sum_prod_type, map_sum, map_smul, Finset.smul_sum]

end MathlibExt.LinearAlgebra.SignedFaceNorm
