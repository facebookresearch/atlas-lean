/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhyslibExt.Chemistry.HoneycombTightBinding
public import PhyslibExt.Chemistry.KagomeTightBinding

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Honeycomb nearest-neighbour dispersion relation

## i. Overview

The Bloch ansatz is a wave on cells, not an element of the infinite lattice's `ℓ²` space.
The two components of a cell carry the same spatial phase, with no shift for the B site.

## ii. Key result

`WantedExt.Physics.honeycomb_nearestNeighbourDispersion` characterizes the nonzero solutions
of this form by the Bloch matrix and gives the two possible energies.
-/

namespace WantedExt.Physics

open Complex
open scoped InnerProductSpace ComplexConjugate

/-- **Honeycomb nearest-neighbour dispersion relation.** Let `v₁, v₂` generate the honeycomb
Bravais lattice of bond length `a > 0`, and let `k₁, k₂` be their reciprocal basis with
`kᵢ · vⱼ = 2π δᵢⱼ`. Take `k` strictly closer to zero than to any nonzero reciprocal lattice
point. Use real hopping `t ≠ 0` with prefactor `+t` and A-to-B cell offsets `0, -v₁, -v₂`.
For example, the bonds at an A site in `honeycombSites` have these offsets when `v₁, v₂`
are the negatives of the generators displayed in `honeycombBravais`.

For real energy `E` and a nonzero constant complex amplitude `α` (A at index `0`, B at `1`),
the wave `α exp(-i E T) exp(i k · (n v₁ + m v₂))` solves `i ∂ψ/∂T = t ∑ ψ` over the three
neighbours at every cell and time if and only if `α` is an eigenvector of
`t !![0, conj q; q, 0]` for `E`, where `q = 1 + exp(i k · v₁) + exp(i k · v₂)`.
Such an amplitude exists if and only if `E` is one of `±|t| ‖q‖`.

The underscored hypotheses specify the physical lattice, zone and nonzero hopping, even
though substituting the wave into the cell equations does not require these restrictions.

Source: [C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, *Honeycomb Schrödinger operators
in the strong binding regime*
(arXiv:1610.04930v2, §1.2, Eqs. (1.1)–(1.4)) (not read; unverified)][fefferman2018honeycomb]. -/
public theorem honeycomb_nearestNeighbourDispersion {a : ℝ} (_ha : 0 < a)
    (v₁ v₂ k₁ k₂ k : EuclideanSpace ℝ (Fin 2))
    (_hΛ : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) '' triangularLattice v₁ v₂ =
      honeycombBravais a)
    (_hdual : ⟪k₁, v₁⟫_ℝ = 2 * Real.pi ∧ ⟪k₁, v₂⟫_ℝ = 0 ∧
      ⟪k₂, v₁⟫_ℝ = 0 ∧ ⟪k₂, v₂⟫_ℝ = 2 * Real.pi)
    (_hk : ∀ G ∈ triangularLattice k₁ k₂, G ≠ 0 → dist k 0 < dist k G)
    (t : ℝ) (_ht : t ≠ 0) (E : ℝ) :
    let q := 1 + exp (I * ⟪k, v₁⟫_ℝ) + exp (I * ⟪k, v₂⟫_ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • !![0, conj q; q, 0]
    let ψ (α : Fin 2 → ℂ) (s : Fin 2) (n m : ℤ) (T : ℝ) :=
      α s * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)
    let solves (α : Fin 2 → ℂ) : Prop := ∀ (n m : ℤ) (T : ℝ),
      HasDerivAt (ψ α 0 n m)
        (-I * t * (ψ α 1 n m T + ψ α 1 (n - 1) m T + ψ α 1 n (m - 1) T)) T ∧
      HasDerivAt (ψ α 1 n m)
        (-I * t * (ψ α 0 n m T + ψ α 0 (n + 1) m T + ψ α 0 n (m + 1) T)) T
    (∀ α : Fin 2 → ℂ, α ≠ 0 → (solves α ↔ Module.End.HasEigenvector C.toLin' (E : ℂ) α)) ∧
      ((∃ α : Fin 2 → ℂ, α ≠ 0 ∧ solves α) ↔ E ∈ ({-(|t| * ‖q‖), |t| * ‖q‖} : Set ℝ)) := by
  intro q C ψ solves
  -- Forward and backward translations give conjugate phase factors.
  have hplus (x y : EuclideanSpace ℝ (Fin 2)) :
      exp (I * ⟪k, x + y⟫_ℝ) = exp (I * ⟪k, x⟫_ℝ) * exp (I * ⟪k, y⟫_ℝ) := by
    rw [inner_add_right, ofReal_add, mul_add, exp_add]
  have hminus (x y : EuclideanSpace ℝ (Fin 2)) :
      exp (I * ⟪k, x - y⟫_ℝ) = exp (I * ⟪k, x⟫_ℝ) * conj (exp (I * ⟪k, y⟫_ℝ)) := by
    rw [sub_eq_add_neg, hplus, inner_neg_right, ofReal_neg, ← exp_conj]
    simp
  let phase (n m : ℤ) (T : ℝ) := -I * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)
  have hphase (n m : ℤ) (T : ℝ) : phase n m T ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (exp_ne_zero _)) (exp_ne_zero _)
  have hsolves (α : Fin 2 → ℂ) : solves α ↔ C.mulVec α = (E : ℂ) • α := by
    have hderiv (s : Fin 2) (n m : ℤ) (T : ℝ) (d : ℂ) :
        HasDerivAt (ψ α s n m) d T ↔ d = phase n m T * (E * α s) := by
      have h : HasDerivAt (ψ α s n m) (phase n m T * (E * α s)) T := by
        have hT : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 T := by
          simpa using (hasDerivAt_id' T).ofReal_comp
        apply ((((hT.const_mul (-I * E)).cexp).const_mul (α s)).mul_const
          (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ))).congr_deriv
        dsimp [phase]
        ring
      exact ⟨fun hd => hd.unique h, fun hd => h.congr_deriv hd.symm⟩
    have hA (n m : ℤ) (T : ℝ) :
        -I * t * (ψ α 1 n m T + ψ α 1 (n - 1) m T + ψ α 1 n (m - 1) T) =
          phase n m T * (t * conj q * α 1) := by
      dsimp [ψ, phase, q]
      rw [sub_smul, one_smul, ← add_sub_right_comm, sub_smul, one_smul, ← add_sub_assoc,
        hminus, hminus, map_add, map_add, map_one]
      ring
    have hB (n m : ℤ) (T : ℝ) :
        -I * t * (ψ α 0 n m T + ψ α 0 (n + 1) m T + ψ α 0 n (m + 1) T) =
          phase n m T * (t * q * α 0) := by
      dsimp [ψ, phase, q]
      rw [add_smul, one_smul, add_right_comm (n • v₁) v₁, add_smul, one_smul, ← add_assoc,
        hplus (n • v₁ + m • v₂) v₁, hplus (n • v₁ + m • v₂) v₂]
      ring
    simp only [solves, hderiv, hA, hB, mul_right_inj' (hphase _ _ _), forall_const]
    rw [funext_iff, Fin.forall_fin_two]
    simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro α hα
    rw [hsolves, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
      Matrix.toLin'_apply, and_iff_left hα]
  -- Singularity detects a nonzero amplitude without dividing by the structure factor.
  calc
    _ ↔ (C - (E : ℂ) • 1).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      simp only [hsolves, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero]
    _ ↔ E ^ 2 = (|t| * ‖q‖) ^ 2 := by
      simp [Matrix.det_fin_two, C, sub_eq_zero, mul_mul_mul_comm (t : ℂ) (conj q) (t : ℂ) q,
        conj_mul', ← pow_two, mul_pow, sq_abs, ← ofReal_pow, ← ofReal_mul]
    _ ↔ _ := by rw [sq_eq_sq_iff_eq_or_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

end WantedExt.Physics
