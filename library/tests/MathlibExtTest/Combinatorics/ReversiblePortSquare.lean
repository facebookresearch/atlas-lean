/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReversiblePortSquare
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-! # The two-bit shift forgets after two steps but has one-step centered norm one

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.5, Problem 2.10(2), p. 44. This directed example is chosen
here to separate the common-successor graph from a second forward step and the directed
singular norm from the centered eigenvalues. -/

open Matrix Finset MathlibExt.Combinatorics.ReversiblePort

private abbrev V := Bool × Bool

-- Outgoing label c appends a new bit; the discarded bit a becomes the incoming port's label.
private def shift : Equiv.Perm (V × Bool) where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  left_inv := by rintro ⟨⟨a, b⟩, c⟩; rfl
  right_inv := by rintro ⟨⟨a, b⟩, c⟩; rfl

private noncomputable abbrev M := transition shift
private noncomputable abbrev R := transition (squarePorts shift)

private lemma entry (x y : V) : M x y = if x.2 = y.1 then 1 / 2 else 0 := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [M, transition, counts, shift] <;> decide

private lemma forward_twice : M * M = Matrix.of (fun _ _ : V ↦ (1 / 4 : ℝ)) := by
  ext x y; obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.mul_apply, entry, Fintype.sum_prod_type]

private lemma paired (u v : V) : R u v = if u.2 = v.2 then 1 / 2 else 0 := by
  have hr : R = M * Mᵀ := (square_matrix shift).2.2
  rw [hr, Matrix.mul_apply]; obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [entry, Fintype.sum_prod_type]

-- Two of four paired labels are loops; the other two share one endpoint. MᵀM uses FIRST bits.
example : (square shift).rot ((false, true), (true, false)) = ((false, true), (true, false)) ∧
    (square shift).rot ((false, true), (true, true)) = ((true, true), (true, false)) := by
  decide +kernel

private lemma killed (x : centered V) : move shift (move shift x) = 0 := by
  apply Subtype.ext; apply WithLp.ofLp_injective; rw [move_val, move_val, mulVec_mulVec]
  change (Mᵀ * Mᵀ) *ᵥ x.val.ofLp = 0
  rw [← transpose_mul, forward_twice]; funext i
  change (∑ j, (1 / 4 : ℝ) * x.val.ofLp j) = 0
  rw [← mul_sum]; exact mul_eq_zero_of_right _ x.property

example {s : ℝ} (h : Module.End.HasEigenvalue (move shift).toLinearMap s) : s = 0 := by
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp h)
  have e : move shift x = s • x := Module.End.mem_eigenspace_iff.mp hx
  have hh := killed x; rw [e, map_smul, e, smul_smul, smul_eq_zero] at hh
  exact mul_self_eq_zero.mp (hh.resolve_right hn)

private def sign (i : V) : ℝ := if i.2 then -1 else 1

private noncomputable def witness : centered V := ⟨WithLp.toLp 2 sign, by
  change ∑ i, sign i = 0; norm_num [sign, Fintype.sum_prod_type]⟩

private lemma fixed : move (squarePorts shift) witness = witness := by
  apply Subtype.ext; apply WithLp.ofLp_injective; rw [move_val]; funext i
  obtain ⟨a, b⟩ := i; change (Rᵀ *ᵥ sign) (a, b) = sign (a, b)
  cases a <;> cases b <;> norm_num [Matrix.mulVec, dotProduct, paired, Fintype.sum_prod_type, sign]

example : ‖move shift‖ = 1 := by
  have hn : witness ≠ 0 := by
    intro h; have e := congrArg (fun x : centered V ↦ x.val (false, false)) h
    change (1 : ℝ) = 0 at e; norm_num at e
  have b := (move (squarePorts shift)).le_opNorm witness
  rw [fixed, (centered_square shift 0 le_rfl).2.1] at b
  have low : 1 ≤ ‖move shift‖ ^ 2 :=
    (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp (by simpa using b)
  apply le_antisymm (contraction_one shift)
  apply (sq_le_sq₀ zero_le_one (norm_nonneg (move shift))).mp
  rwa [one_pow]

-- Zero-label boundary on one vertex: with no labels the transition is the zero matrix (so not
-- stochastic), while the normalized product identity still holds.
example (P : Equiv.Perm (Unit × Empty)) : transition P = 0 := by
  ext u v; simp [transition]

example (P : Equiv.Perm (Unit × Empty)) :
    (Fintype.card (Empty × Empty) : ℝ)⁻¹ • (square P).adjMatrix = transition P * (transition P)ᵀ :=
  (square_matrix P).2.2

-- The paired graph's absolute spectral expansion is the squared directed norm.
example : (square shift).walkLambda = ‖move shift‖ ^ 2 := walkLambda_square shift
