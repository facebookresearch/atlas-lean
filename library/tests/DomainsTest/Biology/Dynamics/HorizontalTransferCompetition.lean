/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.HorizontalTransferCompetition

import Mathlib.Tactic.NormNum

/-!
# Tests for two-trait competition with horizontal transfer

A two-trait instance on `Bool` with unit growth rates and competition satisfies the hypotheses of
the three theorems, and, with symmetric transfer, every point of the open segment
$n^x + n^y = 1$ is an interior equilibrium: the infinite alternative of `interior_equilibria`
occurs. With frequency-dependent transfer and unequal growth rates the interior equilibria include
an arc that does not lie on a line.
-/

@[expose] public section

open Domains.Biology.Dynamics.HorizontalTransferCompetition

namespace DomainsTest.Biology.Dynamics.HorizontalTransferCompetition

/-- With unit growth rates and competition and no transfer, the boundary equilibria are
$(0, 0)$, $(1, 0)$ and $(0, 1)$, and the invasion fitness at $(1, 0)$, the derivative there of the
second component of the field along the second coordinate, is $0$. -/
example : (∀ z : Fin 2 → ℝ, (z 0 = 0 ∨ z 1 = 0) →
      (field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 0) 1 0 true false z = 0 ↔
        z = ![0, 0] ∨ z = ![1 / 1, 0] ∨ z = ![0, 1 / 1])) ∧
    HasDerivAt (fun t => field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 0) 1 0 true false
      (Function.update ![1 / 1, 0] 1 t) 1) 0 0 := by
  have h := boundary_equilibria (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1)
    (τ := fun _ _ => 0) (x := true) (y := false) (β := 1) (μ := 0) one_pos one_pos one_pos one_pos
    zero_le_one le_rfl (by norm_num)
  refine ⟨h.1, ?_⟩
  convert h.2.2.1 1 1 using 1 <;> norm_num

/-- With symmetric transfer, every state $(p, 1 - p)$ is an equilibrium. -/
theorem field_neutral (β μ p : ℝ) :
    field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 2) β μ true false ![p, 1 - p] = 0 := by
  funext i
  fin_cases i <;> simp [field]

/-- The set of interior equilibria of the neutral instance is infinite, for each form of transfer;
this is the second alternative of `interior_equilibria`. -/
example (β μ : ℝ) :
    {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧
      field (fun _ : Bool => 1) (fun _ _ => 1) (fun _ _ => 2) β μ true false z = 0}.Infinite := by
  have hinj : Set.InjOn (fun p : ℝ => ![p, 1 - p]) (Set.Ioo 0 1) := by
    intro p _ q _ h
    simpa using congrFun h 0
  refine Set.Infinite.mono ?_ ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj)
  rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  exact ⟨by simpa using hp0, by simpa using hp1, field_neutral β μ p⟩

/-- For Beddington–DeAngelis transfer with unit parameters, the interior equilibria are at most
three or infinitely many. -/
example (τ : Bool → Bool → ℝ) :
    let E := {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧
      field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false z = 0}
    E.encard ≤ 3 ∨ E.Infinite :=
  (interior_equilibria (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1) (τ := τ) (x := true)
    (y := false) one_pos one_pos one_pos one_pos one_pos one_pos zero_le_one zero_le_one
    (by norm_num)).1 one_pos one_pos

/-- The Dulac divergence at $(1, 1)$ of the unit instance is $-2$. -/
example (τ : Bool → Bool → ℝ) :
    deriv (fun s => field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false ![s, 1] 0 / (s * 1))
        1 +
      deriv (fun t => field (fun _ : Bool => 1) (fun _ _ => 1) τ 1 1 true false ![1, t] 1 /
        (1 * t)) 1 = -2 := by
  rw [(dulac_divergence (r := fun _ : Bool => (1 : ℝ)) (C := fun _ _ => 1) (τ := τ) (x := true)
    (y := false) one_pos one_pos (by norm_num) one_pos one_pos).1]
  norm_num

/-- The frequency-dependent instance with $r(x) = 1$, $r(y) = 2$, unit competition and net transfer
rate $\alpha(x, y) = 1$. -/
noncomputable abbrev arcField : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  field (fun b : Bool => if b then 1 else 2) (fun _ _ => 1)
    (fun a b : Bool => if a && !b then 1 else 0) 0 1 true false

/-- Every state $(s (2 - s), s (s - 1))$ with $1 < s < 2$ is an interior equilibrium of the
frequency-dependent instance. -/
theorem arcField_eq_zero {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    0 < s * (2 - s) ∧ 0 < s * (s - 1) ∧ arcField ![s * (2 - s), s * (s - 1)] = 0 := by
  have hs0 : s ≠ 0 := by positivity
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hsum : s * (2 - s) + s * (s - 1) = s := by ring
  funext i
  fin_cases i
  · simp only [arcField, field, Matrix.cons_val_zero, Matrix.cons_val_one, hsum, Pi.zero_apply]
    apply mul_eq_zero_of_left
    norm_num
    field_simp
    ring
  · simp only [arcField, field, Matrix.cons_val_zero, Matrix.cons_val_one, hsum, Pi.zero_apply]
    apply mul_eq_zero_of_left
    norm_num
    field_simp
    ring

/-- These interior equilibria do not lie on a line: no nonzero $(a, b)$ and $c$ have
$a n^x + b n^y = c$ at all of them. -/
example : ¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ s ∈ Set.Ioo (1 : ℝ) 2, a * (s * (2 - s)) + b * (s * (s - 1)) = c := by
  rintro ⟨a, b, c, hab, h⟩
  have h1 := h (5 / 4) ⟨by norm_num, by norm_num⟩
  have h2 := h (3 / 2) ⟨by norm_num, by norm_num⟩
  have h3 := h (7 / 4) ⟨by norm_num, by norm_num⟩
  have hb : b = 0 := by linarith
  have ha : a = 0 := by linarith
  exact hab.elim (fun h => h ha) (fun h => h hb)

end DomainsTest.Biology.Dynamics.HorizontalTransferCompetition
