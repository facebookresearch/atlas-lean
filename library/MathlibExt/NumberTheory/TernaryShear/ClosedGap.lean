/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.BoundedBasis
import Mathlib.Tactic.Linarith

/-!
# A uniform gap on integral columns

Requiring a positive lower bound in absolute value on all nonzero integral
columns is a closed condition. Frames with this property and fixed positive
absolute determinant have representatives in a common compact set.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

/-- Absolute values on nonzero integral columns are at least `ε`. -/
def Gap (ε : ℝ) (D : Mat) : Prop :=
  ∀ n : IVec, n ≠ 0 → ε ≤ |value D (embed n)|

/-- Frames with fixed absolute determinant and a uniform gap. -/
def frames (Δ ε : ℝ) : Set Mat := {g | |g.det| = Δ ∧ Gap ε (form g)}

/-- A shear on the left followed by a basis change on the right. -/
def move (t : ℝ) (γ : Change) (g : Mat) : Mat := U t * g * basis γ

/-- Invariance under all real shears and integral changes of basis. -/
def Stable (S : Set Mat) : Prop := ∀ ⦃g⦄, g ∈ S → ∀ t γ, move t γ g ∈ S

/-- A set of representatives meeting every right orbit in `S`. -/
def Represents (K S : Set Mat) : Prop := ∀ ⦃g⦄, g ∈ S → ∃ γ, g * basis γ ∈ K

variable {Δ ε : ℝ} {g D : Mat}

/-- For any real `ε`, the matrices whose quadratic values have absolute value at least `ε` on
every nonzero integral column form a closed set. -/
theorem gap_closed (ε : ℝ) : IsClosed {D | Gap ε D} := by
  simp only [Gap, ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_value continuous_id continuous_const).abs

/-- If the absolute quadratic values of `D` on all nonzero integral columns are at least `ε`,
the same bound holds after any integral change of basis. -/
theorem Gap.change (h : Gap ε D) (γ : Change) : Gap ε (pull D (basis γ)) := by
  intro n hn
  rw [value_pull]
  simpa only [embed_mul] using! h _ (change_ne_zero γ hn)

/-- For any real `Δ` and `ε`, the set of frames with absolute determinant `Δ` and gap `ε` on all
nonzero integral columns is closed. -/
theorem frames_closed (Δ ε : ℝ) : IsClosed (frames Δ ε) :=
  (isClosed_eq (continuous_id (X := Mat)).matrix_det.abs continuous_const).inter
    ((gap_closed ε).preimage (continuous_form continuous_id))

/-- For fixed shear time and integral change of basis, `move` is continuous in the frame. -/
@[fun_prop] theorem continuous_move (t : ℝ) (γ : Change) : Continuous (move t γ) :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- A shear at time zero and the identity change of basis leave every frame unchanged. -/
@[simp] theorem move_id (g : Mat) : move 0 1 g = g := by simp [move]

/-- Moving first by `(t, γ)` and then by `(s, η)` adds the shear times and applies the integral
change of basis `γ * η`. -/
theorem move_move (s t : ℝ) (γ η : Change) (g : Mat) :
    move s η (move t γ g) = move (s + t) (γ * η) g := by
  simp only [move, map_mul, ← U_mul, mul_assoc]

/-- A real shear followed by an integral change of basis preserves the absolute determinant. -/
theorem det_move (g : Mat) (t : ℝ) (γ : Change) : |(move t γ g).det| = |g.det| := by
  simp [move, det_mul, abs_mul]

/-- After a shear and an integral change of basis `γ`, the new form is the pullback of the
original form by `basis γ`. -/
theorem form_move (t : ℝ) (γ : Change) (g : Mat) :
    form (move t γ g) = pull (form g) (basis γ) := by
  rw [move, form_mul, form_U_mul]

/-- Real shears and integral changes of basis preserve the set of frames with absolute
determinant `Δ` and gap `ε` on all nonzero integral columns. -/
theorem frames_stable (Δ ε : ℝ) : Stable (frames Δ ε) := by
  intro g hg t γ
  refine ⟨(det_move g t γ).trans hg.1, ?_⟩
  rw [form_move]
  exact hg.2.change γ

/-- For fixed real `s` and `ε`, the frames in which `J + E s` has gap `ε` on all nonzero
integral columns are stable under real shears and integral changes of basis. -/
theorem stable_pencil (ε s : ℝ) : Stable {g | Gap ε (pull (J + E s) g)} := by
  intro g hg t γ
  change Gap ε (pull (J + E s) (U t * g * basis γ))
  rw [pull_mul, pull_mul, pull_add, pull_E_U, show pull J (U t) = J from form_U t]
  exact Gap.change hg γ

/-- If the absolute determinant of `g` equals a positive `Δ`, then `g.det` is a unit. -/
theorem unit_of_det (hΔ : 0 < Δ) (h : |g.det| = Δ) : IsUnit g.det :=
  isUnit_iff_ne_zero.mpr (abs_pos.mp (h.symm ▸ hΔ))

/-- For any real column `v`, the absolute value of `J` at `v` is at most three times the square
of its supremum norm. -/
theorem value_bound (v : Vec) : |value J v| ≤ 3 * ‖v‖ ^ 2 := by
  have h (i) : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  rw [value_J]
  calc
    _ ≤ |2 * v 0 * v 2| + |v 1 ^ 2| := abs_sub _ _
    _ = 2 * (|v 0| * |v 2|) + |v 1| * |v 1| := by rw [abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, pow_two]
    _ ≤ 2 * (‖v‖ * ‖v‖) + ‖v‖ * ‖v‖ := by gcongr <;> apply h
    _ = _ := by ring

/-- For every positive `ε` there is a positive `δ` with `3δ² < ε`. -/
theorem separation_scale (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ 3 * δ ^ 2 < ε := by
  let δ := min 1 (ε / 4)
  have hp : 0 < δ := lt_min zero_lt_one (by positivity)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 4 := min_le_right _ _
  exact ⟨δ, hp, by nlinarith⟩

private theorem separated_of_gap {δ : ℝ} (hδ : 0 < δ) (he : 3 * δ ^ 2 < ε)
    (h : Gap ε (form g)) : Separated δ g := by
  intro n hn
  have h1 := h n hn
  rw [form, value_pull] at h1
  by_contra! hlt
  have ht := h1.trans (value_bound _)
  nlinarith [norm_nonneg (g *ᵥ embed n)]

/-- For positive `Δ` and `ε`, each frame with these bounds can be taken
into a common compact set by some integral change of basis. -/
theorem compact_frames (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ Represents K (frames Δ ε) := by
  obtain ⟨δ, hp, hs⟩ := separation_scale hε
  obtain ⟨K, hk, _, hr⟩ := bounded_basis hΔ hp
  exact ⟨K, hk, fun g hg => hr g hg.1 (separated_of_gap hp hs hg.2)⟩

end MathlibExt.NumberTheory.TernaryShear
