/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeRotation.Word
public import MathlibExt.GroupTheory.ThreeRotation.Angles
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar evaluation of a word in three rotations

If the imaginary vector never vanishes, its direction gives a family of sphere maps.
At the two poles of the last axis these maps are equivariant, with incompatible actions
on the poles of the first axis. The integer multiples of `π` from the angle choices
matter only by a common sign.
-/

noncomputable section

open Real NormedSpace Metric Quaternion

namespace ThreeRotation

local notation "Axis" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 : Type)
local notation "Longitude" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 : Type)

private lemma pole_signs {x y z a b c : ℝ} {i j k : ℤ}
    (hx : x = a + i * π) (hy : y = b + j * π) (hz : z = c + k * π)
    (ha' : a ≤ π / 2) (hb' : b ≤ π / 2) (hc' : c ≤ π / 2) (hs : π < a + b + c) :
    (sin (x + y + z) < 0 ∧ 0 < sin (-x + y + z) ∧ 0 < sin (x + y + -z) ∧
      sin (-x + y + -z) < 0) ∨
    (0 < sin (x + y + z) ∧ sin (-x + y + z) < 0 ∧ sin (x + y + -z) < 0 ∧
      0 < sin (-x + y + -z)) := by
  have hp := pi_pos
  have h₁ : sin (a + b + c) < 0 := by
    have h := sin_pos_of_pos_of_lt_pi (x := a + b + c - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at h
    exact neg_pos.mp h
  have h₂ : 0 < sin (-a + b + c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h₃ : 0 < sin (a + b + -c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h₄ : sin (-a + b + -c) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  let m := i + j + k
  rw [show x + y + z = a + b + c + m * π by rw [hx, hy, hz]; unfold m; push_cast; ring,
    show -x + y + z = -a + b + c + m * π - i * (2 * π) by
      rw [hx, hy, hz]; unfold m; push_cast; ring,
    show x + y + -z = a + b + -c + m * π - k * (2 * π) by
      rw [hx, hy, hz]; unfold m; push_cast; ring,
    show -x + y + -z = -a + b + -c + m * π - (↑(i + k : ℤ) : ℝ) * (2 * π) by
      rw [hx, hy, hz]; unfold m; push_cast; ring]
  simp only [sin_sub_int_mul_two_pi, sin_add_int_mul_pi, neg_one_zpow_eq_ite]
  by_cases hm : Even m
  · left; simpa [hm] using And.intro h₁ ⟨h₂, h₃, h₄⟩
  · right; simp [hm, h₁, h₂, h₃, h₄]

private lemma turn_normalize (u : Longitude) (v : EuclideanSpace ℝ (Fin 3)) :
    normalize (turnVec u v) = turnVec u (normalize v) := by
  rw [NormedSpace.normalize, norm_turnVec, NormedSpace.normalize]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turnVec] <;> ring

private lemma zero_of_signs (w : FreeGroup (Fin 3)) (a b c : ℝ)
    (signs : let x := weight w 0 * a
             let y := weight w 1 * b
             let z := weight w 2 * c
             (sin (x + y + z) < 0 ∧ 0 < sin (-x + y + z) ∧ 0 < sin (x + y + -z) ∧
               sin (-x + y + -z) < 0) ∨
             (0 < sin (x + y + z) ∧ sin (-x + y + z) < 0 ∧ sin (x + y + -z) < 0 ∧
               0 < sin (-x + y + -z))) :
    ∃ x z : Axis, value w a b c x z = 0 := by
  by_contra! h
  let F (p : Axis × Axis) : Axis := ⟨normalize (value w a b c p.1 p.2),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (h p.1 p.2))⟩
  have hF : Continuous F := by
    have hv := continuous_value w a b c
    exact ((hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (h p.1 p.2))).smul hv).subtype_mk _
  let f (z : Axis) : C(Axis, Axis) := ⟨fun x => F (x, z),
    hF.comp (continuous_id.prodMk continuous_const)⟩
  have equiv (z : Axis) (hz : ∀ u, turn u z = z) (u : Longitude) (x : Axis) :
      f z (turn u x) = turn u (f z x) := by
    apply Subtype.ext
    change normalize (value w a b c (turn u x) z) = turnVec u (normalize (value w a b c x z))
    rw [← turn_normalize, ← value_turn, hz]
  have : SimplyConnectedSpace Axis := simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  let γ := PathConnectedSpace.somePath north (-north)
  have hom : (f north).Homotopic (f (-north)) := by
    refine ⟨{ toFun := fun p => F (p.2, γ p.1)
              continuous_toFun := hF.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · rw [γ.source]; rfl
    · rw [γ.target]; rfl
  have hn := equiv north turn_north
  have hs := equiv (-north) (fun u => by rw [turn_neg, turn_north])
  have pos {x z : Axis} {s : ℝ} (he : value w a b c x z = s • north.val) (hp : 0 < s) :
      f z x = north := by
    apply Subtype.ext
    change normalize (value w a b c x z) = north.val
    rw [he, normalize_smul_of_pos hp, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]
  have neg {x z : Axis} {s : ℝ} (he : value w a b c x z = s • north.val) (hp : s < 0) :
      f z x = -north := by
    apply Subtype.ext
    change normalize (value w a b c x z) = -north.val
    rw [he, normalize_smul_of_neg hp, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]
  have v₁ := congrArg (fun q : unitary ℍ => vector q) (lift_spin w north a b c)
  have v₂ := congrArg (fun q : unitary ℍ => vector q) (lift_spin w north (-a) b c)
  have v₃ := congrArg (fun q : unitary ℍ => vector q) (lift_spin w north a b (-c))
  have v₄ := congrArg (fun q : unitary ℍ => vector q) (lift_spin w north (-a) b (-c))
  simp only [vector_spin, ← spin_neg, mul_neg] at v₁ v₂ v₃ v₄
  rcases signs with ⟨s₁, s₂, s₃, s₄⟩ | ⟨s₁, s₂, s₃, s₄⟩
  · exact incompatible_poles hs hn (pos v₃ s₃) (neg v₄ s₄) (neg v₁ s₁) (pos v₂ s₂) hom.symm
  · exact incompatible_poles hn hs (pos v₁ s₁) (neg v₂ s₂) (neg v₃ s₃) (pos v₄ s₄) hom

/-- Given three prime orders with the first two distinct and a word whose exponent
sums are nonzero modulo the respective orders, choose rotations satisfying the power
relations, with nontrivial first rotation, whose word has scalar quaternion lift. -/
public theorem exists_scalar {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (w : FreeGroup (Fin 3)) (h₀ : (weight w 0 : ZMod p) ≠ 0)
    (h₁ : (weight w 1 : ZMod q) ≠ 0) (h₂ : (weight w 2 : ZMod r) ≠ 0) :
    ∃ a b c : ℝ, 0 < sin a ∧ sin (p * a) = 0 ∧ sin (q * b) = 0 ∧ sin (r * c) = 0 ∧
      ∃ x z : Axis, value w a b c x z = 0 := by
  obtain ⟨a, A, i, ha, hpa, hA, la, ua, sa⟩ := exists_angle hp h₀
  obtain ⟨b, B, j, _, hqb, hB, lb, ub, sb⟩ := exists_angle hq h₁
  obtain ⟨c, C, k, _, hrc, hC, lc, uc, _⟩ := exists_angle hr h₂
  have h : π < A + B + C := by
    by_cases hp3 : p = 3
    · linarith [sb (by omega)]
    · linarith [sa hp3]
  exact ⟨a, b, c, ha, hpa, hqb, hrc, zero_of_signs w a b c
    (pole_signs hA hB hC ua ub uc h)⟩

end ThreeRotation
