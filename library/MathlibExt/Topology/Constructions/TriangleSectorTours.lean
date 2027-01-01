/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # Alternating corner sectors at a vertex -/

public noncomputable section

open Function Equiv

namespace TriangleSurface

variable {D : Type*}

-- Each sector has a left and a right end. An end is glued to an end of the same kind
-- in another sector. In a barycentric chamber the two kinds are the other two colors.
structure Ends (D : Type*) where
  left : Equiv.Perm D
  right : Equiv.Perm D
  left_sq : Involutive left
  right_sq : Involutive right
  left_free (d : D) : left d ≠ d
  right_free (d : D) : right d ≠ d

namespace Ends

variable (E : Ends D)

private def rot : Equiv.Perm D := E.left * E.right
private def atStep (d : D) (z : ℤ) : D := (E.rot ^ z) d

private lemma step_add (d : D) (a b : ℤ) : E.atStep d (a + b) = E.atStep (E.atStep d b) a := by
  simp [atStep, zpow_add, Perm.mul_apply]
private lemma step_next (d : D) (a : ℤ) : E.atStep d (a + 1) = E.left (E.right (E.atStep d a)) := by
  rw [add_comm, step_add]; simp [atStep, rot, Perm.mul_apply]
private lemma reflected (d : D) (z : ℤ) : E.right (E.atStep d z) = E.atStep (E.right d) (-z) := by
  have h : E.right * E.rot * E.right⁻¹ = E.rot⁻¹ := by
    ext x
    simp only [rot, mul_inv_rev, Perm.coe_mul, Perm.coe_inv, comp_apply]
    rw [E.right.apply_symm_apply]
    have linv : E.left.symm x = E.left x := E.left.injective
      ((E.left.apply_symm_apply _).trans (E.left_sq _).symm)
    have rinv (y : D) : E.right.symm y = E.right y := E.right.injective
      ((E.right.apply_symm_apply _).trans (E.right_sq _).symm)
    rw [linv, rinv]
  have hz := congrArg (fun p : Equiv.Perm D ↦ (p ^ z) (E.right d)) h
  simpa only [conj_zpow, Perm.mul_apply,
    show E.right⁻¹ (E.right d) = d from E.right.symm_apply_apply _,
    inv_zpow, zpow_neg, atStep] using hz

-- A reflection of a finite cycle must meet a vertex or an intervening end if it preserves
-- a direction orbit. Both possibilities are impossible for fixed-point-free end pairings.
private lemma separate (d : D) (a b : ℤ) : E.atStep d a ≠ E.right (E.atStep d b) := by
  intro h
  have eq : E.right d = E.atStep d (a + b) := by
    apply (E.rot ^ (-b)).injective
    change E.atStep (E.right d) (-b) = E.atStep (E.atStep d (a + b)) (-b)
    rw [← reflected, ← step_add, show -b + (a + b) = a by ring, h]
  have mirror (z : ℤ) : E.right (E.atStep d z) = E.atStep d (a + b - z) := by
    rw [reflected, eq, ← step_add]; congr 1; ring
  let k := (a + b) / 2
  rcases Int.emod_two_eq_zero_or_one (a + b) with even | odd
  · apply E.right_free (E.atStep d k); rw [mirror]; congr 1; dsimp [k]; omega
  · have hh : E.right (E.atStep d k) = E.atStep d (k + 1) := by
      rw [mirror]; congr 1; dsimp [k]; omega
    exact E.left_free (E.right (E.atStep d k)) ((E.step_next d k).symm.trans hh.symm)

-- Chamber labels in one two-color orbit, with all repeats removed by the local period.
structure Tour (E : Ends D) (root : D) where
  length : ℕ
  pos : 0 < length
  even : Fin length → D
  odd : Fin length → D
  starts : even ⟨0, pos⟩ = root
  even_inj : Injective even
  odd_inj : Injective odd
  apart (i j) : even i ≠ odd j
  cross (i) : E.right (even i) = odd i
  next (i) : E.left (odd i) = even ⟨(i.val + 1)%length, Nat.mod_lt _ pos⟩

/-- **Alternating two fixed-point-free involutions gives a closed tour without repetitions.**

For a finite set of sectors with two fixed-point-free end pairings, choose a starting
sector. There are two disjoint injective cyclic lists of equal positive length. The first
starts at the chosen sector; the right pairing crosses to the second list at the same
index, and the left pairing returns to the next member of the first.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
def tour [Finite D] (d : D) : E.Tour d := by
  let n := minimalPeriod E.rot d
  have hper : d ∈ periodicPts E.rot := E.rot.injective.mem_periodicPts d
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hper
  let a (i : Fin n) := E.rot^[i.val] d
  have ia : Injective a := by
    intro i j h; apply Fin.ext; exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h
  refine ⟨n, hn, a, fun i ↦ E.right (a i), rfl, ia, E.right.injective.comp ia, ?_, fun _ ↦ rfl, ?_⟩
  · intro i j; have h := E.separate d (i.val : ℤ) (j.val : ℤ)
    simpa [a, atStep, Perm.coe_pow] using h
  · intro i; change E.rot (E.rot^[i.val] d) = E.rot^[(i.val + 1)%n] d
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']

end Ends
end TriangleSurface
