/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.Data.Matrix.Basis

import Mathlib.RingTheory.LittleWedderburn
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# A uniform generator bound for finite simple matrix rings

Two cyclic shifts move a matrix entry to an arbitrary row and column. At the first entry the
multiplicative group of the finite coefficient field is cyclic.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open Matrix

private abbrev Mat (D : Type) (n : ℕ) := Matrix (Fin n) (Fin n) D

private noncomputable def down (D : Type) [Ring D] (n : ℕ) [NeZero n] : Mat D n :=
  ∑ i, Matrix.single (i + 1) i 1

private noncomputable def rightShift (D : Type) [Ring D] (n : ℕ) [NeZero n] : Mat D n :=
  ∑ i, Matrix.single i (i + 1) 1

private theorem down_single {D : Type} [Ring D] {n : ℕ} [NeZero n] (i j : Fin n) (a : D) :
    down D n * Matrix.single i j a = Matrix.single (i + 1) j a := by
  rw [down, Finset.sum_mul, Finset.sum_eq_single i]
  · simp
  · intro z _ h
    exact Matrix.single_mul_single_of_ne _ _ _ _ h _
  · simp

private theorem single_right {D : Type} [Ring D] {n : ℕ} [NeZero n] (i j : Fin n) (a : D) :
    Matrix.single i j a * rightShift D n = Matrix.single i (j + 1) a := by
  rw [rightShift, Finset.mul_sum, Finset.sum_eq_single j]
  · simp
  · intro z _ h
    exact Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _
  · simp

/-- **Four generators for a finite simple matrix ring.** For any positive $n$ and finite division
ring $D$, the ring of $n$-by-$n$ matrices over $D$ has a set of at most four generators even
when regarded as a non-unital ring. Two generators shift rows and columns, and two provide the
unit coefficient and a generator of the multiplicative group of $D$ at a single matrix entry.

Source: [M. Kassabov, *Presentations of matrix rings* (Theorem 1)][kassabov2009presentations]
uses matrix shifts; the coefficient-entry generators here account for the finite field. -/
public theorem matrix_four_generators (D : Type) [DivisionRing D] [Finite D] (n : ℕ) [NeZero n] :
    ∃ s : Finset (Matrix (Fin n) (Fin n) D), s.card ≤ 4 ∧
      NonUnitalSubring.closure (s : Set (Matrix (Fin n) (Fin n) D)) = ⊤ := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Dˣ)
  let e (a : D) : Mat D n := Matrix.single 0 0 a
  let s : Finset (Mat D n) := {down D n, rightShift D n, e 1, e g}
  let H := NonUnitalSubring.closure (s : Set (Mat D n))
  have hd : down D n ∈ H := NonUnitalSubring.subset_closure (by simp [s])
  have hr : rightShift D n ∈ H := NonUnitalSubring.subset_closure (by simp [s])
  have h1 : e 1 ∈ H := NonUnitalSubring.subset_closure (by simp [s])
  have hgen : e g ∈ H := NonUnitalSubring.subset_closure (by simp [s])
  have entries (a : D) : e a ∈ H := by
    by_cases h : a = 0
    · simp [e, h]
    obtain ⟨k, hk⟩ := hg (Units.mk0 a h)
    have pw (z : ℕ) : e ((g : D) ^ z) ∈ H := by
      induction z with
      | zero => simpa using h1
      | succ z ih => simpa [e, pow_succ] using H.mul_mem ih hgen
    have he : (g : D) ^ k = a := congrArg Units.val hk
    exact he ▸ pw k
  have spread (g₁ : Fin n → Prop) (base : g₁ 0) (step : ∀ i, g₁ i → g₁ (i + 1)) (i : Fin n) :
      g₁ i := by
    have aux (k : ℕ) : g₁ (Fin.ofNat n k) := by
      induction k with
      | zero => exact base
      | succ k ih =>
        have he : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
          apply Fin.ext
          simp [Fin.val_add, Nat.add_mod]
        exact he ▸ step _ ih
    simpa using aux i.val
  refine ⟨s, Finset.card_le_four, top_unique fun M _ => ?_⟩
  refine Matrix.induction_on' (P := fun m => m ∈ H) M H.zero_mem (fun _ _ => H.add_mem) ?_
  intro i j a
  apply spread (fun j => Matrix.single i j a ∈ H) _ _ j
  · apply spread (fun i => Matrix.single i 0 a ∈ H) (entries a) _ i
    intro u hu
    rw [← down_single]
    exact H.mul_mem hd hu
  · intro u hu
    rw [← single_right]
    exact H.mul_mem hu hr

end MathlibExt.Algebra.FiniteRingFiniteBasis
