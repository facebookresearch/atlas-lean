/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators ENNReal

namespace InformationTheory

private theorem sum_eq_of_permuted_entries {A : Type*} [Fintype A]
    (u v : A → ℝ≥0∞) (h : ∃ e : Equiv.Perm A, ∀ a, v (e a) = u a) :
    (∑ a, u a) = ∑ a, v a := by
  obtain ⟨e, he⟩ := h
  calc
    (∑ a, u a) = ∑ a, v (e a) :=
      Finset.sum_congr rfl (fun a _ => (he a).symm)
    _ = ∑ a, v a := Equiv.sum_comp e v

/-- **Output orbits give the Gallager partition of an input-symmetric channel.**
Let a group act transitively on a finite input alphabet and
act on a finite output alphabet. Suppose simultaneous actions preserve
the channel entries. On each output orbit, any two rows are permutations
of one another, and any two columns are permutations of one another.

The mass of that orbit is the same in each input row. More precisely, its
size times any one of its column sums equals the input-alphabet size times
its mass in any one row. These identities apply also to zero-mass orbits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.4, justification of the first implication in (19.23), p. 385: each
subchannel from the inputs to one output orbit is input- and output-symmetric, so by (19.18)
and the definition of a Gallager-symmetric channel, p. 383 (not read; unverified), its rows,
and its columns, are permutations of one another. The two orbit-mass identities are derived
here. A block need not have positive probability.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem channel_output_orbit_partition
    (G : Type*) {X Y : Type*} [Group G] [Fintype X] [Finite Y]
    [MulAction G X] [MulAction G Y] [MulAction.IsPretransitive G X]
    (W : X → PMF Y) (hW : ∀ (g : G) (x : X) (y : Y), W (g • x) (g • y) = W x y)
    (z : Y) :
    let _ : Fintype (MulAction.orbit G z) := Fintype.ofFinite _
    (∀ x x' : X, ∃ e : Equiv.Perm (MulAction.orbit G z),
      ∀ y : MulAction.orbit G z, W x' (e y).val = W x y.val) ∧
    (∀ y y' : MulAction.orbit G z, ∃ e : Equiv.Perm X,
      ∀ x : X, W (e x) y'.val = W x y.val) ∧
    (∀ x x' : X, (∑ y : MulAction.orbit G z, W x y.val) =
      ∑ y : MulAction.orbit G z, W x' y.val) ∧
    (∀ (x : X) (y : MulAction.orbit G z),
      (Fintype.card (MulAction.orbit G z) : ℝ≥0∞) * (∑ a : X, W a y.val) =
        (Fintype.card X : ℝ≥0∞) * ∑ b : MulAction.orbit G z, W x b.val) := by
  classical
  let _ : Fintype (MulAction.orbit G z) := Fintype.ofFinite _
  have rows (x x' : X) :
      ∃ e : Equiv.Perm (MulAction.orbit G z),
        ∀ y : MulAction.orbit G z, W x' (e y).val = W x y.val := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x x'
    refine ⟨MulAction.toPerm g, ?_⟩
    intro y
    change W x' (g • y.val) = W x y.val
    rw [← hg]
    exact hW g x y.val
  have cols (y y' : MulAction.orbit G z) :
      ∃ e : Equiv.Perm X, ∀ x : X, W (e x) y'.val = W x y.val := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp y.property
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp y'.property
    have hmove : (h * g⁻¹) • y.val = y'.val := by
      rw [← hg, ← hh, mul_smul, inv_smul_smul]
    refine ⟨MulAction.toPerm (h * g⁻¹), ?_⟩
    intro x
    change W ((h * g⁻¹) • x) y'.val = W x y.val
    rw [← hmove]
    exact hW (h * g⁻¹) x y.val
  have rowMass (x x' : X) :
      (∑ y : MulAction.orbit G z, W x y.val) =
        ∑ y : MulAction.orbit G z, W x' y.val :=
    sum_eq_of_permuted_entries _ _ (rows x x')
  have colMass (y y' : MulAction.orbit G z) :
      (∑ x : X, W x y.val) = ∑ x : X, W x y'.val :=
    sum_eq_of_permuted_entries _ _ (cols y y')
  refine ⟨rows, cols, rowMass, ?_⟩
  intro x y
  calc
    (Fintype.card (MulAction.orbit G z) : ℝ≥0∞) * (∑ a : X, W a y.val) =
        ∑ _b : MulAction.orbit G z, ∑ a : X, W a y.val := by
      simp [nsmul_eq_mul]
    _ = ∑ b : MulAction.orbit G z, ∑ a : X, W a b.val :=
      Finset.sum_congr rfl (fun b _ => colMass y b)
    _ = ∑ a : X, ∑ b : MulAction.orbit G z, W a b.val := Finset.sum_comm
    _ = ∑ _a : X, ∑ b : MulAction.orbit G z, W x b.val :=
      Finset.sum_congr rfl (fun a _ => rowMass a x)
    _ = (Fintype.card X : ℝ≥0∞) * ∑ b : MulAction.orbit G z, W x b.val := by
      simp [nsmul_eq_mul]

end InformationTheory
