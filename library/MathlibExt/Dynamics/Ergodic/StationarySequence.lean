/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Algebra.Group.End
import MathlibExt.Dynamics.Ergodic.ErgodicAlmostInvariantEvents

/-!
# Stationary ergodic sequences on path space

A sequence of real random variables induces a law on the full path space with its product
Borel σ-algebra. The left shift acts there, so the construction needs no transformation on
the original probability space. The coordinates may be dependent.

For both natural and integer indices, `FullShift.shift 1` reads coordinate `1 + i = i + 1`
at position `i`. On these two index types it is respectively `shift` and `twoSidedShift`.
-/

@[expose] public section

open MeasureTheory SymbolicDynamics
open StatMech.ErgodicStructure
open MathlibExt.Dynamics.Ergodic.BernoulliShift
open scoped symmDiff

namespace MathlibExt.Dynamics.Ergodic.StationarySequence

variable {Ω I : Type*} [MeasurableSpace Ω] [AddCommMonoidWithOne I]
    (P : ProbabilityMeasure Ω) (Z : I → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))

/-- A family of measurable real random variables is stationary if the probability of
each measurable set of paths equals the probability of its preimage under the left shift.
Although `Measure.map` takes no measurability proof, the coordinate hypothesis `_hZ`
ensures that the path map is measurable and its pushforward is the joint law.

Source: László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in
*Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141,
[open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2
(numbered pp. 1 and 3) (not read; unverified). -/
def IsStationary (_hZ : ∀ i, Measurable (Z i)) : Prop :=
  let μ := (P : Measure Ω).map (fun ω i => Z i ω)
  ∀ A : Set (I → ℝ), MeasurableSet A → μ (FullShift.shift (1 : I) ⁻¹' A) = μ A

/-- A family of measurable real random variables is stationary ergodic if it is stationary
and every measurable path event that differs from its shift preimage by a null set has
probability zero or one.

Source: László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in
*Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141,
[open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2
(numbered pp. 1 and 3) (not read; unverified). -/
def IsStationaryErgodic : Prop :=
  let μ := (P : Measure Ω).map (fun ω i => Z i ω)
  IsStationary P Z hZ ∧ ∀ A : Set (I → ℝ), MeasurableSet A →
    μ (A ∆ (FullShift.shift (1 : I) ⁻¹' A)) = 0 → μ A = 0 ∨ μ A = 1

/-- Stationarity of a family of measurable real random variables is equivalent to
preservation of the joint path law by the left shift. -/
theorem isStationary_iff :
    IsStationary P Z hZ ↔
      let μ := (P : Measure Ω).map (fun ω i => Z i ω)
      MeasurePreserving (FullShift.shift (1 : I)) μ μ := by
  have hm : Measurable (FullShift.shift (1 : I) (A := ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  constructor
  · intro h
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hm hA]
    exact h A hA
  · exact fun h A hA => h.measure_preimage hA.nullMeasurableSet

/-- A family of measurable real random variables is stationary ergodic exactly when
the left shift is ergodic for the joint path law. -/
theorem isStationaryErgodic_iff :
    IsStationaryErgodic P Z hZ ↔
      _root_.Ergodic (FullShift.shift (1 : I)) ((P : Measure Ω).map (fun ω i => Z i ω)) := by
  unfold IsStationaryErgodic
  dsimp only
  rw [isStationary_iff, ergodic_iff_invariantsTrivial]
  refine and_congr_right fun h => ?_
  rw [invariantsTrivial_iff_forall_measure_symmDiff_preimage_eq_zero h]
  exact forall_congr' fun A => by rw [symmDiff_comm]

/-- For a one-sided sequence of real random variables, the original path and the coordinate
process on path space have the same law. The measurable left shift reads the next coordinate,
and evaluation at zero after `i` shifts recovers coordinate `i` on every path.

Source: László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in
*Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141,
[open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2
(numbered pp. 1 and 3) (not read; unverified). -/
theorem oneSided_representation (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    let μ := (P : Measure Ω).map (fun ω i => X i ω)
    MeasurePreserving (fun ω i => X i ω) P μ ∧
    MeasurePreserving (fun (z : ℕ → ℝ) i => z i) μ μ ∧
    Measurable (shift (S := ℝ)) ∧ (∀ (z : ℕ → ℝ) i, shift z i = z (i + 1)) ∧
    ∀ (z : ℕ → ℝ) (i : ℕ), shift^[i] z 0 = z i :=
  ⟨(Measurable.of_eval hX).measurePreserving _, MeasurePreserving.id _,
    measurable_shift, shift_apply, fun z i => by rw [shift_iterate_apply, zero_add]⟩

/-- On a two-sided real path, the `i`-th power of the left shift reads coordinate `k + i`
at position `k`, including for negative `i`. -/
theorem twoSidedShift_zpow_apply (i : ℤ) (z : ℤ → ℝ) (k : ℤ) :
    ((twoSidedShiftEquiv.toEquiv : Equiv.Perm (ℤ → ℝ)) ^ i) z k = z (k + i) := by
  let θ : Equiv.Perm (ℤ → ℝ) := twoSidedShiftEquiv.toEquiv
  have forward (n : ℕ) (x : ℤ → ℝ) (j : ℤ) : (θ ^ (n : ℤ)) x j = x (j + n) := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact twoSidedShift_iterate_apply n x j
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact forward n z k
  · have h := forward n ((θ ^ (-(n : ℤ))) z) (k - n)
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply, sub_add_cancel] at h
    exact h.symm.trans (by rw [sub_eq_add_neg])

/-- For a two-sided sequence of real random variables, the original path and the coordinate
process on path space have the same law. The measurable left shift reads the next coordinate
and its measurable inverse reads the preceding one. Evaluation at zero after any integer
power of the shift recovers the corresponding coordinate on every path.

Source: László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in
*Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141,
[open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2
(numbered pp. 1 and 3) (not read; unverified). -/
theorem twoSided_representation (X : ℤ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    let μ := (P : Measure Ω).map (fun ω i => X i ω)
    let θ : Equiv.Perm (ℤ → ℝ) := twoSidedShiftEquiv.toEquiv
    MeasurePreserving (fun ω i => X i ω) P μ ∧
    MeasurePreserving (fun (z : ℤ → ℝ) i => z i) μ μ ∧
    Measurable θ ∧ (∀ z i, θ z i = z (i + 1)) ∧
    Measurable (⇑θ⁻¹) ∧ (∀ z i, θ⁻¹ z i = z (i - 1)) ∧
    ∀ z (i : ℤ), (θ ^ i) z 0 = z i := by
  refine ⟨(Measurable.of_eval hX).measurePreserving _, MeasurePreserving.id _,
    measurable_twoSidedShift, twoSidedShift_apply, twoSidedShiftEquiv.symm.measurable, ?_, ?_⟩
  · intro z i
    simpa only [zpow_neg_one, sub_eq_add_neg] using twoSidedShift_zpow_apply (-1) z i
  · intro z i
    rw [twoSidedShift_zpow_apply, zero_add]

end MathlibExt.Dynamics.Ergodic.StationarySequence
