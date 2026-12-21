/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Batteries.Tactic.Lint.Basic

/-!
# Loading a toy vessel: displaced volume and the loading record

The displaced-volume curve of a hull from its cross-sectional areas, and the running total mass
and first vertical moment of a loading record.

## i. Overview

A rigid watertight hull of height `H > 0` has a nonnegative, finitely piecewise continuous profile
`A` of horizontal cross-sectional areas. Its displaced volume at waterline `t ∈ [0, H]` is
`∫ z in 0..t, A z`; `displaced_volume_draft` gives this curve, valued in `ℝ≥0`, together with the
integrability of `A` on each `[0, t]`. The integrability comes from the pieces: on each closed
piece `A` agrees, off the right endpoint, with a continuous function.

A loading record lists the hull mass `M_h > 0` and height `z_h` and the payload mass-height
pairs. `loading_record_mass_and_moment` folds the payloads into the running total mass and first
vertical moment, and proves the prefix description, the step rule and the mass bounds.

## ii. Key results

- `WantedExt.Physics.displaced_volume_draft`: the displaced-volume curve.
- `WantedExt.Physics.loading_record_mass_and_moment`: the accumulators of a loading record.

## iii. Table of contents

- A. Integrability of a piecewise continuous profile
- B. The displaced-volume curve
- C. The loading record

## iv. References

- G. Strang and E. Herman, *Calculus Volume 2*, OpenStax, §2.2, "Determining Volumes by
  Slicing" (volume as the integral of the cross-sectional area).
- S. J. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, OpenStax, §9.6, "Center of
  Mass", Eqs. (9.19) and (9.32) (total mass and the center-of-mass coordinate).
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace WantedExt.Physics

/-! ## A. Integrability of a piecewise continuous profile -/

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is interval
integrable on `[a, b]`. -/
private lemma intervalIntegrable_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {A f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hEq : EqOn A f (Ioo a b)) :
    IntervalIntegrable A volume a b := by
  have hf : IntervalIntegrable f volume a b :=
    (hfc.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  refine hf.congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_uIoc (a := a) (b := b))).2 ?_
  filter_upwards [Measure.ae_ne volume b] with x hx hxI
  rw [uIoc_of_le hab] at hxI
  exact (hEq ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩).symm

/-- A finitely piecewise continuous function on `[0, H]`, in the sense of
`displaced_volume_draft`, is interval integrable on `[0, H]`. -/
private lemma intervalIntegrable_of_pieces {H : ℝ} {A : ℝ → ℝ}
    (hpieces : ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = H ∧
        ∀ i : Fin n, ∃ f : ℝ → ℝ,
          ContinuousOn f (Icc (p i.castSucc) (p i.succ)) ∧
            EqOn A f (Ioo (p i.castSucc) (p i.succ))) :
    IntervalIntegrable A volume 0 H := by
  obtain ⟨n, p, hmono, hp0, hpn, hpiece⟩ := hpieces
  have hint : ∀ i : Fin n, IntervalIntegrable A volume (p i.castSucc) (p i.succ) := by
    intro i
    obtain ⟨f, hfc, hEq⟩ := hpiece i
    exact intervalIntegrable_of_eqOn_Ioo (hmono (Fin.castSucc_lt_succ (i := i))).le hfc hEq
  let a : ℕ → ℝ := fun k => if h : k ≤ n then p ⟨k, by omega⟩ else H
  have h := IntervalIntegrable.trans_iterate (a := a) (n := n) (μ := volume) (f := A)
    (fun k hk => by
      have := hint ⟨k, hk⟩
      simpa [a, hk.le, Nat.succ_le_of_lt hk, Fin.castSucc, Fin.succ] using this)
  simpa [a, hp0, ← hpn, Fin.last] using h

/-! ## B. The displaced-volume curve -/

/-- **Displaced-volume curve of a watertight hull from its cross-sectional areas.**
The displaced-volume curve of a rigid watertight hull at a fixed orientation, with height
measured upward from its lowest exterior point and top height `H > 0`. The nonnegative profile
`A` is the horizontal cross-sectional area of the entire exterior-enclosed region, including air.
Its values outside `[0, H]` are irrelevant.

Finite piecewise continuity is expressed by a strictly increasing partition from `0` to `H`,
with a continuous extension to each closed piece agreeing with `A` on its interior. Thus finite
one-sided limits are required, while jumps and arbitrary nonnegative values at knots are allowed.

The curve takes admissible waterlines `t ∈ [0, H]` to nonnegative volumes in cubic length units.
`A` is integrable on `[0, t]`, and the volume is `V(t) = ∫ z in 0..t, A z`.

Source: G. Strang and E. Herman, *Calculus Volume 2*,
[§2.2, “Determining Volumes by Slicing”](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing),
with horizontal slices and the waterline as the upper integration limit. -/
@[nolint defsWithUnderscore]
noncomputable def displaced_volume_draft (H : ℝ) (hH : 0 < H) (A : ℝ → ℝ)
    (hA : ∀ z ∈ Icc 0 H, 0 ≤ A z)
    (hpieces : ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = H ∧
        ∀ i : Fin n, ∃ f : ℝ → ℝ,
          ContinuousOn f (Icc (p i.castSucc) (p i.succ)) ∧
            EqOn A f (Ioo (p i.castSucc) (p i.succ))) :
    {V : Icc (0 : ℝ) H → ℝ≥0 // ∀ t : Icc (0 : ℝ) H,
      IntervalIntegrable A volume 0 t.val ∧
        (V t : ℝ) = ∫ z in (0 : ℝ)..t.val, A z} :=
  ⟨fun t => ⟨∫ z in (0 : ℝ)..t.val, A z,
      intervalIntegral.integral_nonneg t.2.1 fun z hz => hA z ⟨hz.1, hz.2.trans t.2.2⟩⟩,
    fun t => ⟨by
      refine (intervalIntegrable_of_pieces hpieces).mono_set ?_
      rw [uIcc_of_le t.2.1, uIcc_of_le hH.le]
      exact Icc_subset_Icc_right t.2.2, rfl⟩⟩

/-! ## C. The loading record -/

/-- A loading record has hull mass `M_h > 0`, hull height `z_h`, and a finite, possibly empty
list of payload mass-height pairs with nonnegative masses. All heights are signed distances
from one fixed datum plane along its unit normal, pointing up when the hull is upright and
level, in common length and mass units. The hull height is its empty center-of-mass height;
positive-mass payload heights are their center-of-mass heights. Negative heights and arbitrary
heights for zero-mass payloads are allowed.

The requested data are the accumulators `A k = (M_k, S_k)` for `0 ≤ k ≤ n`, together with the
final total mass and first vertical moment `(M, S) = A n`. Each prefix is computed by a left
fold starting at `(M_h, M_h * z_h)` and adding `(m, m * z)` for each payload `(m, z)`.
Thus each step has nondecreasing mass, and every accumulator has mass at least `M_h` and
strictly positive. In particular, the final mass is positive and nonzero, so `S / M` has a
nonzero denominator. The first moment is measured in mass times length.

Source: S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*,
[§9.6, “Center of Mass”](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass),
Eqs. (9.19) and (9.32), with the freely chosen origin described in “Calculating the Center
of Mass”. The fold accumulates the total mass and the numerator of the vertical
center-of-mass coordinate one entry at a time. -/
@[nolint defsWithUnderscore]
def loading_record_mass_and_moment (M_h z_h : ℝ) (hHull : 0 < M_h)
    (payloads : List (ℝ × ℝ)) (hPayloads : ∀ p ∈ payloads, 0 ≤ p.1) :
    { result : (Fin (payloads.length + 1) → ℝ × ℝ) × (ℝ × ℝ) //
      let A := result.1
      let M := result.2.1
      let S := result.2.2
      (∀ k : Fin (payloads.length + 1),
        A k = (payloads.take k.val).foldl
          (fun acc p => (acc.1 + p.1, acc.2 + p.1 * p.2)) (M_h, M_h * z_h)) ∧
      A 0 = (M_h, M_h * z_h) ∧
      (∀ k : Fin payloads.length,
        A k.succ = ((A k.castSucc).1 + payloads[k.val].1,
          (A k.castSucc).2 + payloads[k.val].1 * payloads[k.val].2)) ∧
      (M, S) = A (Fin.last payloads.length) ∧
      (∀ k : Fin payloads.length, (A k.castSucc).1 ≤ (A k.succ).1) ∧
      (∀ k : Fin (payloads.length + 1), M_h ≤ (A k).1 ∧ 0 < (A k).1) ∧
      0 < M ∧ M ≠ 0 } :=
  let A : Fin (payloads.length + 1) → ℝ × ℝ := fun k =>
    (payloads.take k.val).foldl (fun acc p => (acc.1 + p.1, acc.2 + p.1 * p.2)) (M_h, M_h * z_h)
  have hzero : A 0 = (M_h, M_h * z_h) := rfl
  have hsucc : ∀ k : Fin payloads.length,
      A k.succ = ((A k.castSucc).1 + payloads[k.val].1,
        (A k.castSucc).2 + payloads[k.val].1 * payloads[k.val].2) := by
    intro k
    simp only [A, Fin.val_succ, Fin.val_castSucc, List.take_add_one,
      List.getElem?_eq_getElem k.isLt, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have hmono : ∀ k : Fin payloads.length, (A k.castSucc).1 ≤ (A k.succ).1 := by
    intro k
    rw [hsucc k]
    exact le_add_of_nonneg_right (hPayloads _ (List.getElem_mem _))
  have hlower : ∀ k : Fin (payloads.length + 1), M_h ≤ (A k).1 := by
    intro k
    induction k using Fin.induction with
    | zero => exact le_of_eq (by rw [hzero])
    | succ k ih => exact ih.trans (hmono k)
  ⟨(A, A (Fin.last payloads.length)), fun _ => rfl, hzero, hsucc, rfl, hmono,
    fun k => ⟨hlower k, hHull.trans_le (hlower k)⟩,
    hHull.trans_le (hlower _), (hHull.trans_le (hlower _)).ne'⟩

end WantedExt.Physics
