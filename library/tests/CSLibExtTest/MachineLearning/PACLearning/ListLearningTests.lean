/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.ListLearning
public import CSLibExt.MachineLearning.PACLearning.FundamentalTheorem

/-!
# Tests for list PAC learning

* A map giving two labels to every point is a `2`-list predictor, and a map giving every label
  has error `0`.
* Through `isListPACLearnable_one_iff` and the fundamental theorem of PAC learning, a binary class
  of finite VC dimension on a countable space with measurable singletons is `k`-list PAC
  learnable for every `k ≥ 1`.
* With `k = 0` every predictor is empty, so the class of the one function on `Unit`, which has a
  realizable distribution, is not `0`-list PAC learnable.
-/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

-- Two labels at every point give a `2`-list predictor.
example : IsListPredictor 2 (fun _ : Fin 2 => ({0, 1} : Finset (Fin 3))) := fun _ => by
  decide +revert

-- A predictor that lists every label never misses.
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (D : Measure (X × Y)) : listError D (fun _ => Finset.univ) = 0 := by
  simp [listError]

-- A binary class of finite VC dimension is `k`-list PAC learnable for every `k ≥ 1`.
example {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (H : ConceptClass X Bool) (hH : HasFiniteVCDim H) {k : ℕ} (hk : 1 ≤ k) :
    IsListPACLearnable k H :=
  (isListPACLearnable_one_iff.2
    ((isPACLearnable_realizableFamily_iff_hasFiniteVCDim H).2 hH)).mono hk

-- No label at all is never enough once some distribution is realizable.
example : ¬ IsListPACLearnable 0 ({fun _ => ()} : ConceptClass Unit Unit) := by
  intro h
  obtain ⟨m, A, hA, hD⟩ := h ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal : Measure.dirac ((), ()) ∈
      realizableFamily ({fun _ => ()} : ConceptClass Unit Unit) :=
    ⟨fun _ => (), rfl, by simp [error]⟩
  have hempty : ∀ S, listError (Measure.dirac ((), ())) (A S) = 1 := by
    intro S
    have h0 : A S () = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hA S ()))
    simp [listError, h0]
  have hfail := hD (Measure.dirac ((), ())) hreal
  have hset : {S : LabeledSample Unit Unit m |
      (((1 / 2 : ℝ≥0) : ℝ≥0∞)) < listError (Measure.dirac ((), ())) (A S)} = Set.univ :=
    Set.eq_univ_of_forall fun S => by
      simp only [Set.mem_ofPred_eq, hempty]
      norm_num
  rw [hset, measure_univ] at hfail
  norm_num at hfail

end Cslib.MachineLearning.PACLearning
