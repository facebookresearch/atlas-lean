/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Interval.CutPairs

open Set

variable {T : Type*} [LinearOrder T]

-- A half-open interval (a,b] keeps its closed right endpoint, even on a discrete order.
example {a b : T} (hab : a < b) :
    let I : {S : Set T // b ∈ S ∧ S.OrdConnected} := ⟨Ioc a b, ⟨hab, le_rfl⟩, ordConnected_Ioc⟩
    let cuts := OrdConnected.containingEquivCutPair b I
    (cuts.1.val, cuts.2.val) = (LowerSet.Iic a, LowerSet.Iic b) := by
  let p : {l : LowerSet T // b ∉ l} × {u : LowerSet T // b ∈ u} :=
    (⟨LowerSet.Iic a, hab.not_ge⟩, ⟨LowerSet.Iic b, le_rfl⟩)
  have h : (OrdConnected.containingEquivCutPair b).symm p =
      ⟨Ioc a b, ⟨hab, le_rfl⟩, ordConnected_Ioc⟩ := by
    apply Subtype.ext
    ext x
    change (x ≤ b ∧ ¬ x ≤ a) ↔ a < x ∧ x ≤ b
    simp [and_comm]
  have he := (OrdConnected.containingEquivCutPair b).symm_apply_eq.mp h
  exact congrArg (fun c ↦ (c.1.val, c.2.val)) he.symm

-- Equal numerical endpoints need not give equal cuts: a singleton has a strict lower side.
example (a : T) :
    ((OrdConnected.nonemptyEquivCutPair T)
      ⟨({a} : Set T), singleton_nonempty _, ordConnected_singleton⟩).val =
      (LowerSet.Iio a, LowerSet.Iic a) := by
  change ((upperClosure ({a} : Set T)).compl, lowerClosure ({a} : Set T)) = _
  simp
  ext x
  exact not_le

-- The two improper cuts are both needed for the whole index set. No endpoints are assumed.
example [Nonempty T] :
    ((OrdConnected.nonemptyEquivCutPair T) ⟨(univ : Set T), univ_nonempty, ordConnected_univ⟩).val =
      (⊥, ⊤) := by
  change ((upperClosure (univ : Set T)).compl, lowerClosure (univ : Set T)) = _
  simp
