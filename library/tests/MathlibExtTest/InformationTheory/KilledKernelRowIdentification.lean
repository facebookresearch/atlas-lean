/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KilledKernelRowIdentification

namespace InformationTheory

open KilledAudit

-- On two transient states, calibrating one entry leaves the other observable in the exit clock.
example (K H : Bool → Bool → ℝ) (hk : good K) (hh : good H) (hf : H false true = K false true)
    (hother : H true = K true) (hs : ∀ n, survive H n = survive K n) :
    H false false = K false false := by
  apply (killed_kernel_row_identification K hk false false {true}).1 _ H hh
  · simpa using hf
  · intro i hi
    cases i <;> simp_all
  · exact hs
  · have a : survive K 0 ∈ reading K ({true} : Set Bool) :=
      Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    have b : Pi.single true (1 : ℝ) ∈ reading K ({true} : Set Bool) :=
      Submodule.subset_span (Or.inr ⟨true, rfl, rfl⟩)
    have e : (Pi.single false (1 : ℝ) : Bool → ℝ) = survive K 0 - Pi.single true (1 : ℝ) := by
      funext i; cases i <;> simp [survive]
    rw [e]; exact Submodule.sub_mem _ a b

end InformationTheory
