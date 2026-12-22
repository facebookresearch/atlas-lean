/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ZeroErrorConfusability

open InformationTheory

-- Two different messages with the same empty word cannot both be decoded.
example (W : Bool → PMF Bool) (c : Bool → Fin 0 → Bool) :
    ¬ ∃ d : (Fin 0 → Bool) → Bool, ∀ m y, (∏ i, W (c m i) (y i)) ≠ 0 → d y = m := by
  intro h
  obtain ⟨i, _⟩ := (zero_error_confusability W c).mp h false true (by decide)
  exact Fin.elim0 i
