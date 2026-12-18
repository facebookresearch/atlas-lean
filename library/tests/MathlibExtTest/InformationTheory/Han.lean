/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.Han

open InformationTheory
open scoped ENNReal

-- For three countably valued coordinates the normalized pair entropy sits above the
-- normalized joint entropy, while the unnormalized pair entropy sits below the joint entropy.
example (p : PMF (Fin 3 → ℕ)) :
    meanSubsetEntropy p 3 / 3 ≤ meanSubsetEntropy p 2 / 2 ∧
      meanSubsetEntropy p 2 ≤ meanSubsetEntropy p 3 :=
  ⟨(han_inequality p).2.1 2 (by decide) (by decide), (han_inequality p).1 2 (by decide)⟩

-- Endpoints: a two-coordinate law includes the empty subset in the concavity comparison.
example (p : PMF (Fin 2 → ℕ)) : meanSubsetEntropy p 2 + meanSubsetEntropy p 0 ≤
    meanSubsetEntropy p 1 + meanSubsetEntropy p 1 := (han_inequality p).2.2 0 le_rfl
