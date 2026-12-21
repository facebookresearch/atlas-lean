/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KrichevskyTrofimov

open InformationTheory Finset

-- After a single true symbol, the two possible next symbols have odds three to one.
example (x : Fin 1 → Bool) (h : ∀ i, x i = true) :
    ktProbability (Fin.snoc x true) = 3 * ktProbability (Fin.snoc x false) := by
  rw [ktProbability_snoc, ktProbability_snoc]
  simp [h]
  ring
