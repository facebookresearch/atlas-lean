/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AssortativePairPooling
import Mathlib.Tactic

open InformationTheory Finset

-- Swapping opposite risks (negative probabilities one quarter and three quarters)
-- costs half an extra query in expectation across the two pairs.
example : let a := fun b : Bool => if b then (3/4:ℝ) else 1/4
    let C := fun σ : Equiv.Perm Bool => ∑ i, (a i*a (σ i) +
      3*((1-a i)*a (σ i)+a i*(1-a (σ i))+(1-a i)*(1-a (σ i))))
    C (Equiv.swap false true)-C (Equiv.refl Bool)=1/2 := by
  intro a C
  have ord : Monovary a a := fun _ _ h => h.le
  have h := (assortative_pair_pooling a a ord).2 (Equiv.refl Bool)
  have swap := h.2.2 false true (by decide)
  change C ((Equiv.swap false true).trans (Equiv.refl Bool))-C (Equiv.refl Bool) = _ at swap
  rw [Equiv.trans_refl] at swap
  rw [swap]; norm_num [a]
