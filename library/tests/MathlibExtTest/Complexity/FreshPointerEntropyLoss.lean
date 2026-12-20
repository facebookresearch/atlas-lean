/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FreshPointerEntropyLoss
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open InformationTheory Real

example (F : Finset (Fin 16 → Bool)) (hF : F.Nonempty) (q : PMF (Fin 16))
    (h : (∑ i, |(q i).toReal - 1/16|)/2 ≤ 1/4) : ∃ i : Fin 16, 1/32 ≤ (q i).toReal := by
  obtain ⟨i,_,_,popular⟩ := fresh_pointer_entropy_loss F hF ∅ (by simp) q h
  exact ⟨i,by norm_num at popular ⊢; exact popular⟩
