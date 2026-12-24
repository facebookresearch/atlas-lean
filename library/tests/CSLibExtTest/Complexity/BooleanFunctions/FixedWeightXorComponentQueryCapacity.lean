/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FixedWeightXorComponentQueryCapacity
public meta import CSLibExt.Complexity.BooleanFunctions.FixedWeightXorComponentQueryCapacity

import Mathlib.Tactic
open SliceComponents Finset
private def signature (s : Finset (Fin 4)) := (answer s 1 2, answer s 2 3)
example : ∀ i j : Fin 4, signature {i}=signature {j} → i=j := by decide
example : answer ({0,1} : Finset (Fin 4)) 1 2 = answer {2,3} 1 2 ∧
    answer ({0,1} : Finset (Fin 4)) 2 3 = answer {2,3} 2 3 := by decide
example : ¬∃ x : Fin 3 → ℕ, (∀ i j,i≠j → 1≤x i+x j) ∧ (∑ i,(2*x i+1))=5 := by
  rintro ⟨x,h,sz⟩; have a:=h 0 1 (by decide); have b:=h 0 2 (by decide); have c:=h 1 2 (by decide)
  simp [Fin.sum_univ_succ] at sz; omega
