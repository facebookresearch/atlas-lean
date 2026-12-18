/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.GuardedFragment

namespace MathlibExt.Logic.GuardedFragmentTest

open FirstOrder FirstOrder.Language MathlibExt.Logic.GuardedFragmentWanted

variable {L : Language.{0, 0}} [L.IsRelational]

-- Every atom whose free names lie in the pool belongs to the fragment when no symbol is
-- restricted to guards.
example (V : Set ℕ) (T : Set (L.Relations 2)) (singleton : Bool) (p : L.Formula ℕ)
    (hp : p.IsAtomic) (hV : (↑p.freeVarFinset : Set ℕ) ⊆ V) :
    p ∈ (guardedFragment.{0, 0, 0} L).val.fragment V T false singleton :=
  ((guardedFragment.{0, 0, 0} L).property.1 V T false singleton).1.1 p hp hV
    (fun h => absurd h Bool.false_ne_true)

-- The fragment is closed under negation.
example (V : Set ℕ) (T : Set (L.Relations 2)) (guardsOnly singleton : Bool) (p : L.Formula ℕ)
    (hp : p ∈ (guardedFragment.{0, 0, 0} L).val.fragment V T guardsOnly singleton) :
    p.not ∈ (guardedFragment.{0, 0, 0} L).val.fragment V T guardsOnly singleton :=
  ((guardedFragment.{0, 0, 0} L).property.1 V T guardsOnly singleton).1.2.1 p hp

-- A satisfiable formula is a member of the chosen fragment.
example (finite : Bool) (S : Set (L.Formula ℕ)) (T : Set (L.Relations 2))
    (f : Option (L.Relations 2)) (p : L.Formula ℕ)
    (h : (guardedFragment.{0, 0, 0} L).val.satisfiable finite S T f p) : p ∈ S :=
  (((guardedFragment.{0, 0, 0} L).property.2.2.2 finite S T f p).mp h).1

end MathlibExt.Logic.GuardedFragmentTest
