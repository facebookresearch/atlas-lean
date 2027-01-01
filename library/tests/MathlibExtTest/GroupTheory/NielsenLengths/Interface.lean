/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Interface

/-!
# Signed triples, star sums and a disjoint suffix
-/

namespace MathlibExt.NielsenLengths

variable {s : Sequence} {l : Filter ℕ} {D : Cost}

example (h : s.Limits l D) (ha : s.Apart l) :
    Alignments.family D (some false) none none (2,23) =
      Alignments.family D (some false) none none (23,2) := by
  exact (Sequence.form_of_apart h ha).symm ((3,true),(4,false),(5,true),2)
    ((3,false),(7,true),(8,true),23)

example (h : s.Limits l D) (ha : s.Apart l) :
    0 ≤ Alignments.family D (some true) (some true) (some true) (23,23) := by
  have ht := (Sequence.form_of_apart h ha).pos [(1,(0,true),(0,true),(0,true),23)]
  simpa [triples, labeled, overlap] using ht

example (h : s.Limits l D) : starValue D 1 = 0 :=
  (Sequence.apart_and_equations h).2.1 1 (Or.inr rfl)

example (h : s.Limits l D) :
    cost D [initial,initial,((2,false),(4,true))] + cost D [initial] =
      cost D [initial,initial] + cost D [initial,((2,false),(4,true))] := by
  have eq := (Sequence.apart_and_equations h).2.2 initial initial ((2,false),(4,true))
    (by unfold Four initial; decide)
  linarith

end MathlibExt.NielsenLengths
