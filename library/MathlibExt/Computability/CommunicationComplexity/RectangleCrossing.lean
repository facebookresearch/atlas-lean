/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Crossing criterion for a combinatorial rectangle.** A subset $S$ of a two-party input
space $X\times Y$ is a rectangle exactly when, for every two points of $S$, the two points
obtained by exchanging their second coordinates belong to $S$ as well. This includes the empty
rectangle.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
T. Roughgarden, [*Communication Complexity (for Algorithm
Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §4.2.4, p. 56, characterizes
rectangles by closure under exchanging coordinates. The set-theoretic equivalence, including
the empty set, is proved here. -/
theorem exists_rectangle_iff_crossing {X Y : Type*} (S : Set (X × Y)) :
    (∃ R : Rectangle X Y, R.points = S) ↔
      ∀ p ∈ S, ∀ q ∈ S, (p.1, q.2) ∈ S ∧ (q.1, p.2) ∈ S := by
  constructor
  · rintro ⟨R, rfl⟩ p hp q hq
    exact ⟨⟨hp.1, hq.2⟩, ⟨hq.1, hp.2⟩⟩
  · intro h
    refine ⟨(Prod.fst '' S, Prod.snd '' S), ?_⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
      exact (h p hp q hq).1
    · intro hp
      exact ⟨⟨(x, y), hp, rfl⟩, ⟨(x, y), hp, rfl⟩⟩

end MathlibExt.Computability.CommunicationComplexity
