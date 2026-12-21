/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

/-! # Tests for rectangle-DAGs -/

namespace MathlibExt.Computability.CommunicationComplexity

private def diamondChildren (v : Fin 4) : Finset (Fin 4) :=
  if v = 0 then {1, 2} else if v = 3 then ∅ else {3}

private def fullRectangle : Rectangle Bool Bool := (Set.univ, Set.univ)

-- A diamond has a shared sink. Both root children cover the same inputs, so a
-- disjointness requirement would reject this valid DAG.
private def diamond : RectangleDAG (Fin 4) Bool Bool Bool (fun _ _ o => o = true) where
  root := 0
  children := diamondChildren
  wf := by
    refine Subrelation.wf ?_ (measure (fun v : Fin 4 => 3 - v.val)).wf
    intro u v h
    exact (by decide +kernel : ∀ a b : Fin 4,
      a ∈ diamondChildren b → 3 - a.val < 3 - b.val) u v h
  root_noIncoming := by
    exact (by decide +kernel : ∀ v : Fin 4, (0 : Fin 4) ∉ diamondChildren v)
  children_card_le := by
    exact (by decide +kernel : ∀ v : Fin 4, (diamondChildren v).card ≤ 2)
  label _ := fullRectangle
  root_full := by simp [fullRectangle, Rectangle.points]
  cover := by
    intro v h p hp
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu, hp⟩
  output _ _ := true
  output_valid := by
    intro v hv x y hxy
    rfl

example : diamond.size = 4 := by decide +kernel

example : (3 : Fin 4) ∈ diamond.children 1 ∧ (3 : Fin 4) ∈ diamond.children 2 := by
  decide +kernel

example : ∃ p : Protocol Bool Bool, ∀ x y, p.eval x y = true := diamond.exists_protocol

-- In this cover Alice cannot choose a child from her coordinate alone, since
-- either value of Bob's coordinate is possible for the same Alice input.
private def bobFalse : Rectangle Bool Bool := (Set.univ, {false})
private def bobTrue : Rectangle Bool Bool := (Set.univ, {true})

example : ¬ ∃ ask : Bool → Bool, ∀ x y, (x, y) ∈ fullRectangle.points →
    (x, y) ∈ (if ask x then bobTrue else bobFalse).points := by
  rintro ⟨ask, h⟩
  have h0 := h false false (by simp [fullRectangle, Rectangle.points])
  have h1 := h false true (by simp [fullRectangle, Rectangle.points])
  cases hbit : ask false <;> simp_all [bobFalse, bobTrue, Rectangle.points]

example : ∃ ask : Bool → Bool, ∀ x y, (x, y) ∈ fullRectangle.points →
    (x, y) ∈ (if ask y then bobTrue else bobFalse).points := by
  refine ⟨id, ?_⟩
  intro x y _
  cases y <;> simp [bobFalse, bobTrue, Rectangle.points]

end MathlibExt.Computability.CommunicationComplexity
