/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Arcs

/-!
# Four arcs around an index square

Suppose four arcs meet in cyclic order and each starts outside its own
allowed interior. If adding each start to its interior gives pairwise
disjoint regions, the concatenated walk is simple. For the coloring from
`Follow.polygon`, the corner turns agree if the neighbors reached by unused
rays at all four corners lie off the walk and share one color.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase

/-- A listed walk, simple on its starting sites, occupying only `S`. -/
private def Inside (l : List Foot) (S : Set (ℤ × ℤ)) : Prop :=
  (l.map Foot.site).Nodup ∧ ∀ p ∈ l.map Foot.site, p ∈ S

variable {x y z w : ℤ × ℤ} {i j k r a b c d : Fin 4} {s t u v : ℤ}
  {U V W X : Set (ℤ × ℤ)}

private theorem Inside.join {l m : List Foot} (h : Inside l U) (g : Inside m V)
    (hd : Disjoint U V) : Inside (l ++ m) (U ∪ V) := by
  unfold Inside
  rw [List.map_append, List.nodup_append']
  refine ⟨⟨h.1, g.1, fun p hp hq => Set.disjoint_left.mp hd (h.2 p hp) (g.2 p hq)⟩,
    fun p hp => ?_⟩
  exact (List.mem_append.mp hp).imp (h.2 p) (g.2 p)

private theorem Arc.side (h : Arc x y i j t U) (hx : x ∉ U) (k : Fin 4) :
    ∃ l : List Foot, Follow l (x, k) (y, j) ∧ (l.map Foot.angle).sum = ons_turnPow k i + t ∧
      Inside l (insert x U) ∧ (⟨x, k, i⟩ : Foot) ∈ l := by
  obtain ⟨l, hf, ha, hn, hl⟩ := h
  refine ⟨⟨x, k, i⟩ :: l, ⟨rfl, hf⟩, by simp [ha, Foot.angle], ⟨?_, ?_⟩, by simp⟩
  · exact List.nodup_cons.mpr ⟨fun hh => hx (hl _ hh), hn⟩
  · intro p hp
    exact (List.mem_cons.mp hp).imp_right (hl p)

/-- Every unused ray at a turn from `i` to `j` at `x` reaches a neighbor
outside the walk `l` having color `p` under `f`. -/
def Outside (l : List Foot) (f : ℤ × ℤ → ZMod 2) (p : ZMod 2) (x : ℤ × ℤ)
    (i j : Fin 4) : Prop :=
  ∀ k, k ≠ i + 2 → k ≠ j → x + stepOf k ∉ l.map Foot.site ∧ f (x + stepOf k) = p

/-- Four cyclically matching arcs with each start outside its own allowed interior and
pairwise disjoint start-inclusive regions admit a list of steps supported in their union
and a stable coloring off that list. If one outside color works at all four corners,
their turns agree, have magnitude one, and the sum of the arc turns and corner turns is
four or minus four. -/
theorem Arc.square (h₁ : Arc x y i a s U) (h₂ : Arc y z j b t V)
    (h₃ : Arc z w k c u W) (h₄ : Arc w x r d v X)
    (hx : x ∉ U) (hy : y ∉ V) (hz : z ∉ W) (hw : w ∉ X)
    (h₁₂ : Disjoint (insert x U) (insert y V))
    (h₁₃ : Disjoint (insert x U) (insert z W))
    (h₁₄ : Disjoint (insert x U) (insert w X))
    (h₂₃ : Disjoint (insert y V) (insert z W))
    (h₂₄ : Disjoint (insert y V) (insert w X))
    (h₃₄ : Disjoint (insert z W) (insert w X)) :
    ∃ l f, Stable l f ∧
      (∀ p ∈ l.map Foot.site, p ∈ insert x U ∪ insert y V ∪ insert z W ∪ insert w X) ∧
      ∀ p, Outside l f p x d i → Outside l f p y a j → Outside l f p z b k →
        Outside l f p w c r →
        let o := ons_turnPow d i
        (o = 1 ∨ o = -1) ∧ ons_turnPow a j = o ∧ ons_turnPow b k = o ∧ ons_turnPow c r = o ∧
          (s + t + u + v + 4 * o = 4 ∨ s + t + u + v + 4 * o = -4) := by
  obtain ⟨l, fl, al, il, ml⟩ := h₁.side hx d
  obtain ⟨m, fm, am, im, mm⟩ := h₂.side hy a
  obtain ⟨n, fn', an, in', mn⟩ := h₃.side hz b
  obtain ⟨q, fq, aq, iq, mq⟩ := h₄.side hw c
  have hi := ((il.join im h₁₂).join in' (Set.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩)).join iq
    (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h₁₄, h₂₄⟩, h₃₄⟩)
  have hlen : 3 ≤ (l ++ m ++ n ++ q).length := by
    simp only [List.length_append]
    have := List.length_pos_of_mem ml
    have := List.length_pos_of_mem mm
    have := List.length_pos_of_mem mn
    omega
  obtain ⟨ht, f, e, hf, he⟩ := (((fl.join fm).join fn').join fq).polygon hi.1 hlen
  refine ⟨_, f, hf, hi.2, fun p ox oy oz ow => ?_⟩
  have ax := he ⟨x, d, i⟩ (by simp [ml]) p ox
  have ay := he ⟨y, a, j⟩ (by simp [mm]) p oy
  have az := he ⟨z, b, k⟩ (by simp [mn]) p oz
  have aw := he ⟨w, c, r⟩ (by simp [mq]) p ow
  simp only [Foot.angle] at ax ay az aw
  simp only [List.map_append, List.sum_append, al, am, an, aq] at ht
  dsimp only
  split at ax <;> split at ay <;> split at az <;> split at aw <;> first | contradiction | omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
