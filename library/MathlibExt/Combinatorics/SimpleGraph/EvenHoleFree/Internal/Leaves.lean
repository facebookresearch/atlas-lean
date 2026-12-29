/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Exists

/-!
# Three neighbours of a vertex all of which reach an edge

Three pairwise nonadjacent neighbours of `z` attached to a connected set `W` apart from `z`, two by
two joined in `W` apart from the third one, are the first vertices of the legs of a pyramid
(`LeavesJoined.false`), and the legs of these pyramids do not all reach a fixed edge
(`EvenHoleFree.false_of_leaves`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W X : Set V} {z : V}

/- The component of `v` in `U` is connected. -/
theorem connOn_component {U : Set V} (v : V) : G.ConnOn {w | G.ReachIn U v w} := fun _ hx _ hy ↦
  (ReachIn.symm (reachIn_component hx) (.refl : G.ReachIn U v v)).trans (reachIn_component hy)

/-- Let `x`, `y`, `y'` be pairwise nonadjacent neighbours of `z`, and `a` a neighbour of `x` apart
from `z`. There are no two connected sets apart from `z` and from each other, both next to `a` and
avoiding the neighbours of `x`, one of them next to `y`, the other one next to `y'`. -/
private theorem EvenHoleFree.no_arms (hG : G.EvenHoleFree) {x y y' a : V} {F F' : Set V}
    (hzF : ∀ w ∈ F, w ≠ z ∧ ¬ G.Adj z w) (hzF' : ∀ w ∈ F', w ≠ z ∧ ¬ G.Adj z w) (hF : G.ConnOn F)
    (hF' : G.ConnOn F') (zx : G.Adj z x) (zy : G.Adj z y) (zy' : G.Adj z y')
    (xy : G.Apart [x] [y]) (xy' : G.Apart [x] [y']) (yy' : G.Apart [y] [y'])
    (za : a ≠ z ∧ ¬ G.Adj z a) (ax : G.Adj a x) (xF : ∀ w ∈ F, ¬ G.Adj w x)
    (xF' : ∀ w ∈ F', ¬ G.Adj w x) (hFF : ∀ w ∈ F, ∀ v ∈ F', w ≠ v ∧ ¬ G.Adj w v)
    (h₁ : G.Attached F y) (h₂ : G.Attached F' y') (h₃ : G.Attached F a) (h₄ : G.Attached F' a) :
    False := by
  have zA : G.Apart [z] [a] := apart_singleton.2 ⟨za.1.symm, za.2⟩
  have ne : ∀ {v}, G.Adj z v → v ≠ a := by rintro v hv rfl; exact za.2 hv
  have ay : ¬ G.Adj y a := fun h ↦ hG.not_adj_two zx zy xy zA ax h.symm
  have ay' : ¬ G.Adj y' a := fun h ↦ hG.not_adj_two zx zy' xy' zA ax h.symm
  have apx : ∀ (F : Set V) (l : List V), (∀ w ∈ F, w ≠ z ∧ ¬ G.Adj z w) → (∀ w ∈ F, ¬ G.Adj w x) →
      (∀ v ∈ l, v ∈ F) → G.Apart l [x] := by
    intro F l h1 h2 h3 v hv c hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact (h1 _ (h3 _ hv)).2 zx, h2 v (h3 v hv)⟩
  have xa : G.PathLink [x] [a] := PathLink.singleton_iff.2 ⟨ax.symm, by simp⟩
  have lx : G.PathLink [z] ([x] ++ [a]) := PathLink.singleton_iff.2 ⟨zx, zA⟩
  -- no neighbour of `z` is next to both sets
  have two : ∀ y, G.Adj z y → G.Apart [x] [y] → ¬ G.Adj y a → G.Attached F y → G.Attached F' y →
      False := by
    intro y zy xy ay h1 h2
    obtain ⟨l, il, l0, hl⟩ := exists_indList hF (ne zy) ay h1 h₃
    obtain ⟨m, im, m0, hm⟩ := exists_indList hF' (ne zy) ay h2 h₄
    have hzl := apart_of_subset hzF hl
    have hzm := apart_of_subset hzF' hm
    exact hG.no_three_arms (y := y) (a := a) (B₁ := l) (B₂ := m) (B₃ := [z, x]) il.tail im.tail
      ⟨zx, by simpa using ⟨za.1.symm, za.2⟩, ax.symm, by simp, trivial⟩
      (PathLink.of_append (A := [y]) il (by simp) (by simp))
      (PathLink.of_append (A := [y]) im (by simp) (by simp))
      (PathLink.singleton_iff.2 ⟨zy.symm, (Apart.cons_right (l₁ := [a])).2
        ⟨xy.symm, apart_singleton.2 ⟨ne zy, ay⟩⟩⟩) m0 (by simp)
      (fun v hv w hw ↦ hFF v (hl v hv) w (hm w hw))
      (Apart.cons_right.2 ⟨hzl.symm, apx F l hzF xF hl⟩)
      (Apart.cons_right.2 ⟨hzm.symm, apx F' m hzF' xF' hm⟩)
  have n₁ : ¬ G.Attached F' y := two y zy xy ay h₁
  have n₂ : ¬ G.Attached F y' := fun h ↦ two y' zy' xy' ay' h h₂
  obtain ⟨l, il, l0, hl⟩ := exists_indList hF (ne zy) ay h₁ h₃
  obtain ⟨m, im, m0, hm⟩ := exists_indList hF' (ne zy') ay' h₂ h₄
  have hzl := apart_of_subset hzF hl
  have hzm := apart_of_subset hzF' hm
  refine hG.no_three_arms (y := z) (a := a) (B₁ := [x]) (B₂ := y :: l) (B₃ := y' :: m)
    (xa.glue trivial trivial) il im lx
    (PathLink.singleton_iff.2 ⟨zy, Apart.append_right.2 ⟨hzl, zA⟩⟩)
    (PathLink.singleton_iff.2 ⟨zy', Apart.append_right.2 ⟨hzm, zA⟩⟩) (by simp) (by simp)
    (Apart.cons_right.2 ⟨xy, (apx F l hzF xF hl).symm⟩)
    (Apart.cons_right.2 ⟨xy', (apx F' m hzF' xF' hm).symm⟩)
    (.cons_cons yy' ?_ ?_ fun v hv w hw ↦ hFF v (hl v hv) w (hm w hw))
  · intro c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact (hzF' _ (hm _ hv)).2 zy, fun h ↦ n₁ ⟨v, hm v hv, h⟩⟩
  · intro v hv c hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact (hzF _ (hl _ hv)).2 zy', fun h ↦ n₂ ⟨v, hl v hv, h.symm⟩⟩

/- Let `x`, `y`, `y'` be pairwise nonadjacent neighbours of `z`, let `c ∈ W` be a neighbour of `x`,
and let `u`, `u'` be neighbours of `y` and `y'` in `W` not adjacent to `x`. If the vertices reached
in `W` from `u` and those reached from `u'`, avoiding the neighbours of `x`, are both next to `c`,
then `u'` is reached from `u` in this way. -/
theorem EvenHoleFree.reachIn_of_common (hG : G.EvenHoleFree) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w)
    {x y y' c u u' : V} (zx : G.Adj z x) (zy : G.Adj z y) (zy' : G.Adj z y') (xy : G.Apart [x] [y])
    (xy' : G.Apart [x] [y']) (yy' : G.Apart [y] [y']) (hc : c ∈ W) (hcx : G.Adj c x)
    (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hu' : u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u)
    (hyu' : G.Adj y' u') (h : G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c)
    (h' : G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u' w} c) :
    G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
  by_contra hr
  set N := {w | w ∈ W ∧ ¬ G.Adj w x} with hN
  have sub : ∀ u ∈ N, ∀ w ∈ {w | G.ReachIn N u w}, w ∈ N := fun u hu w hw ↦ ReachIn.mem hw hu
  refine hG.no_arms (F := {w | G.ReachIn N u w}) (F' := {w | G.ReachIn N u' w})
    (fun w hw ↦ hzW w (sub u hu w hw).1) (fun w hw ↦ hzW w (sub u' hu' w hw).1) (connOn_component u)
    (connOn_component u') zx zy zy' xy xy' yy' (hzW c hc) hcx (fun w hw ↦ (sub u hu w hw).2)
    (fun w hw ↦ (sub u' hu' w hw).2) ?_ ⟨u, .refl, hyu⟩ ⟨u', .refl, hyu'⟩ h h'
  intro w hw v hv
  have hv' : G.ReachIn N v u' := ReachIn.symm hv hu'
  refine ⟨?_, fun h ↦ hr ((Relation.ReflTransGen.tail hw ⟨h, sub u' hu' v hv⟩).trans hv')⟩
  rintro rfl
  exact hr (Relation.ReflTransGen.trans hw hv')

/- For three different vertices `x`, `y`, `y'` of `X`, the neighbours of `y` and of `y'` in `W` are
joined in `W` avoiding the neighbours of `x`. -/
def LeavesJoined (G : SimpleGraph V) (W X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ y' ∈ X, x ≠ y → x ≠ y' → y ≠ y' → ∀ u u', u ∈ {w | w ∈ W ∧ ¬ G.Adj w x} →
    u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x} → G.Adj y u → G.Adj y' u' →
      G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u'

private theorem LeavesJoined.noShort (hG : G.EvenHoleFree) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w)
    (h : G.LeavesJoined W X) : G.NoShortLeg W z X := by
  intro x hx y hy y' hy' t t' M M' hP hM hM' hW hW'
  have a₁ : G.Apart (y :: M) [x] :=
    (PathLink.right_part (A := y :: M) (B := [t]) hP.l₁₃ (by simp)).2
  have a₂ : G.Apart (y' :: M') [x] :=
    (PathLink.right_part (A := y' :: M') (B := [t']) hP.l₂₃ (by simp)).2
  have a₃ : G.Apart [y] [y'] := by
    have := (PathLink.right_part (A := y :: M) (B := [t]) hP.l₁₂ (by simp)).2
    exact this.mono (by simp) (by simp)
  obtain ⟨m, M, rfl⟩ := List.exists_cons_of_ne_nil hM
  obtain ⟨m', M', rfl⟩ := List.exists_cons_of_ne_nil hM'
  have hm : m ∈ W ∧ ¬ G.Adj m x := ⟨hW m (by simp), (a₁ m (by simp) x (by simp)).2⟩
  have hm' : m' ∈ W ∧ ¬ G.Adj m' x := ⟨hW' m' (by simp), (a₂ m' (by simp) x (by simp)).2⟩
  have hr :=
    h x hx y hy y' hy' (a₁ y (by simp) x (by simp)).1.symm (a₂ y' (by simp) x (by simp)).1.symm
    (a₃ y (by simp) y' (by simp)).1 m m' hm hm' hP.i₁.1 hP.i₂.1
  have sub : ∀ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} m w → w ∈ W ∧ ¬ G.Adj w x := fun w hw ↦
    ReachIn.mem hw hm
  exact hP.no_short_leg hG (U := {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} m w}) (connOn_component m)
    (fun w hw ↦ hzW w (sub w hw).1) (fun w hw ↦ (sub w hw).2) ⟨m, by simp, .refl⟩ ⟨m', by simp, hr⟩

/- **Three leaves.** Three pairwise nonadjacent neighbours of `z` attached to `W`, two by two joined
in `W` apart from the third one, are the first vertices of the legs of a pyramid. -/
theorem LeavesJoined.false (hG : G.EvenHoleFree) (hW : G.ConnOn W)
    (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) {x₁ x₂ x₃ : V} (z₁ : G.Adj z x₁) (z₂ : G.Adj z x₂)
    (z₃ : G.Adj z x₃) (x₁₂ : G.Apart [x₁] [x₂]) (x₂₃ : G.Apart [x₂] [x₃]) (x₃₁ : G.Apart [x₃] [x₁])
    (hatt : ∀ x ∈ ({x₁, x₂, x₃} : Set V), G.Attached W x) (hJ : G.LeavesJoined W {x₁, x₂, x₃})
    (hno : G.NoPyramidIn W z {x₁, x₂, x₃}) : False := by
  have m₁ : x₁ ∈ ({x₁, x₂, x₃} : Set V) := by simp
  have m₂ : x₂ ∈ ({x₁, x₂, x₃} : Set V) := by simp
  have m₃ : x₃ ∈ ({x₁, x₂, x₃} : Set V) := by simp
  have n₁₂ := (apart_singleton.1 x₁₂).1
  have n₂₃ := (apart_singleton.1 x₂₃).1
  have n₃₁ := (apart_singleton.1 x₃₁).1
  have link : ∀ x ∈ ({x₁, x₂, x₃} : Set V), ∀ y ∈ ({x₁, x₂, x₃} : Set V),
      ∀ y' ∈ ({x₁, x₂, x₃} : Set V), G.Adj z x → G.Adj z y → G.Adj z y' → G.Apart [y] [x] →
      G.Apart [y'] [x] → y ≠ y' →
      ∃ U ⊆ W, G.ConnOn U ∧ (∀ w ∈ U, ¬ G.Adj w x) ∧ G.Attached U y ∧ G.Attached U y' := by
    intro x hx y hy y' hy' zx zy zy' h1 h2 h3
    obtain ⟨u, hu, hyu⟩ := hatt y hy
    obtain ⟨u', hu', hyu'⟩ := hatt y' hy'
    have hz : ∀ w ∈ W, G.Apart [z] [w] := fun w hw ↦
      apart_singleton.2 ⟨(hzW w hw).1.symm, (hzW w hw).2⟩
    have nu := hG.not_adj_two zy zx h1 (hz u hu) hyu.symm
    have nu' := hG.not_adj_two zy' zx h2 (hz u' hu') hyu'.symm
    have hr :=
      hJ x hx y hy y' hy' (apart_singleton.1 h1).1.symm (apart_singleton.1 h2).1.symm h3 u u'
      ⟨hu, nu⟩ ⟨hu', nu'⟩ hyu hyu'
    have sub : ∀ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w → w ∈ W ∧ ¬ G.Adj w x := fun w hw ↦
      ReachIn.mem hw ⟨hu, nu⟩
    exact ⟨{w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w}, fun w hw ↦ (sub w hw).1,
      connOn_component u,
      fun w hw ↦ (sub w hw).2, ⟨u, .refl, hyu⟩, ⟨u', hr, hyu'⟩⟩
  obtain ⟨U₁, w₁, c₁, n₁, a₁, b₁⟩ := link x₁ m₁ x₂ m₂ x₃ m₃ z₁ z₂ z₃ x₁₂.symm x₃₁ n₂₃
  obtain ⟨U₂, w₂, c₂, n₂, a₂, b₂⟩ := link x₂ m₂ x₁ m₁ x₃ m₃ z₂ z₁ z₃ x₁₂ x₂₃.symm n₃₁.symm
  obtain ⟨U₃, w₃, c₃, n₃, a₃, b₃⟩ := link x₃ m₃ x₁ m₁ x₂ m₂ z₃ z₁ z₂ x₃₁.symm x₂₃ n₁₂
  exact hno.false hG (hJ.noShort hG hzW) hW hzW m₁ m₂ m₃ z₁ z₂ z₃ x₁₂ x₂₃ x₃₁
    c₁ w₁ n₁ a₁ b₁ c₂ w₂ n₂
    a₂ b₂ c₃ w₃ n₃ a₃ b₃

/- Let `x₁`, `x₂`, `x₃` be pairwise nonadjacent neighbours of `z` attached to `W`, two by two joined
in `W` apart from the third one. It is impossible that, in every pyramid with apex `z` whose second
leg starts at one of them and whose first leg is clear, the second leg reaches the edge `a b`. -/
theorem EvenHoleFree.false_of_leaves (hG : G.EvenHoleFree) (hW : G.ConnOn W)
    (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) {a b x₁ x₂ x₃ : V} (ha : a ∈ W) (hb : b ∈ W)
    (hab : G.Adj a b) (z₁ : G.Adj z x₁) (z₂ : G.Adj z x₂) (z₃ : G.Adj z x₃)
    (x₁₂ : G.Apart [x₁] [x₂]) (x₂₃ : G.Apart [x₂] [x₃]) (x₃₁ : G.Apart [x₃] [x₁])
    (hatt : ∀ x ∈ ({x₁, x₂, x₃} : Set V), G.Attached W x) (hJ : G.LeavesJoined W {x₁, x₂, x₃})
    (hR : ∀ {y₁ y₂ y₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
      G.IsPyramidIn W z (y₁ :: E₁) t₁ (y₂ :: E₂) t₂ (y₃ :: E₃) t₃ → y₂ ∈ ({x₁, x₂, x₃} : Set V) →
        G.IsClearLeg W (y₁ :: E₁) t₁ (y₂ :: E₂) t₂ (y₃ :: E₃) t₃ → G.LegReaches W t₁ y₂ E₂ a b) :
    False :=
  hJ.false hG hW hzW z₁ z₂ z₃ x₁₂ x₂₃ x₃₁ hatt fun h1 h2 h3 S ↦
    S.false_of_reach hG (X := {x₁, x₂, x₃}) ha hb hab (fun S' _ h _ C ↦ hR S' h C) h1 h2 h3

/- Let `x` and `t` be apart. If the neighbours of `x` in `W` do not form a clique, then one of them
is apart from `t`. -/
theorem EvenHoleFree.exists_far (hG : G.EvenHoleFree) {x t : V} (hxt : x ≠ t ∧ ¬ G.Adj x t)
    (h : ¬ G.IsClique {v | v ∈ W ∧ G.Adj x v}) : ∃ v ∈ W, G.Adj x v ∧ v ≠ t ∧ ¬ G.Adj t v := by
  by_contra! hc
  refine h fun u hu v hv huv ↦ ?_
  have key : ∀ v, v ∈ W → G.Adj x v → G.Adj t v := fun v hv h ↦
    hc v hv h (by rintro rfl; exact hxt.2 h)
  exact (hG.not_square hu.2 (key u hu.1 hu.2).symm (key v hv.1 hv.2) hv.2.symm
    hxt.1 huv).resolve_left
    hxt.2

end SimpleGraph
