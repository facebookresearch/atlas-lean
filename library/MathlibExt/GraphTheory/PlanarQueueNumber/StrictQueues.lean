/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.EliminationBags

/-! # Queue orders with distinct colors at a common right endpoint -/

namespace PlanarQueueNumber

open SimpleGraph

/-- **Strict queue layout.** A queue layout in which distinct edges with the same right endpoint
have different colors. The color function is used on edges only, with the left endpoint first. -/
public structure StrictQueues {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- **Vertex position.** Position in the layout order. -/
  pos : V → ℕ
  /-- **Edge color.** Color assigned to a left-to-right edge. -/
  col : V → V → ℕ
  /-- **Distinct positions.** Positions distinguish vertices. -/
  inj : Function.Injective pos
  /-- **Color bound.** Each edge gets a color smaller than $k$. -/
  bound : ∀ {a b}, G.Adj a b → pos a < pos b → col a b < k
  /-- **Nested edges.** Nested edges have different colors. -/
  nest : ∀ {a b c d}, G.Adj a d → G.Adj b c → pos a < pos b → pos b < pos c → pos c < pos d →
    col a d ≠ col b c
  /-- **Common right endpoint.** Two edges arriving from the left at one vertex have different
  colors. -/
  right : ∀ {a b d}, G.Adj a d → G.Adj b d → pos a < pos b → pos b < pos d → col a d ≠ col b d

/-- **Queue layouts within bags.** Strict queues for the individual bags, expressed in the common
ambient vertex type. Local positions need not distinguish vertices of different bags. -/
public structure BagQueues {V B : Type*} (G : SimpleGraph V) (part : V → B) (k : ℕ) where
  /-- **Local position.** Local position inside a bag. -/
  pos : V → ℕ
  /-- **Local edge color.** Intrabag edge color, with the left endpoint first. -/
  col : V → V → ℕ
  /-- **Distinct positions within a bag.** Local positions are injective within each bag. -/
  inj : ∀ {a b}, part a = part b → pos a = pos b → a = b
  /-- **Local color bound.** Intrabag colors are smaller than $k$. -/
  bound : ∀ {a b}, part a = part b → G.Adj a b → pos a < pos b → col a b < k
  /-- **Nested edges within a bag.** Nested edges within one bag have distinct local colors. -/
  nest : ∀ {a b c d}, part a = part b → part a = part c → part a = part d → G.Adj a d → G.Adj b c →
    pos a < pos b → pos b < pos c → pos c < pos d → col a d ≠ col b c
  /-- **Common right endpoint within a bag.** Edges in one bag with a common right endpoint have
  distinct local colors. -/
  right : ∀ {a b d}, part a = part b → part a = part d → G.Adj a d → G.Adj b d →
    pos a < pos b → pos b < pos d → col a d ≠ col b d

-- Local layouts of all the induced bag graphs give positions and edge colors on their union.
public noncomputable def BagQueues.ofLayouts {V B : Type*} {G : SimpleGraph V} {part : V → B}
    {k : ℕ}
    (Q : ∀ b, StrictQueues (G.induce {v | part v = b}) k) : BagQueues G part k := by
  classical
  let pos v := (Q (part v)).pos ⟨v,rfl⟩
  let col u v := if h : part v = part u then (Q (part u)).col ⟨u,rfl⟩ ⟨v,h⟩ else 0
  have posAt {v : V} {b : B} (hv : part v = b) : pos v = (Q b).pos ⟨v,hv⟩ := by subst b; rfl
  have colAt {u v : V} {b : B} (hu : part u = b) (hv : part v = b) :
      col u v = (Q b).col ⟨u,hu⟩ ⟨v,hv⟩ := by subst b; exact dite_eq_left hv
  refine ⟨pos,col,?_,?_,?_,?_⟩
  · intro a b hb he
    exact congrArg Subtype.val ((Q (part a)).inj ((posAt rfl).symm.trans (he.trans
      (posAt hb.symm))))
  · intro a b hb hab hp
    rw [colAt rfl hb.symm]
    exact (Q _).bound hab (by simpa only [← posAt] using hp)
  · intro a b c d hb hc hd had hbc h₁ h₂ h₃
    rw [colAt rfl hd.symm,colAt hb.symm hc.symm]
    exact (Q (part a)).nest (a := ⟨a,rfl⟩) (b := ⟨b,hb.symm⟩) (c := ⟨c,hc.symm⟩) (d := ⟨d,hd.symm⟩)
      had hbc (by simpa only [← posAt] using h₁) (by simpa only [← posAt] using h₂)
      (by simpa only [← posAt] using h₃)
  · intro a b d hb hd had hbd h₁ h₂
    rw [colAt rfl hd.symm,colAt hb.symm hd.symm]
    exact (Q (part a)).right (a := ⟨a,rfl⟩) (b := ⟨b,hb.symm⟩) (d := ⟨d,hd.symm⟩)
      had hbd (by simpa only [← posAt] using h₁) (by simpa only [← posAt] using h₂)

/-- **Parent anchors.** Global ordering only needs these facts about the rightmost parent
neighbors of the bags. -/
public structure BagAnchors {V B : Type*} (G : SimpleGraph V) (depth : V → ℕ) (part : V → B)
    {k : ℕ} (Q : BagQueues G part k) where
  /-- **Parent anchor.** Parent anchor of a bag; arbitrary on root bags. -/
  anchor : B → V
  /-- **Layer span.** Edges do not skip a layer. -/
  span : ∀ {u v}, G.Adj u v → depth v ≤ depth u + 1
  /-- **Same-layer edges.** An edge in one layer stays within one bag. -/
  same : ∀ {u v}, G.Adj u v → depth u = depth v → part u = part v
  /-- **Lower neighbors.** An edge from an earlier layer starts in the same layer and bag as its
  anchor, at or before that anchor. When distinct from the anchor, the starting vertex is adjacent
  to it. -/
  lower : ∀ {u v}, G.Adj u v → depth u < depth v →
    depth (anchor (part v)) = depth u ∧ part (anchor (part v)) = part u ∧
    Q.pos u ≤ Q.pos (anchor (part v)) ∧ (u ≠ anchor (part v) → G.Adj u (anchor (part v)))

/-- **Anchors from an elimination order.** Rightmost neighbors in the preceding layer are anchors
for the elimination bags. -/
public noncomputable def BoundedElimination.anchors {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k t : ℕ}
    (E : BoundedElimination G k) (Q : BagQueues G E.bag t) : BagAnchors G E.layer E.bag Q := by
  classical
  let S (b : V) := Finset.univ.filter (fun p => ∃ x, E.bag x = b ∧ G.Adj x p ∧
    E.layer p < E.layer x)
  let anchor b := if h : (S b).Nonempty then ((S b).exists_max_image Q.pos h).choose else b
  refine ⟨anchor,fun h => ?_,fun h eq => E.same_layer_bag h eq,?_⟩
  · rcases lt_or_gt_of_ne (E.injective.ne h.ne) with hr | hr
    · exact (E.layers_of_later_edge h hr).1.trans (Nat.le_succ _)
    · exact (E.layers_of_later_edge h.symm hr).2
  · intro u v huv hL
    have mem : u ∈ S (E.bag v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl,huv.symm,hL⟩
    have hn : (S (E.bag v)).Nonempty := ⟨u,mem⟩
    have hm := ((S (E.bag v)).exists_max_image Q.pos hn).choose_spec
    have eq : anchor (E.bag v) = _ := dite_eq_left hn
    obtain ⟨w,hw,hwa,hLa⟩ := (Finset.mem_filter.mp hm.1).2
    have hLay : E.layer w = E.layer v := (E.bag_spec w).1.symm.trans ((congrArg E.layer hw).trans
      (E.bag_spec v).1)
    have hn₁ := (E.layers_of_later_edge huv.symm (E.deeper_earlier huv.symm hL)).2
    have hn₂ := (E.layers_of_later_edge hwa (E.deeper_earlier hwa hLa)).2
    have sameL : E.layer ((S (E.bag v)).exists_max_image Q.pos hn).choose = E.layer u := by omega
    rw [eq]
    refine ⟨sameL,?_,hm.2 u mem,fun hne => E.parent_clique hw.symm huv.symm hwa hL hLa hne⟩
    by_cases he : u = ((S (E.bag v)).exists_max_image Q.pos hn).choose
    · rw [he]
    · exact E.same_layer_bag (E.parent_clique hw.symm huv.symm hwa hL hLa he).symm sameL

end PlanarQueueNumber
