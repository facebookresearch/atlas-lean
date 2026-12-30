/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.StrictQueues
import Mathlib.Order.Prod.Lex.Basic

/-! # Layer-major order with bags sorted by their parent anchors -/

namespace PlanarQueueNumber

/-- **Order of layered bags.** An order respecting the layers, the within-bag ranks, and the order
of parent anchors. -/
public structure BagOrder {V B : Type*} (depth : V → ℕ) (part : V → B) (loc : V → ℕ) (anchor : B →
    V) where
  /-- **Global position.** Global vertex position. -/
  pos : V → ℕ
  /-- **Distinct positions.** Global positions are injective. -/
  inj : Function.Injective pos
  /-- **Layer order.** Earlier layers precede later layers. -/
  before : ∀ {u v}, depth u < depth v → pos u < pos v
  /-- **Monotonicity of layers.** Position order cannot decrease layer. -/
  nondec : ∀ {u v}, pos u < pos v → depth u ≤ depth v
  /-- **Order inside a bag.** Within one bag of a layer, order agrees with the local ranks. -/
  within : ∀ {u v}, depth u = depth v → part u = part v → (pos u < pos v ↔ loc u < loc v)
  /-- **Bag intervals.** Distinct bags in a layer occupy disjoint consecutive blocks. -/
  blocks : ∀ {a b x y}, depth a = depth b → depth x = depth a → depth y = depth b →
    part x = part a → part y = part b → part a ≠ part b → pos a < pos b → pos x < pos y
  /-- **Order of child bags.** The order of unequal anchors strictly orders their bags in the
  following layer. -/
  children : ∀ {x y}, depth x = depth (anchor (part x)) + 1 → depth y = depth (anchor
    (part y)) + 1 →
    pos (anchor (part x)) < pos (anchor (part y)) → pos x < pos y

/-- **Extending the orders of the bags.** On finite vertex and bag types, injective local ranks
within each bag extend to a layer-major order; bags in a layer are sorted by their anchors'
positions in the preceding layer. -/
public noncomputable def BagOrder.make {V B : Type*} [Fintype V] [Fintype B] (depth : V → ℕ)
    (part : V → B) (loc : V → ℕ) (anchor : B → V)
    (injective : ∀ {u v}, part u = part v → loc u = loc v → u = v) : BagOrder depth part loc
      anchor := by
  classical
  let idx (b : B) := ((Fintype.equivFin B) b).val
  let tag (old : V → ℕ) (b : B) : ℕ ×ₗ ℕ := toLex (old (anchor b),idx b)
  let code (old : V → ℕ) (v : V) : (ℕ ×ₗ ℕ) ×ₗ ℕ := toLex (tag old (part v),loc v)
  let ranks : ℕ → V → ℕ := Nat.rec (fun _ => 0) (fun _ old => rankBy (code old))
  let key (v : V) : ℕ ×ₗ ℕ := toLex (depth v,ranks (depth v+1) v)
  let pos := rankBy key
  have tagInj (old : V → ℕ) : Function.Injective (tag old) := by
    intro a b he
    exact (Fintype.equivFin B).injective (Fin.ext (congrArg (fun z => (ofLex z).2) he))
  have layerInj (n : ℕ) : Function.Injective (ranks (n+1)) := by
    apply rankBy_injective (key := code (ranks n))
    intro a b he
    exact injective (tagInj _ (congrArg (fun z => (ofLex z).1) he)) (congrArg (fun z => (ofLex z).2)
      he)
  have lt {u v : V} : pos u < pos v ↔ depth u < depth v ∨ depth u = depth v ∧
      ranks (depth u+1) u < ranks (depth v+1) v := rankBy_lt_iff.trans Prod.Lex.toLex_lt_toLex
  have inLayer (n : ℕ) {u v : V} : ranks (n+1) u < ranks (n+1) v ↔
      tag (ranks n) (part u) < tag (ranks n) (part v) ∨
      tag (ranks n) (part u) = tag (ranks n) (part v) ∧ loc u < loc v :=
    (rankBy_lt_iff (key := code (ranks n))).trans Prod.Lex.toLex_lt_toLex
  refine ⟨pos,rankBy_injective ?_,fun h => lt.mpr (Or.inl h),fun h => (lt.mp h).elim LT.lt.le
    (fun e => e.1.le),?_,?_,?_⟩
  · intro a b he
    have hd : depth a = depth b := congrArg (fun z => (ofLex z).1) he
    have h : ranks (depth a+1) a = ranks (depth b+1) b := congrArg (fun z => (ofLex z).2) he
    rw [hd] at h
    exact layerInj _ h
  · intro u v hd hb
    rw [lt,hd,inLayer,hb]; simp
  · intro a b x y hab hx hy hxa hyb hn hpos
    obtain h | ⟨_,h⟩ := lt.mp hpos
    · exact (h.ne hab).elim
    rw [hab] at h
    have hprior := (inLayer _).mp h
    refine lt.mpr (Or.inr ⟨hx.trans (hab.trans hy.symm),?_⟩)
    rw [hx,hy,hab,inLayer,hxa,hyb]
    exact Or.inl (hprior.resolve_right (fun h => hn (tagInj _ h.1)))
  · intro x y hx hy hpos
    rcases lt.mp hpos with h | ⟨hd,h⟩
    · exact lt.mpr (Or.inl (by omega))
    · have he : depth x = depth y := by omega
      refine lt.mpr (Or.inr ⟨he,?_⟩)
      rw [he,inLayer,hy]
      apply Or.inl
      apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inl (by simpa only [hd] using h)

end PlanarQueueNumber
