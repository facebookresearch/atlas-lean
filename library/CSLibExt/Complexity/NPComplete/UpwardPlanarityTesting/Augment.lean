/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Encoding
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Incidences
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Reading
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Soundness
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Data.Fintype.Sum

/-!
# From a tiled grid to an ordered drawing

Binary exactness and connectivity across sides force each vertex link to be connected.
Count one unit at a mixed angle and two at each of the two unmarked vertices on the
outer face. The resulting switch system gives an acyclic orientation. Number the
vertices in a topological order and straighten the resulting ordered triangular map.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces Finset Grid Grid.Patch

variable {V : Type} [Fintype V] {F : V → V → V → Prop} {D : V → V → Prop} {a c x y z : V}

private theorem around (h : Cover F D a c) (y : V) {i j : V} (g : F x i j) :
    Relation.ReflTransGen (F x) y i ↔ Relation.ReflTransGen (F x) y j := by
  classical
  let R (v : V) := Edge F x v ∧ Relation.ReflTransGen (F x) y v
  let f (v : Subtype R) : Subtype R :=
    ⟨v.property.1.choose, h.rev ⟨_, h.rot (h.rot v.property.1.choose_spec)⟩,
      v.property.2.tail v.property.1.choose_spec⟩
  have step (v : Subtype R) : F x v (f v) := v.property.1.choose_spec
  have inj : Function.Injective f := by
    intro u v eq
    have m := step u
    rw [eq] at m
    exact Subtype.ext (h.unique (h.rot (h.rot m)) (h.rot (h.rot (step v))))
  refine ⟨fun p => p.tail g, fun p => ?_⟩
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj ⟨j, h.rev ⟨_, h.rot (h.rot g)⟩, p⟩
  have u := step t
  rw [ht] at u
  have same : t.val = i := h.unique (h.rot (h.rot u)) (h.rot (h.rot g))
  exact same ▸ t.property.2

private theorem spherical (h : Cover F D a c) (exactness : ∀ l, Flat F l →
    ∃ p : V → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y))) : Sphere F := by
  classical
  refine ⟨h.rot, h.ne, h.unique, h.rev, ?_, exactness⟩
  intro x y z e g
  let r := Relation.ReflTransGen (F x) y
  let l (i j : V) := if i = x then r j else if j = x then r i else True
  have flat : Flat F l := by
    constructor
    · intro i j _; unfold l; split_ifs <;> grind
    · intro i j k t
      have ij := h.ne t
      have jk := h.ne (h.rot t)
      have ki := h.ne (h.rot (h.rot t))
      by_cases u : i = x
      · subst i; have := around h y t; unfold l r; grind
      by_cases v : j = x
      · subst j; have := around h y (h.rot t); unfold l r; grind
      by_cases w : k = x
      · subst k; have := around h y (h.rot (h.rot t)); unfold l r; grind
      simp [l, u, v, w]
  obtain ⟨p, hp⟩ := exactness l flat
  have off (i j : V) (m : Edge F i j) (hi : i ≠ x) (hj : j ≠ x) : p i ↔ p j :=
    (hp m).mp (by simp [l, hi, hj])
  let q (i j : V) := if i = x then p j else p i
  have sym (i j : V) (m : Edge F i j) : q i j ↔ q j i := by
    unfold q
    split_ifs <;> first | rfl | exact off _ _ m (by assumption) (by assumption) | grind
  have step (i j k : V) (t : F i j k) : q i j ↔ q j k := by
    have ij := h.ne t
    have jk := h.ne (h.rot t)
    have ki := h.ne (h.rot (h.rot t))
    have := off i j ⟨_, t⟩
    have := off k i ⟨_, h.rot (h.rot t)⟩
    unfold q; split_ifs <;> grind
  have yz : p y ↔ p z := by simpa [q] using h.dual q sym step e g
  have ry : l x y := by simpa [l, r] using Relation.ReflTransGen.refl (r := F x) (a := y)
  have rz := (hp g).mpr (((hp e).mp ry).trans yz)
  simpa [l, r] using rz

private theorem switches (h : Cover F D a c) {r : V} (t : F a c r) :
    ∃ w, Switches F D w a c r := by
  classical
  let w (i j : V) : ℤ := (if Mid F D i j then 1 else 0) +
    (if i = a ∧ j = c then 2 else 0) + (if i = c ∧ j = r then 2 else 0)
  have ac := h.ne t
  have cr := h.ne (h.rot t)
  have ra := h.ne (h.rot (h.rot t))
  refine ⟨w, ⟨t, ?_, ?_⟩, ?_, ?_⟩
  · intro i _
    have full : weight F w (fun _ _ => True) i = ∑ j, w i j := by
      refine sum_congr rfl fun j _ => ?_
      by_cases e : Edge F i j
      · simp [e]
      have m : ¬Mid F D i j := fun ⟨k, g, _⟩ => e ⟨k, g⟩
      have n : ¬(i = a ∧ j = c) := by rintro ⟨rfl,rfl⟩; exact e ⟨_, t⟩
      have u : ¬(i = c ∧ j = r) := by rintro ⟨rfl,rfl⟩; exact e ⟨_, h.rot t⟩
      simp only [e, w, m, n, u, false_and, ↓reduceIte, add_zero]
    have marks : (∑ j, if Mid F D i j then (1 : ℤ) else 0) = (load F D i : ℤ) := by
      simp [load]
    rw [full]
    simp only [w, sum_add_distrib, marks, h.count]
    by_cases ha : i = a
    · subst i; simp [ac]
    by_cases hc : i = c
    · subst i; simp [ac.symm]
    simp [ha, hc]
  · intro i j k f
    have first (x y z : V) (g : F x y z) (u : x = a) (v : y = c) : z = r := by
      subst x y; exact h.unique g t
    have second (x y z : V) (g : F x y z) (u : x = c) (v : y = r) : z = a := by
      subst x y; exact h.unique g (h.rot t)
    have main : (if Mid F D i j then (1 : ℤ) else 0) + (if Mid F D j k then 1 else 0) +
        (if Mid F D k i then 1 else 0) = 1 := by
      rcases h.one f with ⟨p,q,s⟩ | ⟨p,q,s⟩ | ⟨p,q,s⟩ <;> simp [p,q,s]
    have := first i j k f
    have := first j k i (h.rot f)
    have := first k i j (h.rot (h.rot f))
    have := second i j k f
    have := second j k i (h.rot f)
    have := second k i j (h.rot (h.rot f))
    unfold w
    grind only [Cyc]
  · intro i j _; unfold w; split_ifs <;> omega
  · intro i j k f m
    have u : Mid F D i j := ⟨k, f, m⟩
    unfold w; rw [ite_eq_left u]; split_ifs <;> omega

private theorem neighbors (h : Cover F D a c) (x : V) (ha : x ≠ a) (hc : x ≠ c) :
    (∃ y, Edge F x y ∧ D y x) ∧ ∃ y, Edge F x y ∧ D x y := by
  classical
  have m : ∃ y, Mid F D x y := by
    by_contra! n
    have := h.count x
    simp [load, n, ha, hc] at this
  obtain ⟨y, z, f, n⟩ := m
  have e : Edge F x y := ⟨_, f⟩
  have g : Edge F x z := h.rev ⟨_, h.rot (h.rot f)⟩
  by_cases d : D x y
  · exact ⟨⟨z, g, (h.dir g).mpr (fun k => n (iff_of_true d k))⟩, ⟨y, e, d⟩⟩
  · exact ⟨⟨y, e, (h.dir e).mpr d⟩, ⟨z, g, by grind⟩⟩

private theorem ordered [LinearOrder V] (h : Cover F D a c) (S : Sphere F) {r : V}
    (t : F a c r) : ∃ σ : V ≃ Fin (Fintype.card V),
      Ordered (fun i j k => F (σ.symm i) (σ.symm j) (σ.symm k)) (σ a) (σ c) (σ r) ∧
      ∀ i j, Edge F i j → D i j → σ i < σ j := by
  obtain ⟨w, W⟩ := switches h t
  let H : Digraph V := ⟨fun x y => Edge F x y ∧ D x y⟩
  have dag : H.IsAcyclic := W.acyclic S (fun _ _ e d k => (h.dir e).mp k d)
  obtain ⟨σ, lt⟩ := dag.exists_isTopologicalOrder
  let G i j k := F (σ.symm i) (σ.symm j) (σ.symm k)
  have move {i j k} (e : F i j k) : G (σ i) (σ j) (σ k) := by simpa [G] using e
  have back {i j} (e : Edge G i j) : Edge F (σ.symm i) (σ.symm j) :=
    ⟨_, e.choose_spec⟩
  have push {i j} (e : Edge F i j) : Edge G (σ i) (σ j) := ⟨_, move e.choose_spec⟩
  refine ⟨σ, ⟨⟨fun _ _ _ e => S.rot e, fun _ _ _ e => σ.symm.injective.ne_iff.mp (S.ne e),
    fun _ _ _ _ e g => σ.symm.injective (S.unique e g), ?_, ?_, ?_⟩, move t, ?_⟩,
    fun i j e d => lt ⟨e, d⟩⟩
  · intro i j e
    simpa using push (S.rev (back e))
  · intro i j k e g
    have lift : F (σ.symm i) ≤ Function.onFun (G i) σ := by
      intro u v f
      change G i (σ u) (σ v)
      simpa [G] using f
    have route := Relation.ReflTransGen.lift σ lift _ _ (S.star (back e) (back g))
    simpa [Function.onFun] using route
  · intro l w
    let m (x y : V) := l (σ x) (σ y)
    have flat : Flat F m := ⟨fun _ _ e => w.1 (push e), fun _ _ _ f => w.2 (move f)⟩
    obtain ⟨p, hp⟩ := S.label m flat
    refine ⟨p ∘ σ.symm, fun i j e => ?_⟩
    simpa [m] using hp (back e)
  · intro i _ n
    have ha : σ.symm i ≠ a := fun e => n (.inl (σ.symm_apply_eq.mp e))
    have hc : σ.symm i ≠ c := fun e => n (.inr (.inl (σ.symm_apply_eq.mp e)))
    obtain ⟨⟨j, e, d⟩, k, g, u⟩ := neighbors h _ ha hc
    refine ⟨⟨σ j, ?_, ?_⟩, σ k, ?_, ?_⟩
    · simpa using push e
    · simpa using lt (show H.Adj j (σ.symm i) from ⟨S.rev e, d⟩)
    · simpa using push g
    · simpa using lt (show H.Adj (σ.symm i) k from ⟨g, u⟩)

private theorem embed {d : Grid} {n : ℕ} {F : Fin n → Fin n → Fin n → Prop}
    {o p r : Fin n} (h : Ordered F o p r) (l : Fin n → Site) (inj : Function.Injective l)
    (edges : ∀ u v, (u, v) ∈ mesh d → ∃ i j, l i = u ∧ l j = v ∧ Edge F i j ∧ i < j) :
    UpwardPlanarityTestingFeasible (emit d) := by
  classical
  let label (i : Fin n) : Fin (emit d).1 ⊕ Fin n :=
    if e : Fits d.1.length (l i) then Sum.inl ⟨number d.1.length (l i), number_lt e⟩ else Sum.inr i
  have unique : Function.Injective label := by
    intro i j eq
    unfold label at eq
    split_ifs at eq with a b
    · exact inj (number_inj a b (congrArg Fin.val (Sum.inl.inj eq)))
    · exact Sum.inr.inj eq
  refine drawing_of_ordered (Graph (emit d)) h unique (index := Sum.inl) Sum.inl_injective ?_
  intro a b e
  obtain ⟨u, v, g, ua, vb⟩ := mem_emit.mp e
  obtain ⟨i, j, rfl, rfl, m, lt⟩ := edges u v g
  obtain ⟨hi, hj⟩ := fits_mesh g
  refine ⟨i, j, ?_, ?_, lt, m⟩
  · unfold label; rw [dite_eq_left hi]; exact congrArg Sum.inl (Fin.ext ua)
  · unfold label; rw [dite_eq_left hj]; exact congrArg Sum.inl (Fin.ext vb)

/-- If flat binary labels on every finite triangular cover come from vertex labels, every
balanced valid grid gives a straight-line upward drawing of its emitted mesh. -/
public theorem Grid.draw_of_exactness
    (exactness : ∀ {V : Type} [Fintype V] {F : V → V → V → Prop} {D : V → V → Prop}
      {a c : V}, Cover F D a c → ∀ l, Flat F l →
        ∃ p : V → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y)))
    {d : Grid} (h : Grid.Valid d) (b : Grid.Balanced d) :
    UpwardPlanarityTestingFeasible (Grid.emit d) := by
  obtain ⟨t, joined, keep⟩ := assembled h b apex (pt d.1.length d.1.length) 0
  simp only [add_zero] at keep
  have ac := outer_edge (d := d) (lt_of_lt_of_le (by decide : 0 < 8) h.1)
  obtain ⟨n, l, F, D, a, c, inj, chart, read⟩ := realize joined (keep (closed d))
    (Multiset.mem_add.mpr (.inl (arc_mem ac)))
  obtain ⟨r, tr⟩ := chart.outer
  obtain ⟨σ, order, lt⟩ := ordered chart (spherical chart (exactness chart)) tr
  refine embed order (l ∘ σ.symm) (inj.comp σ.symm.injective) ?_
  intro u v m
  have mem : (u, v) ∈ arcs d := List.mem_append.mpr (.inl m)
  obtain ⟨i, j, rfl, rfl, e, g⟩ := read u v (Multiset.mem_add.mpr (.inl (arc_mem mem)))
  refine ⟨σ i, σ j, by simp, by simp, ⟨σ e.choose, ?_⟩, lt i j e g⟩
  simpa using e.choose_spec

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
