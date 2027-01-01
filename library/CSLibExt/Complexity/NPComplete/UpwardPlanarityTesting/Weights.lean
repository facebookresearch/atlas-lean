/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Certificate
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Sectors

/-!
# Angular weights of the ordered certificate

The lower link at a nonextreme vertex is a single block. Its two ends receive one unit
each. At an extreme vertex both units go to the outer face.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces Finset

variable {k : ℕ} {F : Fin k → Fin k → Fin k → Prop} {o p r x y z i j : Fin k}

private theorem unique_exit (S : Sphere F) (L : LowerLinks F) (h : F x y z) (g : F x i j)
    (same : y < x ↔ i < x) (m : ¬ (y < x ↔ z < x)) (n : ¬ (i < x ↔ j < x)) : y = i := by
  by_contra bad
  have ne : z ≠ j := by rintro rfl; exact bad (S.prev h g)
  have ez := S.rev (show Edge F z x from ⟨y, S.rot (S.rot h)⟩)
  have ej := S.rev (show Edge F j x from ⟨i, S.rot (S.rot g)⟩)
  obtain ⟨u, a, b, hu⟩ := S.sector ez ej ne
  have step {l r : Fin k} (f : F x l r) (hl : l < x) (hr : r < x) : u l ↔ u r := by
    refine (hu l r f).mpr ⟨?_, ?_⟩
    · intro eq; subst r
      have := S.prev f h
      grind
    · intro eq; subst r
      have := S.prev f g
      grind
  have lower {l r : Fin k} (path : Relation.ReflTransGen
      (fun i j => i < x ∧ j < x ∧ (F x i j ∨ F x j i)) l r) : u l ↔ u r := by
    induction path with
    | refl => rfl
    | tail _ e ih =>
      rcases e with ⟨hl, hr, f | f⟩
      · exact ih.trans (step f hl hr)
      · exact ih.trans (step f hr hl).symm
  by_cases yz : y < x
  · have := lower (L x y i ⟨z, h⟩ ⟨j, g⟩ yz (same.mp yz))
    have := hu y z h
    have := hu i j g
    grind
  · exact b ((lower (L x z j ez ej (by grind) (by grind))).mp a)

private theorem changes (S : Sphere F) (lo : Edge F x y) (hi : Edge F x z) (a : y < x)
    (b : x < z) : (∃ i j, F x i j ∧ i < x ∧ x < j) ∧ ∃ i j, F x i j ∧ x < i ∧ j < x := by
  constructor
  · by_contra bad
    refine b.not_gt (S.spread (P := fun i => i < x) lo hi a ?_)
    intro i j g _ lt
    have := S.ne (S.rot (S.rot g))
    exact lt_of_not_ge fun ge => bad ⟨i, j, g, lt, by grind⟩
  · by_contra bad
    refine a.not_gt (S.spread (P := fun i => x < i) hi lo b ?_)
    intro i j g _ lt
    have := S.ne (S.rot (S.rot g))
    exact lt_of_not_ge fun ge => bad ⟨i, j, g, lt, by grind⟩

private theorem mixed_outer (H : Ordered F o p r) (g : Cyc o p r x y z)
    (lo : ∃ i, Edge F x i ∧ i < x) (hi : ∃ j, Edge F x j ∧ x < j) : ¬ (y < x ↔ z < x) := by
  obtain ⟨i, e, a⟩ := lo
  obtain ⟨j, f, b⟩ := hi
  obtain ⟨l, cl, ll⟩ := (H.bounds (show i ∈ support F from ⟨x, H.rev e⟩)).1
  obtain ⟨u, cu, uu⟩ := (H.bounds (show j ∈ support F from ⟨x, H.rev f⟩)).2
  have low := ll.trans_lt a
  have high := b.trans_le uu
  grind [Cyc, Corner]

/-- An ordered spherical triangular map on `Fin k` with connected lower links admits
angular weights for the orientation by increasing position. -/
theorem LowerLinks.switches (L : LowerLinks F) (H : Ordered F o p r) :
    ∃ d, Switches F (· < ·) d o p r := by
  classical
  let a (i j u : Fin k) : ℤ := if (j < i ↔ u < i) then
    (if Cyc o p r i j u then 2 else 0) else 1
  let d (i j : Fin k) := if e : Edge F i j then a i j e.choose else 0
  have val {i j u} (f : F i j u) : d i j = a i j u := by
    have e : Edge F i j := ⟨u, f⟩
    simp [d, e, H.unique e.choose_spec f]
  have edge_sum (x) (f : Fin k → ℤ) (h : ∀ y z, F x y z → a x y z = f y)
      (n : ∀ y, ¬ Edge F x y → f y = 0) : weight F d (fun _ _ => True) x = ∑ i, f i := by
    refine sum_congr rfl fun y _ => ?_
    by_cases e : Edge F x y
    · simp only [e, and_self, ite_true]
      exact (val e.choose_spec).trans (h _ _ e.choose_spec)
    · simp [e, n y e]
  refine ⟨d, ⟨H.outer, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    by_cases m : (∃ y, Edge F x y ∧ y < x) ∧ ∃ z, Edge F x z ∧ x < z
    · obtain ⟨⟨y, ey, lo⟩, ⟨z, ez, hi⟩⟩ := m
      obtain ⟨⟨i, j, u, il, jh⟩, ⟨v, w, g, vh, wl⟩⟩ := changes H.toSphere ey ez lo hi
      let f (t : Fin k) : ℤ := (if i = t then 1 else 0) + (if v = t then 1 else 0)
      suffices weight F d (fun _ _ => True) x = ∑ t, f t by
        rw [this]; simp [f, sum_add_distrib]
      refine edge_sum x f ?_ ?_
      · intro t s e
        have out (c : Cyc o p r x t s) := mixed_outer H c ⟨y, ey, lo⟩ ⟨z, ez, hi⟩
        have ex := unique_exit H.toSphere L e u
        have ex' := unique_exit H.toSphere L e g
        have eq (h : i = t) : j = s := by subst t; exact H.unique u e
        have eq' (h : v = t) : w = s := by subst t; exact H.unique g e
        unfold a f
        by_cases q : t < x ↔ s < x
        · grind
        · by_cases lt : t < x
          · have := ex (iff_of_true lt il) q (by grind)
            grind
          · have := ex' (iff_of_false lt vh.not_gt) q (by grind)
            grind
      · intro t nt
        have ne : i ≠ t := fun h => nt (h ▸ (show Edge F x i from ⟨j, u⟩))
        have ne' : v ≠ t := fun h => nt (h ▸ (show Edge F x v from ⟨w, g⟩))
        simp [f, ne, ne']
    · have hx' : Corner o p r x := Classical.byContradiction fun n => m (H.mixed hx n)
      have op := H.ne H.outer
      have pr := H.ne (H.rot H.outer)
      have ro := H.ne (H.rot (H.rot H.outer))
      obtain ⟨i, j, g, h⟩ : ∃ i j, F x i j ∧ Cyc o p r x i j := by
        rcases hx' with rfl | rfl | rfl
        · exact ⟨p, r, H.outer, .inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨r, o, H.rot H.outer, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨o, p, H.rot (H.rot H.outer), .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
      let f (t : Fin k) : ℤ := if i = t then 2 else 0
      suffices weight F d (fun _ _ => True) x = ∑ t, f t by rw [this]; simp [f]
      refine edge_sum x f ?_ ?_
      · intro t s e
        have ts : t < x ↔ s < x := by
          have ne := H.ne e
          have ne' := H.ne (H.rot (H.rot e))
          have et : Edge F x t := ⟨s, e⟩
          have es := H.rev (show Edge F s x from ⟨t, H.rot (H.rot e)⟩)
          exact ⟨fun lt => Classical.byContradiction fun n => m ⟨⟨t, et, lt⟩, ⟨s, es, by grind⟩⟩,
            fun lt => Classical.byContradiction fun n => m ⟨⟨s, es, lt⟩, ⟨t, et, by grind⟩⟩⟩
        have eq (he : i = t) : j = s := by subst t; exact H.unique g e
        unfold a f
        rw [ite_eq_left ts]
        grind only [Cyc]
      · intro t nt
        have ne : i ≠ t := fun e => nt (e ▸ (show Edge F x i from ⟨j, g⟩))
        simp [f, ne]
  · intro x y z e
    rw [val e, val (H.rot e), val (H.rot (H.rot e))]
    have := H.ne e
    have := H.ne (H.rot e)
    have := H.ne (H.rot (H.rot e))
    have e₁ : Cyc o p r y z x ↔ Cyc o p r x y z := by grind only [Cyc]
    have e₂ : Cyc o p r z x y ↔ Cyc o p r x y z := by grind only [Cyc]
    simp only [a, e₁, e₂]
    grind
  · intro x y e
    rw [val e.choose_spec]; unfold a; grind
  · intro x y z e n
    have := H.ne e
    have := H.ne (H.rot (H.rot e))
    rw [val e]; unfold a; grind

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
