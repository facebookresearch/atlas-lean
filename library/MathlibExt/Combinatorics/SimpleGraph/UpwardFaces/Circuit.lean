/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Rotation

/-!
# Cutting a triangular map

Choose a sector in each link along a circuit. Two adjacent vertices may disagree about
which side of an edge they label. The discrepancies form a flat binary labeling, so we
can flip entire links to make the choices agree. For a three-cycle, closing either side
with the reverse boundary gives another triangular map.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*} {F : V → V → V → Prop} {a b c x y z w : V} {q : V → V → Prop}

/-- Vertices joined in the given order around a triangle. -/
structure Triangle (F : V → V → V → Prop) (a b c : V) : Prop where
  ab : Edge F a b
  bc : Edge F b c
  ca : Edge F c a

/-- Face labels constant across a triangle and changing exactly along the specified
three-cycle, with the positive label on its forward darts. -/
structure Cut (F : V → V → V → Prop) (a b c : V) (q : V → V → Prop) : Prop where
  tri : Triangle F a b c
  turn : ∀ ⦃x y z⦄, F x y z → (q x y ↔ q y z)
  cross : ∀ ⦃x y⦄, Edge F x y → (q x y ∧ ¬q y x ↔ Rim a b c x y)

/-- The positive triangles of the cut, closed by the reverse boundary. -/
def Cap (F : V → V → V → Prop) (a b c : V) (q : V → V → Prop) (x y z : V) :=
  (F x y z ∧ q x y) ∨ Cyc a c b x y z

/-- Local binary sectors can be flipped vertex by vertex to give consistent face labels.
The output agrees with the chosen sector at `a`. -/
theorem Sphere.patch (S : Sphere F) (a : V) (r p : V → V → Prop)
    (symm : ∀ x y, r x y ↔ r y x)
    (loc : ∀ ⦃x y z⦄, F x y z → ((p x y ↔ p x z) ↔ ¬ r x z)) :
    ∃ q : V → V → Prop, (∀ ⦃x y z⦄, F x y z → (q x y ↔ q y z)) ∧
      (∀ ⦃x y⦄, Edge F x y → ((q x y ↔ q y x) ↔ ¬ r x y)) ∧
      (∀ x i j, (q x i ↔ q x j) ↔ (p x i ↔ p x j)) ∧ ∀ x, q a x ↔ p a x := by
  let l (x y : V) := (p x y ↔ p y x) ↔ ¬ r x y
  have step {x y z : V} (f : F x y z) : l x y ↔ (p x y ↔ p y z) := by
    have := loc (S.rot f)
    have := symm x y
    unfold l
    grind
  have flat : Flat F l := by
    constructor
    · intro x y _
      unfold l
      rw [symm x y, iff_comm (a := p x y)]
    · intro x y z f
      rw [step f, step (S.rot f), step (S.rot (S.rot f))]
      grind
  obtain ⟨v, hv⟩ := S.label l flat
  refine ⟨fun x y => (p x y ↔ (v x ↔ v a)), ?_, ?_, ?_, ?_⟩
  · intro x y z f
    have := (step f).symm.trans (hv ⟨z, f⟩)
    grind
  · intro x y e
    have h := hv e
    unfold l at h
    grind
  · intros; grind
  · simp

/-- Every directed three-cycle of a spherical triangular map admits a cut. -/
theorem Sphere.cut (S : Sphere F) (t : Triangle F a b c) : ∃ q, Cut F a b c q := by
  classical
  have ab := S.ne t.ab.choose_spec
  have bc := S.ne t.bc.choose_spec
  have ca := S.ne t.ca.choose_spec
  obtain ⟨u, ub, uc, hu⟩ := S.sector t.ab (S.rev t.ca) bc
  obtain ⟨v, vc, va, hv⟩ := S.sector t.bc (S.rev t.ab) ca
  obtain ⟨w, wa, wb, hw⟩ := S.sector t.ca (S.rev t.bc) ab
  let p (x : V) := if x = a then u else if x = b then v else if x = c then w else fun _ => False
  let r (x y : V) := Rim a b c x y ∨ Rim a b c y x
  have loc : ∀ ⦃x y z⦄, F x y z → ((p x y ↔ p x z) ↔ ¬r x z) := by
    intro x y z f
    by_cases ha : x = a
    · subst x; simpa [p, r, Rim, ab, ca.symm] using hu y z f
    by_cases hb : x = b
    · subst x; simpa [p, r, Rim, ab.symm, bc] using hv y z f
    by_cases hc : x = c
    · subst x; simpa [p, r, Rim, ca, bc.symm] using hw y z f
    simp [p, r, Rim, ha, hb, hc]
  obtain ⟨q, turn, cross, link, start⟩ := S.patch a r p (fun _ _ => or_comm) loc
  refine ⟨q, t, turn, ?_⟩
  have qab : q a b := (start b).mpr (by simpa [p] using ub)
  have qac : ¬q a c := mt (start c).mp (by simpa [p] using uc)
  have qba : ¬q b a := fun h => (cross t.ab).mp (iff_of_true qab h) (.inl (.inl ⟨rfl, rfl⟩))
  have qbc : q b c := by
    simpa [p, ab.symm, vc, va, qba] using link b a c
  have qcb : ¬q c b := fun h => (cross t.bc).mp (iff_of_true qbc h) (.inl (.inr (.inl ⟨rfl, rfl⟩)))
  have qca : q c a := by
    simpa [p, ca, bc.symm, wa, wb, qcb] using link c b a
  intro x y e
  have g := cross e
  unfold r at g
  grind only [Rim]

/-- Reversing the boundary exchanges the two sides of the cut. -/
theorem Cut.flip (C : Cut F a b c q) (S : Sphere F) : Cut F a c b (fun x y => ¬ q x y) := by
  refine ⟨⟨S.rev C.tri.ca, S.rev C.tri.bc, S.rev C.tri.ab⟩,
    fun _ _ _ f => not_congr (C.turn f), ?_⟩
  intro x y e
  have := C.cross (S.rev e)
  grind only [Rim]

/-- The edges of a capped side consist of its incident darts and the reverse rim. -/
theorem Cut.edge (C : Cut F a b c q) (S : Sphere F) :
    Edge (Cap F a b c q) x y ↔ Edge F x y ∧ (q x y ∨ Rim a b c y x) := by
  constructor
  · rintro ⟨z, ⟨f, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨z, f⟩, .inl h⟩
    · exact ⟨S.rev C.tri.ca, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨S.rev C.tri.bc, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨S.rev C.tri.ab, .inr (.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨⟨z, f⟩, h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨z, .inl ⟨f, h⟩⟩
    · exact ⟨c, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
    · exact ⟨a, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
    · exact ⟨b, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Away from the boundary a whole vertex link has a single label. -/
theorem Cut.same (C : Cut F a b c q) (S : Sphere F) (h : ¬ Corner a b c x)
    (e : Edge F x y) (f : Edge F x z) : q x y → q x z := by
  intro hy
  refine S.spread (P := q x) e f hy fun i j g _ hi => ?_
  have hj := (C.turn (S.rot g)).mp ((C.turn g).mp hi)
  apply Classical.byContradiction
  intro hn
  have := (C.cross ⟨i, S.rot (S.rot g)⟩).mp ⟨hj, hn⟩
  grind only [Corner, Rim]

private theorem capStar (C : Cut F a b c q) (S : Sphere F)
    (e : Edge (Cap F a b c q) x y) (f : Edge (Cap F a b c q) x z) :
    Relation.ReflTransGen (Cap F a b c q x) y z := by
  have ab := S.ne C.tri.ab.choose_spec
  have bc := S.ne C.tri.bc.choose_spec
  have ca := S.ne C.tri.ca.choose_spec
  obtain ⟨ey, hy⟩ := (C.edge S).mp e
  obtain ⟨ez, hz⟩ := (C.edge S).mp f
  let R := Relation.ReflTransGen (Cap F a b c q x) y
  let P (i : V) := (q x i → R i) ∧ (¬q x i → ∃ k, Rim a b c k x ∧ R k)
  have start : P y := ⟨fun _ => .refl, fun hn => ⟨y, hy.resolve_left hn, .refl⟩⟩
  have step (i j : V) (g : F x i j) (_ : j ≠ y) (h : P i) : P j := by
    have g' := S.rot (S.rot g)
    have link := (C.turn g).trans (C.turn (S.rot g))
    by_cases hi : q x i
    · have rj : R j := (h.1 hi).tail (.inl ⟨g, hi⟩)
      exact ⟨fun _ => rj, fun hn => ⟨j, (C.cross ⟨i, g'⟩).mp ⟨link.mp hi, hn⟩, rj⟩⟩
    · refine ⟨fun hj => ?_, fun _ => h.2 hi⟩
      obtain ⟨k, hk, rk⟩ := h.2 hi
      have r := (C.cross (S.rev ⟨i, g'⟩)).mp ⟨hj, mt link.mpr hi⟩
      exact rk.tail (.inr (by grind only [Rim, Cyc]))
  have endp := S.spread ey ez start step
  by_cases h : q x z
  · exact endp.1 h
  obtain ⟨k, hk, rk⟩ := endp.2 h
  have hz' := hz.resolve_left h
  have : k = z := by grind only [Rim]
  exact this ▸ rk

private theorem capLabel (C : Cut F a b c q) (S : Sphere F)
    (l : V → V → Prop) (h : Flat (Cap F a b c q) l) :
    ∃ p : V → Prop, ∀ ⦃x y⦄, Edge (Cap F a b c q) x y → (l x y ↔ (p x ↔ p y)) := by
  classical
  let u (x : V) := x = a ∨ l a x
  let m (x y : V) := if q x y then l x y else (u x ↔ u y)
  have rim : ∀ x y, Rim a b c y x → (l x y ↔ (u x ↔ u y)) := by
    have ab := S.ne C.tri.ab.choose_spec
    have ca := S.ne C.tri.ca.choose_spec
    have g : Cap F a b c q a c b := .inr (.inl ⟨rfl, rfl, rfl⟩)
    have ba : Cap F a b c q b a c := .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))
    have eq := h.1 ⟨c, ba⟩
    have cyc := h.2 g
    rintro x y r
    unfold u
    grind only [Rim]
  have keep {x y : V} (e : Edge (Cap F a b c q) x y) : m x y ↔ l x y := by
    unfold m
    split
    · rfl
    · rename_i hn
      exact (rim x y (((C.edge S).mp e).2.resolve_left hn)).symm
  have flat : Flat F m := by
    constructor
    · intro x y e
      by_cases r : q x y ∨ q y x
      · have ey : Edge (Cap F a b c q) x y := (C.edge S).mpr ⟨e, by
          by_cases hq : q x y
          · exact .inl hq
          · exact .inr ((C.cross (S.rev e)).mp ⟨r.resolve_left hq, hq⟩)⟩
        have ex : Edge (Cap F a b c q) y x := (C.edge S).mpr ⟨S.rev e, by
          by_cases hq : q y x
          · exact .inl hq
          · exact .inr ((C.cross e).mp ⟨r.resolve_right hq, hq⟩)⟩
        rw [keep ey, keep ex, h.1 ey]
      · unfold m
        grind
    · intro x y z f
      have h₁ := C.turn f
      have h₂ := C.turn (S.rot f)
      by_cases e : q x y
      · simpa [m, e, h₁.mp e, h₂.mp (h₁.mp e)] using h.2 (x := x) (y := y) (z := z) (.inl ⟨f, e⟩)
      · unfold m
        grind
  obtain ⟨p, hp⟩ := S.label m flat
  exact ⟨p, fun _ _ e => (keep e).symm.trans (hp ((C.edge S).mp e).1)⟩

/-- Capping a side along a three-cycle preserves the sphere conditions. -/
theorem Cut.sphere (C : Cut F a b c q) (S : Sphere F) : Sphere (Cap F a b c q) where
  rot := by
    rintro x y z (⟨g, h⟩ | r)
    · exact .inl ⟨S.rot g, (C.turn g).mp h⟩
    · exact .inr (by grind only [Cyc])
  ne := by
    intro x y z f
    exact S.ne ((C.edge S).mp ⟨z, f⟩).1.choose_spec
  unique := by
    intro x y z w f g
    have ab := S.ne C.tri.ab.choose_spec
    have bc := S.ne C.tri.bc.choose_spec
    have ca := S.ne C.tri.ca.choose_spec
    have cross := C.cross (S.rev ((C.edge S).mp ⟨z, f⟩).1)
    rcases f with ⟨f, hf⟩ | f <;> rcases g with ⟨g, hg⟩ | g
    · exact S.unique f g
    all_goals grind only [Rim, Cyc]
  rev := by
    intro x y e
    obtain ⟨e', h⟩ := (C.edge S).mp e
    refine (C.edge S).mpr ⟨S.rev e', ?_⟩
    have := C.cross e'
    have := C.cross (S.rev e')
    grind
  star := fun _ _ _ => capStar C S
  label := capLabel C S

end SimpleGraph.UpwardFaces
