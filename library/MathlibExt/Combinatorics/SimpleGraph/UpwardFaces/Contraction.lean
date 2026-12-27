/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Circuit

/-!
# Edge contraction in an oriented triangulation

Identify the endpoints of an edge and drop the two degenerate faces. If its only common
neighbors are the two opposite vertices, there is no ambiguity at a surviving dart. The
link of the identified vertex is obtained by following the two complementary paths.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*} {F : V → V → V → Prop} {d : V → V} {s v a b x y z w : V}

/-- An identification of the endpoints of a directed edge whose only common neighbors
are the two distinct third vertices at that edge. -/
structure Collapse (F : V → V → V → Prop) (d : V → V) (s v a b : V) : Prop where
  sphere : Sphere F
  left : F s v a
  right : F v s b
  diff : a ≠ b
  common : ∀ ⦃i⦄, Edge F s i → Edge F v i → i = a ∨ i = b
  ker : ∀ i j, d i = d j ↔ i = j ∨ (i = s ∧ j = v) ∨ (i = v ∧ j = s)

/-- The oriented triangles with three distinct images under `d`. -/
def ImageFaces (F : V → V → V → Prop) (d : V → V) (x y z : V) :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ∃ i j k, F i j k ∧ d i = x ∧ d j = y ∧ d k = z

namespace Collapse

variable (C : Collapse F d s v a b)
include C

private theorem doubled (f : F x y z) (h : d x = d y) : ¬ F y x z := by
  intro g
  rcases (C.ker x y).mp h with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.sphere.ne f e
  · exact C.diff ((C.sphere.unique C.left f).trans (C.sphere.unique g C.right))
  · exact C.diff ((C.sphere.unique C.left g).trans (C.sphere.unique f C.right))

/-- A dart survives identification whenever its endpoints remain distinct. -/
theorem edge (e : Edge F x y) (h : d x ≠ d y) : Edge (ImageFaces F d) (d x) (d y) := by
  have S := C.sphere
  obtain ⟨z, f⟩ := e
  have other {i j t : V} (eq : d i = d j) (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t) :
      d i ≠ d t := by
    have := (C.ker i j).mp eq
    simp only [ne_eq, C.ker]
    grind
  by_cases e : d y = d z
  · obtain ⟨t, g⟩ := S.rev (show Edge F z x from ⟨y, S.rot (S.rot f)⟩)
    refine ⟨d t, h, ?_, ?_, x, z, t, g, rfl, e.symm, rfl⟩
    · have ne : y ≠ t := by rintro rfl; exact C.doubled (S.rot f) e (S.rot g)
      exact other e (S.ne (S.rot f)) ne (S.ne (S.rot g))
    · intro ht
      have eq := (C.ker y z).mp e
      have eq' := (C.ker t x).mp ht
      have n := S.ne (S.rot f)
      have n' := S.ne (S.rot (S.rot g))
      have nx := S.ne f
      have nz := S.ne (S.rot (S.rot f))
      grind
  by_cases e' : d z = d x
  · obtain ⟨t, g⟩ := S.rev (show Edge F y z from ⟨x, S.rot f⟩)
    refine ⟨d t, h, ?_, ?_, z, y, t, g, e', rfl, rfl⟩
    · intro ht
      have eq := (C.ker z x).mp e'
      have eq' := (C.ker y t).mp ht
      have n := S.ne (S.rot (S.rot f))
      have n' := S.ne (S.rot g)
      have nx := S.ne f
      have nz := S.ne (S.rot f)
      grind
    · have ne : x ≠ t := by
        rintro rfl
        exact C.doubled (S.rot (S.rot f)) e' (S.rot (S.rot g))
      exact (other e'.symm (S.ne (S.rot (S.rot f))).symm ne (S.ne (S.rot (S.rot g))).symm).symm
  exact ⟨d z, h, e, e', x, y, z, f, rfl, rfl, rfl⟩

private theorem wedge (h : d x = d y) (hne : x ≠ y) (f : Edge F x z) (g : Edge F y z) :
    F x y z ∨ F y x z := by
  rcases (C.ker x y).mp h with eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · contradiction
  · rcases C.common f g with rfl | rfl
    · exact .inl C.left
    · exact .inr C.right
  · rcases C.common g f with rfl | rfl
    · exact .inr C.left
    · exact .inl C.right

private theorem unique (f : ImageFaces F d x y z) (g : ImageFaces F d x y w) : z = w := by
  have S := C.sphere
  obtain ⟨h, h₁, h₂, i, j, k, f, rfl, rfl, rfl⟩ := f
  obtain ⟨_, h₃, h₄, i', j', k', g, ei, ej, rfl⟩ := g
  have eq : i' = i ∨ j' = j := by
    have e := (C.ker i' i).mp ei
    have e' := (C.ker j' j).mp ej
    have sv := (C.ker s v).mpr (.inr (.inl ⟨rfl, rfl⟩))
    grind
  rcases eq with rfl | rfl
  · by_cases hj : j' = j
    · subst j'; rw [S.unique f g]
    rcases C.wedge ej hj (S.rev ⟨k', g⟩) (S.rev ⟨k, f⟩) with p | p
    · have := S.unique g (S.rot (S.rot p)); grind
    · have := S.unique f (S.rot (S.rot p)); grind
  · by_cases hi : i' = i
    · subst i'; rw [S.unique f g]
    rcases C.wedge ei hi ⟨k', g⟩ ⟨k, f⟩ with p | p
    · have := S.unique f (S.rot p); grind
    · have := S.unique g (S.rot p); grind

private theorem fan {u t : V} (p : F x w u) (q : F w x t) (h : d x = d w)
    (e : Edge F x y) (hy : d x ≠ d y) :
    Relation.ReflTransGen (ImageFaces F d (d x)) (d u) (d y) ∧
    Relation.ReflTransGen (ImageFaces F d (d x)) (d y) (d t) := by
  have S := C.sphere
  have n := S.ne p
  have eq := (C.ker x w).mp h
  have step {i j : V} (f : F x i j) (hi : w ≠ i) (hj : w ≠ j) :
      ImageFaces F d (d x) (d i) (d j) := by
    have xi := S.ne f
    have ij := S.ne (S.rot f)
    have jx := S.ne (S.rot (S.rot f))
    refine ⟨?_, ?_, ?_, x, i, j, f, rfl, rfl, rfl⟩ <;> simp only [ne_eq, C.ker] <;> grind
  have wy : w ≠ y := fun g => hy (g ▸ h)
  have g := S.rot q
  constructor
  · refine S.spread (P := fun i => w ≠ i → Relation.ReflTransGen (ImageFaces F d (d x))
        (d u) (d i)) (S.rev ⟨w, S.rot (S.rot p)⟩) e (fun _ => .refl) ?_ wy
    intro i j f hju ih hj
    have hi : w ≠ i := by rintro rfl; exact hju (S.unique f p)
    exact (ih hi).tail (step f hi hj)
  · refine S.back (P := fun i => w ≠ i → Relation.ReflTransGen (ImageFaces F d (d x))
        (d i) (d t)) e ⟨w, g⟩ (fun _ => .refl) ?_ wy
    intro i j f hit ih hi
    have hj : w ≠ j := by rintro rfl; exact hit (S.prev f g)
    exact (ih hj).head (step f hi hj)

private theorem star (e : Edge (ImageFaces F d) x y) (f : Edge (ImageFaces F d) x z) :
    Relation.ReflTransGen (ImageFaces F d x) y z := by
  obtain ⟨_, h, _, _, i, j, k, p, rfl, rfl, rfl⟩ := e
  obtain ⟨_, h', _, _, u, t, r, g, eq, rfl, rfl⟩ := f
  have S := C.sphere
  have sv := (C.ker s v).mpr (.inr (.inl ⟨rfl, rfl⟩))
  by_cases hi : d i = d s
  · rw [hi] at h h' ⊢
    have hu := eq.trans hi
    have path {m n : V} (he : Edge F m n) (hm : d m = d s) (hn : d s ≠ d n) :
        Relation.ReflTransGen (ImageFaces F d (d s)) (d a) (d n) ∧
        Relation.ReflTransGen (ImageFaces F d (d s)) (d n) (d a) := by
      have sa : d s ≠ d a := by
        have na := S.ne (S.rot C.left)
        have ns := S.ne (S.rot (S.rot C.left))
        simp only [ne_eq, C.ker]; grind
      have sb : d s ≠ d b := by
        have nb := S.ne (S.rot C.right)
        have nv := S.ne (S.rot (S.rot C.right))
        simp only [ne_eq, C.ker]; grind
      have ha := (C.fan C.left C.right sv ⟨v, S.rot C.right⟩ sb).1
      have hb := (C.fan C.right C.left sv.symm ⟨s, S.rot C.left⟩ (sv ▸ sa)).1
      rw [← sv] at hb
      have : m = s ∨ m = v := by rw [C.ker] at hm; grind
      rcases this with rfl | rfl
      · have p := C.fan C.left C.right sv he hn
        exact ⟨p.1, p.2.trans hb⟩
      · have p := C.fan C.right C.left sv.symm he (sv ▸ hn)
        rw [← sv] at p
        exact ⟨ha.trans p.1, p.2⟩
    exact (path ⟨k, p⟩ hi h).2.trans (path ⟨r, g⟩ hu h').1
  · have hu : u = i := by rw [C.ker] at eq; grind
    subst u
    refine S.spread (P := fun n => Relation.ReflTransGen (ImageFaces F d (d i)) (d j) (d n))
      ⟨k, p⟩ ⟨r, g⟩ .refl fun m n f _ ih => ?_
    by_cases hm : d m = d n
    · rw [← hm]; exact ih
    have im := S.ne f
    have ni := S.ne (S.rot (S.rot f))
    refine ih.tail ⟨?_, hm, ?_, i, m, n, f, rfl, rfl, rfl⟩ <;> rw [ne_eq, C.ker] <;> grind

private theorem label (l : V → V → Prop) (h : Flat (ImageFaces F d) l) :
    ∃ p : V → Prop, ∀ ⦃x y⦄, Edge (ImageFaces F d) x y → (l x y ↔ (p x ↔ p y)) := by
  let m (x y : V) := d x = d y ∨ l (d x) (d y)
  have symm {x y : V} (e : Edge F x y) : m x y ↔ m y x := by
    by_cases eq : d x = d y
    · simp [m, eq]
    · simp only [m, eq, Ne.symm eq, false_or, h.1 (C.edge e eq)]
  have flat : Flat F m := by
    refine ⟨fun _ _ e => symm e, ?_⟩
    intro x y z f
    have hxy := symm ⟨z, f⟩
    have hyz := symm ⟨x, C.sphere.rot f⟩
    have hzx := symm ⟨y, C.sphere.rot (C.sphere.rot f)⟩
    unfold m at *
    by_cases e : d x = d y
    · grind
    by_cases g : d y = d z
    · grind
    by_cases k : d z = d x
    · grind
    have im : ImageFaces F d (d x) (d y) (d z) := ⟨e, g, k, x, y, z, f, rfl, rfl, rfl⟩
    simpa [e, g, k] using h.2 im
  obtain ⟨p, hp⟩ := C.sphere.label m flat
  let u (x : V) := ∃ i, d i = x ∧ p i
  have eq (i : V) : u (d i) ↔ p i := by
    have sv := (C.ker s v).mpr (.inr (.inl ⟨rfl, rfl⟩))
    have same := (hp ⟨a, C.left⟩).mp (.inl sv)
    refine ⟨?_, fun hi => ⟨i, rfl, hi⟩⟩
    rintro ⟨j, e, hj⟩
    rw [C.ker] at e
    grind
  refine ⟨u, ?_⟩
  rintro _ _ ⟨_, ne, _, _, i, j, k, f, rfl, rfl, rfl⟩
  rw [eq, eq]
  simpa only [m, ne, false_or] using hp ⟨k, f⟩

/-- Contracting an edge with distinct opposite vertices and no other common neighbors
in a spherical triangulation again yields a spherical triangulation. -/
theorem imageSphere : Sphere (ImageFaces F d) where
  rot := by
    rintro _ _ _ ⟨h, g, k, x, y, z, f, rfl, rfl, rfl⟩
    exact ⟨g, k, h, y, z, x, C.sphere.rot f, rfl, rfl, rfl⟩
  ne := fun _ _ _ f => f.1
  unique := fun _ _ _ _ => C.unique
  rev := by
    rintro _ _ ⟨_, ne, _, _, i, j, k, f, rfl, rfl, rfl⟩
    exact C.edge (C.sphere.rev ⟨k, f⟩) ne.symm
  star := fun _ _ _ => C.star
  label := C.label

end Collapse

end SimpleGraph.UpwardFaces
