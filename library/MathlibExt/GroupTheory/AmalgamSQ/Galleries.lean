/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Corridors

/-!
# Paths with turns in cliques

We give a turn a label, and require that successive turns of the same label can
be combined or cancelled. A gallery has no such pair. We record the first and
last labels to describe exactly when concatenation is possible.

The applications use two different sets of labels. Passing between incident
edges in the coset tree uses the type of the common vertex. Passing between
translates of a subtree uses the axis of the translating element.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

/-- A symmetric labelled relation in which two successive steps of the same label
either return to the start or can be replaced by one such step. -/
structure Turns (X I : Type*) where
  /-- An allowed step, with its label in the middle. -/
  step : X → I → X → Prop
  /-- Steps can be reversed without changing the label. -/
  flip : ∀ ⦃x i y⦄, step x i y → step y i x
  /-- Two successive steps of the same label combine or cancel. -/
  fold : ∀ ⦃x i y z⦄, step x i y → step y i z → x = z ∨ step x i z

namespace Turns

variable {X I : Type*} (F : Turns X I)

/-- A nonempty path of the given length with successive labels different.
The two labels in the indices are those of the first and last steps. -/
inductive Gallery : X → I → X → I → ℕ → Prop
  | one {x y : X} {i : I} (h : F.step x i y) : Gallery x i y i 1
  | cons {x y z : X} {i j k : I} {n : ℕ} (h : F.step x i y) (hne : i ≠ j)
      (tail : Gallery y j z k n) : Gallery x i z k (n + 1)

/-- The endpoints can be connected by at most `n` steps, allowing the empty path. -/
def Reach (x y : X) (n : ℕ) : Prop :=
  x = y ∨ ∃ i j m, F.Gallery x i y j m ∧ m ≤ n

variable {F} {x y z w : X} {i j k l : I} {n m : ℕ}

theorem Gallery.pos (p : F.Gallery x i y j n) : 0 < n := by cases p <;> exact Nat.succ_pos _

theorem Gallery.reach (p : F.Gallery x i y j n) : F.Reach x y n :=
  Or.inr ⟨_, _, _, p, le_rfl⟩

theorem Gallery.append (p : F.Gallery x i y j n) (q : F.Gallery y k z l m) (h : j ≠ k) :
    F.Gallery x i z l (n + m) := by
  induction p with
  | one a =>
    rw [Nat.one_add]
    exact .cons a h q
  | cons a ne _ ih =>
    rw [Nat.succ_add]
    exact .cons a ne (ih q h)

theorem Gallery.reverse (p : F.Gallery x i y j n) : F.Gallery y j x i n := by
  induction p with
  | one a => exact .one (F.flip a)
  | cons a ne _ ih => exact ih.append (.one (F.flip a)) ne.symm

/-- Apply a map preserving steps and distinguishing different labels. -/
theorem Gallery.map (p : F.Gallery x i y j n) (f : X → X) (d : I → I)
    (hd : Function.Injective d)
    (h : ∀ ⦃u a v⦄, F.step u a v → F.step (f u) (d a) (f v)) :
    F.Gallery (f x) (d i) (f y) (d j) n := by
  induction p with
  | one a => exact .one (h a)
  | cons a ne _ ih => exact .cons (h a) (fun e => ne (hd e)) ih

theorem Gallery.first (p : F.Gallery x i y j n) :
    ∃ u, F.step x i u ∧ F.Reach u y (n - 1) := by
  cases p with
  | one a => exact ⟨_, a, Or.inl rfl⟩
  | cons a _ q => exact ⟨_, a, q.reach⟩

theorem Reach.mono (p : F.Reach x y n) (h : n ≤ m) : F.Reach x y m := by
  obtain e | ⟨i, j, l, q, hl⟩ := p
  · exact Or.inl e
  · exact Or.inr ⟨i, j, l, q, Nat.le_trans hl h⟩

theorem Reach.symm (p : F.Reach x y n) : F.Reach y x n := by
  obtain e | ⟨i, j, l, q, hl⟩ := p
  · exact Or.inl e.symm
  · exact Or.inr ⟨j, i, l, q.reverse, hl⟩

/-- Replace the initial endpoint by a neighbor in the same clique. If the first
step disappears, the tail is already a gallery. -/
theorem Gallery.fold_first (p : F.Gallery x i y j n) (a : F.step z i x) :
    F.Reach z y n := by
  cases p with
  | one b =>
    rcases F.fold a b with e | c
    · exact Or.inl e
    · exact (Gallery.one c).reach
  | cons b ne q =>
    rcases F.fold a b with e | c
    · subst z
      exact q.reach.mono (Nat.le_succ _)
    · exact (Gallery.cons c ne q).reach

theorem Reach.prepend (p : F.Reach x y n) (a : F.step z i x) : F.Reach z y (n + 1) := by
  obtain rfl | ⟨j, k, m, q, hm⟩ := p
  · exact (Gallery.one a).reach.mono (Nat.succ_pos _)
  · by_cases e : i = j
    · subst j
      exact (q.fold_first a).mono (by omega)
    · exact (Gallery.cons a e q).reach.mono (by omega)

theorem Reach.trans (p : F.Reach x y n) (q : F.Reach y z m) : F.Reach x z (n + m) := by
  obtain rfl | ⟨i, j, l, t, hl⟩ := p
  · exact q.mono (by omega)
  · suffices F.Reach x z (l + m) from this.mono (by omega)
    clear hl
    induction t with
    | one a =>
      rw [Nat.one_add]
      exact q.prepend a
    | cons a _ _ ih =>
      rw [Nat.succ_add]
      exact (ih q).prepend a

/-- There is no nonempty closed gallery. -/
def Acyclic (F : Turns X I) : Prop := ∀ ⦃x i j n⦄, ¬ F.Gallery x i x j n

/-- Every pair can be joined by finitely many steps. -/
def Connected (F : Turns X I) : Prop := ∀ x y, ∃ n, F.Reach x y n

theorem Acyclic.start (h : F.Acyclic) (p : F.Gallery x i y j n)
    (q : F.Gallery x k y l m) : i = k := by
  by_contra e
  exact h (p.reverse.append q e)

/-- In the absence of closed galleries, length is determined by the endpoints. -/
theorem Acyclic.length (h : F.Acyclic) (p : F.Gallery x i y j n)
    (q : F.Gallery x k y l m) : n = m := by
  induction p generalizing k l m with
  | @one x y i a =>
    obtain rfl := h.start (.one a) q
    cases q with
    | one => rfl
    | cons b ne r =>
      rcases F.fold (F.flip b) a with e | c
      · subst y
        exact (h r).elim
      · exact (ne (h.start (.one c) r)).elim
  | @cons x u y i j k n a ne t ih =>
    obtain rfl := h.start (.cons a ne t) q
    cases q with
    | one b =>
      rcases F.fold (F.flip a) b with e | c
      · subst y
        exact (h t).elim
      · exact (ne (h.start (.one c) t)).elim
    | @cons _ v _ _ j' _ _ b ne' r =>
      rcases F.fold (F.flip a) b with e | c
      · subst v
        exact congrArg Nat.succ (ih r)
      · exact (ne (h.start (.cons c ne' r) t)).elim

namespace Connected

variable (c : F.Connected)

include c in
theorem exists_gallery (hne : x ≠ y) : ∃ n i j, F.Gallery x i y j n := by
  obtain ⟨_, e | ⟨i, j, m, p, _⟩⟩ := c x y
  · exact (hne e).elim
  · exact ⟨m, i, j, p⟩

/-- A choice of gallery length away from the diagonal, unique in the acyclic case. -/
noncomputable def dist (c : F.Connected) (x y : X) : ℕ := by
  classical
  exact if h : x = y then 0 else (c.exists_gallery h).choose

@[simp] theorem dist_self (x : X) : c.dist x x = 0 := by simp [dist]

theorem gallery (he : x ≠ y) : ∃ i j, F.Gallery x i y j (c.dist x y) := by
  rw [dist, dite_eq_right he]
  exact (c.exists_gallery he).choose_spec

theorem reach (x y : X) : F.Reach x y (c.dist x y) := by
  by_cases he : x = y
  · exact Or.inl he
  · obtain ⟨_, _, p⟩ := c.gallery he
    exact p.reach

variable (h : F.Acyclic)
include h

theorem dist_eq (p : F.Gallery x i y j n) : c.dist x y = n := by
  have hne : x ≠ y := by rintro rfl; exact h p
  obtain ⟨_, _, q⟩ := c.gallery hne
  exact h.length q p

theorem dist_le (p : F.Reach x y n) : c.dist x y ≤ n := by
  obtain rfl | ⟨_, _, _, q, hq⟩ := p
  · simp
  · rwa [c.dist_eq h q]

theorem symm (x y : X) : c.dist x y = c.dist y x :=
  Nat.le_antisymm (c.dist_le h (c.reach y x).symm) (c.dist_le h (c.reach x y).symm)

theorem triangle (x y z : X) : c.dist x z ≤ c.dist x y + c.dist y z :=
  c.dist_le h ((c.reach x y).trans (c.reach y z))

theorem point (x y : X) (n : ℕ) (hn : n ≤ c.dist x y) :
    ∃ z, c.dist x z = n ∧ c.dist x y = c.dist x z + c.dist z y := by
  induction n generalizing x with
  | zero => exact ⟨x, c.dist_self _, by simp⟩
  | succ n ih =>
    have he : x ≠ y := by rintro rfl; simp at hn
    obtain ⟨_, _, p⟩ := c.gallery he
    obtain ⟨u, a, q⟩ := p.first
    have := c.dist_le h q
    have := c.dist_eq h (.one a)
    have := c.triangle h x u y
    obtain ⟨z, hz, hz'⟩ := ih u (by omega)
    have := c.triangle h x u z
    have := c.triangle h x z y
    exact ⟨z, by omega, by omega⟩

theorem tripod (x y z w : X) (he : c.dist x z = c.dist x y + c.dist y z) :
    c.dist x w = c.dist x y + c.dist y w ∨ c.dist w z = c.dist w y + c.dist y z := by
  by_cases hx : x = y
  · subst x; simp
  by_cases hz : y = z
  · subst z; simp
  by_cases hw : y = w
  · subst w; simp
  obtain ⟨_, i, p⟩ := c.gallery hx
  obtain ⟨j, _, q⟩ := c.gallery hz
  obtain ⟨k, _, r⟩ := c.gallery hw
  by_cases e : i = k
  · by_cases e' : k = j
    · subst i j
      obtain ⟨u, a, t⟩ := p.reverse.first
      have := c.dist_le h (t.symm.trans (q.fold_first (F.flip a)))
      have := p.pos
      omega
    · right
      rw [c.symm h w y]
      exact c.dist_eq h (r.reverse.append q e')
  · exact Or.inl (c.dist_eq h (p.append r e))

/-- The length of galleries defines a discrete tree metric on a connected system
of turns without nonempty closed galleries. -/
noncomputable def tree (c : F.Connected) (h : F.Acyclic) : Tree X where
  dist := c.dist
  zero x y := by
    refine ⟨fun hz => ?_, by rintro rfl; simp⟩
    by_contra he
    obtain ⟨_, _, p⟩ := c.gallery he
    exact (Nat.ne_of_gt p.pos) hz
  symm := c.symm h
  triangle := c.triangle h
  point := c.point h
  tripod := c.tripod h

/-- A step-preserving map that distinguishes labels preserves the distance in the
tree of a connected acyclic system. -/
theorem map_dist (f : X → X) (d : I → I) (hd : Function.Injective d)
    (hf : ∀ ⦃u a v⦄, F.step u a v → F.step (f u) (d a) (f v)) (x y : X) :
    (c.tree h).dist (f x) (f y) = (c.tree h).dist x y := by
  by_cases he : x = y
  · subst x; simp
  · obtain ⟨_, _, p⟩ := c.gallery he
    exact c.dist_eq h (p.map f d hd hf)

end Connected
end Turns
end MathlibExt.GroupTheory.AmalgamSQ
