/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.TileLine

/-!
# Patches of the line of tiles

A patch consists of a tile and of its neighbours. As long as a trajectory in the line of tiles does
not reach the far end of a neighbour of its first tile, it is determined by the environment of that
tile and by the starting point in the tile.

## Main definitions

* `patchMatching η`: the connectors between a tile with environment `η` and its neighbours.
* `IsFar`: the far ends of the neighbours.
* `toLine t`: the map from the patch of the tile `t` to the line of tiles.

## Main results

* `connPerm_toLine`: the connectors of the patch agree with those of the line, away from the far
  ends.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-- The matching joining the central tile `none` to its neighbours according to `η`. -/
def patchMatching (η : Env) : Matching (Option Bool × Bool) where
  edge x := match x.1 with
    | none => (η x.2).map fun y => (y.1, (some x.2, y.2))
    | some c => (η c).bind fun y => if y.2 = x.2 then some (y.1, (none, c)) else none
  symm {x l y} h := by
    obtain ⟨_ | c, b⟩ := x
    · rcases hη : η b with _ | ⟨l', b'⟩
      · simp [hη] at h
      · simp only [hη, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hη]
    · rcases hη : η c with _ | ⟨l', b'⟩
      · simp [hη] at h
      · simp only [hη, Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [hη]

/-- A neighbour's end is far if it is not joined to the central tile. -/
def FarEnd (η : Env) (x : Option Bool × Bool) : Prop :=
  match x.1 with
  | none => False
  | some c => ∀ l, η c ≠ some (l, x.2)

/-- Whether an end of a neighbouring tile is far is decidable. -/
instance instDecidableFarEnd (η : Env) (x : Option Bool × Bool) : Decidable (FarEnd η x) := by
  unfold FarEnd; split <;> infer_instance

private lemma patchMatching_edge_of_farEnd {η : Env} {x : Option Bool × Bool} (h : FarEnd η x) :
    (patchMatching η).edge x = none := by
  obtain ⟨_ | c, b⟩ := x
  · exact h.elim
  · rcases hη : η c with _ | ⟨l, b'⟩
    · simp [patchMatching, hη]
    · have : b' ≠ b := fun hb => h l (by rw [hη, hb])
      simp [patchMatching, hη, this]

variable {W : Type*} (e : Bool ↪ W)

/-- The points of a patch which are at the far end of a neighbour. -/
def IsFar (η : Env) (x : Option Bool × W) : Prop := ∃ b, x.2 = e b ∧ FarEnd η (x.1, b)

/-- With decidable equality on the tile, being at a far end is decidable. -/
instance instDecidableIsFar [DecidableEq W] (η : Env) (x : Option Bool × W) :
    Decidable (IsFar e η x) := by
  unfold IsFar; infer_instance

private lemma patchMatching_lift_of_isFar {η : Env} (u : Conn) {x : Option Bool × W}
    (h : IsFar e η x) :
    (patchMatching η).lift e u x = x := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨s, w⟩ := x
  simp only at hb h
  subst hb
  rw [Matching.lift_end, Matching.crossFun_of_none _ (patchMatching_edge_of_farEnd h)]

/-- The line index of a tile in the patch around `t`, defaulting to zero for a missing neighbour. -/
def tileOf (t : ℕ) : Option Bool → ℕ
  | none => t
  | some c => match lineEdge t c with
    | some (_, j, _) => j
    | none => 0

/-- The map from the patch of the tile `t` to the line of tiles. -/
def toLine (t : ℕ) (x : Option Bool × W) : ℕ × W := (tileOf t x.1, x.2)

private lemma lineMatching_crossFun_tileOf (t : ℕ) (u : Conn) {x : Option Bool × Bool}
    (h : ¬ FarEnd (env t) x) :
    lineMatching.crossFun u (tileOf t x.1, x.2) =
      (tileOf t ((patchMatching (env t)).crossFun u x).1,
        ((patchMatching (env t)).crossFun u x).2) := by
  obtain ⟨_ | c, b⟩ := x
  · change lineMatching.crossFun u (t, b) = _
    rcases hl : lineEdge t b with _ | ⟨l, j, b'⟩
    · rw [lineMatching.crossFun_of_none (x := (t, b)) hl,
        (patchMatching (env t)).crossFun_of_none (x := (none, b))
          (by simp [patchMatching, env, hl])]
      rfl
    · rw [lineMatching.crossFun_of_some (x := (t, b)) hl,
        (patchMatching (env t)).crossFun_of_some (x := (none, b)) (l := l) (y := (some b, b'))
          (by simp [patchMatching, env, hl])]
      split_ifs
      · simp [tileOf, hl]
      · rfl
  · simp only [FarEnd, ne_eq, not_forall, not_not] at h
    obtain ⟨l, hl⟩ := h
    simp only [env, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hl
    obtain ⟨l', j, b', hl, rfl, rfl⟩ := hl
    have h1 : tileOf t (some c) = j := by simp [tileOf, hl]
    have h2 : (patchMatching (env t)).edge (some c, b') = some (l', (none, c)) := by
      simp [patchMatching, env, hl]
    simp only [h1]
    rw [lineMatching.crossFun_of_some (x := (j, b')) (lineEdge_symm hl),
      Matching.crossFun_of_some _ h2]
    split_ifs
    · rfl
    · simp [h1]

/- The connectors of the patch of `t` agree with those of the line, away from the far ends. -/
private lemma connPerm_toLine (t : ℕ) (u : Conn) {x : Option Bool × W} (h : ¬ IsFar e (env t) x) :
    connPerm e u (toLine t x) = toLine t ((patchMatching (env t)).lift e u x) := by
  obtain ⟨s, w⟩ := x
  by_cases hw : ∃ b, w = e b
  · obtain ⟨b, rfl⟩ := hw
    have h1 : ¬ FarEnd (env t) (s, b) := fun h' => h ⟨b, rfl, h'⟩
    simp only [toLine]
    rw [connPerm, Matching.lift_end, Matching.lift_end, lineMatching_crossFun_tileOf t u h1]
  · push Not at hw
    simp only [toLine]
    rw [connPerm, Matching.lift_of_notMem _ _ _ _ hw, Matching.lift_of_notMem _ _ _ _ hw]

/-- A patch step applies `a` within each tile and then crosses the connectors seen by `u`. -/
noncomputable def patchStep (η : Env) (u : Conn) (a : Perm W) : Perm (Option Bool × W) :=
  (patchMatching η).lift e u * diag (Option Bool) a

private lemma isFar_patchStep {η : Env} {u : Conn} {a : Perm W} {x : Option Bool × W}
    (h : IsFar e η (x.1, a x.2)) : IsFar e η (patchStep e η u a x) := by
  rw [patchStep, Perm.mul_apply, diag_apply, patchMatching_lift_of_isFar e u h]; exact h

/-- A patch step ending away from the far ends agrees with the corresponding step on the line. -/
lemma line_step_toLine (t : ℕ) (u : Conn) (a : Perm W) {x : Option Bool × W}
    (h : ¬ IsFar e (env t) (patchStep e (env t) u a x)) :
    (connPerm e u * diag ℕ a) (toLine t x) = toLine t (patchStep e (env t) u a x) := by
  have h1 : ¬ IsFar e (env t) (x.1, a x.2) := fun h' => h (isFar_patchStep e h')
  exact connPerm_toLine e t u h1

/-! ### Computable versions -/

namespace Matching

variable {T : Type*} [DecidableEq W] (m : Matching (T × Bool))

/-- A computable version of `Matching.lift`. -/
def liftFun (u : Conn) (x : T × W) : T × W :=
  if x.2 = e false then ((m.crossFun u (x.1, false)).1, e (m.crossFun u (x.1, false)).2)
  else if x.2 = e true then ((m.crossFun u (x.1, true)).1, e (m.crossFun u (x.1, true)).2)
  else x

/-- The lifted permutation agrees pointwise with its computable version. -/
lemma lift_eq_liftFun (u : Conn) (x : T × W) : m.lift e u x = m.liftFun e u x := by
  obtain ⟨t, w⟩ := x
  unfold liftFun
  split_ifs with h1 h2
  · simp only at h1; subst h1; exact m.lift_end e u t false
  · simp only at h2; subst h2; exact m.lift_end e u t true
  · exact m.lift_of_notMem e u t (by rintro (_ | _) h <;> simp_all)

end Matching

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
