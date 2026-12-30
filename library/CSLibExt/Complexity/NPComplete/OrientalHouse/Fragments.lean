/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Seams

/-!
# Placing disjoint closed fragments of the drawing

A fragment contributes an entire closed matching, rotated by its frame.
Give every unassigned block the identity matching until its attachment
as filler. Before joining the contacts, each fragment keeps its own
forest and cyclic order.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- Piecewise placement on the white blocks, with disjoint images. -/
structure Fragments (B F : Type) where
  piece : F → Block.Sewing
  put : ∀ i, (piece i).White → B
  angle : F → Fin 4
  inj (i) : Function.Injective (put i)
  apart {i j} (x : (piece i).White) (y : (piece j).White) : put i x = put j y → i = j

namespace Fragments

variable {B F : Type} (D : Fragments B F)

def active (b : B) := ∃ i x, D.put i x = b

def corner (i : F) (x : (D.piece i).White × Fin 4) := (D.put i x.1, D.angle i + x.2)

/-- Only one fragment can prescribe a matching on a given block. -/
noncomputable def across (x : B × Fin 4) : B × Fin 4 := by
  classical
  exact if h : D.active x.1 then
    let i := h.choose
    let b := h.choose_spec.choose
    D.corner i ((D.piece i).exchange (b, x.2 - D.angle i))
  else x

theorem corner_inj (i : F) : Function.Injective (D.corner i) := by
  intro x y he
  exact Prod.ext (D.inj i (Prod.mk.inj he).1) (add_left_cancel (Prod.mk.inj he).2)

theorem lift_eq (i : F) (x : (D.piece i).White × Fin 4) :
    D.across (D.corner i x) = D.corner i ((D.piece i).exchange x) := by
  have h : D.active (D.corner i x).1 := ⟨i, x.1, rfl⟩
  rw [across, dite_eq_left h]
  suffices ∀ j (b : (D.piece j).White), D.put j b = D.put i x.1 →
      D.corner j ((D.piece j).exchange (b, (D.corner i x).2 - D.angle j)) =
        D.corner i ((D.piece i).exchange x) from this _ _ h.choose_spec.choose_spec
  intro j b e
  have := D.apart b x.1 e
  subst j
  rw [D.inj i e]
  simp [corner]

theorem cases (p : B × Fin 4 → Prop) (piece : ∀ i x, p (D.corner i x))
    (empty : ∀ x, ¬D.active x.1 → p x) (x) : p x := by
  by_cases h : D.active x.1
  · obtain ⟨i, b, hb⟩ := h
    have eq : D.corner i (b, x.2 - D.angle i) = x := Prod.ext hb (add_sub_cancel _ _)
    rw [← eq]
    apply piece
  exact empty _ h

theorem invol : Function.Involutive D.across := by
  apply D.cases
  · intro i x
    rw [lift_eq, lift_eq, Block.Sewing.invol]
  intro x hx
  have e : D.across x = x := by rw [across, dite_eq_right hx]
  rw [e, e]

/-- All fragment seams, before opening any sides. -/
noncomputable def closed : Seams B := ⟨D.across, D.invol⟩

theorem contour (i : F) (x : (D.piece i).White × Fin 4) :
    D.closed.contour (D.corner i x) = D.corner i ((D.piece i).seams.contour x) := by
  change ((D.across (D.corner i x)).1, finRotate 4 (D.across (D.corner i x)).2) =
    D.corner i (((D.piece i).exchange x).1, finRotate 4 ((D.piece i).exchange x).2)
  rw [D.lift_eq]
  simp only [corner, finRotate_apply, add_assoc]

theorem forest (h : ∀ i, (D.piece i).seams.Forest) : D.closed.Forest := by
  classical
  choose dep par guide using h
  let put (z : Σ i, (D.piece i).White) := D.put z.1 z.2
  have inj : Function.Injective put := by
    rintro ⟨i, x⟩ ⟨j, y⟩ eq
    have e := D.apart x y eq
    subst j
    exact congrArg (Sigma.mk i) (D.inj i eq)
  let depth := Function.extend put (fun z => dep z.1 z.2) (fun _ => 0)
  let parent := Function.extend put (fun z => D.angle z.1 + par z.1 z.2) (fun _ => 0)
  refine ⟨depth, parent, ?_⟩
  suffices ∀ x : B × Fin 4, x.2 ≠ parent x.1 → D.across x ≠ x →
      depth x.1 < depth (D.across x).1 from fun b d => this (b, d)
  apply D.cases
  · intro i x ne moved
    have hp : parent (D.put i x.1) = D.angle i + par i x.1 := inj.extend_apply _ _ ⟨i, x.1⟩
    have hd (b) : depth (D.put i b) = dep i b := inj.extend_apply _ _ ⟨i, b⟩
    rw [lift_eq] at moved ⊢
    simp only [corner, hp, hd, ne_eq, add_right_inj] at ne ⊢
    exact guide i x.1 x.2 ne (fun eq => moved (congrArg (D.corner i) eq))
  intro x off _ moved
  exact (moved (by rw [across, dite_eq_right off])).elim

end Fragments

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
