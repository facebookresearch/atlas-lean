/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Relator

/-!
# Products along finite paths

A step reads the label at its source. In particular, stopping at a marked state
need not consume any marked edge.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

open Relation

variable {S M : Type} [Monoid M] {R : S → S → Prop} {f : S → M} {x y z : S} {m n : M}

/-- A finite path with its product of source labels, in traversal order. -/
inductive Walk (R : S → S → Prop) (f : S → M) : S → M → S → Prop
  | stop (x : S) : Walk R f x 1 x
  | step {x y z : S} {m : M} : R x y → Walk R f y m z → Walk R f x (f x * m) z

lemma Walk.join (p : Walk R f x m y) (q : Walk R f y n z) :
    Walk R f x (m * n) z := by
  induction p with
  | stop => rwa [one_mul]
  | step e _ ih => rw [mul_assoc]; exact .step e (ih q)

lemma Walk.forget (p : Walk R f x m y) : ReflTransGen R x y := by
  induction p with
  | stop => exact .refl
  | step e _ ih => exact .head e ih

lemma Walk.lift (f : S → M) (p : ReflTransGen R x y) : ∃ m, Walk R f x m y := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .stop _⟩
  | head e _ ih => exact ⟨_, .step e ih.choose_spec⟩

/-- Existence of a path with the specified product to a state satisfying `Q`. -/
def Search (R : S → S → Prop) (f : S → M) (m : M) (Q : S → Prop) (x : S) : Prop :=
  ∃ y, Walk R f x m y ∧ Q y

/-- Restrict the step to sources outside `C`. -/
def avoid (R : S → S → Prop) (C : S → Prop) (x y : S) := ¬ C x ∧ R x y

/-- One step from a mark, then an unmarked path ending at a mark. -/
def jump (R : S → S → Prop) (C : S → Prop) (x y : S) : Prop :=
  C x ∧ C y ∧ ∃ z, R x z ∧ ReflTransGen (avoid R C) z y

variable {C : S → Prop}

lemma Walk.includeAvoid (p : Walk (avoid R C) f x m y) : Walk R f x m y := by
  induction p with
  | stop => exact .stop _
  | step e _ ih => exact .step e.2 ih

lemma Walk.first (d : Relator.RightUnique R) (p : Walk (avoid R C) f x m y) (hy : C y)
    (q : Walk (avoid R C) f x n z) (hz : C z) : y = z ∧ m = n := by
  induction p generalizing n with
  | stop =>
    cases q with
    | stop => exact ⟨rfl, rfl⟩
    | step e _ => exact (e.1 hy).elim
  | step e _ ih =>
    cases q with
    | stop => exact (e.1 hz).elim
    | step e' q =>
      obtain rfl := d e.2 e'.2
      obtain ⟨h, rfl⟩ := ih hy q
      exact ⟨h, rfl⟩

lemma jump_unique (d : Relator.RightUnique R) (C : S → Prop) :
    Relator.RightUnique (jump R C) := by
  rintro x y z ⟨_, hy, a, ea, p⟩ ⟨_, hz, b, eb, q⟩
  obtain rfl := d ea eb
  obtain ⟨_, h⟩ := Walk.lift (fun _ => (1 : ℕ)) p
  exact (h.first d hy (Walk.lift (fun _ => (1 : ℕ)) q).choose_spec hz).1

end Cslib.LTL.Word.Kamp
