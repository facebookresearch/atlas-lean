/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Ring

/-!
# Replacing variables and clauses in an incidence drawing

Clause positions fit on a circle in any order. Variable positions must respect the specified
cyclic order. Truncate every incidence at its two assigned positions.
-/

open Sum
open NormedSpace renaming normalize → dir

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board

variable {X C : Type} (B : Board X C)

/-- The incidence relation, directed from clauses to variables. -/
@[expose] public def Incidence : X ⊕ C → X ⊕ C → Prop
  | inr c, inl x => ∃ j i b, B.Uses c j x i b
  | _, _ => False

/-- No clause has two active occurrences of the same variable. -/
@[expose] public def Distinct : Prop := ∀ ⦃c j k x i l b t⦄,
  B.Uses c j x i b → B.Uses c k x l t → j = k

private def center : Node X C → X ⊕ C
  | inl ((x, _), _) => inl x
  | inr (c, _) => inr c

private def ring (x : X) (i : Position) : Node X C := inl ((x, i.1), i.2)

private theorem project {u v : Node X C} (h : Stroke B.Edge u v) :
    Stroke B.Incidence (center u) (center v) := by
  have aux {a b : Node X C} (he : B.Edge a b) : Stroke B.Incidence (center a) (center b) := by
    rcases he with ⟨_, _, rfl⟩ | he
    · cases a <;> exact .inl rfl
    · rcases a with s | ⟨c, j⟩ <;> rcases b with ⟨⟨x, i⟩, b⟩ | t <;> try exact False.elim he
      exact .inr (.inl ⟨j, i, b, he⟩)
  rcases h with rfl | h | h
  · exact .inl rfl
  · exact aux h
  · exact (aux h).symm

private theorem clause_points (hd : B.Distinct) {p : X ⊕ C → ℂ} (hp : Clear B.Incidence p)
    (c : C) : ∃ q : Fin 3 → ℂ, (∀ j, ‖q j‖ = 1) ∧ Function.Injective q ∧
    ∀ j x i b, B.Uses c j x i b → q j = dir (p (inl x) - p (inr c)) := by
  let r (j : Fin 3) (y : X ⊕ C) := ∃ x i b, B.Uses c j x i b ∧ y = inl x
  have st : ∀ j y, r j y → Stroke B.Incidence (inr c) y ∧ inr c ≠ y := by
    rintro j _ ⟨x, i, b, h, rfl⟩
    exact ⟨.inr (.inl ⟨j, i, b, h⟩), by simp⟩
  have hl : ∀ i j y, r i y → r j y → i = j := by
    rintro i j _ ⟨x, k, b, h, rfl⟩ ⟨z, l, t, h', he⟩
    obtain rfl := inl.inj he
    exact hd h h'
  have hr : ∀ j y z, r j y → r j z → y = z := by
    rintro j _ _ ⟨x, k, b, h, rfl⟩ ⟨y, l, t, h', rfl⟩
    exact congrArg inl (Prod.mk.inj (Prod.mk.inj (Option.some.inj (h.2.symm.trans h'.2))).1).1
  obtain ⟨q, hq, hi, he⟩ := Fan.extend_rays hp (inr c) r st hl hr
  exact ⟨q, hq, hi, fun j x i b h => he j _ ⟨x, i, b, h, rfl⟩⟩

private theorem ring_edge {x : X} {i j : Position} (h : Stroke B.Edge (ring x i) (ring x j)) :
    Stroke (fun a b => step a = b) i j := by
  obtain ⟨i, b⟩ := i
  obtain ⟨j, t⟩ := j
  simpa [Stroke, Edge, next, ring, Active, step] using h

private theorem disks (q : Node X C → ℂ) (v : X ⊕ C → ℂ)
    (hr : ∀ x : X, Clear (fun i j => step i = j) (q ∘ ring x))
    (hc : ∀ c : C, Clear (fun _ _ => True) (fun i : Fin 3 => q (inr (c, i))))
    (hp : ∀ a, ‖q a‖ ≤ 1)
    (hw : ∀ c j x i b, B.Uses c j x i b → q (ring x (i, b)) = dir (v (inr c) - v (inl x)) ∧
      q (inr (c, j)) = dir (v (inl x) - v (inr c))) :
    Replacement B.Incidence v B.Edge center q := by
  refine ⟨fun _ _ => B.project, hp, ?_, ?_⟩
  · intro a b c d hab hcd he hf hg hac had hbc hbd
    have hh : center a = center d := hf.trans hg
    rcases a with ⟨⟨x, i⟩, s⟩ | ⟨x, i⟩ <;> rcases b with ⟨⟨y, j⟩, t⟩ | ⟨y, j⟩ <;>
      rcases c with ⟨⟨z, k⟩, u⟩ | ⟨z, k⟩ <;> rcases d with ⟨⟨r, l⟩, w⟩ | ⟨r, l⟩ <;>
      simp only [center, inl.injEq, inr.injEq, reduceCtorEq] at he hf hh
    · subst y z r
      apply hr x (B.ring_edge (i := (i, s)) (j := (j, t)) hab)
        (B.ring_edge (i := (k, u)) (j := (l, w)) hcd)
      all_goals rintro h; cases h; contradiction
    · subst y z r
      have clear := hc x
      apply clear (a := i) (b := j) (c := k) (d := l) (.inr (.inl trivial)) (.inr (.inl trivial))
      all_goals rintro rfl; contradiction
  · have cross {a b : Node X C} (h : B.Edge a b) (hn : center a ≠ center b) :
        q a = dir (v (center b) - v (center a)) ∧ q b = dir (v (center a) - v (center b)) := by
      rcases h with ⟨_, _, rfl⟩ | h
      · cases a <;> exact (hn rfl).elim
      · rcases a with s | ⟨c, j⟩ <;> rcases b with ⟨⟨x, i⟩, b⟩ | t <;> try exact False.elim h
        exact (hw c j x i b h).symm
    intro a b h hn
    rcases h with rfl | h | h
    · exact (hn rfl).elim
    · exact (cross h hn).1
    · exact (cross h hn.symm).2

/-- A finite board with no repeated variable in a clause has a clear drawing whenever its
incidence relation has one in which the outgoing rays at each variable extend to the prescribed
ordered list of integer directions, one for each cycle position. -/
public theorem drawing [Finite X] [Finite C] (hd : B.Distinct) {p : X ⊕ C → ℂ}
    (hp : Clear B.Incidence p) (v : X → Position → Grid.Point) (hv : ∀ x, Ordered (v x))
    (hr : ∀ c j x i b, B.Uses c j x i b →
      dir (Grid.plane (v x (i, b))) = dir (p (inr c) - p (inl x))) :
    ∃ q, Clear B.Edge q := by
  choose f hf hi hs using B.clause_points hd hp
  let q : Node X C → ℂ
    | inl ((x, i), b) => dir (Grid.plane (v x (i, b)))
    | inr (c, j) => f c j
  have repl : Replacement B.Incidence p B.Edge center q := by
    apply B.disks q p
    · exact fun x => (cycle_clear (hv x)).2
    · exact fun c => three_clear _ (hf c) (hi c)
    · rintro (⟨⟨x, i⟩, b⟩ | ⟨c, j⟩)
      · exact ((cycle_clear (hv x)).1 (i, b)).le
      · exact (hf c j).le
    · exact fun c j x i b h => ⟨hr c j x i b h, hs c j x i b h⟩
  obtain ⟨_, _, h⟩ := Replacement.exists_clear hp repl
  exact ⟨_, h⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
