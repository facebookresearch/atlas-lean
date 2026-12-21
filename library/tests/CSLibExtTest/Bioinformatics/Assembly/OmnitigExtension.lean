/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.OmnitigExtension
public meta import CSLibExt.Bioinformatics.Assembly.OmnitigExtension
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the extension property of omnitigs

`G₁` has two nodes and three arcs: `e₀ : 0 → 1` (the join arc `f`), its sibling `e₁ : 0 → 1`, and
`e₂ : 1 → 0`. It is strongly connected and `[e₀, e₂]` is an omnitig whose tail never enters
`h(e₀) = 1`, so every hypothesis of `isOmnitig_extension_property` holds. The extension is unique:
`[e₀, e₂, e₁]` is an omnitig, and `[e₀, e₂, e₀]` and `[e₀, e₂, e₂]` are not. The oracle step
`extensionStep` returns `e₁` after one query, and `none` after two queries when two entries pass.
Here `e₀` itself also leaves the end of `[e₀, e₂]` and reaches `h(e₀)` by the empty walk, so the
candidates must exclude `f`.

`G₂` has one node and two loops `a = 0`, `b = 1`. Boundary: `[a, b]` is an omnitig, but
`[a, b, b]` is not, although `b` is the only arc other than `a` that leaves the end of `[a, b]`
and reaches back; the tail `[b]` enters `h(a)`, so the condition on `W` in part 1b cannot be
dropped. Part 1a, which has no such condition, still rules out `[a, b, a]`. Axiom audit
follows.
-/

namespace Cslib.Bioinformatics.Assembly.Omnitig.ExtensionTests

/-- The test multigraph `G₁`: `e₀ : 0 → 1`, `e₁ : 0 → 1`, `e₂ : 1 → 0`. -/
def G₁ : Multigraph (Fin 2) (Fin 3) where
  src e := if e = 2 then 1 else 0
  tgt e := if e = 2 then 0 else 1

/-- `G₁` is strongly connected. -/
theorem strongly_connected_G₁ : ∀ u v : Fin 2, ∃ p, WalkFrom G₁ u v p := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact ⟨[], rfl⟩
  · exact ⟨[0], by simp [WalkFrom, G₁]⟩
  · exact ⟨[2], by simp [WalkFrom, G₁]⟩
  · exact ⟨[], rfl⟩

/-- `e₀` is a join arc of `G₁`: `e₁` has the same head. -/
theorem join_e₀ : ∃ f', f' ≠ (0 : Fin 3) ∧ G₁.tgt f' = G₁.tgt 0 :=
  ⟨1, by decide, by simp [G₁]⟩

/-- `[e₀, e₂]` is an omnitig of `G₁`: every arc out of `1` is `e₂`. -/
theorem isOmnitig_e₀_e₂ : IsOmnitig G₁ [0, 2] := by
  refine ⟨by simp, by simp [IsWalk, G₁], ?_⟩
  intro i j hi hij hj p hp f₁ hf₁ l hl hsrc htgt hf₁ne hlne
  obtain rfl : j = 1 := by simp at hj; omega
  have hf₁2 : f₁ = 2 := by
    revert hsrc
    fin_cases f₁ <;> simp [G₁]
  exact hf₁ne (by simp [hf₁2])

/-- The tail `[e₂]` never enters `h(e₀) = 1`. -/
theorem tail_avoids : ∀ e ∈ [(2 : Fin 3)], G₁.tgt e ≠ G₁.tgt 0 := by
  simp [G₁]

/-- Unique extension: `[e₀, e₂, e₁]` is an omnitig, by part 1b of the extension property. -/
theorem isOmnitig_e₀_e₂_e₁ : IsOmnitig G₁ [0, 2, 1] := by
  have h := (isOmnitig_extension_property G₁ strongly_connected_G₁ join_e₀
    isOmnitig_e₀_e₂).2.1 tail_avoids 1
  refine h ⟨by decide, by simp [G₁], ⟨[], by simp [WalkFrom, G₁], by simp⟩, ?_⟩
  intro g' hg' hsrc _
  revert hg' hsrc
  fin_cases g' <;> simp [G₁]

/-- Non-extension: `[e₀, e₂, e₀]` is not an omnitig, by part 2 (at most one extension). -/
theorem not_isOmnitig_e₀_e₂_e₀ : ¬ IsOmnitig G₁ [0, 2, 0] := fun h =>
  absurd ((isOmnitig_extension_property G₁ strongly_connected_G₁ join_e₀
    isOmnitig_e₀_e₂).2.2.1 1 0 isOmnitig_e₀_e₂_e₁ h) (by decide)

/-- Non-extension: `[e₀, e₂, e₂]` is not an omnitig, by part 1a (`e₂` does not leave `0`). -/
theorem not_isOmnitig_e₀_e₂_e₂ : ¬ IsOmnitig G₁ [0, 2, 2] := fun h => by
  have := ((isOmnitig_extension_property G₁ strongly_connected_G₁ join_e₀
    isOmnitig_e₀_e₂).1 2 h).2.1
  simp [G₁] at this

/-- The oracle step on the candidate list `[e₁]` returns `e₁` after one query. -/
theorem extensionStep_G₁ :
    extensionStep G₁ (fun _ => true) [1] = ⟨some 1, 1⟩ := rfl

/-- When two entries pass, the oracle step returns `none` after two queries: it needs exactly one
success, rather than taking the first. -/
theorem extensionStep_G₁_two :
    extensionStep G₁ (fun _ => true) [0, 1] = ⟨none, 2⟩ := rfl

/-- Part 3 for `G₁`: the step costs one query and its answer is the omnitig extension. -/
example : (extensionStep G₁ (fun _ => true) [1]).time = 1 ∧
    ((extensionStep G₁ (fun _ => true) [1]).ret = some 1 ↔ IsOmnitig G₁ [0, 2, 1]) := by
  have h3 := (isOmnitig_extension_property G₁ strongly_connected_G₁ join_e₀
    isOmnitig_e₀_e₂).2.2.2 [1] (by simp) (by
      intro e
      fin_cases e <;> simp [G₁]) (fun _ => true) (by
      intro v
      simp only [true_iff]
      fin_cases v
      · exact ⟨[1], by simp [WalkFrom, G₁], by decide⟩
      · exact ⟨[], by simp [WalkFrom, G₁], by simp⟩)
  exact ⟨h3.1, h3.2 tail_avoids 1⟩

/-- The test multigraph `G₂`: one node and two loops `a = 0` and `b = 1`. -/
def G₂ : Multigraph (Fin 1) (Fin 2) where
  src _ := 0
  tgt _ := 0

/-- A path of `G₂` is a single loop. -/
theorem path_G₂ {p : List (Fin 2)} (hp : IsPath G₂ p) : ∃ e, p = [e] := by
  obtain ⟨hne, -, hnd, -⟩ := hp
  match p, hne, hnd with
  | [e], _, _ => exact ⟨e, rfl⟩
  | _ :: _ :: _, _, hnd => simp [G₂] at hnd

/-- Boundary: `[a, b]` is an omnitig, although `a` itself leaves its end and reaches back. -/
theorem isOmnitig_a_b : IsOmnitig G₂ [0, 1] := by
  refine ⟨by simp, by simp [IsWalk, G₂], ?_⟩
  intro i j hi hij hj p hp f₁ hf₁ l hl hsrc htgt hf₁ne hlne
  obtain rfl : j = 1 := by simp at hj; omega
  obtain rfl : i = 1 := by omega
  obtain ⟨e, rfl⟩ := path_G₂ hp
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf₁
  simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hl
  subst hf₁
  subst hl
  revert hf₁ne hlne
  fin_cases e <;> simp

/-- Boundary: `[a, b, b]` is not an omnitig; the loop `a` is a forbidden path at `(2, 2)`. -/
theorem not_isOmnitig_a_b_b : ¬ IsOmnitig G₂ [0, 1, 1] := by
  rintro ⟨-, -, h⟩
  exact h 2 2 (by omega) le_rfl (by simp) [0] ⟨by simp, by simp [IsWalk], by simp, by simp⟩
    0 (by simp) 0 (by simp) (by simp [G₂]) (by simp [G₂]) (by decide) (by decide)

/-- In `G₂`, `b` is the only arc other than `a` that leaves the end of `[a, b]` and reaches
back, and `a` is a join arc; so part 1b needs its condition that no arc of `W` enters `h(a)`. -/
example : (∀ g', g' ≠ (0 : Fin 2) → G₂.src g' = G₂.tgt 1 →
      (∃ p, WalkFrom G₂ (G₂.tgt g') (G₂.tgt 0) p ∧ (0 : Fin 2) ∉ p) → g' = 1) ∧
    (∃ p, WalkFrom G₂ (G₂.tgt 1) (G₂.tgt 0) p ∧ (0 : Fin 2) ∉ p) ∧
    G₂.tgt 1 = G₂.tgt 0 ∧ ¬ IsOmnitig G₂ [0, 1, 1] := by
  refine ⟨fun g' hg' _ _ => ?_, ⟨[], by simp [WalkFrom, G₂], by simp⟩, by simp [G₂],
    not_isOmnitig_a_b_b⟩
  revert hg'
  fin_cases g' <;> simp

/-- `a` is a join arc of `G₂`: `b` has the same head. -/
theorem join_a : ∃ f', f' ≠ (0 : Fin 2) ∧ G₂.tgt f' = G₂.tgt 0 :=
  ⟨1, by decide, rfl⟩

/-- `G₂` is strongly connected. -/
theorem strongly_connected_G₂ : ∀ u v : Fin 1, ∃ p, WalkFrom G₂ u v p := by
  intro u v
  exact ⟨[], Subsingleton.elim u v⟩

/-- Part 1a needs no condition on `W`: the tail `[b]` of the omnitig `[a, b]` enters `h(a)`, and
part 1a still rules out `[a, b, a]`, whose last arc is `a` itself. -/
theorem not_isOmnitig_a_b_a : ¬ IsOmnitig G₂ [0, 1, 0] := fun h =>
  ((isOmnitig_extension_property G₂ strongly_connected_G₂ join_a isOmnitig_a_b).1 0 h).1 rfl

end Cslib.Bioinformatics.Assembly.Omnitig.ExtensionTests

/-! ## Axiom audit -/

#print axioms Cslib.Bioinformatics.Assembly.Omnitig.isOmnitig_extension_property
