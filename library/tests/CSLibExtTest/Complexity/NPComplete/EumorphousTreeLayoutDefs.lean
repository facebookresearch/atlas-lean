/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EumorphousTreeLayoutDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EumorphousTreeLayout

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EumorphousTreeLayoutInstance) :
    eumorphousTreeLayoutDec (bitEncode i) = true ↔
      WellFormed i ∧ EumorphousTreeLayoutFeasible i := by
  simp [eumorphousTreeLayoutDec, bitDecode_bitEncode]

/-- A vertex with no children has only itself as a descendant. -/
private theorem desc_leaf (i : EumorphousTreeLayoutInstance) {u w : Fin i.1}
    (h : IsDescendant i u w) (hu : ∀ b c, ¬ IsChild i b u c) : w = u := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨b, hc⟩, -⟩
  · exact h.symm
  · exact absurd hc (hu b c)

/-- A single vertex, the root `0`, and the width bound `K`. -/
private abbrev single (K : ℕ) : EumorphousTreeLayoutInstance := (1, 0, [], K)

/-- A root `0` with the left child `1` and the right child `2`, and the width bound `K`. -/
private abbrev cherry (K : ℕ) : EumorphousTreeLayoutInstance :=
  (3, 0, [(0, 1, false), (0, 2, true)], K)

/-- The single vertex is drawn at the origin. -/
private theorem single_feasible : EumorphousTreeLayoutFeasible (single 1) := by
  have hc : ∀ b (p c : Fin (single 1).1), ¬ IsChild (single 1) b p c := fun b p c h => by
    simp [IsChild] at h
  refine ⟨fun _ => (0, 0), fun a b _ => Subsingleton.elim a b, ⟨0, fun _ => by simp⟩,
    fun _ _ => rfl, fun b p c h => absurd h (hc b p c),
        fun u v h => absurd (Subsingleton.elim u v) h,
    fun p c h => absurd h (hc _ p c), fun p c h => absurd h (hc _ p c),
    fun p l r h => absurd h (hc _ p l), fun b₁ b₂ p₁ c₁ p₂ c₂ h => absurd h (hc b₁ p₁ c₁),
    fun u v φ _ => ⟨0, fun w _ => by simp⟩⟩

/-- The single vertex is a well-formed tree. -/
private theorem single_wellFormed : WellFormed (single 1) :=
  ⟨by decide, by simp, by simp, by simp, by simp,
    fun v => ⟨0, rfl, by rw [Subsingleton.elim v 0]; exact .refl⟩, by decide⟩

/-- The two children lie strictly left and right of the root, so the drawing is at least `2`
wide, over the bound `1`. -/
private theorem cherry_infeasible : ¬ EumorphousTreeLayoutFeasible (cherry 1) := by
  rintro ⟨pt, -, ⟨a, ha⟩, -, -, -, hr, hl, -⟩
  have h1 := hl 0 1 (show ((0 : ℕ), (1 : ℕ), false) ∈ (cherry 1).2.2.1 by simp)
  have h2 := hr 0 2 (show ((0 : ℕ), (2 : ℕ), true) ∈ (cherry 1).2.2.1 by simp)
  have b1 := ha 1
  have b2 := ha 2
  change a ≤ _ ∧ _ ≤ a + 1 at b1 b2
  omega

/-- `cherry K` is a well-formed binary tree for `0 < K`. -/
private theorem cherry_wellFormed : WellFormed (cherry 1) := by
  refine ⟨by decide, by simp, by decide, by simp, by simp, fun v => ⟨0, rfl, ?_⟩, by decide⟩
  fin_cases v
  · exact .refl
  · exact .single ⟨false, show ((0 : ℕ), (1 : ℕ), false) ∈ (cherry 1).2.2.1 by simp⟩
  · exact .single ⟨true, show ((0 : ℕ), (2 : ℕ), true) ∈ (cherry 1).2.2.1 by simp⟩

/-- The decision problem accepts the encoding of `single 1`. -/
example : eumorphousTreeLayoutDec (bitEncode (single 1)) = true := by
  simp [eumorphousTreeLayoutDec, bitDecode_bitEncode, single_wellFormed, single_feasible]

/-- It rejects the encoding of the well-formed instance `cherry 1`. -/
example : WellFormed (cherry 1) ∧ eumorphousTreeLayoutDec (bitEncode (cherry 1)) = false :=
  ⟨cherry_wellFormed, by
    simp [eumorphousTreeLayoutDec, bitDecode_bitEncode, cherry_infeasible]⟩

/-- The subtree test does not ask for a bijection: the constant map to the leaf `2` matches the
leaf `1` with it. -/
example : IsSubtreeIso (cherry 1) 1 2 (fun _ => 2) := by
  have h1 : ∀ b c, ¬ IsChild (cherry 1) b 1 c := fun b c h => by simp [IsChild] at h
  have h2 : ∀ b c, ¬ IsChild (cherry 1) b 2 c := fun b c h => by simp [IsChild] at h
  refine ⟨rfl, fun w hw b => ?_⟩
  obtain rfl := desc_leaf _ hw h1
  exact ⟨fun c h => absurd h (h1 b c), fun ⟨c, h⟩ => absurd h (h2 b c)⟩

/-- Malformed: the root `5` is not a vertex. -/
example : ¬ WellFormed ((1, 5, [], 1) : EumorphousTreeLayoutInstance) := fun h =>
  absurd h.1 (by decide)

/-- Malformed: two left children of the root. -/
example : ¬ WellFormed ((3, 0, [(0, 1, false), (0, 2, false)], 2) : EumorphousTreeLayoutInstance) :=
  fun h => absurd (h.2.2.2.2.1 (0, 1, false) (by simp) (0, 2, false) (by simp) rfl rfl) (by decide)

/-- Malformed: the width bound `K = 0`. The single vertex still fits, so the feasibility
predicate alone accepts the instance. -/
example : EumorphousTreeLayoutFeasible (single 0) ∧ ¬ WellFormed (single 0) := by
  have hc : ∀ b (p c : Fin (single 0).1), ¬ IsChild (single 0) b p c := fun b p c h => by
    simp [IsChild] at h
  refine ⟨⟨fun _ => (0, 0), fun a b _ => Subsingleton.elim a b, ⟨0, fun _ => by simp⟩,
    fun _ _ => rfl, fun b p c h => absurd h (hc b p c),
        fun u v h => absurd (Subsingleton.elim u v) h,
    fun p c h => absurd h (hc _ p c), fun p c h => absurd h (hc _ p c),
    fun p l r h => absurd h (hc _ p l), fun b₁ b₂ p₁ c₁ p₂ c₂ h => absurd h (hc b₁ p₁ c₁),
    fun u v φ _ => ⟨0, fun w _ => by simp⟩⟩, fun h => absurd h.2.2.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : eumorphousTreeLayoutDec [true] = false := by
  have h : bitDecode (α := EumorphousTreeLayoutInstance) [true] = none := rfl
  simp [eumorphousTreeLayoutDec, h]

end MetaMathlibExt.Complexity.NPComplete.EumorphousTreeLayout
