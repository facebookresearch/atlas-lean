/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonContainmentForFreeBSchemesDefs

namespace MetaMathlibExt.Complexity.NPComplete.NonContainmentForFreeBSchemes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NonContainmentForFreeBSchemesInstance) :
    nonContainmentForFreeBSchemesDec (bitEncode i) = true ↔
      WellFormed i ∧ NonContainmentForFreeBSchemesFeasible i := by
  simp [nonContainmentForFreeBSchemesDec, bitDecode_bitEncode]

/-- The scheme that outputs the function `f` at once. -/
private abbrev leaf (f : ℕ) : Scheme := [(false, f, 0, 0)]

/-- A single leaf has no test node, so no node has a child. -/
private theorem leaf_no_child (f k k' : ℕ) : ¬ Child (leaf f) k k' := by
  rintro ⟨b, l, r, h, -⟩
  match k, h with
  | 0, h | _ + 1, h => simp at h

/-- A single leaf is a free B-scheme. -/
private theorem leaf_free (f : ℕ) : IsFreeBScheme (leaf f) := by
  refine ⟨by simp, fun k b l r h => ?_, fun k g l r h => ?_, fun k h => ?_, fun k hk => ?_,
    fun k k' b b' l r l' r' h => ?_⟩
  · match k, h with
    | 0, h | _ + 1, h => simp at h
  · match k, h with
    | 0, h => simp at h; omega
    | _ + 1, h => simp at h
  · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    exact leaf_no_child f _ _ hc
  · obtain rfl : k = 0 := by simpa using hk
    exact Relation.ReflTransGen.refl
  · match k, h with
    | 0, h | _ + 1, h => simp at h

/-- From the root of a single leaf, every computation stays at the root. -/
private theorem leaf_reach (f : ℕ) (t : ℕ → Bool) {j : ℕ}
    (h : Relation.ReflTransGen (Next (leaf f) t) 0 j) : j = 0 := by
  induction h with
  | refl => rfl
  | tail _ hn ih =>
    subst ih
    obtain ⟨b, l, r, h, -⟩ := hn
    simp at h

/-- A single leaf ends at its own function. -/
private theorem leaf_endsAt {f g : ℕ} {t : ℕ → Bool} (h : EndsAt (leaf f) t g) : g = f := by
  obtain ⟨j, l, r, hj, hs⟩ := h
  obtain rfl := leaf_reach f t hj
  simp at hs
  exact hs.1.symm

/-- A test of `b₀` sends the computation to its left child when `b₀` is true and to its right
child otherwise. -/
example : EndsAt [(true, 0, 1, 2), (false, 1, 0, 0), (false, 2, 0, 0)] (fun _ => true) 1 ∧
    EndsAt [(true, 0, 1, 2), (false, 1, 0, 0), (false, 2, 0, 0)] (fun _ => false) 2 :=
  ⟨⟨1, 0, 0, Relation.ReflTransGen.single ⟨0, 1, 2, rfl, rfl⟩, rfl⟩,
    ⟨2, 0, 0, Relation.ReflTransGen.single ⟨0, 1, 2, rfl, rfl⟩, rfl⟩⟩

/-- Leaves with the functions `1` and `2` disagree on every assignment, so the first is not
contained in the second and the decision problem accepts the pair. -/
example : nonContainmentForFreeBSchemesDec (bitEncode ((leaf 1, leaf 2) :
    NonContainmentForFreeBSchemesInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨leaf_free 1, leaf_free 2⟩, fun _ => true, 1, 2,
    ⟨0, 0, 0, Relation.ReflTransGen.refl, rfl⟩, ⟨0, 0, 0, Relation.ReflTransGen.refl, rfl⟩,
    by decide, by decide⟩

/-- Two equal leaves always agree. -/
private theorem same_infeasible :
    ¬ NonContainmentForFreeBSchemesFeasible ((leaf 1, leaf 1) :
      NonContainmentForFreeBSchemesInstance) := by
  rintro ⟨t, f₁, f₂, h₁, h₂, hne, -⟩
  exact hne ((leaf_endsAt h₁).trans (leaf_endsAt h₂).symm)

/-- The decision problem rejects the well-formed pair of equal leaves. -/
example : WellFormed ((leaf 1, leaf 1) : NonContainmentForFreeBSchemesInstance) ∧
    nonContainmentForFreeBSchemesDec (bitEncode ((leaf 1, leaf 1) :
      NonContainmentForFreeBSchemesInstance)) = false :=
  ⟨⟨leaf_free 1, leaf_free 1⟩,
    by simp [nonContainmentForFreeBSchemesDec, bitDecode_bitEncode, same_infeasible]⟩

/-- The function `0` of the first scheme stands for an undefined result, so it never witnesses
non-containment, even against a different leaf. -/
example : WellFormed ((leaf 0, leaf 2) : NonContainmentForFreeBSchemesInstance) ∧
    ¬ NonContainmentForFreeBSchemesFeasible ((leaf 0, leaf 2) :
      NonContainmentForFreeBSchemesInstance) := by
  refine ⟨⟨leaf_free 0, leaf_free 2⟩, ?_⟩
  rintro ⟨t, f₁, f₂, h₁, -, -, h0⟩
  exact h0 (leaf_endsAt h₁)

/-- A second leaf that the root cannot reach makes the first scheme malformed, though the root
still disagrees with the leaf `2`. -/
example : NonContainmentForFreeBSchemesFeasible (([(false, 1, 0, 0), (false, 3, 0, 0)], leaf 2) :
      NonContainmentForFreeBSchemesInstance) ∧
    ¬ WellFormed (([(false, 1, 0, 0), (false, 3, 0, 0)], leaf 2) :
      NonContainmentForFreeBSchemesInstance) := by
  refine ⟨⟨fun _ => true, 1, 2, ⟨0, 0, 0, Relation.ReflTransGen.refl, rfl⟩,
    ⟨0, 0, 0, Relation.ReflTransGen.refl, rfl⟩, by decide, by decide⟩, fun h => ?_⟩
  have hr := h.1.2.2.2.2.1 1 (by decide)
  obtain h10 | ⟨c, -, hc⟩ := Relation.ReflTransGen.cases_tail hr
  · exact absurd h10 (by decide)
  obtain ⟨b, l, r, hb, -⟩ := hc
  match c, hb with
  | 0, hb | 1, hb | _ + 2, hb => simp at hb

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonContainmentForFreeBSchemesDec [true] = false := by
  have h : bitDecode (α := NonContainmentForFreeBSchemesInstance) [true] = none := rfl
  simp [nonContainmentForFreeBSchemesDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonContainmentForFreeBSchemes
