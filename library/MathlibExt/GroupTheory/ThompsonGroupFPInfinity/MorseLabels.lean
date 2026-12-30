/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.GapFace
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matched and critical labels of the free group-ring complex

Matched pairs are indexed by their upper cube. The pivot is the zero face
at the first deviation. The label and gap encodings agree on all faces, so
the inverse pairing and strict order apply to the actual basis labels.
-/

@[expose] public section

namespace ThompsonCubical.Morse

/-- Critical basis labels in degree `n`. -/
abbrev Critical (n : ℕ) := {σ : Label n // pairing (gapList σ) = .critical}

/-- Upper basis labels whose pivot has degree `n`. -/
abbrev Pair (n : ℕ) := {σ : Label (n + 1) // ∃ d, pairing (gapList σ) = .upper d}

/-- The pivot direction of the upper member of a matching pair. -/
def slot {n : ℕ} (u : Pair n) : Fin (n + 1) :=
  ⟨neutral (gapList u.val), by
    obtain ⟨d, hd⟩ := u.property
    simpa only [gapList_length] using (upper_length hd).2⟩

/-- Lower basis label of a pair, as a zero face of its upper label. -/
def lower {n : ℕ} (u : Pair n) : Label n := faceLabel u.val (slot u) false

/-- In actual cube coordinates, taking the pivot face realizes the matching on gap lists. -/
theorem paired {n : ℕ} (u : Pair n) : pairing (gapList u.val) = .upper (gapList (lower u)) := by
  obtain ⟨d, hd⟩ := u.property
  rw [lower, gapList_face, show (slot u).val = neutral (gapList u.val) from rfl, pivot_face hd]
  exact hd

/-- The inverse pairing recovers the upper cube from the pivot label. -/
theorem paired_lower {n : ℕ} (u : Pair n) : pairing (gapList (lower u)) = .lower (gapList u.val) :=
  (pairing_inverse _).1 _ (paired u)

/-- Two different pairs cannot share their pivot. -/
theorem lower_injective (n : ℕ) : Function.Injective (@lower n) := by
  intro u v h
  have e := paired_lower u
  rw [h, paired_lower v] at e
  exact Subtype.ext (gapList_injective _ (Match.lower.inj e).symm)

private theorem of_matched_lower {n : ℕ} (σ : Label n) {u : List ℕ}
    (h : pairing (gapList σ) = .lower u) :
    ∃ p : Pair n, lower p = σ := by
  have hu := (pairing_inverse _).2 _ h
  have len := (upper_length hu).1
  rw [gapList_length] at len
  obtain ⟨τ, ht⟩ := exists_gapList u len
  let p : Pair n := ⟨τ, gapList σ, ht ▸ hu⟩
  refine ⟨p, gapList_injective n ?_⟩
  exact Match.upper.inj ((paired p).symm.trans (show pairing (gapList p.val) = _ from ht ▸ hu))

/-- Positive-dimensional labels are exhausted by the upper, lower, and critical sets. -/
theorem cases_succ {n : ℕ} (σ : Label (n + 1)) : (∃ u : Pair n, u.val = σ) ∨
    (∃ v : Pair (n + 1), lower v = σ) ∨ ∃ k : Critical (n + 1), k.val = σ := by
  cases e : pairing (gapList σ) with
  | upper d => exact .inl ⟨⟨σ, d, e⟩, rfl⟩
  | lower u => exact .inr (.inl (of_matched_lower σ e))
  | critical => exact .inr (.inr ⟨⟨σ, e⟩, rfl⟩)

/-- Every degree-zero basis label is critical. -/
theorem zero_critical (σ : Label 0) : pairing (gapList σ) = .critical := by
  have h := List.length_eq_zero_iff.mp (gapList_length σ)
  rw [h]; rfl

/-- There are finitely many critical labels in each degree. -/
instance criticalFinite (n : ℕ) : Finite (Critical n) := by
  classical
  cases n with
  | zero =>
    apply Finite.of_injective (fun _ : Critical 0 ↦ ())
    intro a b _
    apply Subtype.ext
    ext i
    exact i.elim0
  | succ n =>
    let first := List.replicate n 1 ++ [0]
    apply Finite.of_injective (fun c : Critical (n + 1) ↦ decide (gapList c.val = first))
    intro a b h
    have ha := (critical_iff n (gapList_length a.val)).mp a.property
    have hb := (critical_iff n (gapList_length b.val)).mp b.property
    exact Subtype.ext (gapList_injective _ (by dsimp only [first] at h; grind))

/-- There is exactly one critical generator in degree zero. -/
theorem critical_card_zero : Nat.card (Critical 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun a b ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ i.elim0)⟩, ?_⟩
  obtain ⟨v, _⟩ := exists_gapList (n := 0) [] rfl
  exact ⟨v, zero_critical v⟩

/-- There are exactly two distinct critical generators in each positive degree. -/
theorem critical_card_succ (n : ℕ) : Nat.card (Critical (n + 1)) = 2 := by
  let a := List.replicate n 1 ++ [0]
  let b := List.replicate (n + 1) (1 : ℕ)
  have ha : a.length = n + 1 := by simp [a]
  have hb : b.length = n + 1 := by simp [b]
  have hab : a ≠ b := by
    intro e
    have h : (0 : ℕ) ∈ b := e ▸ (show 0 ∈ a by simp [a])
    simp [b] at h
  obtain ⟨σ, hσ⟩ := exists_gapList a ha
  obtain ⟨τ, hτ⟩ := exists_gapList b hb
  let u : Critical (n + 1) := ⟨σ, (critical_iff n (gapList_length σ)).mpr (Or.inl hσ)⟩
  let v : Critical (n + 1) := ⟨τ, (critical_iff n (gapList_length τ)).mpr (Or.inr hτ)⟩
  refine Nat.card_eq_two_iff.mpr ⟨u, v, fun h ↦ hab ?_, Set.eq_univ_of_forall ?_⟩
  · exact hσ.symm.trans ((congrArg (fun c : Critical (n + 1) ↦ gapList c.val) h).trans hτ)
  · intro z
    rcases (critical_iff n (gapList_length z.val)).mp z.property with h | h
    · exact Or.inl (Subtype.ext (gapList_injective _ (h.trans hσ.symm)))
    · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (gapList_injective _ (h.trans hτ.symm))))

end ThompsonCubical.Morse
