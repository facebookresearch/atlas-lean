/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Negator

/-!
# Components of the coloring circuit

The three base components constrain signals, not specific colors. The two wires
can accommodate prescribed colors at both ends, provided the signals agree for a
positive wire and disagree for a negative one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open Cslib.Complexity.Karp

/-- The five local gadgets: a copier, a permutation gadget, a true constant, and positive and
negating wires. -/
inductive Kind | copy | perm | one | pos | negated

/-- Whether the gadget is a positive or negating wire. -/
def Kind.wire : Kind → Bool
  | .pos | .negated => true
  | _ => false

/-- The number of signal pairs: three for `copy` and `perm`, one for `one`, and two for each
wire. -/
def Kind.ports : Kind → ℕ
  | .copy | .perm => 3
  | .one => 1
  | _ => 2

/-- The local edge list for each gadget, built from triangles and negation gadgets. -/
def Kind.edges : Kind → Edges
  | .perm => tri 0 2 4 ++ tri 1 3 5
  | .one => tri 0 1 2
  | .copy => tri 6 8 10 ++ tri 7 9 11 ++ tri 12 13 14 ++
      neg 0 1 6 7 12 15 ++ neg 2 3 8 9 13 23 ++ neg 4 5 10 11 14 31
  | .pos => neg 0 1 4 5 6 8 ++ neg 4 5 2 3 7 16
  | .negated => neg 0 1 4 5 8 11 ++ neg 4 5 6 7 9 19 ++ neg 6 7 2 3 10 27

/-- All three Boolean signals have the same value. -/
def Agree (a b c : Bool) : Prop := a = b ∧ b = c

/-- The number of true signals among the three is not one. -/
def Permits (a b c : Bool) : Prop :=
  (a = true → b || c) ∧ (b = true → a || c) ∧ (c = true → a || b)

/-- The port constraints: `copy` requires agreement, `perm` rules out exactly one true signal,
`one` requires truth, `pos` requires equal signals, and `negated` requires opposite signals. -/
def Kind.Accepts (k : Kind) (s : ℕ → Bool) : Prop :=
  match k with
  | .copy => Agree (s 0) (s 1) (s 2)
  | .perm => Permits (s 0) (s 1) (s 2)
  | .one => s 0 = true
  | .pos => s 0 = s 1
  | .negated => s 0 = !s 1

/-- If two signal assignments agree on every port, the gadget accepts one if and only if it
accepts the other. -/
theorem Kind.congr (k : Kind) {s t : ℕ → Bool} (h : ∀ j < k.ports, s j = t j) :
    k.Accepts s ↔ k.Accepts t := by
  cases k <;> simp only [Kind.ports] at h <;> simp only [Kind.Accepts] <;>
    simp only [h 0 (by decide)]
  all_goals simp only [h 1 (by decide)]
  all_goals rw [h 2 (by decide)]

private theorem flip_bit : ∀ a b c d e : Color,
    Inverts a b c d e → bit a b = !bit c d := by
  unfold Inverts Rainbow
  decide

private theorem perms : ∀ a b c d e f : Color, Rainbow a c e → Rainbow b d f →
    Permits (bit a b) (bit c d) (bit e f) := by
  unfold Rainbow Permits
  decide +kernel

-- In two permutations differing in two positions, the two differing pairs have
-- the same missing color. The triangle of spare vertices rules this out.
private theorem copier : ∀ a b c d e f : Color, Rainbow a c e → Rainbow b d f →
    (∀ x y z : Color, Rainbow x y z →
      (a ≠ b → Rainbow a b x) → (c ≠ d → Rainbow c d y) → (e ≠ f → Rainbow e f z) →
      Agree (!bit a b) (!bit c d) (!bit e f)) := by
  unfold Rainbow Agree
  decide +kernel

private theorem spare {a b c d e : Color} (h : Inverts a b c d e) (hne : c ≠ d) :
    Rainbow c d e := (h.resolve_right (fun r => hne r.1)).2

/-- Every proper coloring of a gadget's edges induces signals accepted by that gadget. -/
theorem Kind.sound (k : Kind) (f : Paint) (h : ColProper f k.edges) :
    k.Accepts (signal f) := by
  cases k <;> simp only [edges, proper_append, proper_tri, and_assoc] at h <;>
    simp only [Accepts, signal]
  · obtain ⟨h₁, h₂, h₃, l, m, r⟩ := h
    have x := neg_sound _ _ _ _ _ _ _ l
    have y := neg_sound _ _ _ _ _ _ _ m
    have z := neg_sound _ _ _ _ _ _ _ r
    rw [flip_bit _ _ _ _ _ x, flip_bit _ _ _ _ _ y, flip_bit _ _ _ _ _ z]
    exact copier _ _ _ _ _ _ h₁ h₂ _ _ _ h₃ (spare x) (spare y) (spare z)
  · exact perms _ _ _ _ _ _ h.1 h.2
  · exact decide_eq_true h.1
  · have x := flip_bit _ _ _ _ _ (neg_sound _ _ _ _ _ _ _ h.1)
    have y := flip_bit _ _ _ _ _ (neg_sound _ _ _ _ _ _ _ h.2)
    rw [y, Bool.not_not] at x
    exact x
  · have x := flip_bit _ _ _ _ _ (neg_sound _ _ _ _ _ _ _ h.1)
    have y := flip_bit _ _ _ _ _ (neg_sound _ _ _ _ _ _ _ h.2.1)
    have z := flip_bit _ _ _ _ _ (neg_sound _ _ _ _ _ _ _ h.2.2)
    rw [y, Bool.not_not, z] at x
    exact x

private def Realizes (f : Paint) (k : ℕ) (es : Edges) : Prop :=
  ∃ g : Paint, ColProper g es ∧ ∀ j < k, g j = f j

private theorem Realizes.add {f : Paint} {k : ℕ} {es : Edges} (hr : Realizes f k es)
    (a b c d e i : ℕ) (h : Inverts (f a) (f b) (f c) (f d) (f e))
    (hb : a < k ∧ b < k ∧ c < k ∧ d < k ∧ e < k ∧ k ≤ i)
    (hm : ∀ p ∈ es, p.1 < i ∧ p.2 < i) : Realizes f k (es ++ neg a b c d e i) := by
  obtain ⟨g, hg, ho⟩ := hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hi⟩ := hb
  rw [← ho a h₁, ← ho b h₂, ← ho c h₃, ← ho d h₄, ← ho e h₅] at h
  obtain ⟨u, hu, hn⟩ := neg_complete g a b c d e i h (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨u, (proper_append ..).mpr ⟨?_, hn⟩, fun j hj => (hu j (by omega)).trans (ho j hj)⟩
  intro p hp
  rw [hu _ (hm _ hp).1, hu _ (hm _ hp).2]
  exact hg p hp

private def palette (colors : List Color) : Paint := fun i => colors.getD i 0

private theorem copy_exists (b : Bool) : ∃ f, ColProper f Kind.copy.edges ∧
    signal f 0 = b ∧ signal f 1 = b ∧ signal f 2 = b := by
  let u : List Color := [0, 0, 1, 1, 2, 2]
  let v : List Color := [0, 1, 1, 2, 2, 0]
  let f := palette ((if b then v ++ u else u ++ v) ++ [2, 0, 1])
  have h : Realizes f 15 (tri 6 8 10 ++ tri 7 9 11 ++ tri 12 13 14) := by
    refine ⟨f, ?_, fun _ _ => rfl⟩
    rw [proper_append, proper_append, proper_tri, proper_tri, proper_tri]
    unfold Rainbow
    dsimp only [f, u, v]; cases b <;> decide
  have l := h.add 0 1 6 7 12 15
    (by unfold Inverts Rainbow; dsimp only [f, u, v]; cases b <;> decide)
    (by decide) (by decide)
  have m := l.add 2 3 8 9 13 23
    (by unfold Inverts Rainbow; dsimp only [f, u, v]; cases b <;> decide)
    (by decide) (by decide)
  obtain ⟨g, hg, he⟩ := m.add 4 5 10 11 14 31
    (by unfold Inverts Rainbow; dsimp only [f, u, v]; cases b <;> decide) (by decide) (by decide)
  refine ⟨g, hg, ?_⟩
  change bit (g 0) (g 1) = b ∧ bit (g 2) (g 3) = b ∧ bit (g 4) (g 5) = b
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide),
    he 5 (by decide)]
  dsimp only [f, u, v]; cases b <;> decide

private theorem perm_exists : ∀ a b c : Bool, Permits a b c →
    ∃ x y z : Color, Rainbow x y z ∧ bit 0 x = a ∧ bit 1 y = b ∧ bit 2 z = c := by
  unfold Permits Rainbow
  decide

/-- For a gadget that is not a wire, every accepted signal assignment is realized on all its ports
by a proper coloring of its edges. -/
theorem Kind.base (k : Kind) (h : k.wire = false) (s : ℕ → Bool) (hs : k.Accepts s) :
    ∃ f, ColProper f k.edges ∧ ∀ j < k.ports, signal f j = s j := by
  cases k <;> simp only [wire, Bool.true_eq_false] at h
  · obtain ⟨f, hf, h₀, h₁, h₂⟩ := copy_exists (s 0)
    change Agree (s 0) (s 1) (s 2) at hs
    refine ⟨f, hf, fun j hj => ?_⟩
    change j < 3 at hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    · exact h₀
    · exact h₁.trans hs.1
    · exact h₂.trans (hs.1.trans hs.2)
  · obtain ⟨x, y, z, hr, hx, hy, hz⟩ := perm_exists (s 0) (s 1) (s 2) hs
    refine ⟨palette [0, x, 1, y, 2, z], ?_, fun j hj => ?_⟩
    · rw [edges, proper_append, proper_tri, proper_tri]
      exact ⟨show Rainbow 0 1 2 by unfold Rainbow; decide, hr⟩
    · change j < 3 at hj
      rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
  · refine ⟨palette [0, 1, 2], ?_, fun j hj => ?_⟩
    · rw [edges, proper_tri]
      exact show Rainbow 0 1 2 by unfold Rainbow; decide
    · change j < 1 at hj
      obtain rfl : j = 0 := by omega
      exact Eq.symm (show s 0 = true from hs)

private theorem pair_exists : ∀ a b c d : Color, bit a b = bit c d →
    ∃ x y r s : Color, Inverts a b x y r ∧ Inverts x y c d s := by
  unfold Inverts Rainbow
  decide +kernel

private theorem inv_exists : ∀ a b : Color,
    ∃ x y r : Color, Inverts a b x y r := by
  unfold Inverts Rainbow
  decide

/-- If a wire accepts the signals of a coloring, there is a proper coloring of its edges that
agrees with the original coloring on the first four vertices. -/
theorem Kind.extend (k : Kind) (h : k.wire = true) (f : Paint) (hf : k.Accepts (signal f)) :
    ∃ g : Paint, ColProper g k.edges ∧ ∀ j < 4, g j = f j := by
  cases k <;> simp only [wire, Bool.false_eq_true] at h
  · obtain ⟨x, y, r, s, hx, hy⟩ := pair_exists (f 0) (f 1) (f 2) (f 3) hf
    let p := palette [f 0, f 1, f 2, f 3, x, y, r, s]
    have z : Realizes p 8 [] := ⟨p, by simp [ColProper], fun _ _ => rfl⟩
    have l := z.add 0 1 4 5 6 8 hx (by decide) (by decide)
    obtain ⟨g, hg, he⟩ := l.add 4 5 2 3 7 16 hy (by decide) (by decide)
    refine ⟨g, hg, fun j hj => ?_⟩
    rw [he j (by omega)]
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨x, y, r, hx⟩ := inv_exists (f 0) (f 1)
    have heq : bit x y = bit (f 2) (f 3) := by
      have hnot : (!bit x y) = (!bit (f 2) (f 3)) := (flip_bit _ _ _ _ _ hx).symm.trans hf
      simpa using congrArg Bool.not hnot
    obtain ⟨u, v, s, t, hy, hz⟩ := pair_exists x y (f 2) (f 3) heq
    let p := palette [f 0, f 1, f 2, f 3, x, y, u, v, r, s, t]
    have z : Realizes p 11 [] := ⟨p, by simp [ColProper], fun _ _ => rfl⟩
    have l := z.add 0 1 4 5 8 11 hx (by decide) (by decide)
    have m := l.add 4 5 6 7 9 19 hy (by decide) (by decide)
    obtain ⟨g, hg, he⟩ := m.add 6 7 2 3 10 27 hz (by decide) (by decide)
    refine ⟨g, hg, fun j hj => ?_⟩
    rw [he j (by omega)]
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl | rfl <;> rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
