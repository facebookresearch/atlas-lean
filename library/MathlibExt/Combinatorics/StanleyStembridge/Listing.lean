/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Levels
public import MathlibExt.Combinatorics.StanleyStembridge.TallWalk
import MathlibExt.Combinatorics.StanleyStembridge.ComponentNumber

/-!
# Part listings for finite `(3+1)`-free posets

A part number specifies the position of a vertex's part, not its position within the part.
Vertices in one part occupy at most two adjacent levels; their cross-level comparisons are
specified by a bicolored graph. Unused numbers do not affect the represented order.

## References

* [M. Guay-Paquet, A. H. Morales and E. Rowland, *Structure and enumeration of (3+1)-free
  posets* (§2)][guayPaquetMoralesRowland2013].
* [M. Guay-Paquet, *A modular relation for the chromatic symmetric functions of (3+1)-free
  posets* (§2)][guayPaquet2013modular].
-/

namespace StanleyStembridge

/-- A numbered part listing on `V`: each vertex has a level and a part, and comparisons
between opposite levels inside one part are selected by `edge`. -/
public structure Listing (V : Type*) where
  /-- The level, starting at zero. -/
  level : V → ℕ
  /-- The ordered position of the part. -/
  part : V → ℕ
  /-- Internal edges oriented from the lower level to the upper level. Only edges within a
  part and across one level are inspected. -/
  edge : V → V → Prop
  /-- A part meets at most two consecutive levels. -/
  levels_close : ∀ x y, part x = part y → level y ≤ level x + 1

/-- A vertex below another by at least two levels precedes it. On adjacent levels, the
part order decides, except inside one part where the bicolored edge decides. -/
@[expose] public def Listing.Before {V : Type*} (L : Listing V) (x y : V) : Prop :=
  L.level x + 2 ≤ L.level y ∨ L.level x + 1 = L.level y ∧
    (L.part x < L.part y ∨ L.part x = L.part y ∧ L.edge x y)

private def aux {V : Type*} [PartialOrder V] (l : V → ℕ) (x y : V) : Prop :=
  (l x + 1 = l y ∧ x < y) ∨ (l y + 1 = l x ∧ ¬ y < x)

private theorem no_four {V : Type*} [PartialOrder V] {l : V → ℕ} (hm : StrictMono l)
    (hf : ¬ ∃ a b c d : V, a < b ∧ b < c ∧ (¬ a ≤ d ∧ ¬ d ≤ a) ∧ (¬ b ≤ d ∧ ¬ d ≤ b) ∧
      (¬ c ≤ d ∧ ¬ d ≤ c)) {a b c d : V} (hab : aux l a b) (hbc : aux l b c)
    (hcd : aux l c d) (hda : aux l d a) (h₁ : l b = l a + 1) (h₂ : l c = l b + 1) : False := by
  have hstep {x y : V} : aux l x y → l x + 1 = l y ∨ l y + 1 = l x := Or.imp And.left And.left
  have h₃ : l d = l b := by rcases hstep hcd with h | h <;> rcases hstep hda with h' | h' <;> omega
  have h₄ : a < b := (hab.resolve_right (fun h => by have he := h.1; omega)).2
  have h₅ : b < c := (hbc.resolve_right (fun h => by have he := h.1; omega)).2
  have hn₁ : ¬ a < d := (hda.resolve_left (fun h => by have he := h.1; omega)).2
  have hn₂ : ¬ d < c := (hcd.resolve_left (fun h => by have he := h.1; omega)).2
  have hbd : b ≠ d := fun he => hn₂ (he ▸ h₅)
  have hne {x y : V} (h : l x < l y) : x ≠ y := fun he => h.ne (congrArg l he)
  refine hf ⟨a, b, c, d, h₄, h₅, ⟨fun had => hn₁ (had.lt_of_ne (hne (by omega))), ?_⟩,
    ⟨fun hb => ?_, fun hd => ?_⟩, ⟨?_, fun hd => hn₂ (hd.lt_of_ne (hne (by omega)))⟩⟩
  · intro hd; have hh := hm.monotone hd; omega
  · have hh := hm (hb.lt_of_ne hbd); omega
  · have hh := hm (hd.lt_of_ne hbd.symm); omega
  · intro hc; have hh := hm.monotone hc; omega

/-- Every finite poset avoiding an induced disjoint union of a three-element chain and one
vertex admits a part listing whose comparisons are exactly its strict order, with levels
given by the usual height. -/
public theorem exists_listing {V : Type*} [Finite V] [PartialOrder V]
    (hf : ¬ ∃ a b c d : V, a < b ∧ b < c ∧ (¬ a ≤ d ∧ ¬ d ≤ a) ∧ (¬ b ≤ d ∧ ¬ d ≤ b) ∧
      (¬ c ≤ d ∧ ¬ d ≤ c)) :
    ∃ L : Listing V, (∀ x, L.level x = (Order.height x).toNat) ∧ ∀ x y, L.Before x y ↔ x < y := by
  let l (x : V) := (Order.height x).toNat
  have hmono : StrictMono l := Order.height_toNat_strictMono
  have hstep {x y : V} : aux l x y → l x + 1 = l y ∨ l y + 1 = l x := Or.imp And.left And.left
  have hjoin {x y : V} (h : l y = l x + 1) : aux l x y ∨ aux l y x := by
    by_cases hxy : x < y
    · exact .inl (.inl ⟨h.symm, hxy⟩)
    · exact .inr (.inr ⟨h.symm, hxy⟩)
  obtain ⟨p, hpe, hple⟩ := Levels.exists_component_number (aux l)
  let L : Listing V := ⟨l, p, (· < ·), fun x y h =>
    Levels.level_le_succ_of_mutually_reachable (l := l) (E := aux l) hstep hjoin
      (no_four hmono hf) ((hpe x y).mp h).1 ((hpe x y).mp h).2⟩
  refine ⟨L, fun _ => rfl, fun x y => ?_⟩
  change (l x + 2 ≤ l y ∨ l x + 1 = l y ∧ (p x < p y ∨ p x = p y ∧ x < y)) ↔ x < y
  constructor
  · rintro (h | ⟨h, hp | ⟨_, hlt⟩⟩)
    · by_contra hxy
      obtain ⟨a, b, ha, hb, h₁, h₂, h₃⟩ := Order.exists_three_chain_incomp_of_height_gap h hxy
      exact hf ⟨a, b, y, x, ha, hb, h₁, h₂, h₃⟩
    · by_contra hxy
      exact hp.not_ge (hple y x (.single (.inr ⟨h, hxy⟩)))
    · exact hlt
  · intro hxy
    have hlt := hmono hxy
    by_cases h : l x + 1 = l y
    · have hle := hple x y (.single (.inl ⟨h, hxy⟩))
      exact .inr ⟨h, hle.lt_or_eq.imp_right fun he => ⟨he, hxy⟩⟩
    · exact .inl (by omega)

end StanleyStembridge
