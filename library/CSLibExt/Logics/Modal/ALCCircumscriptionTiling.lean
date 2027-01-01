/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALCCircumscription
public import Mathlib.Data.Fintype.Basic

/-!
# The ALC tiling TBox for role-minimizing circumscription

For a quadrant tiling instance `P = (T, H, V)`, with a finite type `T` of tiles and relations
`H, V ⊆ T × T` of allowed horizontal and vertical neighbours, `tilingTBox T H V` is the ALC TBox
`𝒯_P` over the role names `x, y` and the concept names `A_t` (for `t : T`), `N`, `B` and `D`, and
`tilingPattern T` is the circumscription pattern `CP_P`, which minimizes `x`, `y`, `N` and every
`A_t`, fixes nothing, lets `B` and `D` vary and gives no name priority over another.

Finite conjunctions and disjunctions are CSLib's `⋀` and `⋁` (`Cslib.Logic.finiteAnd` and
`Cslib.Logic.finiteOr`, right folds ending in `⊤` and `⊥`) over the tiles listed in the order
`Finset.toList` gives.

## References

* [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
  logic* (Section 6.2, the TBox (66)–(72) and the pattern before Lemma 27,
  p. 751)][bonatti2009circumscription].
-/

public section

namespace Cslib.Logic.Modal.ALC.Circumscription

open scoped Cslib.Logic

universe u

/-- **Concept names of the tiling construction.** For a type `T` of tiles, a concept name `A_t`
for each tile `t` and three further concept names `N`, `B` and `D`.

Source: [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
logic* (Section 6.2, the names of the TBox (66)–(72), p. 751)][bonatti2009circumscription]. -/
inductive TilingConceptName (T : Type u) where
  /-- The concept name `A_t` of the tile `t`. -/
  | tile (t : T)
  /-- The concept name `N`. -/
  | n
  /-- The concept name `B`. -/
  | b
  /-- The concept name `D`. -/
  | d

/-- **Role names of the tiling construction.** The two role names `x` and `y`.

Source: [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
logic* (Section 6.2, the names of the TBox (66)–(72), p. 751)][bonatti2009circumscription]. -/
inductive TilingRole where
  /-- The role name `x`. -/
  | x
  /-- The role name `y`. -/
  | y

open Classical in
/-- **The ALC tiling TBox.** For a quadrant tiling instance `P = (T, H, V)`, with a finite type
`T` of tiles and relations `H, V ⊆ T × T` of allowed horizontal and vertical neighbours, the TBox
`𝒯_P` over the role names `x, y` and the concept names `A_t` for `t : T`, `N`, `B` and `D`,
consisting of the seven inclusions
* `⊤ ⊑ ∃x.⊤ ⊓ ∃y.⊤`;
* `⊤ ⊑ ⊔_{t ∈ T} (A_t ⊓ ⊓_{t' ∈ T, t' ≠ t} ¬A_{t'})`;
* `⊤ ⊑ (⊓_{t ∈ T} (A_t → ⊔_{(t, t') ∈ H} ∀x.A_{t'})) ⊓`
  `(⊓_{t ∈ T} (A_t → ⊔_{(t, t') ∈ V} ∀y.A_{t'}))`;
* `⊤ ⊑ N ⊔ (∃x.∃y.B ⊓ ∃y.∃x.¬B)`;
* `¬N ⊑ D`;
* `∃x.D ⊔ ∃y.D ⊑ D`;
* `D ⊑ ∀x.D ⊓ ∀y.D`.

Finite conjunctions and disjunctions are CSLib's `⋀` and `⋁`, right folds ending in `⊤` and `⊥`,
of the concepts for the tiles listed by `Finset.toList`; `tilingTBox_eq` spells the list out.

Source: [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
logic* (Section 6.2, the TBox (66)–(72), p. 751)][bonatti2009circumscription]. -/
noncomputable def tilingTBox (T : Type u) [Fintype T] (H V : Set (T × T)) :
    TBox (TilingConceptName T) TilingRole :=
  let A : T → Concept (TilingConceptName T) TilingRole := fun t => .atom (.tile t)
  let top : Concept (TilingConceptName T) TilingRole := .true
  let N : Concept (TilingConceptName T) TilingRole := .atom .n
  let B : Concept (TilingConceptName T) TilingRole := .atom .b
  let D : Concept (TilingConceptName T) TilingRole := .atom .d
  [⟨top, (d⟨TilingRole.x⟩top).and (d⟨TilingRole.y⟩top)⟩,
    ⟨top, ⋁((Finset.univ : Finset T).toList.map fun t =>
      (A t).and ⋀((Finset.univ.filter fun t' : T => t' ≠ t).toList.map fun t' => (A t').not))⟩,
    ⟨top, (⋀((Finset.univ : Finset T).toList.map fun t => (A t).imp
        ⋁((Finset.univ.filter fun t' : T => (t, t') ∈ H).toList.map fun t' =>
          d[TilingRole.x](A t')))).and
      ⋀((Finset.univ : Finset T).toList.map fun t => (A t).imp
        ⋁((Finset.univ.filter fun t' : T => (t, t') ∈ V).toList.map fun t' =>
          d[TilingRole.y](A t')))⟩,
    ⟨top, N.or ((d⟨TilingRole.x⟩(d⟨TilingRole.y⟩B)).and
      (d⟨TilingRole.y⟩(d⟨TilingRole.x⟩B.not)))⟩,
    ⟨N.not, D⟩,
    ⟨(d⟨TilingRole.x⟩D).or (d⟨TilingRole.y⟩D), D⟩,
    ⟨D, (d[TilingRole.x]D).and (d[TilingRole.y]D)⟩]

open Classical in
/-- The ALC tiling TBox `tilingTBox T H V` is the list of its seven inclusions, in the order
(66)–(72), with the finite conjunctions and disjunctions `⋀` and `⋁` over the tiles listed by
`Finset.toList`; `A t` is the concept name of the tile `t`. -/
theorem tilingTBox_eq (T : Type u) [Fintype T] (H V : Set (T × T)) :
    tilingTBox T H V =
      let A : T → Concept (TilingConceptName T) TilingRole := fun t => .atom (.tile t)
      let top : Concept (TilingConceptName T) TilingRole := .true
      let N : Concept (TilingConceptName T) TilingRole := .atom .n
      let B : Concept (TilingConceptName T) TilingRole := .atom .b
      let D : Concept (TilingConceptName T) TilingRole := .atom .d
      [⟨top, (d⟨TilingRole.x⟩top).and (d⟨TilingRole.y⟩top)⟩,
        ⟨top, ⋁((Finset.univ : Finset T).toList.map fun t =>
          (A t).and ⋀((Finset.univ.filter fun t' : T => t' ≠ t).toList.map fun t' => (A t').not))⟩,
        ⟨top, (⋀((Finset.univ : Finset T).toList.map fun t => (A t).imp
            ⋁((Finset.univ.filter fun t' : T => (t, t') ∈ H).toList.map fun t' =>
              d[TilingRole.x](A t')))).and
          ⋀((Finset.univ : Finset T).toList.map fun t => (A t).imp
            ⋁((Finset.univ.filter fun t' : T => (t, t') ∈ V).toList.map fun t' =>
              d[TilingRole.y](A t')))⟩,
        ⟨top, N.or ((d⟨TilingRole.x⟩(d⟨TilingRole.y⟩B)).and
          (d⟨TilingRole.y⟩(d⟨TilingRole.x⟩B.not)))⟩,
        ⟨N.not, D⟩,
        ⟨(d⟨TilingRole.x⟩D).or (d⟨TilingRole.y⟩D), D⟩,
        ⟨D, (d[TilingRole.x]D).and (d[TilingRole.y]D)⟩] := by
  unfold tilingTBox
  rfl

/-- **The circumscription pattern of the tiling construction.** For a type `T` of tiles, the
pattern `CP_P = (∅, M, ∅, {B, D})`: the minimized names are `M = {x, y, N} ∪ {A_t | t ∈ T}`, no
name is fixed, `B` and `D` vary, and the priority order is equality on the minimized names, so
that its strict part is empty and no name has priority over another
(`not_higherPriority_tilingPattern`).

Source: [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
logic* (Section 6.2, the circumscription pattern before Lemma 27,
p. 751)][bonatti2009circumscription]. -/
def tilingPattern (T : Type u) : Pattern (TilingConceptName T) TilingRole where
  minimized := {Sum.inr .x, Sum.inr .y, Sum.inl .n} ∪ Set.range fun t => Sum.inl (.tile t)
  fixed := ∅
  varying := {Sum.inl .b, Sum.inl .d}
  minimized_fixed := Set.disjoint_empty _
  minimized_varying := by
    rw [Set.disjoint_left]
    rintro p (hp | ⟨t, rfl⟩) hq
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> simp at hq
    · simp at hq
  fixed_varying := Set.empty_disjoint _
  priority :=
    { le := (· = ·)
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }

/-- The minimized names of the tiling pattern are `x`, `y`, `N` and the tile names `A_t`. -/
theorem tilingPattern_minimized (T : Type u) :
    (tilingPattern T).minimized =
      {Sum.inr .x, Sum.inr .y, Sum.inl .n} ∪ Set.range fun t => Sum.inl (.tile t) := by
  unfold tilingPattern
  rfl

/-- The tiling pattern fixes no name. -/
theorem tilingPattern_fixed (T : Type u) : (tilingPattern T).fixed = ∅ := by
  unfold tilingPattern
  rfl

/-- The varying names of the tiling pattern are `B` and `D`. -/
theorem tilingPattern_varying (T : Type u) :
    (tilingPattern T).varying = {Sum.inl .b, Sum.inl .d} := by
  unfold tilingPattern
  rfl

/-- The tiling pattern is parallel: no minimized name has priority over another. -/
theorem not_higherPriority_tilingPattern (T : Type u)
    (p q : PredicateName (TilingConceptName T) TilingRole) :
    ¬ higherPriority (tilingPattern T) q p := by
  unfold higherPriority tilingPattern
  rintro ⟨hq, hp, hlt⟩
  exact hlt.2 hlt.1.symm

end Cslib.Logic.Modal.ALC.Circumscription
