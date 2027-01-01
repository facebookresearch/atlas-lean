/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.RecurringTilingDefs

/-!
# Transposing recurring tilings below the diagonal

Reflecting the cells and the tiles of a recurring tiling instance across the diagonal turns
its tilings below the diagonal, with the designated tile in every row, into tilings above the
diagonal with the reflected designated tile in every column, and back.

## References

* The ATLAS roadmap page *Transposition exchanges row and column recurrence in triangular
  tilings*, which cites [M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, *HyperLTL
  Satisfiability Is Highly Undecidable, HyperCTL\* is Even Harder* (footnote 4 to the proof
  of Theorem 3.4, p. 3:9)][fortin2025hyperltl]
-/

public section

namespace Cslib.Decidability.RecurringTilingInstance

variable {C : Type*}

/-- The reflection of a tile across the diagonal. -/
private def reflect (τ : WangTile C) : WangTile C :=
  { north := τ.east, east := τ.north, south := τ.west, west := τ.south }

/-- Matching transfers along the reflection of cells and tiles across the diagonal. -/
private theorem isValidOn_of_reflect {T T' : Finset (WangTile C)} {R R' : Set (ℤ × ℤ)}
    (hR : ∀ p ∈ R', p.swap ∈ R) {f : R → T} {g : R' → T'}
    (hg : ∀ p : R', (g p : WangTile C) = reflect (f ⟨p.1.swap, hR p.1 p.2⟩))
    (hf : WangTile.IsValidOn f) : WangTile.IsValidOn g := by
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_⟩
  · rw [hg p, hg q]
    exact hf.2 _ _ (by simp [hpq])
  · rw [hg p, hg q]
    exact hf.1 _ _ (by simp [hpq])

/-- **Transposition exchanges row and column recurrence.** For a tile $\tau$, write
$\tau^\top$ for its reflection across the diagonal, whose east, west, north and south edges
carry the colors of the north, south, east and west edges of $\tau$. An instance is positive
exactly when the cells $(i, j)$ with integer coordinates $0 \le i \le j$ admit a placement of
the reflected tiles $\tau^\top$ in which horizontally and vertically adjacent tiles of the
region match, as for `IsPositive`, and in which each column $i$ contains the reflected
designated tile $\tau_0^\top$ in some row $j \ge i$. More precisely, a placement $f$ below the
diagonal witnesses positivity exactly when the placement $g(j, i) = f(i, j)^\top$ above the
diagonal has these properties.

Source: the ATLAS roadmap page *Transposition exchanges row and column recurrence in
triangular tilings*, which cites [M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann,
*HyperLTL Satisfiability Is Highly Undecidable, HyperCTL\* is Even Harder* (footnote 4 to the
proof of Theorem 3.4, p. 3:9)][fortin2025hyperltl]. -/
theorem isPositive_iff_transpose (I : RecurringTilingInstance) :
    let tr : WangTile I.Color → WangTile I.Color :=
      fun τ => { north := τ.east, east := τ.north, south := τ.west, west := τ.south }
    let D : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
    let D' : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}
    let T' := I.tiles.map (Function.Involutive.toPerm tr fun _ => rfl).toEmbedding
    let IsColumnRecurrent : (D' → T') → Prop := fun g =>
      WangTile.IsValidOn g ∧
        ∀ i : ℕ, ∃ p : D', p.1.1 = i ∧ (g p : WangTile I.Color) = tr I.designated
    (I.IsPositive ↔ ∃ g, IsColumnRecurrent g) ∧
      ∀ f : D → I.tiles,
        (WangTile.IsValidOn f ∧ ∀ j : ℕ, ∃ p : D, p.1.2 = j ∧ f p = I.designated) ↔
          IsColumnRecurrent fun p => ⟨tr (f ⟨p.1.swap, p.2⟩), Finset.mem_map_of_mem _ (f _).2⟩ := by
  intro tr D D' T' IsColumnRecurrent
  have htr : Function.Injective tr := (Function.Involutive.injective fun _ => rfl)
  have key (f : D → I.tiles) :
      (WangTile.IsValidOn f ∧ ∀ j : ℕ, ∃ p : D, p.1.2 = j ∧ f p = I.designated) ↔
        IsColumnRecurrent fun p => ⟨tr (f ⟨p.1.swap, p.2⟩), Finset.mem_map_of_mem _ (f _).2⟩ := by
    constructor
    · rintro ⟨hf, hrow⟩
      refine ⟨isValidOn_of_reflect (fun _ hp => hp) (fun _ => rfl) hf, fun i => ?_⟩
      obtain ⟨p, hp, hfp⟩ := hrow i
      exact ⟨⟨p.1.swap, p.2⟩, hp, by
        change tr (f p : WangTile I.Color) = tr I.designated
        rw [hfp]⟩
    · rintro ⟨hg, hcol⟩
      refine ⟨isValidOn_of_reflect (fun _ hp => hp) (fun _ => rfl) hg, fun j => ?_⟩
      obtain ⟨p, hp, hgp⟩ := hcol j
      exact ⟨⟨p.1.swap, p.2⟩, hp, Subtype.ext (htr hgp)⟩
  refine ⟨(isPositive_iff I).trans ⟨fun ⟨f, hf⟩ => ⟨_, (key f).1 hf⟩, fun ⟨g, hg⟩ => ?_⟩, key⟩
  let f : D → I.tiles := fun p => ⟨tr (g ⟨p.1.swap, p.2⟩), Finset.mem_map_equiv.1 (g _).2⟩
  exact ⟨f, (key f).2 hg⟩

end Cslib.Decidability.RecurringTilingInstance
