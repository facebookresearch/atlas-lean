/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
public import CSLibExt.Computability.Decidability.WangTiles

/-!
# Recurrent tiling of the quadrant

A placement on the natural grid gives a placement on the nonnegative part of the integer
lattice. Regional validity there checks exactly the horizontal and vertical matches between
cells of the quadrant, leaving the boundary edges free.
-/

@[expose] public section

namespace Cslib.Decidability.WangTile

open Cslib.QuadrantTilingWanted

variable {C : Type*}

/-- **Recurrent tiling problem.** Given a finite set `T` of oriented Wang tiles and a
designated member `t₀`, does the quadrant admit a tiling in which `t₀` occurs at infinitely
many heights in column zero? Each tile can be used any number of times.

Source: M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of
linear Kripke frames in restricted languages", *Journal of Logic and Computation*
31(5):1266–1288, 2021, doi:10.1093/logcom/exab030; read as arXiv:2105.11811v1,
<https://arxiv.org/abs/2105.11811v1>, whose numbering is used here: Section 3.1
(not read; unverified). -/
def HasRecurrentTiling (T : Finset (WangTile C)) (t₀ : T) : Prop :=
  ∃ f : ℕ × ℕ → T,
    IsValidOn (fun p : Set.Ici (0 : ℤ × ℤ) => f (p.1.1.toNat, p.1.2.toNat)) ∧
    Set.Infinite {m : ℕ | f (0, m) = t₀}

/-- A finite set of Wang tiles admits a recurrent tiling for `t₀` exactly when some placement
matches east to west and north to south at every grid point and takes the value `t₀` at
infinitely many points of the leftmost column. -/
theorem hasRecurrentTiling_iff (T : Finset (WangTile C)) (t₀ : T) :
    HasRecurrentTiling T t₀ ↔ ∃ f : ℕ × ℕ → T,
      (∀ n m, (f (n, m)).1.east = (f (n + 1, m)).1.west ∧
        (f (n, m)).1.north = (f (n, m + 1)).1.south) ∧
      Set.Infinite {m : ℕ | f (0, m) = t₀} := by
  refine exists_congr fun f => and_congr_left' ?_
  constructor
  · rintro ⟨hn, he⟩ n m
    let point (i j : ℕ) : Set.Ici (0 : ℤ × ℤ) :=
      ⟨(i, j), Int.natCast_nonneg i, Int.natCast_nonneg j⟩
    constructor
    · simpa [point] using he (point n m) (point (n + 1) m) (by simp [point, Prod.mk_add_mk])
    · simpa [point] using hn (point n m) (point n (m + 1)) (by simp [point, Prod.mk_add_mk])
  · intro h
    constructor
    · intro p q hq
      simpa [hq, Int.toNat_add p.2.2 zero_le_one] using (h p.1.1.toNat p.1.2.toNat).2
    · intro p q hq
      simpa [hq, Int.toNat_add p.2.1 zero_le_one] using (h p.1.1.toNat p.1.2.toNat).1

/-- A recurrent tiling yields a quadrant tiling for the two relations given by matching
the facing edges of the tiles in the finite set `T`. -/
theorem HasRecurrentTiling.hasQuadrantTiling {T : Finset (WangTile C)} {t₀ : T}
    (h : HasRecurrentTiling T t₀) :
    HasQuadrantTiling T {p | p.1.1.east = p.2.1.west} {p | p.1.1.north = p.2.1.south} := by
  obtain ⟨f, hf, _⟩ := (hasRecurrentTiling_iff T t₀).mp h
  exact ⟨f, hf⟩

end Cslib.Decidability.WangTile
