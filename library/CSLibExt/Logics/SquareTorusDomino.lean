/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Defs

/-!
# Domino systems on square tori

A domino system has a finite set of pieces and two relations on the pieces, for horizontal and
vertical adjacency. A tiling of the square torus `ℤ_m × ℤ_m` places a piece at every point so
that each piece is horizontally adjacent to its right neighbour and vertically adjacent to its
upper neighbour, with both coordinates taken modulo `m`.
-/

@[expose] public section

namespace Cslib.Logic.SquareTorusDomino

/-- **Tiling of a square torus by a domino system.** A domino system `(D, D_H, D_V)` consists of
a finite type `D` of pieces and two relations `D_H` and `D_V` on `D`, for horizontal and vertical
adjacency; `D_H a b` means that `(a, b)` belongs to `D_H ⊆ D × D`, and similarly for `D_V`. Let
`m` be a positive integer and write `ℤ_m` for `ZMod m`, the integers modulo `m`, whose elements
are represented by `0, …, m - 1` and whose addition is addition modulo `m`. A map
`t : ℤ_m × ℤ_m → D` is a tiling of the square torus `ℤ_m × ℤ_m` by the domino system when, for
all `i, j ∈ ℤ_m`, `D_H (t (i, j)) (t (i + 1, j))` and `D_V (t (i, j)) (t (i, j + 1))`.

The finiteness of `D` (the argument `_hD`) is part of the definition of a domino system in
Börger, Grädel and Gurevich, Definition 3.1.2; the tiling condition does not use it.

Sources: E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997,
Definition 3.1.2, p. 89; J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability vs. Finite
Satisfiability in Elementary Modal Logics*, GandALF 2012, EPTCS 96 (2012), 141–154, §2.1,
Definition 3, p. 144, <https://doi.org/10.4204/EPTCS.96.11>. -/
def IsSquareTorusTiling {D : Type*} [_hD : Finite D] (DH DV : D → D → Prop) (m : ℕ+)
    (t : ZMod m × ZMod m → D) : Prop :=
  ∀ i j : ZMod m, DH (t (i, j)) (t (i + 1, j)) ∧ DV (t (i, j)) (t (i, j + 1))

end Cslib.Logic.SquareTorusDomino
