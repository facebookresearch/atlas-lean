/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

public section

namespace WantedExt.ComputerScience.BinaryWangTilingsWanted

universe u

/-- **Binary Wang tilings.** For a color set $C$, a finite tile set $T \subseteq C^5$,
and a collection $S$ of rectangles in one binary subdivision, the tilings are exactly
the maps $f : S \to T$ satisfying the shared-edge conditions. The five entries of a
tile are its top, left, right, bottom-left and bottom-right colors, in that order.
Across a vertical side the right and left colors agree; each bottom half has the
top color of the child below it. A condition applies only when both tiles are in $S$.

Tile $(n,j)$ is column $j$ of the row between heights $2^{-(n+1)}$ and $2^{-n}$,
with column width $2^{-n}$ and columns numbered from left to right. Tile $(0,0)$
is the upper half of the unit square. In the square, $n \ge 0$ and $0 \le j < 2^n$;
this restriction limits the input collections, not the matching rule. In the half-plane,
$n,j \in \mathbb{Z}$. At each coarser row $n=-(m+1)$, a bit $b_m$ specifies whether
column zero of the row below is the left child ($b_m=0$) or the right child ($b_m=1$)
of column zero. Put $d_n=b_m$ at these rows and $d_n=0$ otherwise. The children of
$(n,j)$ occupy columns $k$ and $k+1$ of row $n+1$, where $k=2j-d_n$.

Source: David Eppstein, *Computational Complexities of Folding* (2024), §§6.3 and 6.8,
Figs. 19 and 27. -/
def_wanted binaryWangTilings {C : Type u} (T : Finset (C × C × C × C × C))
    (parents : Option (ℕ → Bool)) (S : Set (ℤ × ℤ))
    (_hS : parents = none →
      ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < (2 : ℤ) ^ p.1.toNat) :
    { A : Set (S → ↥T) //
      ∀ f : S → ↥T, f ∈ A ↔
        ∀ p q : S,
          let (n, j) := p.val
          let d : ℤ :=
            match parents, n with
            | some b, Int.negSucc m => if b m then 1 else 0
            | _, _ => 0
          let k := 2 * j - d
          let (_, _, r, bl, br) := (f p).val
          let (t, l, _, _, _) := (f q).val
          (q.val = (n, j + 1) → r = l) ∧
          (q.val = (n + 1, k) → bl = t) ∧
          (q.val = (n + 1, k + 1) → br = t) }

end WantedExt.ComputerScience.BinaryWangTilingsWanted
