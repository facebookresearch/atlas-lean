/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PNat.Basic

public section

namespace WantedExt.Logic.WhiteBorderedRectangleTilingSystemWanted

/-- **White-bordered rectangle tiling systems.** Fix a finite set $S$ of colors, a white
color $w \in S$, and a tile set $T \subseteq S^4$ with coordinates in left, bottom, right,
top order. For positive integers $n,m$, let $W_{n,m}$ consist of the maps from
$\{0,\ldots,n-1\} \times \{0,\ldots,m-1\}$ to $T$ satisfying the following conditions.
At $(i,j)$ the left, bottom, right, and top edges are white exactly when $i=0$, $j=0$,
$i=n-1$, and $j=m-1$, respectively. The right edge matches the left edge at $(i+1,j)$
whenever that neighbor exists, and the top edge matches the bottom edge at $(i,j+1)$
whenever that neighbor exists. The system is solvable exactly when
$W_{n,m} \ne \varnothing$ for some positive $n,m$. The finiteness assumption restricts the input
class to finite color sets; the definition does not use it.

Source: B. Bednarczyk, “Exploring non-regular extensions of propositional dynamic logic
with description-logics features”, *Logical Methods in Computer Science* 20(2), paper 7
(2024), §4, pp. 7:9–7:10. -/
def_wanted whiteBorderedRectangleTilingSystem
    (S : Type*) [_hS : Finite S] (w : S) (T : Set (S × S × S × S)) :
    { d : ((n m : ℕ+) → Set (Fin (n : ℕ) → Fin (m : ℕ) → ↥T)) × Prop //
      (∀ (n m : ℕ+) (p : Fin (n : ℕ) → Fin (m : ℕ) → ↥T),
        p ∈ d.1 n m ↔
          (∀ (i : Fin (n : ℕ)) (j : Fin (m : ℕ)),
            ((p i j).val.1 = w ↔ i.val = 0) ∧
            ((p i j).val.2.1 = w ↔ j.val = 0) ∧
            ((p i j).val.2.2.1 = w ↔ i.val = (n : ℕ) - 1) ∧
            ((p i j).val.2.2.2 = w ↔ j.val = (m : ℕ) - 1)) ∧
          (∀ (i i' : Fin (n : ℕ)) (j : Fin (m : ℕ)),
            i'.val = i.val + 1 → (p i j).val.2.2.1 = (p i' j).val.1) ∧
          (∀ (i : Fin (n : ℕ)) (j j' : Fin (m : ℕ)),
            j'.val = j.val + 1 → (p i j).val.2.2.2 = (p i j').val.2.1)) ∧
      (d.2 ↔ ∃ n m : ℕ+, (d.1 n m).Nonempty) }

end WantedExt.Logic.WhiteBorderedRectangleTilingSystemWanted
