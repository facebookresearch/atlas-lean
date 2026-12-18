/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

set_option autoImplicit false

namespace RozenmanVadhan

open MathlibExt.Combinatorics

/-- **Rozenman–Vadhan derandomized square.** For a rotation map `G` on vertices `V`
with edge labels `K` (a `|K|`-regular multigraph) and a rotation map `H` on vertices
`K` with edge labels `L` (a `|L|`-regular multigraph on the label set of `G`), the
derandomized square is a rotation map `R` on the same vertices `V` with edge labels
`K × L` (hence `|K| * |L|`-regular on finite types, by `Fintype.card_prod`), whose
rotation law correlates the two `G`-steps through one `H`-step: with
`(w, i₁) = G.rot (v, i)`, `(i₂, j₁) = H.rot (i₁, j)` and `(u, i₃) = G.rot (w, i₂)`,
`R.rot (v, (i, j)) = (u, (i₃, j₁))`. The law is equational, so no finiteness
hypothesis is needed, matching `RotationMap.square` and `RotationMap.zigzag`.

Source: E. Rozenman and S. Vadhan, "Derandomized squaring of graphs",
Proceedings of APPROX–RANDOM 2005, LNCS 3624, pp. 436–447, 2005,
Definition 3.1, doi:10.1007/11538462_37. -/
def_wanted derandomized_square (V K L : Type*) (G : RotationMap V K)
    (H : RotationMap K L) :
    { R : RotationMap V (K × L) //
      ∀ (v : V) (i : K) (j : L),
        R.rot (v, (i, j)) =
          (let a := G.rot (v, i)
           let b := H.rot (a.2, j)
           let c := G.rot (a.1, b.1)
           (c.1, (c.2, b.2))) }

end RozenmanVadhan
