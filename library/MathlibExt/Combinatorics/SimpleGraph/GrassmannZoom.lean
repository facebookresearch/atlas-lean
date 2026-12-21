/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.Combinatorics.SimpleGraph.GrassmannGraph

/-!
# Zoom-in and zoom-out subgraphs of the Grassmann graph

For the Grassmann graph `Gr n ℓ` on the `ℓ`-dimensional subspaces of `𝔽₂ⁿ`, the zoom-in on a
subspace `Q` is the subgraph induced on the vertices containing `Q`, and the zoom-out on a
subspace `W` is the subgraph induced on the vertices contained in `W`. A finite set `S` of
vertices is pseudorandom with parameters `r : ℕ` and `ε : ℝ` when, for all subspaces `Q ≤ W` with
`dim Q + (n - dim W) ≤ r`, the real ratio `|S ∩ SubGr n ℓ Q W| / |SubGr n ℓ Q W|` is at most `ε`,
the ratio being `0` when `SubGr n ℓ Q W` is empty.

## Main definitions

* `GrassmannZoomData n ℓ`: a graph on the vertices containing `Q` for each subspace `Q` of
  dimension less than `ℓ`, a graph on the vertices contained in `W` for each subspace `W`, and a
  predicate on finite vertex sets with parameters `r` and `ε`.
* `zoomInAndZoomOut n ℓ`: the zoom-in and zoom-out subgraphs of `Gr n ℓ` and the pseudorandomness
  predicate, as such data, together with the equations that characterize the three components.
-/

@[expose] public section

namespace MathlibExt.TheoryOfComputation.GrassmannZoomWanted

open Module
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

local notation "𝔽₂" => ZMod 2

-- The data that `zoomInAndZoomOut` builds; the docstring of `zoomInAndZoomOut` describes them.
@[nolint docBlame]
structure GrassmannZoomData (n ℓ : ℕ) where
  zoomIn : (Q : Submodule 𝔽₂ (Fin n → 𝔽₂)) → finrank 𝔽₂ Q < ℓ →
    SimpleGraph {L : GrVertex n ℓ // Q ≤ L.val}
  zoomOut : (W : Submodule 𝔽₂ (Fin n → 𝔽₂)) →
    SimpleGraph {L : GrVertex n ℓ // L.val ≤ W}
  pseudorandom : Finset (GrVertex n ℓ) → ℕ → ℝ → Prop

attribute [nolint docBlame] GrassmannZoomData.zoomIn GrassmannZoomData.zoomOut
  GrassmannZoomData.pseudorandom

open Classical in
/-- **Zoom-in and zoom-out subgraphs of the Grassmann graph.** For the Grassmann graph
`Gr n ℓ` on the ℓ-dimensional subspaces of `𝔽₂ⁿ`, zoom-in on a subspace `Q` with
`dim Q < ℓ` is the induced graph on vertices containing `Q`, and zoom-out on a subspace
`W` is the induced graph on vertices contained in `W`.

The accompanying predicate holds for a vertex set `S` and parameters `r : ℕ`, `ε : ℝ`
exactly when, for every `Q ≤ W` with `dim Q + (n - dim W) ≤ r`, the conditional density
`|S ∩ SubGr n ℓ Q W| / |SubGr n ℓ Q W|` is at most `ε`. The ratio is taken in `ℝ`,
with density zero for an empty vertex interval.

Sources: I. Dinur, S. Khot, G. Kindler, D. Minzer, and M. Safra,
"On non-optimally expanding sets in Grassmann graphs", STOC (2018),
Israel Journal of Mathematics 243 (2021), ECCC TR17-094;
S. Khot, D. Minzer, and M. Safra,
"Pseudorandom sets in Grassmann graph have near-perfect expansion", FOCS (2018),
Annals of Mathematics 198 (2023), ECCC TR18-006. -/
public def zoomInAndZoomOut (n ℓ : ℕ) :
    {data : GrassmannZoomData n ℓ //
      (∀ (Q : Submodule 𝔽₂ (Fin n → 𝔽₂)) (hQ : finrank 𝔽₂ Q < ℓ),
        data.zoomIn Q hQ = (Gr n ℓ).induce {L : GrVertex n ℓ | Q ≤ L.val}) ∧
      (∀ W : Submodule 𝔽₂ (Fin n → 𝔽₂),
        data.zoomOut W = (Gr n ℓ).induce {L : GrVertex n ℓ | L.val ≤ W}) ∧
      (∀ (S : Finset (GrVertex n ℓ)) (r : ℕ) (ε : ℝ),
        data.pseudorandom S r ε ↔
          ∀ (Q W : Submodule 𝔽₂ (Fin n → 𝔽₂)), Q ≤ W →
            finrank 𝔽₂ Q + (n - finrank 𝔽₂ W) ≤ r →
              ((S ∩ SubGr n ℓ Q W).card : ℝ) / (SubGr n ℓ Q W).card ≤ ε)} :=
  ⟨{ zoomIn := fun Q _ ↦ (Gr n ℓ).induce {L : GrVertex n ℓ | Q ≤ L.val}
     zoomOut := fun W ↦ (Gr n ℓ).induce {L : GrVertex n ℓ | L.val ≤ W}
     pseudorandom := fun S r ε ↦
       ∀ (Q W : Submodule 𝔽₂ (Fin n → 𝔽₂)), Q ≤ W →
         finrank 𝔽₂ Q + (n - finrank 𝔽₂ W) ≤ r →
           ((S ∩ SubGr n ℓ Q W).card : ℝ) / (SubGr n ℓ Q W).card ≤ ε },
    fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩

end MathlibExt.TheoryOfComputation.GrassmannZoomWanted
