/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Character

/-!
# Characters determine representations
-/

public section

universe u

namespace WantedExt.RepresentationTheory.CharactersDetermineRepresentations

open CategoryTheory

/-- **Characters determine representations.** The repository page [Characters determine
representations](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/RepresentationTheory/finite-group-representations/characters-of-representations/characters-determine-representations.md)
states that if $G$ is a finite group, $k$ is an algebraically closed field of characteristic $0$,
and two finite-dimensional representations $V$ and $W$ of $G$ over $k$ have the same character,
$\chi_V = \chi_W$, then $V$ and $W$ are isomorphic as representations of $G$.

Source: as stated on the repository page [Characters determine
representations](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/RepresentationTheory/finite-group-representations/characters-of-representations/characters-determine-representations.md),
which credits [P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and
E. Yudovina, *Introduction to representation theory* (arXiv:0901.0827v5, Corollary 3.7, p. 35;
§1.2)][etingof2009introduction] (not read; unverified). -/
theorem_wanted iso_of_character_eq {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] (V W : FDRep k G) (h : V.character = W.character) : Nonempty (V ≅ W)

end WantedExt.RepresentationTheory.CharactersDetermineRepresentations
