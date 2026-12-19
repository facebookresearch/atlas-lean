/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
# Pseudorandom sets in Grassmann graph have near-perfect expansion

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.PseudorandomGrassmann` —
annals_pseudorandom_grassmann (manifest `manifests/problems/annals_pseudorandom_grassmann.toml`,
rev 1, submitter Justus Springer, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.PseudorandomGrassmannWanted`
namespace. Mathematical
statements are unchanged. Source: S. Khot, D. Minzer, and M. Safra, `Pseudorandom sets in Grassmann graph have near-perfect expansion`, Annals of Math, 198 (1) 2023. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2023-198-1-PseudorandomGrassmann.lean
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Grassmann graph over `𝔽₂`

For natural numbers `k` and `ℓ`, the Grassmann graph `Gr k ℓ` has as vertices the
`ℓ`-dimensional linear subspaces of `𝔽₂ᵏ`, and two distinct vertices are adjacent when their
intersection has dimension `ℓ - 1`. For subspaces `A` and `B` of `𝔽₂ᵏ`, `SubGr k ℓ A B` is the
finite set of vertices `L` with `A ≤ L ≤ B`.

## Main definitions

* `GrVertex k ℓ`: the `ℓ`-dimensional subspaces of `𝔽₂ᵏ`, the vertices of the Grassmann graph.
* `Gr k ℓ`: the Grassmann graph.
* `SubGr k ℓ A B`: the vertices `L` of `Gr k ℓ` with `A ≤ L ≤ B`, empty unless `A ≤ B`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted

set_option autoImplicit false

namespace PseudorandomGrassmann

open Module Finset

local notation "𝔽₂" => ZMod 2

/-- **Vertices of the Grassmann graph.** For natural numbers $k$ and $\ell$, the vertices of the
Grassmann graph $\mathrm{Gr}(k, \ell)$ are the $\ell$-dimensional linear subspaces of
$\mathbb{F}_2^k$. -/
abbrev GrVertex (k ℓ : ℕ) : Type :=
  {L : Submodule 𝔽₂ (Fin k → 𝔽₂) // finrank 𝔽₂ L = ℓ}

/-- **Grassmann graph over $\mathbb{F}_2$.** For natural numbers $k$ and $\ell$, the Grassmann
graph $\mathrm{Gr}(k, \ell)$ has as vertices the $\ell$-dimensional linear subspaces of
$\mathbb{F}_2^k$, and two distinct such subspaces $L$ and $L'$ are adjacent when
$\dim(L \cap L') = \ell - 1$. -/
def Gr (k ℓ : ℕ) : SimpleGraph (GrVertex k ℓ) :=
  .fromRel (fun L L' ↦ finrank 𝔽₂ (L.val ⊓ L'.val :) = ℓ - 1)

open Classical in
/-- **Grassmann vertices between two subspaces.** For natural numbers $k$ and $\ell$ and linear
subspaces $A$ and $B$ of $\mathbb{F}_2^k$, $\mathrm{Gr}(k, \ell)[A, B]$ is the finite set of
vertices $L$ of the Grassmann graph $\mathrm{Gr}(k, \ell)$, that is of $\ell$-dimensional
subspaces of $\mathbb{F}_2^k$, with $A \subseteq L \subseteq B$. If $A \not\subseteq B$ the set
is empty.

This is the set $\mathrm{Gr}_{k,\ell}[A, B]$ on page 13 of Khot, Minzer and Safra, Pseudorandom
sets in Grassmann graph have near-perfect expansion. -/
noncomputable def SubGr (k ℓ : ℕ) (A B : Submodule 𝔽₂ (Fin k → 𝔽₂)) : Finset (GrVertex k ℓ) :=
  {L | A ≤ L ∧ L ≤ B}

end PseudorandomGrassmann

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted
