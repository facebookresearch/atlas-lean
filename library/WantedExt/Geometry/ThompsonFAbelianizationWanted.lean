/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Abelianization.Defs
public import MathlibExt.GroupTheory.ThompsonGroupHowson

@[expose] public section

namespace WantedExt.Geometry.ThompsonFAbelianizationWanted

open MathlibExt.GroupTheory.ThompsonGroupHowsonKourovka19Problem40Wanted (ThompsonF)

/-- **Abelianization of Thompson's group $F$.** Let $F$ be Thompson's group and let $[F,F]$
denote its commutator subgroup. The quotient $F/[F,F]$ is isomorphic to the additive group
$\mathbb Z\oplus\mathbb Z$, represented here by `Multiplicative (ℤ × ℤ)`.

Sources: Gili Golan Polak, *The Generation Problem in Thompson Group F*, §2.5, second paragraph,
p. 14 of [arXiv:1608.02572v1](https://arxiv.org/pdf/1608.02572v1#page=14);
James M. Belk, *Thompson's Group F* (Cornell PhD thesis, 2004), §1.4, Proposition 1.4.1, p. 14
(not read; unverified). -/
public theorem_wanted thompsonF_abelianization :
    Nonempty (Group.Abelianization ThompsonF ≃* Multiplicative (ℤ × ℤ))

end WantedExt.Geometry.ThompsonFAbelianizationWanted
