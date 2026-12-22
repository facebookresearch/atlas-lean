/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kourovka Notebook 21, Problem 14
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka21Problem14Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-21.14`), CC BY 4.0. -/
-- Inner automorphism: conjugation by some element of G
/-- `α` is conjugation by some `g : G`, that is, `α x = g * x * g⁻¹` for every `x`. -/
def IsInnerAutomorphism {G : Type} [Group G] (α : G →* G) : Prop :=
  ∃ g : G, ∀ x : G, α x = g * x * g⁻¹

-- Trivial endomorphism: sends every element to 1
/-- `α` sends every element of `G` to `1`. -/
def IsTrivialEndomorphism {G : Type} [Group G] (α : G →* G) : Prop :=
  ∀ x : G, α x = 1

/-- If an endomorphism `α` of a group `G : Type` is such that, for every group `H : Type` and every
homomorphism `f : G →* H`, some endomorphism `β` of `H` satisfies `β (f x) = f (α x)` for all
`x`, then `α` is an inner automorphism or trivial. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] (α : G →* G),
    (∀ (H : Type) [Group H] (f : G →* H), ∃ β : H →* H, ∀ x : G, β (f x) = f (α x)) →
    (IsInnerAutomorphism α ∨ IsTrivialEndomorphism α)

-- Carried source audit `UM-00002523-Q001` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Kourovka Notebook (arXiv:1401.0300v50, 2 Nov 2026) Problem 21.14 is exactly the
Lean question (endomorphism alpha such that for every H and f: G->H some endomorphism beta_f has
beta_f f = f alpha; must alpha be inner or trivial?) and is marked 'Yes, it must (F.
Fournier-Facio, 2026)'. Fournier-Facio Theorem A: for a non-trivial endomorphism, extension
along the constructed embedding forces inner; the paper says this answers [KM, 21.14]. Lean H :
Type suffices (H is a set-sized group built from G). Polarity is claimed to hold. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: F.
Fournier-Facio, An improved characterisation of inner automorphisms of groups,
arXiv:2604.05728v2, https://arxiv.org/abs/2604.05728v2; Khukhro-Mazurov, Kourovka Notebook,
arXiv:1401.0300v50, Problem 21.14, https://arxiv.org/abs/1401.0300. Moved from
`OpenConjectures/GroupTheory/Kourovka21Problem14`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka21Problem14Wanted
