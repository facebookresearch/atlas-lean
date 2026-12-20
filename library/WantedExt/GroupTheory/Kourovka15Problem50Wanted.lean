/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-15.50`), CC BY 4.0.
# Regular automorphisms of order 3 of abelian groups of prime exponent

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 15.50 (V. D. Mazurov).
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka15Problem50Wanted

universe u

/-- Kourovka 15.50: let `V` be an abelian group (written multiplicatively) of prime exponent `p`
and `G` a group of automorphisms of `V`. Suppose `x ∈ G` is regular (it fixes only `1`) of
order `3`, and the
commutator `[x, g] = x⁻¹ g⁻¹ x g` has finite order for every `g ∈ G`. Then the normal closure
`⟨x^G⟩` of `x` in `G` is locally finite: each of its finitely generated subgroups is finite. -/
def conjecture : Prop :=
  ∀ (V : Type u) [CommGroup V] (p : ℕ), p.Prime → (∀ v : V, v ^ p = 1) →
    ∀ (G : Subgroup (MulAut V)) (x : G), orderOf x = 3 → (∀ v : V, (x : MulAut V) v = v → v = 1) →
      (∀ g : G, IsOfFinOrder (x⁻¹ * g⁻¹ * x * g)) →
        ∀ s : Finset G, (s : Set G) ⊆ Subgroup.normalClosure {x} →
          (Subgroup.closure (s : Set G) : Set G).Finite

-- Carried source audit `KOU-15.50` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): No, not always (confirmed by V. D. Mazurov), new in v50. Kourovka Notebook v50
(2 Nov 2026), Problem 15.50 marked solved: see note; entry status dated 2026-10-20 cites the v48
(6 Oct) revision. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2
November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka15Problem50`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka15Problem50Wanted
