/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalFamilies
public import Mathlib.Topology.Sets.Opens

/-!
# Locally bounded families of functions

A family of complex-valued functions on an open subset of the plane is locally bounded when every
point of the set is the centre of a disc, inside the set, on which one bound holds for every
function of the family.

## Main definitions

* `MathlibExt.Analysis.Complex.NormalFamilies.IsLocallyBoundedFamily`: local boundedness of a
  family of functions on an open set `U ⊆ ℂ`.

## Basic properties

* `isLocallyUniformlyBoundedOn_iff_isLocallyBoundedFamily`: a sequence of functions `ℂ → ℂ` is
  locally uniformly bounded on an open set `U` exactly when the family of its restrictions to `U`
  is locally bounded.

## Implementation notes

The open set is an element of `TopologicalSpace.Opens ℂ`, and a family is a set of functions on
it. Discs are open balls of positive radius.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§6.2,
  Definition 6.2.1, p. 154) (not read; unverified)][lebl2026gcca]
-/

@[expose] public section

open Metric

namespace MathlibExt.Analysis.Complex.NormalFamilies

/-- **Local boundedness of a family of functions.** Let $U \subseteq \mathbb C$ be open. A family
$\mathcal F$ of functions $U \to \mathbb C$ is locally bounded if, for each $p \in U$, there is a
disc about $p$ contained in $U$ on which a single finite bound holds for $|f|$ for every
$f \in \mathcal F$: there are a radius $r > 0$ with $\{z \in \mathbb C : |z - p| < r\} \subseteq U$
and a real number $M$ such that $|f(z)| \le M$ for every $f \in \mathcal F$ and every $z \in U$
with $|z - p| < r$. Both the disc and the bound may depend on $p$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§6.2,
Definition 6.2.1, p. 154) (not read; unverified)][lebl2026gcca]. -/
def IsLocallyBoundedFamily (U : TopologicalSpace.Opens ℂ) (𝓕 : Set (U → ℂ)) : Prop :=
  ∀ p ∈ U, ∃ r > 0, ball p r ⊆ (U : Set ℂ) ∧
    ∃ M : ℝ, ∀ f ∈ 𝓕, ∀ z : U, (z : ℂ) ∈ ball p r → ‖f z‖ ≤ M

-- A sequence of functions `ℂ → ℂ` is locally uniformly bounded on an open set `U` exactly when the
-- family of its restrictions to `U` is locally bounded.
theorem isLocallyUniformlyBoundedOn_iff_isLocallyBoundedFamily (U : TopologicalSpace.Opens ℂ)
    (F : ℕ → ℂ → ℂ) :
    IsLocallyUniformlyBoundedOn (U : Set ℂ) F ↔
      IsLocallyBoundedFamily U (Set.range fun n => (U : Set ℂ).domRestrict (F n)) := by
  constructor
  · intro h p hp
    obtain ⟨V, hVo, hpV, hVU, C, -, hC⟩ := h p hp
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVo p hpV
    refine ⟨r, hr, hrV.trans hVU, C, ?_⟩
    rintro _ ⟨n, rfl⟩ z hz
    exact hC n z (hrV hz)
  · intro h x hx
    obtain ⟨r, hr, hrU, M, hM⟩ := h x hx
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hrU, max M 0, le_max_right _ _, ?_⟩
    intro n y hy
    exact (hM _ ⟨n, rfl⟩ ⟨y, hrU hy⟩ hy).trans (le_max_left _ _)

end MathlibExt.Analysis.Complex.NormalFamilies
