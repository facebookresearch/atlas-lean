/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Property (FH)

A topological group has property (FH) when every continuous action of it by affine isometries on a
real Hilbert space has a fixed point.

## Main definitions

* `MathlibExt.GroupTheory.HasPropertyFH G`: the topological group `G` has property (FH).

## Main results

* `MathlibExt.GroupTheory.hasPropertyFH_iff`: `HasPropertyFH G` unfolds to its defining condition.

## Conventions

An action of `G` by affine isometries on `H` is a group homomorphism `G →* (H ≃ᵃⁱ[ℝ] H)`, and it is
continuous when each orbit map `g ↦ α g v` is continuous. The real Hilbert spaces range over the
universe of `G`.
-/

public section

namespace MathlibExt.GroupTheory

universe u

-- Property (FH): every action `α` of `G` by affine isometries on a real Hilbert space `H` in the
-- universe of `G` whose orbit maps `g ↦ α g v` are continuous has a fixed point `v₀`.
@[nolint docBlame]
def HasPropertyFH (G : Type u) [TopologicalSpace G] [Group G] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α : G →* (H ≃ᵃⁱ[ℝ] H)), (∀ v : H, Continuous fun g => α g v) →
      ∃ v₀ : H, ∀ g : G, α g v₀ = v₀

/-- **Property (FH), unfolded.** Let $G$ be a topological group. Then $G$ has property (FH) if and
only if, for every real Hilbert space $H$ in the universe of $G$ and every homomorphism
$\alpha$ from $G$ to the group of affine isometries of $H$ whose orbit maps
$g \mapsto \alpha(g)(v)$, for $v \in H$, are all continuous, there is a point $v_0 \in H$ with
$\alpha(g)(v_0) = v_0$ for every $g \in G$.

Source: derived here. -/
theorem hasPropertyFH_iff {G : Type u} [TopologicalSpace G] [Group G] :
    HasPropertyFH G ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (α : G →* (H ≃ᵃⁱ[ℝ] H)), (∀ v : H, Continuous fun g => α g v) →
        ∃ v₀ : H, ∀ g : G, α g v₀ = v₀ :=
  Iff.rfl

end MathlibExt.GroupTheory
