/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimax groups and their finite images (Kourovka Notebook Problem 12.90)

Kourovka Notebook, Archive of Solved Problems, Problem 12.90 (J. S. Wilson): let `G` be a finitely
generated soluble minimax group and `H` a finitely generated residually finite group with precisely
the same finite images as `G`. Must `H` be a minimax group?
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.CentralLayers
public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.DerivedModule
public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.FiniteResidual

@[expose] public section

namespace MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.90 (J. S.
Wilson). UnsolvedMath record UM-00700907 (`KOU-12.90`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Minimax means a finite subnormal series whose factors satisfy the maximal or the minimal condition
on subgroups. The same finite images means that the same finite groups are homomorphic images of `G`
and of `H`. Residually finite means that every nontrivial element survives in a finite quotient.
-/

/-- **Groups with the same finite images.** Two groups $G$ and $H$ have the same finite images
when, for every finite group $Q$, there is a surjective homomorphism $G \to Q$ exactly when there
is a surjective homomorphism $H \to Q$. -/
def SameFiniteImages (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f)

/-- **Residually finite groups.** A group $G$ is residually finite when for every element
$g \ne 1$ of $G$ there is a normal subgroup $N$ of finite index in $G$ with $g \notin N$. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- **Minimax groups and finite images (Kourovka 12.90).** The statement that for all groups $G$
and $H$, if $G$ is a finitely generated soluble minimax group and $H$ is a finitely generated
residually finite group with the same finite images as $G$ (a finite group is a homomorphic image
of $G$ exactly when it is a homomorphic image of $H$), then $H$ is a minimax group. -/
def minimaxDeterminedByFiniteImages : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Group.FG G → Group.IsSolvable G → IsMinimax G →
    Group.FG H → IsResiduallyFinite H → SameFiniteImages G H → IsMinimax H

/-- **Finite images determine minimaxity (Mann–Segal).** Let $G$ be a finitely generated
soluble minimax group and let $H$ be a finitely generated residually finite group with the same
finite images as $G$: a finite group is a homomorphic image of $G$ exactly when it is a
homomorphic image of $H$. Then $H$ is a minimax group.

This answers Kourovka Problem 12.90 (J. S. Wilson) affirmatively
(A. Mann and D. Segal, 1990; see also A. V. Tushev, 1994).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 12.90 (J. S. Wilson); resolution: A. Mann and D. Segal, Proc. London Math. Soc. (3) 61
(1990), 529-545; A. V. Tushev, Math. Notes 56 (1994), no. 5, 1190-1192, Kourovka Archive, Problem
12.90.
-/
public theorem minimaxDeterminedByFiniteImages_holds : minimaxDeterminedByFiniteImages := by
  intro G H _ _ hg hs hm hh hrf hfin
  let : Group.ResiduallyFinite H := Group.residuallyFinite_iff_exists_finiteIndex.mpr <| by
    intro x hx
    obtain ⟨N, _, hi, hn⟩ := hrf x hx
    exact ⟨N, hi, hn⟩
  obtain ⟨⟨r, hr⟩, U, hn, hi, hu⟩ := Minimax.transfer (H := H) hm
    (fun Q _ _ f hf ↦ (hfin Q).mpr ⟨f, hf⟩)
  have hU := Minimax.of_commutator (Minimax.nilpotent (Minimax.derivedMinimax hr U))
  exact Minimax.extension U hU (Minimax.of_finite _)

end MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
