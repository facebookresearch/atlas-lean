/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_IsLocallyConstant_exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport.lean`
and
`P2M/Sol/S_IsLocallyConstant_exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Int

import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Mathlib.Topology.ContinuousMap.LocallyConstant

/-!
# A uniform stabilizer neighborhood of a locally constant compactly supported function

A locally constant function `Φ` with compact support on a topological group is invariant under
right and left multiplication by elements of some open neighborhood of `1`. The tube lemma gives
one neighborhood for right multiplication on the support. Intersecting it with its inverse
extends the invariance to the whole group.

For every compact Hausdorff space `X`, the continuous functions from `X` to the discrete integers
form a free abelian group. They factor through the profinite space of connected components, where
Mathlib's `LocallyConstant.freeOfProfinite` applies.

## References

* The stabilizer result adapts the Lean formalization in `anthropics/fermats-last-theorem`
  identified in the copyright notice above.
* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 2.36 (J. de Groot's question,
  V. I. Kuz'minov's 1969 solution).
* G. Nöbeling, *Verallgemeinerung eines Satzes von Herrn E. Specker*, Inventiones Mathematicae
  6 (1968), no. 1, 41–55, Satz 1. https://doi.org/10.1007/BF01389832
* Dagur Asgeirsson, *Towards Solid Abelian Groups: A Formal Proof of Nöbeling’s Theorem*,
  ITP 2024, LIPIcs 309 (2024), 6:1–6:17, §4. https://doi.org/10.4230/LIPIcs.ITP.2024.6

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.36 (V. I.
Kuz'minov; question of J. de Groot). UnsolvedMath record UM-00700109 (`KOU-2.36`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace LocallyConstantAux

open Topology Filter Set
open scoped Pointwise

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Zero M]

/-- One-sided version: a locally constant compactly supported function is
invariant under right multiplication by a neighborhood of `1`. -/
private theorem exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport_right
    (Φ : G → M) (hlc : IsLocallyConstant Φ) (hcs : HasCompactSupport Φ) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ g : G, ∀ w ∈ W, Φ (g * w) = Φ g := by
  have hopen : IsOpen {p : G × G | Φ (p.1 * p.2) = Φ p.1} :=
    ((hlc.comp_continuous continuous_mul).prodMk (hlc.comp_continuous continuous_fst))
      (diagonal M)
  obtain ⟨U, V, _, hV, hU, h1, hUV⟩ :=
    generalized_tube_lemma hcs.isCompact (isCompact_singleton (x := (1 : G))) hopen
      (by simp [prod_subset_iff])
  have hmul : ∀ g ∈ U, ∀ w ∈ V, Φ (g * w) = Φ g := prod_subset_iff.mp hUV
  rw [singleton_subset_iff] at h1
  refine ⟨V ∩ V⁻¹, hV.inter hV.inv, by simp [h1], ?_⟩
  intro g w hw
  by_cases hg : g ∈ tsupport Φ
  · exact hmul g (hU hg) w hw.1
  by_cases hgw : g * w ∈ tsupport Φ
  · simpa only [mul_inv_cancel_right] using (hmul (g * w) (hU hgw) w⁻¹ hw.2).symm
  rw [image_eq_zero_of_notMem_tsupport hgw, image_eq_zero_of_notMem_tsupport hg]

end LocallyConstantAux

namespace IsLocallyConstant

/-- A locally constant compactly supported function on a topological group is
invariant under left and right multiplication by elements of some open
neighborhood of `1`. -/
theorem exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport
    {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Zero M]
    (Φ : G → M) (hlc : IsLocallyConstant Φ) (hcs : HasCompactSupport Φ) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
      ∀ g : G, ∀ w ∈ W, Φ (g * w) = Φ g ∧ Φ (w * g) = Φ g := by
  obtain ⟨W₁, hW₁o, hW₁1, hW₁⟩ :=
    LocallyConstantAux.exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport_right
      Φ hlc hcs
  let Ψ : Gᵐᵒᵖ → M := fun x => Φ (MulOpposite.unop x)
  have hΨlc : IsLocallyConstant Ψ := hlc.comp_continuous MulOpposite.continuous_unop
  have hΨcs : HasCompactSupport Ψ := hcs.comp_homeomorph MulOpposite.opHomeomorph.symm
  obtain ⟨W₂, hW₂o, hW₂1, hW₂⟩ :=
    LocallyConstantAux.exists_isOpen_one_mem_forall_mul_eq_of_hasCompactSupport_right
      Ψ hΨlc hΨcs
  refine ⟨W₁ ∩ MulOpposite.op ⁻¹' W₂, hW₁o.inter (hW₂o.preimage MulOpposite.continuous_op),
    ⟨hW₁1, by simpa using hW₂1⟩, fun g w hw => ⟨hW₁ g w hw.1, ?_⟩⟩
  have := hW₂ (MulOpposite.op g) (MulOpposite.op w) hw.2
  simpa [Ψ] using this

end IsLocallyConstant

namespace MathlibExt.Algebra.ContinuousIntegerFunctionsFreeKourovka2Problem36Wanted

/-- Kourovka 2.36 (J. de Groot; V. I. Kuz'minov): for every compact Hausdorff space `X`, the
additive group `C(X, ℤ)` of continuous integer-valued functions on `X` is a free abelian group. -/
def continuousIntegerFunctionsFreeAbelian : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], Module.Free ℤ C(X, ℤ)

/-- **Continuous integer-valued functions on a compact Hausdorff space form a free abelian group.**
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
2.36 (V. I. Kuz'minov; question of J. de Groot); resolution: G. Nöbeling, Invent. Math. 6 (1968),
41-55; V. I. Kuz'minov, 1969, Kourovka Archive, Problem 2.36, https://arxiv.org/abs/1401.0300v49.
-/
theorem continuousIntegerFunctionsFreeAbelian_holds :
    continuousIntegerFunctionsFreeAbelian := by
  intro X _ _ _
  let S := (CompHaus.of X).toProfiniteObj
  let q : C(X, S) := ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩
  let pull : LocallyConstant S ℤ →ₗ[ℤ] C(X, ℤ) :=
    (ContinuousMap.compRightAlgHom ℤ ℤ q).toLinearMap.comp
      (LocallyConstant.toContinuousMapLinearMap ℤ)
  apply Module.Free.of_equiv (LinearEquiv.ofBijective pull ?_)
  constructor
  · intro f g h
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact DFunLike.congr_fun h x
  · intro f
    refine ⟨⟨_, (IsLocallyConstant.iff_continuous _).2
      f.continuous.connectedComponentsLift_continuous⟩, ?_⟩
    ext x
    exact f.continuous.connectedComponentsLift_apply_coe x

end MathlibExt.Algebra.ContinuousIntegerFunctionsFreeKourovka2Problem36Wanted
