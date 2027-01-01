/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_RestrictedProduct_measurable_iff_forall_measurable_apply.lean`
and
`P2M/Sol/S_RestrictedProduct_measurable_iff_forall_measurable_apply.lean`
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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

@[expose] public section

open Filter Topology
open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}
  [∀ i, TopologicalSpace (R i)]

variable [Countable ι] [∀ i, SecondCountableTopology (R i)]
  [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [MeasurableSpace (Πʳ i, [R i, A i])] [BorelSpace (Πʳ i, [R i, A i])]

private theorem measurable_of_forall_measurable_apply (hA : ∀ i, MeasurableSet (A i))
    {X : Type*} [MeasurableSpace X] {f : X → Πʳ i, [R i, A i]}
    (hf : ∀ i, Measurable fun x => f x i) : Measurable f := by
  refine measurable_of_isOpen fun W hW => ?_
  -- On the points whose coordinates outside `T` are restricted, `W` is cut out by an open set `V T`
  -- of the full product.
  choose V hVo hV using fun T : Finset ι =>
    isEmbedding_coe_of_principal.isInducing.isOpen_iff.mp <| hW.preimage <|
      continuous_inclusion (R := R) (A := A) <|
        le_principal_iff.mpr T.finite_toSet.compl_mem_cofinite
  have hmem (T : Finset ι) (x : X) (h : ∀ i ∉ T, f x i ∈ A i) : ⇑(f x) ∈ V T ↔ f x ∈ W :=
    Set.ext_iff.mp (hV T) (mk (f x) (eventually_principal.mpr h))
  have hWeq : f ⁻¹' W = ⋃ T : Finset ι,
      (⋂ i ∈ (↑T : Set ι)ᶜ, (fun x => f x i) ⁻¹' A i) ∩ (fun x => ⇑(f x)) ⁻¹' V T := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_preimage]
    have hfin := eventually_cofinite.mp (f x).eventually
    refine ⟨fun hx => ⟨hfin.toFinset, ?_⟩, fun ⟨T, h, hx⟩ => (hmem T x h).mp hx⟩
    have h : ∀ i ∉ hfin.toFinset, f x i ∈ A i := by simp
    exact ⟨h, (hmem _ x h).mpr hx⟩
  rw [hWeq]
  refine .iUnion fun T => .inter ?_ (measurable_pi_iff.mpr hf (hVo T).measurableSet)
  exact .biInter (Set.to_countable _) fun i _ => hf i (hA i)

/-- A map into a restricted product over a countable index set, with
second-countable Borel factors and measurable restricted sets, is measurable
if and only if every coordinate map is measurable. The restricted product
carries an assumed Borel σ-algebra. -/
public theorem measurable_iff_forall_measurable_apply
    (hA : ∀ i, MeasurableSet (A i))
    {X : Type*} [MeasurableSpace X] (f : X → Πʳ i, [R i, A i]) :
    Measurable f ↔ ∀ i, Measurable fun x => f x i :=
  ⟨fun hf i => (continuous_eval i).measurable.comp hf,
    fun hf => measurable_of_forall_measurable_apply hA hf⟩

end RestrictedProduct
