/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.AlexandroffDuplicate
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Tactic

open Set Function TopologicalSpace Topology unitInterval
open scoped OnePoint

namespace DuplicateTest

attribute [local instance] AlexandroffDuplicate.topology
open AlexandroffDuplicate

-- The upper tags are isolated, but the lower copy still has the topology of the real interval.
example : CompactSpace (I ⊕ I) ∧ T2Space (I ⊕ I) ∧ FirstCountableTopology (I ⊕ I) ∧
    ¬ SeparableSpace (I ⊕ I) ∧ ¬ SecondCountableTopology (I ⊕ I) := by
  have hp := projection (X := I)
  have hn : ¬ Countable I := fun hc ↦ by
    have hh : (Icc (0 : ℝ) 1).Countable := hc
    norm_num at hh
  have ct := countability I
  exact ⟨⟨by simpa using hp.1.isCompact_preimage (isCompact_univ : IsCompact (univ : Set I))⟩,
    hp.2.2.2 inferInstance, ct.1.mpr inferInstance,
    fun h ↦ hn (ct.2.1.mp h), fun h ↦ hn (ct.2.2.mp h).1⟩

-- No restriction is put on the global set of marks for the identity base map.
example (X : Type*) [TopologicalSpace X] [T1Space X] (A : Set X) : Continuous (lift id A) := by
  apply (compact_fibers_iff id A (fun y ↦ isCompact_singleton (X := X) (x := y))).mpr
  exact ⟨continuous_id, fun y ↦ (finite_singleton y).subset inter_subset_right⟩

private lemma const_test (A : Set I) :
    Continuous (lift (fun _ : I ↦ ()) A) ↔ A.Finite := by
  have hc (y : Unit) : IsCompact ((fun _ : I ↦ ()) ⁻¹' {y}) := by
    cases y; simpa using (isCompact_univ : IsCompact (univ : Set I))
  simpa [continuous_const] using compact_fibers_iff (fun _ : I ↦ ()) A hc

-- The marks 1/(n+1) are discrete as a subspace but accumulate at an unmarked point of the
-- unique fiber. Use Mathlib's closed embedding of OnePoint ℕ to verify their discreteness.
private noncomputable def point (n : ℕ) : I := ⟨1 / (n + 1 : ℝ), by
  constructor; · positivity
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

example : IsDiscrete (range point) ∧ ¬ Continuous (lift (fun _ : I ↦ ()) (range point)) := by
  have emb : IsEmbedding point := by
    apply IsEmbedding.of_comp_iff (g := (Subtype.val : I → ℝ)) .subtypeVal |>.mp
    exact LightProfinite.isClosedEmbedding_natUnionInftyEmbedding.isEmbedding.comp
      OnePoint.isOpenEmbedding_coe.isEmbedding
  exact ⟨emb.isInducing.isDiscrete_range, fun h ↦
    (infinite_range_of_injective emb.injective) ((const_test _).mp h)⟩

example (A : Finset I) : Continuous (lift (fun _ : I ↦ ()) (A : Set I)) :=
  (const_test _).mpr A.finite_toSet

-- Preserving the entire upper sheet tests discreteness, not finiteness, of every fiber.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (f : X → Y) :
    Continuous (lift f univ) ↔ Continuous f ∧ ∀ y, IsDiscrete (f ⁻¹' {y}) := by
  rw [continuous_lift_iff]; apply and_congr_right; intro _
  apply forall_congr'; intro y
  simp only [preimage_univ, isClosed_univ, true_and, isDiscrete_univ_iff]
  exact isDiscrete_iff_discreteTopology.symm

-- A single map keeping every upper point can have arbitrarily large finite marked fibers.
example : let f : (Σ n : ℕ, Fin (n+1)) → ℕ := Sigma.fst
    Continuous (lift f univ) ∧ ∀ n : ℕ, Nonempty (Fin (n+1) ≃ (f ⁻¹' {n})) := by
  let f : (Σ n : ℕ, Fin (n+1)) → ℕ := Sigma.fst
  have eqv (n : ℕ) : Fin (n+1) ≃ (f ⁻¹' {n}) :=
    { toFun := fun k ↦ ⟨⟨n,k⟩, rfl⟩
      invFun := fun ⟨⟨m,k⟩, (h : m = n)⟩ ↦ h ▸ k
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨m,k⟩,(rfl : m = n)⟩; rfl }
  have hf (n : ℕ) : (f ⁻¹' {n}).Finite := Finite.of_equiv _ (eqv n)
  exact ⟨(compact_fibers_iff f _ (fun n ↦ (hf n).isCompact)).mpr
    ⟨continuous_sigma fun _ ↦ continuous_const, by simpa using hf⟩, fun n ↦ ⟨eqv n⟩⟩

end DuplicateTest
