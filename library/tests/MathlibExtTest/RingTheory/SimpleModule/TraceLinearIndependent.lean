/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.TraceLinearIndependent

-- The characters of pairwise non-isomorphic simple modules are linearly independent.
example {K A ι : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] [Finite ι] (S : ι → Type*) [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]
    [∀ i, Module K (S i)] [∀ i, IsScalarTower K A (S i)] [∀ i, FiniteDimensional K (S i)]
    [∀ i, IsSimpleModule A (S i)] (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) :
    LinearIndependent K
      (fun i (a : A) => LinearMap.trace K (S i) (DistribSMul.toLinearMap K (S i) a)) :=
  Module.End.linearIndependent_trace_of_isSimpleModule K S hS

-- A single simple module: some element has trace `1` on it.
example {K A V : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] [AddCommGroup V]
    [Module A V] [Module K V] [IsScalarTower K A V] [FiniteDimensional K V] [IsSimpleModule A V] :
    ∃ a : A, LinearMap.trace K V (DistribSMul.toLinearMap K V a) = 1 := by
  obtain ⟨a, ha⟩ := Module.End.exists_trace_eq_single_of_isSimpleModule (A := A) K
    (fun _ : Unit => V) (fun _ _ _ => rfl) ()
  exact ⟨a, by simpa using ha ()⟩
