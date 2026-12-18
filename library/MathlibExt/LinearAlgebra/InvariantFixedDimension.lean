/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Center

/-! # Endomorphisms preserving all subspaces of a fixed dimension -/

open Module Set Submodule

namespace Module.End

/-- **An endomorphism preserving all subspaces of one intermediate dimension is scalar.**
Let $T$ be an endomorphism of an $n$-dimensional vector space over a field. Fix a single integer
$k$ with $1\le k<n$. If every $k$-dimensional subspace is invariant under $T$, then $T$ is a
scalar multiple of the identity.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§5A, Exercise 27, p. 141](https://linear.axler.net/LADR4e.pdf#page=155), for real or complex
spaces ([chapter assumptions, p. 132](https://linear.axler.net/LADR4e.pdf#page=146)).
The extension to arbitrary fields is derived here. -/
public theorem exists_eq_smul_one_of_invariant_fixed_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) {k : ℕ}
    (hk : 1 ≤ k) (hn : k < finrank K V)
    (h : ∀ W : Submodule K V, finrank K W = k → W ∈ T.invtSubmodule) : ∃ a : K, T = a • 1 := by
  classical
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro v hp
  -- If v and T v were independent, complete them to a basis and separate them in that basis.
  let pair : Fin 2 → V := ![v, T v]
  have hi : LinearIndependent K pair := hp
  let C := hi.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Basis C K V := Basis.extend hi.linearIndepOn_id
  let idx (s : Fin 2) : C := ⟨pair s, Basis.subset_extend _ (Set.mem_range_self s)⟩
  have bi (s : Fin 2) : b (idx s) = pair s := Basis.extend_apply_self _ _
  have hne : idx 0 ≠ idx 1 := fun he => Fin.zero_ne_one (hi.injective (congrArg Subtype.val he))
  have : Finite C := b.linearIndependent.finite
  let := Fintype.ofFinite C
  -- Keep the index of v and forbid that of T v while completing the index set to size k.
  let allowed := Finset.univ.erase (idx 1)
  have hcard : k ≤ allowed.card := by
    rw [show allowed.card = Fintype.card C - 1 by simp [allowed], ← finrank_eq_card_basis b]
    omega
  obtain ⟨s, hs₀, hs₁, hs⟩ := Finset.exists_subsuperset_card_eq
    (show {idx 0} ⊆ allowed by simp [allowed, hne]) (by simpa using hk) hcard
  let W := span K (b '' (s : Set C))
  have hdim : finrank K W = k := by
    rw [show W = span K (b '' (s : Set C)) from rfl,
      finrank_span_set_eq_ncard ((b.linearIndepOn _).id_image),
      ncard_image_of_injective _ b.injective]
    simpa using hs
  have hvin : v ∈ W := by
    change pair 0 ∈ W; rw [← bi]
    exact b.self_mem_span_image.mpr (hs₀ (Finset.mem_singleton_self _))
  have hout : T v ∉ W := by
    change pair 1 ∉ W; rw [← bi]
    exact b.linearIndependent.notMem_span_image (fun ha => Finset.notMem_erase _ _ (hs₁ ha))
  exact hout ((mem_invtSubmodule_iff_forall_mem_of_mem T).mp (h W hdim) v hvin)

end Module.End
