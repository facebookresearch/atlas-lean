/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Basic
public import MathlibExt.LinearAlgebra.AbstractIndex

/-!
# Penrose abstract-index tensor algebra

The spaces, relabellings, two permutation averages and Kronecker tensor are fixed, not
parameters to be chosen. We specify the two remaining maps on decomposable tensors in
arbitrary output orders. This suffices because tensor words span and the orders give linear
isomorphisms. An order is only used to describe the result, never to define either map.
-/

open Module TensorProduct Finset

namespace AbstractIndex

open Classical in
/-- Data required to complete the abstract-index operations on a finite-dimensional vector
space over a field: bilinear juxtaposition of disjoint tensors and linear contraction of an
upper with a lower slot. The ordered formulas prescribe concatenation and evaluation on
words. Contracting the Kronecker tensor with a vector returns that vector, and contracting
its two slots gives the dimension scalar. The signed and unsigned permutation averages
on either variance must be idempotent in characteristic zero or greater than the number of
selected slots. -/
public structure AlgebraData (k V L : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] where
  outer : ∀ {U D U' D' : Finset L}, Disjoint U D → Disjoint U' D' →
    Disjoint (U ∪ D) (U' ∪ D') → Tensor k V U D →ₗ[k] Tensor k V U' D' →ₗ[k]
      Tensor k V ↥(U ∪ U') ↥(D ∪ D')
  ordered_outer : ∀ {U D U' D' : Finset L} (h : Disjoint U D) (h' : Disjoint U' D')
    (hd : Disjoint (U ∪ D) (U' ∪ D')) (x : ↥(U ∪ U') → V) (y : ↥(D ∪ D') → Dual k V)
    {p q : ℕ} (u : Fin p ≃ ↥(U ∪ U')) (d : Fin q ≃ ↥(D ∪ D')),
    ordered k V u d (outer h h' hd
      (word k V (fun i : U ↦ x ⟨i, mem_union_left _ i.2⟩)
        (fun j : D ↦ y ⟨j, mem_union_left _ j.2⟩))
      (word k V (fun i : U' ↦ x ⟨i, mem_union_right _ i.2⟩)
        (fun j : D' ↦ y ⟨j, mem_union_right _ j.2⟩))) =
      PiTensorProduct.tprod k (x ∘ u) ⊗ₜ[k] PiTensorProduct.tprod k (y ∘ d)
  contract : ∀ {U D : Finset L}, Disjoint U D → (a : U) → (b : D) →
    Tensor k V U D →ₗ[k] Tensor k V ↥(U.erase a.val) ↥(D.erase b.val)
  ordered_contract : ∀ {U D : Finset L} (h : Disjoint U D) (a : U) (b : D)
    (x : U → V) (y : D → Dual k V) {p q : ℕ}
    (u : Fin p ≃ ↥(U.erase a.val)) (d : Fin q ≃ ↥(D.erase b.val)),
    ordered k V u d (contract h a b (word k V x y)) =
      contractRight k V (x a ⊗ₜ[k] y b) •
        (PiTensorProduct.tprod k (fun i ↦ x ⟨u i, mem_of_mem_erase (u i).2⟩) ⊗ₜ[k]
          PiTensorProduct.tprod k (fun j ↦ y ⟨d j, mem_of_mem_erase (d j).2⟩))
  contract_delta : ∀ {U D : Finset L} [Subsingleton U] [Subsingleton D]
    (h : Disjoint U D) (a : U) (b : D),
    contract h a b (delta k V a b) = (finrank k V : k) • word k V 0 0
  contract_delta_vector : ∀ {U D W : Finset L} [Subsingleton U] [Subsingleton D]
    [Subsingleton W] (h : Disjoint U D) (hw : Disjoint (U ∪ D) (W ∪ ∅))
    (a : U) (b : D) (c : W) (v : V),
    contract (U := U ∪ W) (D := D ∪ ∅)
      (by simpa [disjoint_union_left, h] using (disjoint_union_left.mp hw).2.symm)
      ⟨c, mem_union_right _ c.2⟩ ⟨b, mem_union_left _ b.2⟩
      (outer h (show Disjoint W ∅ by simp) hw (delta k V a b)
        (word k V (fun _ : W ↦ v) 0)) = word k V (fun _ ↦ v) 0
  average_idempotent : ∀ {U D : Finset L}, Disjoint U D → ∀ {p : ℕ},
    ringChar k = 0 ∨ p < ringChar k → ∀ (slots : (Fin p ↪ U) ⊕ (Fin p ↪ D))
      (alternating : Bool) (T : Tensor k V U D),
    average k V slots alternating (average k V slots alternating T) =
      average k V slots alternating T

/-- **Penrose abstract-index tensor algebra.** For a finite-dimensional vector space $V$ over
a field $k$ and a countably infinite label set, construct the following system. For disjoint
finite upper and lower label sets use the tensor product of the multilinear forms on copies
of $V^*$ and those on copies of $V^{**}$, respectively, with its vector-space addition.
Rename the slots by any two bijections respecting variance. Juxtaposition on disjoint label
sets is bilinear; contraction deletes one upper and one lower label, pairing their factors
by evaluation without choosing a basis. The identity tensor sends a vector to the same
vector by contraction and has contraction trace $\dim_k V$ times the scalar unit.

On any $p$ distinct slots of either variance in characteristic zero or greater than $p$,
both the sum of their permutations and the sum weighted by permutation sign, divided by
$p!$, are idempotent. Ordering each label set identifies the space with the tensor product
of the corresponding powers of $V$ and $V^*$. In these orders the operations are place
permutation, tensor product, partial trace and the corresponding permutation averages.
Equality is equality of all components in any one basis and its dual, equivalently in every
basis. The order and component identifications are given by `AbstractIndex.ordered_word`,
`AbstractIndex.ordered_relabel`, `AbstractIndex.ordered_average` and
`AbstractIndex.eq_iff_component`. Only finite subsets enter the operations; countable
infinitude fixes the ambient supply of labels.

Source: [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1: Two-Spinor Calculus and
Relativistic Fields* (Chapter 2) (not read; unverified)][penroseRindler1984spinors1].

Source: [R. M. Wald, *General Relativity* (§2.4) (not read; unverified)][wald1984general].

Source: [R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
(§12.8) (not read; unverified)][penrose2004road]. -/
public def_wanted penroseAbstractIndexAlgebra (k V L : Type*) [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Countable L] [Infinite L] : AlgebraData k V L

end AbstractIndex
