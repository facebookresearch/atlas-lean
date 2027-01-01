/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.ZeroDivisorGraph

/-!
# Neighbors in the zero-divisor graph

`ZeroDivisorGraph.neighbors` describes the neighbors as elements of the ring.
-/

namespace ZeroDivisorGraph

/-- **Neighbors of a zero divisor.** Let $R$ be a finite commutative ring with $1 \ne 0$ and
$x$ a nonzero zero divisor. Viewed in $R$, its neighbors are the elements $y$ of its
annihilator $\{y \in R : yx = 0\}$ other than $0$ and $x$. This excludes $x$ even if $x^2 = 0$.
Finiteness and nontriviality specify the setting, but the vertex conditions alone suffice
for the membership test.

Source: [R. Akhtar and L. Lee, *Connectivity of the zero-divisor graph for finite rings*
(§2, p. 416, Definition 2.1 and the two paragraphs immediately
following it)][akhtarLee2016connectivity] (not read; unverified). -/
public theorem neighbors {R : Type*} [CommRing R] [_nontrivial : Nontrivial R] [_finite : Finite R]
    (x : Vertex R) :
    Subtype.val '' (zeroDivisorGraph R).neighborSet x =
      {y : R | y * (x : R) = 0} \ {0, (x : R)} := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hne, hxz⟩ := (adj_iff R).mp hz
    exact ⟨(mul_comm _ _).trans hxz, z.property.1, Subtype.coe_ne_coe.mpr hne.symm⟩
  · rintro ⟨hyx, hy, hne⟩
    have hd : y ∉ nonZeroDivisors R :=
      notMem_nonZeroDivisors_iff_left.mpr ⟨x, hyx, x.property.1⟩
    obtain ⟨z, rfl⟩ := (exists_vertex_iff R y).mpr ⟨hy, hd⟩
    exact ⟨z, (adj_iff R).mpr ⟨(Subtype.coe_ne_coe.mp hne).symm, (mul_comm _ _).trans hyx⟩, rfl⟩

end ZeroDivisorGraph
