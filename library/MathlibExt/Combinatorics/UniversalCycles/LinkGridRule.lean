/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PairedPacking

/-!
# Inheriting a transversal tiling rule in all vertex links simultaneously
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Link of a finite edge family at a vertex.** The link of $H$ at $x$ consists of
all faces obtained by removing $x$ from the edges of $H$ that contain $x$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: links)][glockKuhnLoOsthus2023]. -/
@[expose] public def vertexLink {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x : V) :=
  (H.filter (x ∈ ·)).image (fun s ↦ s.erase x)

/-- **Membership in a link.** A face $f$ belongs to the link of $x$ in $H$ exactly when
it omits $x$ and its cone with $x$ belongs to $H$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: links)][glockKuhnLoOsthus2023]. -/
public theorem mem_vertexLink {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {x : V}
    {e : Finset V} : e ∈ vertexLink H x ↔ x ∉ e ∧ insert x e ∈ H := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sh, xs⟩ := Finset.mem_filter.mp hs
    exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase xs).symm ▸ sh⟩
  · rintro ⟨out, eh⟩
    exact Finset.mem_image.mpr ⟨insert x e, Finset.mem_filter.mpr ⟨eh, Finset.mem_insert_self ..⟩,
      Finset.erase_insert out⟩

end MathlibExt.Combinatorics.UniversalCycles
