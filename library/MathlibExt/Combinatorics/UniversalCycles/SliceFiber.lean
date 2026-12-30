/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FreeSlot
public import MathlibExt.Combinatorics.UniversalCycles.SliceTransport
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Complete color-preserving placements and their fibers through a root
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **One slice of the complete uniform host.** The rank-$r$ sets having exactly $t$
letters in $A$. When $t>0$, this family has no edge wholly in the complement of $A$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: partite profiles)][glockKuhnLoOsthus2023]. -/
@[expose] public def sliceEdges {W : Type*} [Fintype W] [DecidableEq W] (A : Finset W) (r t : ℕ) :=
  (Finset.univ.powersetCard r).filter fun e ↦ (e ∩ A).card = t

/-- **Two-color compatible placements.** These are all injections $g:V\to W$ for which $g(v)\in
A$ if and only if $v\in B$, for every template vertex $v$. Neither a root nor its image is
specified.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: placements)][glockKuhnLoOsthus2023]. -/
@[expose] public noncomputable def alignedPlacements {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (B : Finset V) (A : Finset W) :=
  Finset.univ.filter fun g : V ↪ W ↦ ∀ z, g z ∈ A ↔ z ∈ B

/-- **Edges keep their slice in a compatible placement.** The image of a template set
of rank $r$ and side-count $t$ has the same two counts on the host alphabet.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: partite profiles)][glockKuhnLoOsthus2023]. -/
public theorem placement_in_slice {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {B : Finset V} {A : Finset W} {g : V ↪ W} (hg : g ∈ alignedPlacements B A)
    {s : Finset V} {r t : ℕ} (rank : s.card = r) (shape : (s ∩ B).card = t) :
    s.image g ∈ sliceEdges A r t := by
  have eq : (s.image g) ∩ A = (s ∩ B).image g := by
    ext z; constructor
    · intro h; obtain ⟨hit,za⟩ := Finset.mem_inter.mp h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hu,
        ((Finset.mem_filter.mp hg).2 u).mp za⟩)
    · intro h; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1,
        ((Finset.mem_filter.mp hg).2 u).mpr (Finset.mem_inter.mp hu).2⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · rw [Finset.card_image_of_injective _ g.injective,rank]
  · rw [eq,Finset.card_image_of_injective _ g.injective,shape]

/-- **Complete slice root fiber.** All compatible placements mapping one specified
template edge $s$ onto the specified unordered host edge $e$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: placements)][glockKuhnLoOsthus2023]. -/
@[expose] public noncomputable def sliceFiber {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (B : Finset V) (A : Finset W) (s : Finset V) (e : Finset W) :=
  (alignedPlacements B A).filter fun g ↦ s.image (g : V ↪ W) = e

private theorem transport_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (B : Finset V) (A : Finset W) (s : Finset V) (e f : Finset W) (π : Equiv.Perm W)
    (keep : ∀ x, π x ∈ A ↔ x ∈ A) (image : e.image π = f) :
    (sliceFiber B A s e).card ≤ (sliceFiber B A s f).card := by
  apply Finset.card_le_card_of_injOn (fun g : V ↪ W ↦ g.trans π.toEmbedding)
  · intro g hg; obtain ⟨ok,root⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z ↦
      (keep _).trans ((Finset.mem_filter.mp ok).2 z)⟩,?_⟩
    rw [← image, ← root, Finset.image_image]; rfl
  · intro g _ h _ eq; exact Function.Embedding.ext fun z ↦ π.injective
      (congrArg (fun f : V ↪ W ↦ f z) eq)

/-- **Constant complete fiber size across a single slice.** The number of compatible
placements mapping $s$ to $e$ equals the number mapping it to any $f$ of the same rank
and side-count. Either number may be zero if there is too little room.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: symmetry)][glockKuhnLoOsthus2023]. -/
public theorem slice_fiber_regular {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (B : Finset V) (A : Finset W) (s : Finset V) {e f : Finset W}
    (rank : e.card = f.card) (shape : (e ∩ A).card = (f ∩ A).card) :
    (sliceFiber B A s e).card = (sliceFiber B A s f).card := by
  obtain ⟨π,l,h⟩ := slice_root_transport A e f rank shape
  obtain ⟨σ,l',h'⟩ := slice_root_transport A f e rank.symm shape.symm
  exact Nat.le_antisymm (transport_le B A s e f π l h) (transport_le B A s f e σ l' h')

end MathlibExt.Combinatorics.UniversalCycles
