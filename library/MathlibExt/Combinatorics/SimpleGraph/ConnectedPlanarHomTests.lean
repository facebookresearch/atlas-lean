/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.Graph.GraphMinor
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.SetTheory.Cardinal.Finite
import all MathlibExt.Combinatorics.Graph.FiveColorTheorem

/-!
# Connected sources suffice for planar homomorphism tests

Planar isomorphism compares two targets by counting adjacency-preserving maps into them from
planar sources. Restricting such a map to each source component is a bijection onto a dependent
product. The component counts therefore determine the count for the entire source, even if it
is empty. The target graphs need not be planar.
-/

namespace SimpleGraph

/-- **Restriction of homomorphisms to connected components.** For simple graphs $K$ and $G$,
homomorphisms from $K$ to $G$ are in bijection, by restriction, with families of homomorphisms
from the individual connected components of $K$ to $G$.

Source: L. Mančinska and D. E. Roberson, *Quantum isomorphism is equivalent to equality of
homomorphism counts from planar graphs*,
[proof of Lemma 7.10, p. 43](https://arxiv.org/pdf/1910.06958v2#page=43).
The paper uses the finite case; the bijection does not require finiteness. -/
@[expose] public def homEquivPiConnectedComponent {V W : Type*} (K : SimpleGraph V)
    (G : SimpleGraph W) : (K →g G) ≃ ((C : K.ConnectedComponent) → C.toSimpleGraph →g G) where
  toFun f C := f.comp C.toSimpleGraph_hom
  invFun := K.homOfConnectedComponents
  left_inv _ := rfl
  right_inv f := by
    funext C
    ext x
    obtain ⟨v, hv⟩ := x
    change K.connectedComponentMk v = C at hv
    subst C
    rfl

end SimpleGraph

namespace MetaMathlibExt.FinGraph

universe w

open SimpleGraph

-- Fix the test universe: every finite graph is isomorphic to one on a finite ordinal.
/-- **Planar isomorphism of finite simple graphs.** Two finite simple graphs are planar isomorphic
if, for every finite simple planar graph $K$, the numbers of homomorphisms from $K$ into the two
graphs agree. Planarity is required of the test graph, not of either target.

Source: L. Mančinska and D. E. Roberson, *Quantum isomorphism is equivalent to equality of
homomorphism counts from planar graphs*,
[Definition 7.1, p. 39](https://arxiv.org/pdf/1910.06958v2#page=39).
The paper allows loops; this definition is for simple graphs. -/
@[expose] public def PlanarIsomorphic (G : FinGraph) (H : FinGraph) : Prop :=
  ∀ n (K : SimpleGraph (Fin n)), K.IsPlanar → Nat.card (K →g G.G) = Nat.card (K →g H.G)

-- Relabeling the source does not change its homomorphism count or its planarity.
private theorem count_congr {U U' : Type*} {K : SimpleGraph U} {K' : SimpleGraph U'}
    (e : K ≃g K') (T : FinGraph) : Nat.card (K →g T.G) = Nat.card (K' →g T.G) :=
  Nat.card_congr (e.homCongr Iso.refl)

private theorem planar_congr {U U' : Type*} {K : SimpleGraph U} {K' : SimpleGraph U'}
    (e : K ≃g K') (hK : K.IsPlanar) : K'.IsPlanar :=
  FiveColor.planar_of_injective_hom hK e.symm.toHom e.symm.injective

/-- **Connected planar graphs suffice as tests.** Two finite simple graphs $G$ and $H$ are
planar isomorphic if and only if each connected finite simple planar graph has equally many
homomorphisms into $G$ as into $H$.

Source: L. Mančinska and D. E. Roberson, *Quantum isomorphism is equivalent to equality of
homomorphism counts from planar graphs*,
[Lemma 7.10, p. 43](https://arxiv.org/pdf/1910.06958v2#page=43),
restricted to simple graphs. -/
public theorem planarIsomorphic_iff_connected_tests (G : FinGraph) (H : FinGraph) :
    G.PlanarIsomorphic H ↔ ∀ K : FinGraph.{w}, K.G.IsPlanar → K.G.Connected →
      Nat.card (K.G →g G.G) = Nat.card (K.G →g H.G) := by
  constructor
  · intro h K hK _
    let : Finite K.V := K.fin
    let : Fintype K.V := Fintype.ofFinite _
    let e := Iso.map (Fintype.equivFin K.V) K.G
    rw [count_congr e G, count_congr e H]
    exact h _ _ (planar_congr e hK)
  · intro h n K hK
    let : Fintype K.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_congr (K.homEquivPiConnectedComponent G.G), Nat.card_pi,
      Nat.card_congr (K.homEquivPiConnectedComponent H.G), Nat.card_pi]
    refine Finset.prod_congr rfl fun C _ => ?_
    have hC := FiveColor.planar_of_injective_hom hK C.toSimpleGraph_hom Subtype.val_injective
    let e := Iso.map (Equiv.ulift : ULift.{w} C ≃ C).symm C.toSimpleGraph
    rw [count_congr e G, count_congr e H]
    exact h ⟨_, _⟩ (planar_congr e hC) (e.connected_iff.mp C.connected_toSimpleGraph)

end MetaMathlibExt.FinGraph
