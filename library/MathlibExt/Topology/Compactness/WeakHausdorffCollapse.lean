/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.WeakHausdorffSpace
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct

/-!
# Collapsing a closed subset in compactly generated weak Hausdorff spaces

The equalizer criterion for weak Hausdorffness can be checked on the compact probes of the
source of a quotient in each variable. For the collapse relation this only requires the old
equality relation and a closed subset. It does not require the ordinary diagonal to be closed.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, author's revised online edition
  (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5, §2, p. 40.
-/

open Set Topology
universe u
namespace Topology.IsQuotientMap

private def TestsClosed {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : X → Y → Prop) : Prop := ∀ (K L : CompHaus.{u}) (f : C(K, X)) (g : C(L, Y)),
      IsClosed {p : K × L | R (f p.1) (g p.2)}

private theorem TestsClosed.flip {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {R : X → Y → Prop} (h : TestsClosed R) : TestsClosed (Function.swap R) := fun K L f g ↦
  (h L K g f).preimage continuous_swap

-- Descend in one variable. The other probe is locally compact, so product with it
-- preserves the quotient map.
private theorem TestsClosed.desc {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactlyGeneratedSpace X] {q : X → Y} (hq : IsQuotientMap q)
    {R : Y → Z → Prop} (h : TestsClosed (fun x z ↦ R (q x) z)) : TestsClosed R := by
  intro K L f g
  let S : Set (Y × L) := {p | R p.1 (g p.2)}
  have hs : IsClosed S := by
    apply (hq.prodMap_left (K := L)).isCoinducing.isClosed_preimage.mp
    let _ : CompactlyGeneratedSpace (X × L) := uCompactlyGeneratedSpace_prod_of_locallyCompact_right
    apply UCompactlyGeneratedSpace.isClosed
    intro T k
    exact (h T L (ContinuousMap.fst.comp k) g).preimage (continuous_id.prodMk k.continuous.snd)
  exact hs.preimage ((f.continuous.comp continuous_fst).prodMk continuous_snd)

/-- **Weak Hausdorffness after collapsing a closed subspace.** Let $X$ be compactly generated
and weak Hausdorff, let $A\subseteq X$ be closed, and let $q:X\to Y$ be a quotient map such that,
for all $x,z\in X$, $q(x)=q(z)$ if and only if $x=z$ or both $x$ and $z$ belong to $A$ (so a
nonempty $A$ is collapsed to a single point and no other points are identified). Then $Y$ is weak
Hausdorff.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5, §2, p. 40,
quotient and closed-subspace pushout propositions. -/
public theorem weakHausdorffSpace_of_collapse {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactlyGeneratedSpace X] [WeakHausdorffSpace X] {q : X → Y}
    (hq : IsQuotientMap q) {A : Set X} (hA : IsClosed A)
    (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) : WeakHausdorffSpace Y := by
  let _ : CompactlyGeneratedSpace Y := uCompactlyGeneratedSpace_of_coinduced hq.continuous
    hq.isCoinducing.eq_coinduced
  have h : TestsClosed (fun x z ↦ q x = q z) := by
    intro K L f g
    simp only [hk, Set.ofPred_or, Set.ofPred_and]
    apply IsClosed.union
    · exact (uWeakHausdorffSpace_iff_isClosed_equalizer.mp (inferInstance : WeakHausdorffSpace X)
        (CompHaus.of (K × L)) (f.comp ContinuousMap.fst) (g.comp ContinuousMap.snd))
    · exact (hA.preimage (f.continuous.comp continuous_fst)).inter
        (hA.preimage (g.continuous.comp continuous_snd))
  have h' : TestsClosed (fun y z ↦ y = q z) := TestsClosed.desc hq h
  have hh : TestsClosed (fun y y' : Y ↦ y' = y) := TestsClosed.desc hq h'.flip
  apply uWeakHausdorffSpace_iff_isClosed_equalizer.mpr
  intro K f g
  exact (hh K K g f).preimage (continuous_id.prodMk continuous_id)

end Topology.IsQuotientMap
