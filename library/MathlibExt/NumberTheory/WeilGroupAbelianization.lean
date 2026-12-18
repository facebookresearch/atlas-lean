/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocalAtTarget
import Mathlib.Tactic

/-!
# The Weil pullback and Hausdorff abelianization

Taking the graph pullback along the discrete integers puts the Weil topology on the
preimage. Commutators have integer coordinate zero, where the two topologies agree.
Density in the original group then identifies the closed commutator subgroups.

## References

* Brian Conrad, Math 249B, *Galois groups and abelianizations*, Theorem 4.2, p. 7,
  <https://math.stanford.edu/~conrad/249BW09Page/handouts/profinite.pdf>.
-/

namespace MathlibExt.NumberTheory

open Set Topology
open scoped commutatorElement

/-- **Hausdorff abelianization commutes with the Weil-group construction.**
Let $G$ be a topological group, $A$ a commutative group with a Hausdorff topology,
$\pi : G \to A$ a homomorphism that is an open quotient map, and $j : \mathbb Z \to A$ an
injective homomorphism with dense image, where $\mathbb Z$ is discrete. The Weil group of $\pi$
is $W = \{(g, n) \in G \times \mathbb Z : \pi(g) = j(n)\}$, with the subspace topology of
$G \times \mathbb Z$. Write $G^{ab}$ for the quotient of $G$ by the closure of its commutator
subgroup, $q : G \to G^{ab}$ for the quotient map, and $W^{ab}$ likewise. Then there is a
continuous homomorphism $\pi' : G^{ab} \to A$ with $\pi' \circ q = \pi$. Moreover, for
$V = \{(x, n) \in G^{ab} \times \mathbb Z : \pi'(x) = j(n)\}$, there is a group isomorphism
$e : W^{ab} \to V$ that is a homeomorphism and sends the class of $(g, n)$ to $(q(g), n)$.
The map sending $x \in W^{ab}$ to the first coordinate of $e(x)$ is injective, with image
$\pi'^{-1}(j(\mathbb Z))$.

Source: Brian Conrad, Math 249B, *Galois groups and abelianizations*, Theorem 4.2, p. 7,
<https://math.stanford.edu/~conrad/249BW09Page/handouts/profinite.pdf>. The source treats a
profinite group mapping onto the profinite integers. The statement here allows any
topological group and any Hausdorff commutative target with a dense injective copy of the
integers and an open quotient homomorphism; that generality is derived here. -/
public theorem weil_group_abelianization {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [T2Space A]
    (π : G →* A) (hπ : IsOpenQuotientMap π) (j : Multiplicative ℤ →* A)
    (hj : DenseRange j) (ji : Function.Injective j) :
    let D := Multiplicative ℤ
    let N := (commutator G).topologicalClosure
    let q := QuotientGroup.mk' N
    let W := (π.comp (MonoidHom.fst G D)).eqLocus (j.comp (MonoidHom.snd G D))
    ∃ π' : TopologicalAbelianization G →* A, Continuous π' ∧ π'.comp q=π ∧
      let V := (π'.comp (MonoidHom.fst _ D)).eqLocus (j.comp (MonoidHom.snd _ D))
      ∃ e : TopologicalAbelianization W ≃* V, Continuous e ∧ Continuous e.symm ∧
        (∀ w : W, (e (QuotientGroup.mk' _ w)).val=(q w.val.1,w.val.2)) ∧
        Function.Injective (fun w ↦ (e w).val.1) ∧
        range (fun w ↦ (e w).val.1)=π' ⁻¹' (range j) := by
  intro D N q W
  have hjc : Continuous j := continuous_of_discreteTopology
  have H : N ≤ π.ker := (commutator G).topologicalClosure_minimal
    (Group.Abelianization.commutator_le_ker π) (isClosed_singleton.preimage hπ.continuous)
  let π' := QuotientGroup.lift N π H
  refine ⟨π', (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hπ.continuous,rfl,?_⟩
  intro V
  let F := q.prodMap (MonoidHom.id D)
  let f : W →* V := (F.comp W.subtype).codRestrict V (fun w ↦ w.prop)
  have ho : IsOpenQuotientMap f :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
      (IsOpenQuotientMap.id (X := D))).restrictPreimage
      (V : Set (TopologicalAbelianization G × D))
  let C := (commutator W).topologicalClosure
  let : IsClosed (N : Set G) := (commutator G).isClosed_topologicalClosure
  let b := (MonoidHom.fst G D).comp W.subtype
  have dense : DenseRange b := by
    have h := hπ.dense_preimage_iff.mpr hj
    apply h.mono; rintro g ⟨n,e⟩; exact ⟨⟨(g,n),e.symm⟩,rfl⟩
  have closedW : IsClosed (W : Set (G × D)) := isClosed_eq
    (hπ.continuous.comp continuous_fst) (hjc.comp continuous_snd)
  let T := (C.map W.subtype).comap (MonoidHom.inl G D)
  have closedT : IsClosed (T : Set G) :=
    ((Topology.IsClosedEmbedding.subtypeVal closedW).isClosedMap _
      (commutator W).isClosed_topologicalClosure).preimage (continuous_id.prodMk continuous_const)
  have key : N ≤ T := by
    apply (commutator G).topologicalClosure_minimal _ closedT
    apply Subgroup.commutator_le.mpr; intro g _ h _
    apply dense.induction_on₂ (p := fun g h ↦ ⁅g,h⁆ ∈ T) _ _ g h
    · exact closedT.preimage (by change Continuous (fun x : G×G ↦ x.1*x.2*x.1⁻¹*x.2⁻¹); fun_prop)
    · intro x y; refine ⟨⁅x,y⁆,(commutator W).le_topologicalClosure
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)),?_⟩
      refine Prod.ext ?_ ?_
      · rfl
      · change ⁅x.val.2,y.val.2⁆=1; exact commutatorElement_eq_one_iff_commute.mpr (Commute.all ..)
  have ker : f.ker=C := by
    apply le_antisymm
    · intro w hw; change f w=1 at hw; have E := congrArg Subtype.val hw
      change (q w.val.1,w.val.2)=(1,1) at E
      obtain ⟨x,hx,e⟩ := key ((QuotientGroup.eq_one_iff _).mp (Prod.mk.inj E).1)
      exact (show x=w by
        apply Subtype.ext
        exact e.trans (Prod.ext rfl (Prod.mk.inj E).2.symm)) ▸ hx
    · exact (commutator W).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker f)
        (isClosed_singleton.preimage ho.continuous)
  let e := QuotientGroup.liftEquiv C ho.surjective ker.symm
  have ec : Continuous e := (QuotientGroup.isQuotientMap_mk C).continuous_iff.mpr ho.continuous
  have es : Continuous e.symm := ho.isQuotientMap.continuous_iff.mpr (by
    change Continuous (fun w : W ↦ e.symm (e (QuotientGroup.mk' C w)))
    simp only [e.symm_apply_apply]; exact QuotientGroup.continuous_mk)
  refine ⟨e,ec,es,fun _ ↦ rfl,?_,?_⟩
  · intro u v h; apply e.injective; apply Subtype.ext; exact Prod.ext h (ji (by
      exact (e u).prop.symm.trans ((congrArg π' h).trans (e v).prop)))
  · ext g; constructor
    · rintro ⟨w,rfl⟩; exact ⟨(e w).val.2,(e w).prop.symm⟩
    · rintro ⟨n,hn⟩; exact ⟨e.symm ⟨(g,n),hn.symm⟩,by simp⟩

end MathlibExt.NumberTheory
