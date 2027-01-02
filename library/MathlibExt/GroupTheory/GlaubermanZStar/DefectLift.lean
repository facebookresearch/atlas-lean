/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.EmbeddedCenter
import MathlibExt.GroupTheory.GlaubermanZStar.DefectFusion

/-!
# Lifting class sums of exact defect

If the coefficients surviving on a centralizer vanish at every larger defect subgroup,
then the normalizer classes in their support do not fuse any further. Assigning their
values to the ambient conjugacy classes constructs a central preimage.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup MonoidAlgebra

variable {G k : Type*} [Group G] [Finite G] [Field k]

local notation "C(" P ")" => centralizer (P : Set _)
local notation "N(" P ")" => normalizer (P : Set _)

private theorem normalized_fusion {H P : Subgroup G} (hp : IsPGroup 2 P) (hle : P ≤ H)
    {x y : H} (hx : x.val ∈ C(P)) (hy : y.val ∈ C(P)) (hxy : IsConj y x)
    (hm : ∀ Q : Subgroup G, P < Q → Q ≤ H ⊓ N(P) → IsPGroup 2 Q → x.val ∉ C(Q)) :
    ∃ n ∈ H ⊓ N(P), MulAut.conj n y.val = x.val := by
  let P' := P.subgroupOf H
  have hp' : IsPGroup 2 P' := hp.comap_subtype
  have heq : P'.map H.subtype = P := map_subgroupOf_eq_of_le hle
  have hpc (w : H) (hw : w.val ∈ C(P)) : P' ≤ centralizer ({w} : Set H) := by
    intro p hpP
    apply mem_centralizer_singleton_iff.mpr
    exact Subtype.ext (hw p.val hpP)
  have hmax (Q : Subgroup H) (hPQ : P' < Q) (hQN : Q ≤ normalizer (P' : Set H))
      (hQ : IsPGroup 2 Q) (hQC : Q ≤ centralizer ({x} : Set H)) : False := by
    let T := Q.map H.subtype
    have hlt : P < T := heq ▸ map_subtype_lt_map_subtype.mpr hPQ
    have hN : T ≤ H ⊓ N(P) := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨q.property, ?_⟩
      change q ∈ (N(P)).subgroupOf H
      rw [subgroupOf_normalizer_eq hle]
      exact hQN hq
    apply hm T hlt hN (hQ.map H.subtype)
    rintro _ ⟨q, hq, rfl⟩
    exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp (hQC hq)).eq
  obtain ⟨S, hs⟩ := sylow_centralizer_of_normalizer_maximal hp' (hpc x hx) hmax
  obtain ⟨n, hn, hg⟩ := fusion_of_centralizer_defect hp' (hpc y hy) S hs hxy
  have hn' : n.val ∈ N(P) := (subgroupOf_normalizer_eq hle ▸ hn : n ∈ (N(P)).subgroupOf H)
  exact ⟨n.val, ⟨n.property, hn'⟩, congrArg Subtype.val hg⟩

/-- **Lifting a normalizer-invariant function of exact defect.** Let $P\le H\le G$ with
$G$ finite and $P$ a $2$-group. Suppose $f\in k[G]$ is supported on $C_H(P)$, is invariant
under conjugation by $N_H(P)$, and its projection at every $2$-subgroup $Q$ of $N_H(P)$
strictly containing $P$ is zero. Then some element of the embedded center of $k[H]$ has
Brauer projection $f$ at $P$. It is obtained by extending the nonzero coefficients to
their $H$-conjugacy classes and setting the other classes to zero.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Lemma 13.26 and proof of Theorem 13.27)][dade1971blocknotes]. -/
public theorem exists_defect_lift {H P : Subgroup G} (hP : IsPGroup 2 P) (hle : P ≤ H)
    (f : MonoidAlgebra k G) (hC : InSubgroupCenter (H ⊓ C(P)) f)
    (hN : InSubgroupCenter (H ⊓ N(P)) f)
    (hQ : ∀ Q : Subgroup G, P < Q → Q ≤ H ⊓ N(P) → IsPGroup 2 Q → brauerCut Q f = 0) :
    ∃ a : MonoidAlgebra k G, InSubgroupCenter H a ∧ brauerCut P a = f := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let W := {x : H // x.val ∈ C(P) ∧ f.coeff x.val ≠ 0}
  let ok (c : ConjClasses H) := ∃ w : W, ConjClasses.mk w.val = c
  let b (c : ConjClasses H) := if h : ok c then f.coeff h.choose.val.val else 0
  let F (x : G) := if h : x ∈ H then b (ConjClasses.mk (⟨x, h⟩ : H)) else 0
  let a : MonoidAlgebra k G := ofCoeff (Finsupp.equivFunOnFinite.symm F)
  have ha (x : G) : a.coeff x = F x := rfl
  refine ⟨a, ⟨fun x hx ↦ by simp [ha, F, hx], fun h hh x ↦ ?_⟩, ?_⟩
  · have hiff : MulAut.conj h x ∈ H ↔ x ∈ H := (mem_normalizer_iff.mp (le_normalizer hh) x).symm
    by_cases hx : x ∈ H
    · simp only [ha, F, dite_eq_left hx, dite_eq_left (hiff.mpr hx)]
      apply congrArg b
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      apply IsConj.symm
      exact isConj_iff.mpr ⟨⟨h, hh⟩, Subtype.ext rfl⟩
    · simp only [ha, F, dite_eq_right hx, dite_eq_right (hx ∘ hiff.mp)]
  · ext x
    change (if x ∈ C(P) then F x else 0) = f.coeff x
    by_cases hc : x ∈ C(P)
    swap
    · exact (ite_eq_right hc).trans (hC.1 x (fun h ↦ hc h.2)).symm
    rw [ite_eq_left hc]
    by_cases hx : x ∈ H
    swap
    · simp [F, hx, hC.1 x (fun h ↦ hx h.1)]
    let v : H := ⟨x, hx⟩
    rw [show F x = b (ConjClasses.mk v) by simp [F, hx, v]]
    by_cases h : ok (ConjClasses.mk v)
    · let w := h.choose
      have hw := w.property
      have hvw : IsConj v w.val := (ConjClasses.mk_eq_mk_iff_isConj.mp h.choose_spec).symm
      have hmax (Q : Subgroup G) (hl : P < Q) (hn : Q ≤ H ⊓ N(P)) (hp : IsPGroup 2 Q)
          (hcQ : w.val.val ∈ C(Q)) : False := by
        have hz := congrArg (fun a : MonoidAlgebra k G ↦ a.coeff w.val.val) (hQ Q hl hn hp)
        exact hw.2 (by simpa [brauerCut, Finsupp.filter_apply, hcQ] using hz)
      obtain ⟨n, hn, hn'⟩ := normalized_fusion hP hle hw.1 hc hvw hmax
      rw [show b (ConjClasses.mk v) = f.coeff w.val.val from dite_eq_left h, ← hn']
      exact hN.2 n hn x
    · have hz : f.coeff x = 0 := not_not.mp fun hn ↦ h ⟨⟨v, hc, hn⟩, rfl⟩
      simp [b, h, hz]

end MathlibExt.GroupTheory.GlaubermanZStar
