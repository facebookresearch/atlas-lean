/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow

/-!
# Fusion at a class with prescribed defect group

For a $p$-subgroup $P$, conjugate elements centralized by $P$ are conjugate under its
normalizer if $P$ is Sylow in the centralizer of one of them. When the Sylow condition
fails, the normalizer condition of a finite $p$-group detects the failure inside $N_G(P)$.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private theorem larger_in_normalizer {P S : Subgroup G} (h : P < S) (hS : IsPGroup p S) :
    P < S ⊓ normalizer (P : Set G) := by
  have hnil := hS.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent (P.subgroupOf S)
    (lt_top_iff_ne_top.mpr fun eq ↦ h.not_ge (subgroupOf_eq_top.mp eq))
  rw [← subgroupOf_normalizer_eq h.le] at hlt
  refine lt_of_le_of_ne (le_inf h.le le_normalizer) fun he ↦ hlt.not_ge ?_
  intro x hx
  exact he.ge ⟨x.property, hx⟩

/-- **Detecting a centralizer defect inside a normalizer.** Let $P$ be a $p$-subgroup of a
finite group $G$ for a prime $p$, and let $x$ commute with $P$. If no larger $p$-subgroup
containing $P$ both normalizes $P$ and centralizes $x$, then $P$ is the image of a Sylow
$p$-subgroup of $C_G(x)$ under its inclusion in $G$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Lemma 13.26)][dade1971blocknotes]. -/
public theorem sylow_centralizer_of_normalizer_maximal {P : Subgroup G} (hP : IsPGroup p P)
    {x : G} (hx : P ≤ centralizer ({x} : Set G))
    (hm : ∀ Q : Subgroup G, P < Q → Q ≤ normalizer (P : Set G) → IsPGroup p Q →
      ¬ Q ≤ centralizer ({x} : Set G)) :
    ∃ S : Sylow p (centralizer ({x} : Set G)), S.toSubgroup.map (centralizer _).subtype = P := by
  let C := centralizer ({x} : Set G)
  obtain ⟨S, hs⟩ := (hP.comap_subtype (K := C)).exists_le_sylow
  let T := S.toSubgroup.map C.subtype
  have hPT : P ≤ T := by
    intro g hg
    exact ⟨⟨g, hx hg⟩, hs (show (⟨g, hx hg⟩ : C) ∈ P.subgroupOf C from hg), rfl⟩
  refine ⟨S, (eq_of_le_of_not_lt hPT (fun h ↦ ?_)).symm⟩
  have hpT := S.isPGroup.map C.subtype
  let Q := T ⊓ normalizer (P : Set G)
  exact hm Q (larger_in_normalizer h hpT) inf_le_right (hpT.to_le inf_le_left)
    (inf_le_left.trans (map_subtype_le _))

/-- **Fusion of a class of defect $P$.** Let $P$ be a $p$-subgroup of a finite group $G$,
let $x,y$ commute with $P$, and suppose $P$ is the image in $G$ of a Sylow $p$-subgroup of
$C_G(x)$. If $x$ and $y$ are conjugate in $G$, then an element of $N_G(P)$ conjugates $y$
to $x$. In particular the intersection of the class of $x$ with $C_G(P)$ is a single
$N_G(P)$-class.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Lemma 13.26)][dade1971blocknotes]. -/
public theorem fusion_of_centralizer_defect {P : Subgroup G} (hP : IsPGroup p P) {x y : G}
    (hy : P ≤ centralizer ({y} : Set G))
    (Q : Sylow p (centralizer ({x} : Set G))) (hQ : Q.toSubgroup.map (centralizer _).subtype = P)
    (hxy : IsConj y x) : ∃ n ∈ normalizer (P : Set G), MulAut.conj n y = x := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hxy
  change MulAut.conj g y = x at hg
  let C := centralizer ({x} : Set G)
  let L := P.map (MulAut.conj g).toMonoidHom
  have hLC : L ≤ C := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    rw [← hg]
    exact (mem_centralizer_singleton_iff.mp (hy ha)).map (MulAut.conj g).toMonoidHom
  obtain ⟨S, hS⟩ := ((hP.map (MulAut.conj g).toMonoidHom).comap_subtype (K := C)).exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C S Q
  let n := c.val * g
  refine ⟨n, mem_normalizer_iff_map_conj_eq.mpr (eq_of_le_of_card_ge ?_ ?_), ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have hm : MulAut.conj g a ∈ L := ⟨a, ha, rfl⟩
    let w : C := ⟨_, hLC hm⟩
    have hw : w ∈ S := hS hm
    have hcw : MulAut.conj c w ∈ Q := hc ▸ (S.equivSMul c ⟨w, hw⟩).property
    rw [← hQ]
    refine ⟨MulAut.conj c w, hcw, ?_⟩
    change MulAut.conj c.val (MulAut.conj g a) = MulAut.conj (c.val * g) a
    rw [map_mul, MulAut.mul_apply]
  · rw [card_map_of_injective (MulAut.conj n).injective]
  · change MulAut.conj (c.val * g) y = x
    rw [map_mul, MulAut.mul_apply, hg, MulAut.conj_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_singleton_iff.mp c.property).eq

end MathlibExt.GroupTheory.GlaubermanZStar
