/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LedgerLoads
public import MathlibExt.Combinatorics.UniversalCycles.LinkMultiplicity
import MathlibExt.Combinatorics.UniversalCycles.OppositeCenters
import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import Mathlib.Tactic.Ring

/-!
# Physical realization of the assembled per-tag ordinary words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem room {n a r m : ℕ} (ha : 0 < a) (shell : n ≤ a * m) (big : 8 * a * r ≤ n) :
    n/(4*a) ≤ m - 2*r - (r+1)*(n/(4*a*(r+1))) := by
  have bound : n/(4*a) + 2*r + (r+1)*(n/(4*a*(r+1))) ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := 4*a) _ (by omega)
    have one := Nat.mul_div_le n (4*a)
    have three := Nat.mul_div_le n (4*a*(r+1))
    calc
      _ = (4*a)*(n/(4*a)) + 8*a*r + (4*a*(r+1))*(n/(4*a*(r+1))) := by ring
      _ ≤ 4*n := by omega
      _ ≤ _ := (Nat.mul_le_mul_left 4 shell).trans_eq (Nat.mul_assoc ..).symm
  omega

/-- **Realization of owned ordinary words in a dense inner reserve.** Fix positive
$r,a,t$. With sufficiently small opposite multiplicity per $r$-face, disjoint forward
partitions on each exterior tag lift simultaneously on large alphabets. The prescribed
pool $Y\subseteq U$ has size at least $n/a$, and at most $n/(4a(r+1))$ extensions per
$r$-set are absent inside $U$. The expenditure belongs to that very reserve, meets
$Y$ on each edge, and has maximum $r$-degree at most $n/t$. No eligible-center or
physical disjointness hypothesis is left to check across distinct exterior tags.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link lifts; physical
realization of owned partitions)][glockJoosKuhnOsthus2020]. -/
public theorem realize_owned_words (r a t : ℕ) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) :
    ∃ g N : ℕ, 0 < g ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I] (U Y : Finset (Fin n)) (x : I ↪ Fin n)
      (K : I → Finset (Finset (Fin n))) (R : I → Finset (Fin (r + (r + 1) - 1) ↪ Fin n))
      (G : Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card → (∀ i, x i ∉ U) →
      (∀ i, K i ⊆ U.powersetCard r ∧
        (↑(R i) : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint
        (pathCopy r (r+1)) ∧ (R i).biUnion (pathCopy r (r+1)) = K i) → G ⊆ U.powersetCard (r+1) →
      (∀ s : Finset (Fin n), s.card = r → ((U.powersetCard (r+1) \ G).filter (s ⊆ ·)).card ≤
        n/(4*a*(r+1))) → (∀ s : Finset (Fin n), s.card = r → (markedWords r R s).card ≤ n/g) →
      ∃ E ⊆ G, (∀ e ∈ E, (e ∩ Y).Nonempty) ∧
        HasCyclePartition (r + 1) (ownedCones x Finset.univ K ∪ E) ∧
        ∀ s : Finset (Fin n), s.card = r → (E.filter (s ⊆ ·)).card ≤ n/t := by
  classical
  obtain ⟨g,N,gp,lift⟩ := lift_unpaired_by_multiplicity r (4*a) t hr (by omega) ht
  refine ⟨g,max N (8*a*r),gp,?_⟩
  intro n big I fi U Y x K R G yu size out rows sub holes small
  let J := (i : I) × ↥(R i)
  let word (j : J) := j.2.val
  let F (j : J) := pathCopy r (r+1) (word j)
  let tag (j : J) := x j.1
  let A (j : J) := (F j).image (insert (tag j))
  have inside (j : J) (f) (hf : f ∈ F j) : f ∈ K j.1 :=
    (rows j.1).2.2 ▸ Finset.mem_biUnion.mpr ⟨j.2.val,j.2.property,hf⟩
  have pin (j : J) (v) : word j v ∈ U := by
    obtain ⟨s,hs,letter⟩ := link_path_vertex_in_face hr (word j) v
    exact (Finset.mem_powersetCard.mp ((rows j.1).1 (inside j s hs))).1 letter
  have sep (i j : J) (ne : i ≠ j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr; intro e hi hj
    obtain ⟨s,si,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨f,fj,eq⟩ := Finset.mem_image.mp hj
    have su := (Finset.mem_powersetCard.mp ((rows i.1).1 (inside i s si))).1
    have fu := (Finset.mem_powersetCard.mp ((rows j.1).1 (inside j f fj))).1
    have same := (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self (tag j) f)).resolve_right
      (fun h ↦ out _ (su h))
    obtain ⟨i,p⟩ := i; obtain ⟨j,q⟩ := j
    have ji : j = i := x.injective same
    subst j
    have erase := congrArg (fun z : Finset (Fin n) ↦ z.erase (x i)) eq
    change (insert (x i) f).erase (x i) = (insert (x i) s).erase (x i) at erase
    rw [Finset.erase_insert (fun h ↦ out i (fu h)),
      Finset.erase_insert (fun h ↦ out i (su h))] at erase
    exact Finset.disjoint_left.mp ((rows i).2.1 p.property q.property (fun h ↦ ne
      (congrArg (Sigma.mk i) (Subtype.ext h)))) si (erase ▸ fj)
  have all : Finset.univ.biUnion A = ownedCones x Finset.univ K := by
    ext e; constructor
    · intro h; obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_univ _,Finset.mem_image_of_mem _ (inside j s hs)⟩
    · intro h; obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp h
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hit
      obtain ⟨w,wi,sw⟩ := Finset.mem_biUnion.mp ((rows i).2.2.symm ▸ hs)
      exact Finset.mem_biUnion.mpr ⟨⟨i,⟨w,wi⟩⟩,Finset.mem_univ _,Finset.mem_image_of_mem _ sw⟩
  have pool : U \ (U \ Y) = Y := by ext v; have h : v ∈ Y → v ∈ U := fun hv ↦ yu hv
                                    simp only [Finset.mem_sdiff]; tauto
  obtain ⟨y,f,yp,_,_,legal,part,cost⟩ := lift n ((le_max_left ..).trans big) J U (U \ Y) G word
    (fun j ↦ oppositeWord r (word j)) tag (fun e he ↦ (Finset.mem_powersetCard.mp (sub he)).1)
    pin (fun j ↦ out _) (fun j ↦ oppositeWord_apply r (word j)) sep (fun s hs ↦
      (marked_words_card r R s).symm.le.trans (small s hs)) (fun j ↦ by
        rw [pool]
        have support (l) : oppositeWord r (word j) l ∈ Finset.univ.image (word j) := by
          rw [oppositeWord_apply]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have ok := opposite_centers_from_inner_defect hr U Y yu G (word j)
          (oppositeWord r (word j)) (pin j) support
          (fun e he ↦ holes e (path_window_support _ he).2)
        apply ((room ha size ((le_max_right ..).trans big)).trans ok).trans (Finset.card_le_card ?_)
        intro z hz; simpa only [Finset.mem_filter] using hz)
  change HasCyclePartition (r+1) (Finset.univ.biUnion A ∪ _) at part
  rw [all] at part; refine ⟨_,legal,fun e he ↦ ?_,part,cost⟩
  obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp he; obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hit
  exact ⟨y j,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,pool ▸ yp j⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
