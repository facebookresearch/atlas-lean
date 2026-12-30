/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.UnmatchedCover
public import MathlibExt.Combinatorics.UniversalCycles.TwinLift
import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Combining paired bulks, mirrored ordinary words and directional repairs
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem cone_union {I V : Type*} [Fintype I] [DecidableEq V] (x : I ↪ V)
    (H K : I → Finset (Finset V)) : ownedCones x Finset.univ (fun i ↦ H i ∪ K i) =
      ownedCones x Finset.univ H ∪ ownedCones x Finset.univ K := by
  ext e; simp only [ownedCones,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.image_union,
    Finset.mem_union,exists_or]

private theorem cone_apart {I V : Type*} [Fintype I] [DecidableEq V] (x : I ↪ V) (U : Finset V)
    (H K : I → Finset (Finset V)) (out : ∀ i, x i ∉ U) (inside : ∀ i, ∀ e ∈ H i ∪ K i, e ⊆ U)
    (sep : ∀ i, Disjoint (H i) (K i)) : Disjoint (ownedCones x Finset.univ H)
      (ownedCones x Finset.univ K) := by
  apply Finset.disjoint_left.mpr; intro e he ke
  obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit
  have kk := (mem_owned_link (P := Finset.univ) (K := K) (out i)
    (fun j _ s hs ↦ inside j s (Finset.mem_union_right _ hs))).mp (mem_vertexLink.mpr
      ⟨fun h ↦ out i (inside i f (Finset.mem_union_left _ hf) h),ke⟩)
  exact Finset.disjoint_left.mp (sep i) hf kk.2

private theorem copied_cost {I W : Type*} [Fintype I] [DecidableEq W] (r : ℕ)
    (C : I × Bool → Finset (Fin (r + (r + 1) - 1) ↪ W))
    (R : I → Finset (Fin (r + (r + 1) - 1) ↪ W)) (s : Finset W) :
    (markedWords r (fun j : I × Bool ↦ C j ∪ R j.1) s).card ≤
      (∑ i, ∑ z, ((C (i,z)).filter fun w : Fin (r + (r + 1) - 1) ↪ W ↦
        s ⊆ Finset.univ.image w).card) +
        2*(markedWords r R s).card := by
  classical
  let hit (w : Fin (r + (r + 1) - 1) ↪ W) := s ∈ pathCopy r (r+1) (oppositeWord r w)
  have inc (w) (hw : hit w) : s ⊆ Finset.univ.image w := by
    intro y hy; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((path_window_support _ hw).1 hy)
    rw [oppositeWord_apply]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [markedWords,Finset.card_sigma]; change (∑ j : I × Bool, ((C j ∪ R j.1).filter hit).card) ≤ _
  calc
    _ ≤ ∑ j : I × Bool, (((C j).filter fun w : Fin (r + (r + 1) - 1) ↪ W ↦
        s ⊆ Finset.univ.image w).card +
          ((R j.1).filter hit).card) := Finset.sum_le_sum fun j _ ↦ by
      rw [Finset.filter_union]; apply (Finset.card_union_le ..).trans (Nat.add_le_add_right _ _)
      exact Finset.card_le_card (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        inc w (Finset.mem_filter.mp hw).2⟩)
    _ = _ := by
      rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,markedWords,
        Finset.card_sigma,Finset.mul_sum]; simp only [Finset.sum_const,Finset.card_univ,
        Fintype.card_bool,Nat.nsmul_eq_mul]; rfl

/-- **Closing all prepared pairs in the same inner reserve.** Fix $r\ge2$ and a
positive pool factor $a$. The common sheets on $U$ are divisible by $r+1$ and their
missing cones at representative tags have a fixed density tolerance. At most $a|U|$
pairs have distinct exterior centers. Their actual links $H$ differ from these common
sheets only by the supplied legitimate disjoint directional repair paths. At each
later precision $t>0$ require sufficiently small joint full-word incidence of those
repairs. If the inner reserve misses at most $n/(4a(r+1))$ extensions per face and
$Y\subseteq U$ has size at least $n/a$, disjoint physical double cycles cover both full
links at every pair. Their inner edges lie in that reserve, meet $Y$ and spend at most
$n/t$ through each $r$-face. The paired bulk costs no inner edges.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link lifts; exact closure
of prepared pairs)][glockJoosKuhnOsthus2020]. -/
public theorem close_prepared_pairs (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ v : ℕ, 0 < v ∧ ∀ t > 0, ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I] [DecidableEq I]
      (U Y : Finset (Fin n)) (x : I × Bool ↪ Fin n) (H : I × Bool → Finset (Finset (Fin n)))
      (K : I → Finset (Finset (Fin n))) (C : I × Bool → Finset (Fin (r + (r + 1) - 1) ↪ Fin n))
      (G : Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card → Fintype.card I ≤ a * U.card →
      (∀ j, x j ∉ U) → (∀ j, H j ⊆ U.powersetCard r) → (∀ i, K i ⊆ U.powersetCard r ∧
        r + 1 ∣ (K i).card) → (∀ j, (↑(C j) : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint
          (pathCopy r (r + 1)) ∧ (C j).biUnion (pathCopy r (r+1)) ⊆ H j ∧
          H j \ (C j).biUnion (pathCopy r (r+1)) = K j.1) → (∀ s : Finset (Fin n), s.card = r →
        ((ownedCones (fun i ↦ x (i,false)) Finset.univ (fun i ↦ U.powersetCard r \ K i)).filter
          (s ⊆ ·)).card ≤ n/v) → (∀ s : Finset (Fin n), s.card = r →
        (∑ i, ∑ z, ((C (i,z)).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
          s ⊆ Finset.univ.image w).card) ≤ n/p) →
      G ⊆ U.powersetCard (r+1) → (∀ s : Finset (Fin n), s.card = r →
        ((U.powersetCard (r+1) \ G).filter (s ⊆ ·)).card ≤ n/(4*a*(r+1))) →
      ∃ E ⊆ G, (∀ e ∈ E, (e ∩ Y).Nonempty) ∧
        HasCyclePartition (r+1) (ownedCones x Finset.univ H ∪ E) ∧
        ∀ s : Finset (Fin n), s.card = r → (E.filter (s ⊆ ·)).card ≤ n/t := by
  classical
  obtain ⟨v,vp,mix⟩ := fixed_density_mixed_links r a a hr ha
  refine ⟨v,vp,fun t ht ↦ ?_⟩
  obtain ⟨g,N,gp,lift⟩ := realize_owned_words r a t (by omega) ha ht
  obtain ⟨M,get⟩ := mix (4*g) (by omega)
  refine ⟨2*g,max M N,by omega,?_⟩
  intro n big I fi di U Y x H K C G yu shell pop out hs ks repair holes small gsub gmiss
  let tag : I ↪ Fin n := ⟨fun i ↦ x (i,false),fun _ _ h ↦ congrArg Prod.fst (x.injective h)⟩
  obtain ⟨B,R,exactK,budget⟩ := get n ((le_max_left ..).trans big) I U tag K
    (shell.trans (Nat.mul_le_mul_left a (Finset.card_le_card yu))) pop (fun i ↦ out _) ks holes
  let F := pathCopy (V := Fin n) r (r+1)
  let A (j : I × Bool) := (C j).biUnion F
  let T (j : I × Bool) := C j ∪ R j.1
  let J (j : I × Bool) := (T j).biUnion F
  have bk (i) : B i ⊆ K i := (exactK i).2.2.2 ▸ Finset.subset_union_left
  have rk (i) : (R i).biUnion F ⊆ K i := (exactK i).2.2.2 ▸ Finset.subset_union_right
  have dis (j : I × Bool) : Disjoint (A j) (K j.1) := (repair j).2.2 ▸ Finset.sdiff_disjoint.symm
  have split (j : I × Bool) : B j.1 ∪ J j = H j := by
    have rr := (exactK j.1).2.2.2; change B j.1 ∪ (R j.1).biUnion F = K j.1 at rr
    have orig : A j ⊆ H j := (repair j).2.1
    have kk : H j \ A j = K j.1 := (repair j).2.2
    change B j.1 ∪ (C j ∪ R j.1).biUnion F = H j; rw [Finset.union_biUnion]
    ext e; have old : e ∈ A j → e ∈ H j := fun h ↦ orig h
    have kt := Finset.ext_iff.mp kk e; have rs := Finset.ext_iff.mp rr e
    change _ ∈ B j.1 ∪ (A j ∪ (R j.1).biUnion F) ↔ _
    simp only [Finset.mem_sdiff,Finset.mem_union] at kt rs ⊢; tauto
  have jsub (j) : J j ⊆ H j := (split j) ▸ Finset.subset_union_right
  have wordSep (j : I × Bool) : (↑(T j) : Set _).PairwiseDisjoint F := by
    have cross := (dis j).mono_right (rk j.1)
    intro p hp q hq ne; rcases Finset.mem_union.mp hp with a | b
    · rcases Finset.mem_union.mp hq with h | h
      · exact (repair j).1 a h ne
      · exact cross.mono (Finset.subset_biUnion_of_mem F a) (Finset.subset_biUnion_of_mem F h)
    · rcases Finset.mem_union.mp hq with h | h
      · exact cross.symm.mono (Finset.subset_biUnion_of_mem F b) (Finset.subset_biUnion_of_mem F h)
      · exact (exactK j.1).2.1 b h ne
  have costs (s : Finset (Fin n)) (sr : s.card = r) : (markedWords r T s).card ≤ n/g := by
    apply (copied_cost r C R s).trans ((Nat.add_le_add (small s sr) (Nat.mul_le_mul_left _
      (budget s sr))).trans ?_)
    apply (Nat.le_div_iff_mul_le gp).mpr
    have one := Nat.mul_div_le n (2*g); have two := Nat.mul_div_le n (4*g)
    have eq : 2*((n/(2*g)+2*(n/(4*g)))*g) = (2*g)*(n/(2*g))+(4*g)*(n/(4*g)) := by ring
    omega
  obtain ⟨E,sub,safe,parts,cost⟩ := lift n ((le_max_right ..).trans big) (I × Bool) U Y x J T G yu
    shell out (fun j ↦ ⟨(jsub j).trans (hs j),wordSep j,rfl⟩) gsub gmiss costs
  let B' := ownedCones x Finset.univ (fun j : I × Bool ↦ B j.1)
  have eqB : B' = Finset.univ.biUnion fun i ↦ (B i).image (insert (x (i,false))) ∪
      (B i).image (insert (x (i,true))) := by
    ext e; simp only [B',ownedCones,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_union,Prod.exists]; constructor
    · rintro ⟨i,z,h⟩; cases z <;> exact ⟨i,by tauto⟩
    · rintro ⟨i,h|h⟩; exacts [⟨i,false,h⟩,⟨i,true,h⟩]
  obtain ⟨bp,_,noInner⟩ := disjoint_exterior_pairs_lift (by omega : 0 < r) U x out B
    (fun i ↦ (bk i).trans (ks i).1) (fun i ↦ (exactK i).1)
  rw [← eqB] at bp noInner
  have sep : Disjoint B' (ownedCones x Finset.univ J) := cone_apart x U _ _ out (fun j e he ↦
    (Finset.mem_powersetCard.mp (hs j (split j ▸ he))).1) (fun j ↦ by
      dsimp only [J,T]; rw [Finset.union_biUnion]; exact Finset.disjoint_union_right.mpr
        ⟨(dis j).symm.mono_left (bk j.1),(exactK j.1).2.2.1⟩)
  have eq : B' ∪ (ownedCones x Finset.univ J ∪ E) = ownedCones x Finset.univ H ∪ E := by
    rw [← Finset.union_assoc,← cone_union]; exact congrArg (· ∪ E) (congrArg
      (ownedCones x Finset.univ) (funext split))
  exact ⟨E,sub,safe,eq ▸ cycle_partition_pair bp parts (Finset.disjoint_union_right.mpr
    ⟨sep,noInner.mono_right (sub.trans gsub)⟩),cost⟩

end MathlibExt.Combinatorics.UniversalCycles
