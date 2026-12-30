/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ClosePairs
public import MathlibExt.Combinatorics.UniversalCycles.CloseParity
import MathlibExt.Combinatorics.UniversalCycles.TwinBulk
import MathlibExt.Combinatorics.UniversalCycles.Iteration
import Mathlib.Tactic.Ring

/-!
# A complete physical cover-down on the full alphabet
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem combine {V : Type*} [DecidableEq V] {k : ℕ}
    {G P H Z E T J A : Finset (Finset V)} (pg : P ⊆ G) (h : H = G \ P) (zh : Z ⊆ H)
    (ei : E ⊆ A ∩ H) (th : T ⊆ H) (ji : J ⊆ (A ∩ H) \ E) (za : Disjoint Z (T ∪ A))
    (ta : Disjoint T A) (cov : H ⊆ A ∪ (T ∪ Z)) (p : HasCyclePartition k P)
    (left : HasCyclePartition k (Z ∪ E)) (right : HasCyclePartition k (T ∪ J)) :
    let Q := P ∪ ((Z ∪ E) ∪ (T ∪ J))
    Q ⊆ G ∧ HasCyclePartition k Q ∧ G \ Q ⊆ A ∧ A ∩ Q ⊆ (A ∩ P) ∪ E ∪ J := by
  intro Q
  have eh := ei.trans Finset.inter_subset_right
  have ja := ji.trans (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have jh := ji.trans (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have both := Finset.union_subset (Finset.union_subset zh eh) (Finset.union_subset th jh)
  have dis : Disjoint (Z ∪ E) (T ∪ J) := Finset.disjoint_union_left.mpr
    ⟨za.mono_right (Finset.union_subset_union Finset.Subset.rfl ja),Finset.disjoint_union_right.mpr
      ⟨ta.symm.mono_left (ei.trans Finset.inter_subset_left),
        Finset.sdiff_disjoint.symm.mono_right ji⟩⟩
  subst H
  refine ⟨Finset.union_subset pg (both.trans Finset.sdiff_subset),cycle_partition_pair p
    (cycle_partition_pair left right dis) (Finset.sdiff_disjoint.symm.mono_right both),?_,?_⟩
  · intro e he; obtain ⟨eg,no⟩ := Finset.mem_sdiff.mp he
    have ep : e ∉ P := fun h ↦ no (Finset.mem_union_left _ h)
    exact (Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨eg,ep⟩))).resolve_right (fun x ↦ by
      apply no; simp only [Q,Finset.mem_union] at x ⊢; tauto)
  · intro e he; obtain ⟨ea,used⟩ := Finset.mem_inter.mp he
    have nz : e ∉ Z := fun z ↦ Finset.disjoint_left.mp za z (Finset.mem_union_right _ ea)
    have nt : e ∉ T := fun t ↦ Finset.disjoint_left.mp ta t ea
    simp only [Q,Finset.mem_union,Finset.mem_inter] at used ⊢; tauto

private theorem charge {V : Type*} [DecidableEq V] {A B C E : Finset (Finset V)}
    (inc : E ⊆ A ∪ B ∪ C) (s : Finset V) : (E.filter (s ⊆ ·)).card ≤
      (A.filter (s ⊆ ·)).card + (B.filter (s ⊆ ·)).card + (C.filter (s ⊆ ·)).card := by
  have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
  rw [Finset.filter_union,Finset.filter_union] at le
  exact le.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))

/-- **Physical cover-down at fixed input density.** Fix $r\ge2$ and $a>0$. Choose a
missing-degree denominator $d>0$ before any expenditure denominator $t>0$. On large
alphabets suppose $(r+1)$ divides each vertex degree, $2(r+1)$ divides the edge count,
and at most $n/d$ extensions are absent per $r$-face. Disjoint tight double cycles
then cover every edge not contained in $U$. Every
spent inner edge meets the prescribed $Y\subseteq U$; their maximum $r$-degree is at
most $n/t$. Both $Y$ and the exterior have size at least $n/a$. There is no parity
condition on the exterior population.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; protected
cover-down assembled here)][glockJoosKuhnOsthus2020]. -/
public theorem physical_cover_down (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (U Y : Finset (Fin n))
      (G : Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card → n ≤ a * (Finset.univ \ U).card →
      G ⊆ Finset.univ.powersetCard (r + 1) → 2 * (r + 1) ∣ G.card →
      (∀ v, r + 1 ∣ (G.filter (v ∈ ·)).card) → (∀ s : Finset (Fin n), s.card = r →
        ((Finset.univ.powersetCard (r + 1) \ G).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ Q ⊆ G, HasCyclePartition (r + 1) Q ∧ G \ Q ⊆ U.powersetCard (r + 1) ∧
        (∀ e ∈ U.powersetCard (r + 1) ∩ Q, (e ∩ Y).Nonempty) ∧ ∀ s : Finset (Fin n), s.card = r →
          ((U.powersetCard (r + 1) ∩ Q).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨v,vp,pair⟩ := close_prepared_pairs r a hr ha
  obtain ⟨w,wp,odd⟩ := close_parity_remainder r a hr ha
  let h := 4*a*(r+1)
  have hp : 0 < h := by dsimp [h]; positivity
  let b := max (2*h) (max v w)
  obtain ⟨d,dp,prep⟩ := fixed_density_entry r a b hr ha (by dsimp [b]; omega)
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  let q := max (3*t) (2*h)
  have tq : 3*t ≤ q := le_max_left ..
  have hq : 2*h ≤ q := le_max_right ..
  obtain ⟨p,M,pp,close⟩ := pair q (by omega)
  obtain ⟨N,parity⟩ := odd q (by omega)
  obtain ⟨L,enter⟩ := prep (max p q) (by omega)
  refine ⟨max L (max M N),?_⟩
  intro n big U Y G yu room outer gs size deg holes
  let X := Finset.univ \ U
  let I := Fin (X.card/2)
  obtain ⟨x,on,rem⟩ := pair_exterior_vertices X
  have outside (j) : x j ∉ U := (Finset.mem_sdiff.mp (on (Finset.mem_image_of_mem x
    (Finset.mem_univ j)))).2
  obtain ⟨P,pg,pc,low,live,safe,sp,K,C,ks,repair,bounds⟩ := enter n (by omega) I U Y G x yu
    room outer outside gs size deg holes
  let H := G \ P
  let A := U.powersetCard (r+1)
  let S := lowerLayers Finset.univ U (r+1) 1
  let T := ownedCones x Finset.univ (fun j ↦ vertexLink H (x j))
  have dv := (divisibility_after_cycle_packing (by omega : 2 ≤ r+1) G P pg pc size deg).2
  have miss (s : Finset (Fin n)) (hs : s.card = r) :
      ((S \ H).filter (s ⊆ ·)).card ≤ n/b := live s hs
  have hb : 2*h ≤ b := le_max_left ..
  have vb : v ≤ b := (le_max_left ..).trans (le_max_right ..)
  have wb : w ≤ b := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨Z,zh,E,ei,zc,za,cov,es,ec⟩ := parity n (by omega) (I × Bool) x U Y H yu room outside
    (by change (X \ Finset.univ.image x).card ≤ 1; rw [rem]; omega) dv low (fun s hs ↦
      (miss s hs).trans (Nat.div_le_div_left wb wp))
  have core : A ⊆ S := fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp he).2⟩,by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powersetCard.mp he).1]; simp⟩
  have loss : A \ ((A ∩ H) \ E) ⊆ (S \ H) ∪ E := by
    intro e he; obtain ⟨ea,no⟩ := Finset.mem_sdiff.mp he; by_cases got : e ∈ E
    · exact Finset.mem_union_right _ got
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨core ea,fun eh ↦ no
        (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ea,eh⟩,got⟩)⟩)
  have room' (s : Finset (Fin n)) (hs : s.card = r) :
      ((A \ ((A ∩ H) \ E)).filter (s ⊆ ·)).card ≤ n/h := by
    have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) loss)
    rw [Finset.filter_union] at le; apply (le.trans (Finset.card_union_le ..)).trans
    exact (Nat.add_le_add ((miss s hs).trans (Nat.div_le_div_left hb (by omega)))
      ((ec s hs).trans (Nat.div_le_div_left hq (by omega)))).trans (split_face_budget hp le_rfl)
  have pop : Fintype.card I ≤ a * U.card := by
    have xn : X.card ≤ n := by simpa using Finset.card_le_univ X
    change Fintype.card (Fin (X.card/2)) ≤ _; rw [Fintype.card_fin]
    exact (Nat.div_le_self ..).trans (xn.trans (room.trans (Nat.mul_le_mul_left _
      (Finset.card_le_card yu))))
  obtain ⟨J,ji,js,jc,jcost⟩ := close n (by omega) I U Y x (fun j ↦ vertexLink H (x j)) K
    (fun j ↦ C j.1 j.2) ((A ∩ H) \ E) yu room pop outside (fun j ↦
      (low_link_facts (by omega : 0 < r) U (x j) (outside j) H low miss).1) ks
    (fun j ↦ ⟨(repair j.1 j.2).1,(repair j.1 j.2).2.1,(repair j.1 j.2).2.2.1⟩)
    (fun s hs ↦ ((bounds s hs).1).trans (Nat.div_le_div_left vb vp)) (fun s hs ↦
      ((bounds s hs).2).trans (Nat.div_le_div_left (le_max_left ..) pp))
    (Finset.sdiff_subset.trans Finset.inter_subset_left) room'
  have th : T ⊆ H := fun _ he ↦ (owned_live_cones.mp he).1
  have ta : Disjoint T A := Finset.disjoint_left.mpr (fun e he ea ↦ by
    obtain ⟨_,i,hit⟩ := owned_live_cones.mp he
    exact outside i ((Finset.mem_powersetCard.mp ea).1 hit))
  obtain ⟨qg,qc,left,inc⟩ := combine pg (show H = G \ P from rfl) zh ei th ji za ta cov pc zc jc
  refine ⟨_,qg,qc,left,fun e he ↦ ?_,fun s hs ↦ ?_⟩
  · rcases Finset.mem_union.mp (inc he) with prev | hj
    · exact (Finset.mem_union.mp prev).elim (safe e) (es e)
    · exact js e hj
  · apply (charge inc s).trans
    have cap := Nat.add_le_add (Nat.add_le_add ((sp s hs).trans (Nat.div_le_div_left
      (le_max_right ..) (by omega : 0 < q))) (ec s hs)) (jcost s hs)
    apply cap.trans ((Nat.le_div_iff_mul_le ht).mpr ?_)
    calc
      _ = (3*t)*(n/q) := by ring
      _ ≤ q*(n/q) := Nat.mul_le_mul_right _ tq
      _ ≤ _ := Nat.mul_div_le ..

end MathlibExt.Combinatorics.UniversalCycles
