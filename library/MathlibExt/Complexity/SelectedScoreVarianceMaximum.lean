/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Variance-maximizing selections fill the tails measured from their own selected mean.**
Allocate unit mass among finitely many real scores subject to nonnegative site capacities
of total at least one. An allocation maximizes variance exactly when no site holding mass
is closer to its mean than another site that still has room. Tied distances permit partial
fills. Maximizers exist and all have the same mean. Relative to a maximizer the loss in
variance equals the decrease in the second moment about its mean plus the squared change
in mean, and both terms are nonnegative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13, p. 27, writes variance as a centered second moment.
The capped selection theorem and its exact gap are proved here. -/
theorem selected_score_variance_maximum {I : Type*} [Fintype I]
    (z cap : I → ℝ) (pos : ∀ i, 0 ≤ cap i) (room : 1 ≤ ∑ i, cap i) :
    let fit := fun (p : I → ℝ) => (∀ i,p i∈Icc 0 (cap i)) ∧ ∑ i,p i=1
    let mean := fun (p : I → ℝ) => ∑ i,p i*z i
    let L := fun (p : I → ℝ) c => ∑ i,p i*(z i-c)^2
    let V := fun p => L p (mean p)
    let best := fun p => fit p ∧ ∀ q,fit q → V q≤V p
    (∃ p,best p) ∧ ∀ p,fit p → (best p ↔ ∀ i j,0<p i → p j<cap j →
      (z j-mean p)^2≤(z i-mean p)^2) ∧ ∀ q,fit q →
        V p-V q=L p (mean p)-L q (mean p)+(mean q-mean p)^2 ∧
        (best p → L q (mean p)≤L p (mean p) ∧ (best q → mean q=mean p)) := by
  classical
  intro fit mean L V best
  have shift p (ok : fit p) c : L p c=V p+(mean p-c)^2 := by
    have pt i : p i*(z i-c)^2=
        p i*(z i-mean p)^2+2*(mean p-c)*(p i*z i)+(c^2-(mean p)^2)*p i := by ring
    dsimp only [L]; simp_rw [pt,sum_add_distrib,←mul_sum,ok.2,mul_one]
    change V p+2*(mean p-c)*mean p+_= _; ring
  have necessary p (bp : best p) i j (pi : 0<p i)
      (cj : p j<cap j) : (z j-mean p)^2≤(z i-mean p)^2 := by
    by_contra! gt
    have ne : i≠j := fun e => (e ▸ gt).false
    let g := (z j-mean p)^2-(z i-mean p)^2; let d := (z j-z i)^2
    have pg : 0<g := sub_pos.mpr gt; have pd : 0<2*(1+d) := by dsimp only [d]; positivity
    let e := min (min (p i) (cap j-p j)) (g/(2*(1+d)))
    have pe : 0<e := lt_min (lt_min pi (sub_pos.mpr cj)) (div_pos pg pd)
    have small : e*(2*(1+d))≤g := (le_div_iff₀ pd).mp (min_le_right ..)
    let q := fun k => p k+(if k=j then e else 0)-(if k=i then e else 0)
    have move (f : I → ℝ) : (∑ k,q k*f k)=(∑ k,p k*f k)+e*(f j-f i) := by
      dsimp only [q]; simp_rw [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul]
      simp; ring
    have fq : fit q := by
      refine ⟨?_,?_⟩
      · intro k; by_cases ki : k=i
        · subst k; simp only [q,ite_eq_right ne,ite_true,add_zero]
          exact ⟨sub_nonneg.mpr ((min_le_left ..).trans (min_le_left ..)),
            (sub_le_self _ pe.le).trans (bp.1.1 i).2⟩
        · by_cases kj : k=j
          · subst k; simp only [q,ite_true,ite_eq_right ki,sub_zero]
            exact ⟨add_nonneg (bp.1.1 j).1 pe.le,by
              have b : e≤cap j-p j := (min_le_left ..).trans (min_le_right ..)
              linarith⟩
          · simpa [q,ki,kj] using bp.1.1 k
      · simpa [bp.1.2] using move (fun _ => 1)
    have mq : mean q=mean p+e*(z j-z i) := move z
    have sq := shift q fq (mean p); have lk := move (fun k => (z k-mean p)^2)
    change L q (mean p)=V p+e*g at lk
    have bd := bp.2 q fq; rw [mq] at sq
    have v : e*g≤e*(e*d) := by dsimp only [d]; nlinarith only [sq,lk,bd]
    have bad := le_of_mul_le_mul_left v pe; have nd : 0≤e*d := mul_nonneg pe.le (sq_nonneg _)
    linarith only [bad,small,nd,pe]
  have linear p (fp : fit p)
      (ordered : ∀ i j,0<p i → p j<cap j → (z j-mean p)^2≤(z i-mean p)^2)
      q (fq : fit q) : L q (mean p)≤L p (mean p) := by
    let S := univ.filter (fun i => p i<cap i); let f := fun i => (z i-mean p)^2
    by_cases non : S.Nonempty
    · obtain ⟨j,js,peak⟩ := S.exists_max_image f non
      have pt i : (q i-p i)*(f i-f j)≤0 := by
        rcases le_total (q i) (p i) with le|le
        · by_cases pi : 0<p i
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
              (sub_nonneg.mpr (ordered i j pi (mem_filter.mp js).2))
          · have eq : q i=p i := le_antisymm le ((le_of_not_gt pi).trans (fq.1 i).1)
            rw [eq,sub_self,zero_mul]
        · rcases lt_or_eq_of_le le with lt|eq
          · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le)
              (sub_nonpos.mpr (peak i (mem_filter.mpr ⟨mem_univ _,lt.trans_le (fq.1 i).2⟩)))
          · rw [eq,sub_self,zero_mul]
      have t := sum_nonpos (s := univ) (fun i _ => pt i)
      simp_rw [mul_sub,sub_mul,sum_sub_distrib,←sum_mul,fp.2,fq.2] at t
      change (∑ i,q i*f i)≤∑ i,p i*f i; linarith only [t]
    · apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (fq.1 i).2.trans (le_of_not_gt (fun h => non ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  constructor
  · let K := (Icc (0 : I → ℝ) cap) ∩ {p : I → ℝ | (∑ i,p i)=1}
    have eq p : p∈K ↔ fit p := by
      change ((0≤p ∧ p≤cap) ∧ (∑ i,p i)=1) ↔ (∀ i,p i∈Icc 0 (cap i)) ∧ (∑ i,p i)=1
      exact and_congr_left' ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
    have comp : IsCompact K := isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    have total : 0<∑ i,cap i := zero_lt_one.trans_le room
    have valid : fit (fun i => cap i/(∑ j,cap j)) :=
      ⟨fun i => ⟨div_nonneg (pos i) total.le,div_le_self (pos i) room⟩,
        by rw [←sum_div,div_self total.ne']⟩
    have cont : Continuous V := by dsimp only [V,L,mean]; fun_prop
    obtain ⟨p,hp,maxi⟩ := comp.exists_isMaxOn ⟨_,(eq _).mpr valid⟩ cont.continuousOn
    exact ⟨p,(eq _).mp hp,fun q h => maxi ((eq q).mpr h)⟩
  · intro p hp; refine ⟨⟨necessary p,?_⟩,?_⟩
    · intro order; refine ⟨hp,fun q h => ?_⟩
      have le := linear p hp order q h; have e := shift q h (mean p)
      change _≤V p at le; linarith only [le,e,sq_nonneg (mean q-mean p)]
    · intro q hq; have e := shift q hq (mean p)
      change V p-V q=V p-L q (mean p)+_ ∧ _; refine ⟨by linarith only [e],?_⟩
      intro bp; have le := linear p hp (necessary p bp) q hq
      refine ⟨le,?_⟩; intro bq; have v := bq.2 p hp
      change _≤V p at le; nlinarith only [v,le,e,sq_nonneg (mean q-mean p)]

end MathlibExt.Probability
