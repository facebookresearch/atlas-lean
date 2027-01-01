/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators Topology

/-- **Optimal log evidence against a nonempty finite family of null laws.**
All null laws and the alternative have positive masses on the same finite space. A positive
score is valid if its expectation under each null is at most one. The unique maximizer of
alternative expected log score is the likelihood ratio against a null mixture minimizing
relative entropy from the alternative. Every positively weighted null in that mixture has
unit expected score. Against any other valid score the growth gap equals a relative entropy
plus the negative log of the score's normalizer under the minimizing mixture.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49 and Exercise 10.22(c), p. 320, relate finite entropy to
relative entropy. The composite-null log-optimal evidence score and sharp growth identity are
proved here. -/
theorem composite_null_log_evidence {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] (p : J → I → ℝ) (q : I → ℝ) (pp : ∀ j i, 0 < p j i)
    (pq : ∀ i, 0 < q i) (mass : ∀ j, (∑ i, p j i) = 1) (unit : (∑ i, q i) = 1) :
    let law := fun a : J → ℝ => (∀ j,0≤a j) ∧ (∑ j,a j)=1
    let mix := fun a i => ∑ j,a j*p j i
    let D := fun (r : I → ℝ) => ∑ i,q i*log (q i/r i)
    let grow := fun (v : I → ℝ) => ∑ i,q i*log (v i)
    let ok := fun v => (∀ i,0<v i) ∧ ∀ j,(∑ i,p j i*v i)≤1
    ∃ a,law a ∧ let r := mix a; let e := fun i => q i/r i
      (∑ i,r i)=1 ∧ (∀ b,law b → D r≤D (mix b)) ∧ ok e ∧ grow e=D r ∧
      (∀ j,0<a j → (∑ i,p j i*e i)=1) ∧ ∀ v,ok v →
        let z := ∑ i,r i*v i
        grow e-grow v=D (fun i => r i*v i/z)-log z ∧
          grow v≤grow e ∧ (grow v=grow e ↔ v=e) := by
  classical
  intro law mix D grow ok
  let A := Set.Icc (0:J → ℝ) (fun _ => 1) ∩ {a | (∑ j,a j)=1}
  have mem a : a∈A ↔ law a := by
    constructor
    · rintro ⟨h,b⟩; exact ⟨h.1,b⟩
    · rintro ⟨nn,b⟩
      exact ⟨⟨nn,fun i => (single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)).trans_eq b⟩,b⟩
  let delta := fun (j k : J) => if k=j then (1:ℝ) else 0
  have vertex j : law (delta j) := ⟨fun k => by dsimp only [delta]; split_ifs <;> norm_num,
    by simp [delta]⟩
  have pos a (h : law a) i : 0<mix a i := by
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun k _ => h.1 k)).mp (show 0<∑ k,
      a k by rw [h.2]; norm_num)
    exact sum_pos' (fun k _ => mul_nonneg (h.1 k) (pp k i).le) ⟨j,mem_univ _,mul_pos hj (pp j i)⟩
  have compact : IsCompact A := isCompact_Icc.inter_right (isClosed_eq (by fun_prop)
    continuous_const)
  have cont : ContinuousOn (fun a => D (mix a)) A := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.mul
    apply ContinuousOn.log (continuousOn_const.div (by dsimp only [mix]; fun_prop) (fun a ha =>
      (pos a ((mem _).mp ha) i).ne'))
    exact fun a ha => (div_pos (pq i) (pos a ((mem _).mp ha) i)).ne'
  obtain ⟨a,ha,best⟩ := compact.exists_isMinOn ⟨_,(mem _).mpr (vertex (Classical.arbitrary J))⟩ cont
  have h := (mem _).mp ha; refine ⟨a,h,?_⟩; intro r e
  have pr i : 0<r i := pos _ h i; have pe i : 0<e i := div_pos (pq i) (pr i)
  have limit j : (∑ i,p j i*e i)≤1 := by
    let b := fun t i => (1-t)*r i+t*p j i
    let G := fun t => ∑ i,q i*(log (q i)-log (b t i))
    have at0 i : b 0 i=r i := by simp [b]
    have dg : HasDerivAt G (1-∑ i,p j i*e i) 0 := by
      have di i : HasDerivAt (fun t => b t i) (p j i-r i) 0 := by
        apply ((((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (r i)).add ((hasDerivAt_id
          (0:ℝ)).mul_const (p j i))).congr_deriv; simp; ring
      apply (HasDerivAt.fun_sum (u := univ) (fun i _ => (((di i).log (at0 i ▸ (pr
        i).ne')).const_sub (log (q i))).const_mul (q i))).congr_deriv
      simp only [at0]; rw [←unit,←sum_sub_distrib]; apply sum_congr rfl; intro i _; dsimp only [e]
      field_simp [(pr i).ne']; ring
    have min t (ht : t∈Set.Icc (0:ℝ) 1) : G 0≤G t := by
      let w := fun k => (1-t)*a k+t*delta j k
      have good : law w := ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (h.1 k))
        (mul_nonneg ht.1 ((vertex j).1 k)),by
        dsimp only [w]; simp_rw [sum_add_distrib,←mul_sum,h.2,(vertex j).2]; ring⟩
      have m i : mix w i=b t i := by
        dsimp only [mix,b,r,w]; simp [add_mul,sum_add_distrib,mul_assoc,←mul_sum,delta,ite_mul]
      have v := best ((mem _).mpr good); change D r≤D (mix w) at v
      simpa only [G,D,at0,m,log_div (pq _).ne' (pr _).ne',
        log_div (pq _).ne' (m _ ▸ (pos w good _).ne')] using v
    have non : 0≤1-∑ i,p j i*e i := by
      apply ge_of_tendsto dg.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht lt
      change 0<t at ht; change t<1 at lt
      simpa only [zero_add,
        smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (min t ⟨ht.le,lt.le⟩))
    exact sub_nonneg.mp non
  have commute (v : I → ℝ) : (∑ j,a j*(∑ i,p j i*v i))=∑ i,r i*v i := by
    simp_rw [mul_sum]; rw [sum_comm]; dsimp only [r,mix]; simp only [sum_mul,mul_assoc]
  have unitE : (∑ i,r i*e i)=1 := by
    rw [←unit]; apply sum_congr rfl; intro i _; dsimp only [e]; field_simp [(pr i).ne']
  have normR : (∑ i,r i)=1 := by
    dsimp only [r,mix]; rw [sum_comm]; simp_rw [←mul_sum,mass,mul_one,h.2]
  refine ⟨normR,fun b hb => best ((mem _).mpr hb),⟨pe,limit⟩,rfl,?_,?_⟩
  · intro j pos; apply mul_left_cancel₀ pos.ne'
    apply (sum_eq_sum_iff_of_le (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (limit j) (h.1
      j))).mp _ j (mem_univ j)
    rw [commute,unitE]; simp [h.2]
  · intro v valid z; have pz : 0<z := sum_pos (fun i _ => mul_pos (pr i) (valid.1 i)) univ_nonempty
    have le : z≤1 := by
      change (∑ i,r i*v i)≤1; rw [←commute]
      rw [←h.2]; apply sum_le_sum; intro j _
      simpa using mul_le_mul_of_nonneg_left (valid.2 j) (h.1 j)
    have gap i : q i*log (e i)-q i*log (v i)=q i*log (q i/(r i*v i/z))-q i*log z := by
      dsimp only [e]
      simp only [log_div (pq _).ne' (pr _).ne',
        log_div (pq _).ne' (div_pos (mul_pos (pr i) (valid.1 i)) pz).ne',
        log_div (mul_pos (pr i) (valid.1 i)).ne' pz.ne',log_mul (pr i).ne' (valid.1 i).ne']; ring
    have point i : q i*log (v i/e i)≤r i*v i-q i := by
      have v₀ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (valid.1 i) (pe i))) (pq
        i).le
      have id : q i*(v i/e i-1)=r i*v i-q i := by dsimp only [e]; field_simp [(pq i).ne',(pr i).ne']
      exact v₀.trans_eq id
    have sum := sum_le_sum (s := univ) (fun i _ => point i)
    have rg : (∑ i,q i*log (v i/e i))=grow v-grow e := by
      simp only [grow,log_div (valid.1 _).ne' (pe _).ne',mul_sub,sum_sub_distrib]
    rw [sum_sub_distrib,rg,unit] at sum; change grow v-grow e≤z-1 at sum
    refine ⟨?_,by linarith only [sum,le],?_⟩
    · dsimp only [grow,D]; rw [←sum_sub_distrib]
      simp_rw [gap,sum_sub_distrib,←sum_mul,unit,one_mul]
    · constructor
      · intro eq; funext i; by_contra ne
        have st := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (valid.1 i) (pe i)) (fun
          z => ne ((div_eq_one_iff_eq (pe i).ne').mp z))) (pq i)
        have eqsum : (∑ i,q i*log (v i/e i))=∑ i,(r i*v i-q i) := by
          rw [rg,sum_sub_distrib,unit]; change _=z-1; linarith only [eq,sum,le]
        have hit := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => point j)).mp eqsum i (mem_univ i)
        have id : q i*(v i/e i-1)=r i*v i-q i := by
          dsimp only [e]; field_simp [(pq i).ne',(pr i).ne']
        linarith only [st,hit,id]
      · rintro rfl; rfl

end MathlibExt.Probability
