/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **Marginal calibration need not justify any use of the weaker binary forecast.**
Two symmetric binary forecasts have strengths $a>b>0$ with $a<1/2$ and correlation
$r$. Their unobserved signed outcome masses have one interaction coordinate $c$;
scale the four cells by four. For a feasible correlation, i.e.
$\min(1+r-a-b,1-r-a+b)\ge 0$, the unique minimax classification-regret rule against
all calibrated completions follows the stronger sign. Its worst regret is explicit,
and the most adverse report correlation is uniquely $r=b$, not independence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite laws and their averages. The
minimax regret under two marginal calibration constraints is proved here. -/
theorem calibrated_pair_fusion_regret (a b : ℝ) (pb : 0 < b) (ba : b < a) (ha : a < 1 / 2) :
    let p := a+b; let q := a-b
    let h := fun c : ℝ => (![p+c,q-c,-q-c,-p+c] : Fin 4 → ℝ)
    let mass := fun r : ℝ => (![1+r,1-r,1-r,1+r] : Fin 4 → ℝ)
    let valid := fun r c : ℝ => ∀ i,|h c i|≤mass r i
    let D := fun r : ℝ => min (1+r-p) (1-r-q)
    let R := fun (f : Fin 4 → ℝ) c => (∑ i,(|h c i|-f i*h c i))/8
    let V := fun r : ℝ => (max 0 (D r-p)+max 0 (D r-q))/4
    let s : Fin 4 → ℝ := ![1,1,-1,-1]
    (∀ r : ℝ,0≤D r → R s (D r)=V r ∧ ∀ f : Fin 4 → ℝ,(∀ i,f i∈Icc (-1:ℝ) 1) →
        ((∀ c,valid r c → R f c≤V r) ↔ f=s)) ∧
      (∀ r : ℝ,V r≤V b ∧ (V r=V b ↔ r=b)) := by
  intro p q h mass valid D R V s; have pq : q<p := by dsimp [q,p]; linarith
  have qq : 0<q := sub_pos.mpr ba; have pp := qq.trans pq
  have form c : R s c=(max 0 (|c|-p)+max 0 (|c|-q))/4 := by
    simp only [R,Fin.sum_univ_four,h,s,Matrix.cons_val]
    rcases le_or_gt 0 c with k|k
    · rw [abs_of_nonneg k]; rcases le_or_gt c q with l|l
      · simp_all only [abs_of_nonneg (by linarith : 0≤p+c),abs_of_nonneg (by linarith : 0≤q-c),
          abs_of_nonpos (by linarith : -q-c≤0),abs_of_nonpos (by linarith : -p+c≤0),
          max_eq_left (by linarith : c-p≤0),max_eq_left (by linarith : c-q≤0)]
        ring
      · rcases le_or_gt c p with z|z <;>
          simp only [abs_of_pos (by linarith : 0<p+c),
            abs_of_neg (by linarith : q-c<0),abs_of_neg (by linarith : -q-c<0)] <;> grind
    · rw [abs_of_neg k]; grind
  have feas r c : valid r c ↔ |c|≤D r := by
    constructor
    · intro z; have h0 := z 0; have h1 := z 1; have h2 := z 2; have h3 := z 3
      dsimp [h,mass] at h0 h1 h2 h3; rw [abs_le] at h0 h1 h2 h3
      dsimp only [D]; rw [le_min_iff,abs_le,abs_le]
      exact ⟨⟨by linarith [h3.1],by linarith [h0.2]⟩,
        ⟨by linarith [h1.2],by linarith [h2.1]⟩⟩
    · intro z i; change |c|≤min _ _ at z; rw [le_min_iff,abs_le,abs_le] at z
      fin_cases i <;> dsimp [h,mass] <;> rw [abs_le] <;> constructor <;>
        linarith [z.1.1,z.1.2,z.2.1,z.2.2]
  refine ⟨?_,?_⟩
  · intro r dr; have base : R s (D r)=V r := by rw [form,abs_of_nonneg dr]
    have opp : R s (-D r)=V r := by rw [form,abs_neg,abs_of_nonneg dr]
    refine ⟨base,?_⟩; intro f fbox; constructor
    · intro all
      have l := all (D r) ((feas ..).mpr (by rw [abs_of_nonneg dr]))
      have u := all (-D r) ((feas ..).mpr (by rw [abs_neg,abs_of_nonneg dr]))
      let loss := fun i => (s i-f i)*h 0 i
      have id : (∑ i,loss i)/4=R f (D r)+R f (-D r)-R s (D r)-R s (-D r) := by
        dsimp only [R,loss]; simp [Fin.sum_univ_four,h,s]; ring
      have nn : ∀ i,0≤loss i := by
        intro i; have v := fbox i; fin_cases i <;> dsimp [loss,s,h] at * <;>
          first | apply mul_nonneg <;> linarith [v.1,v.2]
                | apply mul_nonneg_of_nonpos_of_nonpos <;> linarith [v.1,v.2]
      rw [base,opp] at id; funext i
      have le := single_le_sum (s := univ) (fun i _ => nn i) (mem_univ i)
      have zero : loss i=0 := le_antisymm (by linarith only [id,l,u,le]) (nn i)
      have non : h 0 i≠0 := by fin_cases i <;> dsimp [h] <;> linarith only [pp,qq]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right non)).symm
    · rintro rfl c hc; rw [form]; have e := (feas ..).mp hc
      dsimp only [V]; gcongr
  · intro r; have peak : D b=1-a := by dsimp [D,p,q]; grind
    have cap : D r≤1-a := by dsimp [D,p,q]; grind
    have strict : D r=1-a → r=b := by dsimp [D,p,q]; grind
    have peakQ : q<1-a := by dsimp [q]; linarith
    have l := max_le_max_left 0 (sub_le_sub_right cap p)
    have u := max_le_max_left 0 (sub_le_sub_right cap q)
    dsimp only [V]; rw [peak]; refine ⟨by linarith only [l,u],⟨?_,?_⟩⟩
    · intro e; apply strict
      have eq : max 0 (D r-q)=1-a-q := by
        rw [max_eq_right (sub_nonneg.mpr peakQ.le)] at u
        rw [max_eq_right (sub_nonneg.mpr peakQ.le)] at e; linarith only [e,l,u]
      rcases le_or_gt 0 (D r-q) with v|v
      · rw [max_eq_right v] at eq; linarith only [eq]
      · rw [max_eq_left v.le] at eq; linarith only [eq,peakQ]
    · rintro rfl; rw [peak]

end MathlibExt.Probability
