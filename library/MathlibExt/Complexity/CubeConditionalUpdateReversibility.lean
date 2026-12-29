/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The reversibility defect of binary conditional updates is a sum of local divergences.**
Let a positive cube law supply state masses, and give each bit a positive scan probability.
On each one-bit fiber use an interior probability of writing a one, regardless of the old
bit. The sum over edges of net flux times log forward-to-backward flux ratio is the sum of
the symmetrized Bernoulli divergences between prescribed and actual conditionals, weighted
by scan probability and fiber mass. Its zero set consists exactly of the laws with those
conditionals, equivalently the laws satisfying detailed balance on every one-bit edge.
The identities also hold for positive state and scan weights without normalization.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.24, p. 49, describes averaging over a coordinate. The
reversibility criterion and exact edge-flux defect for prescribed binary conditional resampling
probabilities are proved here. -/
theorem cube_conditional_update_reversibility {n : ℕ} (p : BoolCube n → ℝ) (s : Fin n → ℝ)
    (q : Fin n → BoolCube n → ℝ) (hp : ∀ x, 0 < p x) (hs : ∀ i, 0 < s i)
    (hq : ∀ i x, q i x ∈ Set.Ioo (0 : ℝ) 1) :
    let low := fun i => univ.filter (fun x : BoolCube n => x i=false)
    let y := fun i (x : BoolCube n) => Function.update x i true
    let m := fun i x => p x+p (y i x); let b := fun i x => p (y i x)/m i x
    let A := fun i x => s i*p x*q i x; let B := fun i x => s i*p (y i x)*(1-q i x)
    let J := fun (a b : ℝ) => (a-b)*(log (a/(1-a))-log (b/(1-b)))
    let defect := ∑ i,∑ x∈low i,(A i x-B i x)*log (A i x/B i x)
    defect=(∑ i,∑ x∈low i,s i*m i x*J (q i x) (b i x)) ∧ 0≤defect ∧
      (defect=0 ↔ ∀ i,∀ x∈low i,q i x=b i x) ∧
      (defect=0 ↔ ∀ i,∀ x∈low i,A i x=B i x) := by
  classical
  intro low y m b A B J defect
  have pm i x : 0<m i x := add_pos (hp _) (hp _)
  have comp i x : 1-b i x=p x/m i x := by
    dsimp only [b]; field_simp [(pm i x).ne']; dsimp only [m]; ring
  have pa i x : 0<A i x := mul_pos (mul_pos (hs _) (hp _)) (hq ..).1
  have pb i x : 0<B i x := mul_pos (mul_pos (hs _) (hp _)) (sub_pos.mpr (hq ..).2)
  have flux i x : A i x-B i x=s i*m i x*(q i x-b i x) := by
    dsimp only [A,B,b]; field_simp [(pm i x).ne']; dsimp only [m]; ring
  have ratio i x : log (A i x/B i x)=log (q i x/(1-q i x))-log (b i x/(1-b i x)) := by
    rw [comp]; dsimp only [A,B,b]
    rw [←log_div (div_pos (hq ..).1 (sub_pos.mpr (hq ..).2)).ne'
      (div_pos (div_pos (hp _) (pm ..)) (div_pos (hp _) (pm ..))).ne']
    congr 1
    field_simp [(hs i).ne',(hp x).ne',(hp (y i x)).ne',
      (sub_pos.mpr (hq i x).2).ne',(pm i x).ne']
  have term u v (pu : 0<u) (pv : 0<v) : 0≤(u-v)*log (u/v) ∧ ((u-v)*log (u/v)=0 ↔ u=v) := by
    rw [log_div pu.ne' pv.ne']; rcases lt_trichotomy u v with lt|eq|gt
    · have neg := mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr (log_lt_log pu lt))
      exact ⟨neg.le,iff_of_false neg.ne' lt.ne⟩
    · simp [eq]
    · have pos := mul_pos (sub_pos.mpr gt) (sub_pos.mpr (log_lt_log pv gt))
      exact ⟨pos.le,iff_of_false pos.ne' gt.ne'⟩
  have e i x := term _ _ (pa i x) (pb i x)
  have zero : defect=0 ↔ ∀ i,∀ x∈low i,A i x=B i x := by
    dsimp only [defect]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun x _ => (e i x).1))]
    simp only [mem_univ,true_implies]; apply forall_congr'; intro i
    rw [sum_eq_zero_iff_of_nonneg (fun x _ => (e i x).1)]; simp only [(e _ _).2]
  refine ⟨?_,sum_nonneg (fun i _ => sum_nonneg (fun x _ => (e i x).1)),?_,zero⟩
  · dsimp only [defect,J]; simp_rw [flux,ratio,mul_assoc]
  · rw [zero]; apply forall_congr'; intro i; apply forall_congr'; intro x
    apply imp_congr_right; intro _
    rw [←sub_eq_zero,flux,mul_eq_zero]; simp [(mul_pos (hs i) (pm i x)).ne',sub_eq_zero]

end BooleanCube
