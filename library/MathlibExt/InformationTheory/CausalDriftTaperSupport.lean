/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A causal smoother has a triangular cutoff determined by two consecutive cubic thresholds.**
Combine current and past observations with nonnegative unit-sum weights. With fixed weights,
independent mean-zero unit-variance additive noise and deterministic signals whose
consecutive values differ by at most $\sqrt L$, the worst squared bias plus variance is
the squared weight sum plus $L$ times the squared weighted mean lag. For a span
of $n\ge2$ with $Ln(n-1)(n-2)\le6\le Ln(n-1)(n+1)$, the unique best weights on any longer
history decrease linearly over the first $n$ lags and are zero thereafter. The last retained
weight may itself vanish when the first inequality is tight.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (squared-error linear estimation).
Proved here: the two span thresholds, explicit taper and uniqueness on longer histories.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem causal_drift_taper_support (n M : ℕ) (hn : 2 ≤ n) (size : n ≤ M) (L : ℝ)
    (lp : 0 < L) (low : L * n * (n - 1 : ℝ) * (n - 2 : ℝ) ≤ 6)
    (high : 6 ≤ L * n * (n - 1 : ℝ) * (n + 1 : ℝ)) :
    let N : ℝ := n; let μ := 6*(N-1)/(12+L*N*(N^2-1)); let b := L*μ
    let a := 1/N+b*(N-1)/2; let W := fun i : ℕ => if i<n then a-b*i else 0
    let S := fun w : ℕ → ℝ => ∑ i ∈ range M,(i:ℝ)*w i
    let R := fun w : ℕ → ℝ => (∑ i ∈ range M,(w i)^2)+L*(S w)^2
    (∀ i,0≤W i) ∧ (∑ i ∈ range M,W i)=1 ∧ S W=μ ∧
      ∀ w : ℕ → ℝ,(∀ i<M,0≤w i) → (∑ i ∈ range M,w i)=1 → R W≤R w ∧
        (R w=R W ↔ ∀ i<M,w i=W i) := by
  intro N μ b a W S R
  have np : 2≤N := by dsimp only [N]; exact_mod_cast hn
  have nz : 0<N := by linarith only [np]
  have dpos : 0<12+L*N*(N^2-1) := by
    have s : 0≤N^2-1 := by nlinarith only [np,sq_nonneg (N-1)]
    positivity
  have mup : 0<μ := div_pos (by linarith only [np]) dpos; have bp := mul_pos lp mup
  have md : μ*(12+L*N*(N^2-1))=6*(N-1) := div_mul_cancel₀ _ dpos.ne'
  have boundary (t : ℝ) : (a-b*t)*(N*(12+L*N*(N^2-1)))=
      12+L*N*(N^2-1)+3*L*N*(N-1)^2-6*L*N*(N-1)*t := by
    calc _ = (12+L*N*(N^2-1))+L*N*((N-1)/2-t)*(μ*(12+L*N*(N^2-1))) := by
            dsimp only [a,b]; field_simp [nz.ne']; ring
         _ = _ := by rw [md]; ring
  have last : 0≤a-b*(N-1) := by
    apply nonneg_of_mul_nonneg_left (b:=N*(12+L*N*(N^2-1))) _ (mul_pos nz dpos)
    rw [boundary]; change L*N*(N-1)*(N-2)≤6 at low; nlinarith only [low]
  have stop : a-b*N≤0 := by
    apply nonpos_of_mul_nonpos_left (b:=N*(12+L*N*(N^2-1))) _ (mul_pos nz dpos)
    rw [boundary]; change 6≤L*N*(N-1)*(N+1) at high; nlinarith only [high]
  have non i : 0≤W i := by
    by_cases h : i<n
    · have e : (i:ℝ)+1≤N := by dsimp only [N]; exact_mod_cast h
      dsimp only [W]; rw [ite_eq_left h]
      linarith only [last,mul_le_mul_of_nonneg_left (show (i:ℝ)≤N-1 by linarith) bp.le]
    · simp [W,h]
  have restrict (f : ℕ → ℝ) : (∑ i ∈ range M,if i<n then f i else 0)=∑ i ∈ range n,f i := by
    rw [←sum_filter]; congr 1; ext i; simp only [mem_filter,mem_range]; omega
  have moments (k : ℕ) : (∑ i ∈ range k,(i:ℝ))=k*(k-1:ℝ)/2 ∧
      (∑ i ∈ range k,(i:ℝ)^2)=k*(k-1:ℝ)*(2*k-1)/6 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,sum_range_succ,ih.1,ih.2]; push_cast; constructor <;> ring
  have normal : (∑ i ∈ range M,W i)=1 := by
    dsimp only [W]; rw [restrict,sum_sub_distrib,←mul_sum,(moments n).1]
    simp only [sum_const,card_range,nsmul_eq_mul]
    change N*a-b*(N*(N-1)/2)=1; dsimp only [a]; field_simp; ring
  have center : S W=μ := by
    have row (i : ℕ) : (i:ℝ)*W i=if i<n then a*i-b*(i:ℝ)^2 else 0 := by
      dsimp only [W]; split_ifs <;> ring
    dsimp only [S]; simp_rw [row]
    rw [restrict,sum_sub_distrib,←mul_sum,←mul_sum,(moments n).1,(moments n).2]
    change a*(N*(N-1)/2)-b*(N*(N-1)*(2*N-1)/6)=μ
    calc _ = (N-1)/2-L*μ*N*(N^2-1)/12 := by dsimp only [a,b]; field_simp [nz.ne']; ring
         _ = μ := by nlinarith only [md]
  refine ⟨non,normal,center,?_⟩; intro w hw total
  let g := fun i : ℕ => W i+b*i-a
  have pn i (hi : i∈range M) : 0≤g i*(w i-W i) := by
    by_cases h : i<n
    · dsimp only [g,W]; rw [ite_eq_left h]; ring_nf; positivity
    · have e : N≤(i:ℝ) := by dsimp only [N]; exact_mod_cast Nat.le_of_not_gt h
      dsimp only [g,W]; rw [ite_eq_right h,zero_add,sub_zero]
      exact mul_nonneg (by linarith only [stop,mul_le_mul_of_nonneg_left e bp.le])
        (hw i (mem_range.mp hi))
  have grad : (∑ i ∈ range M,g i*(w i-W i))=(∑ i ∈ range M,W i*(w i-W i))+b*(S w-μ) := by
    have row i : g i*(w i-W i)=W i*(w i-W i)+b*((i:ℝ)*w i-(i:ℝ)*W i)-a*(w i-W i) := by
      dsimp only [g]; ring
    simp only [row,sum_sub_distrib,sum_add_distrib,←mul_sum,normal,total,sub_self,mul_zero,sub_zero]
    rw [←center]
  have gap : R w-R W=(∑ i ∈ range M,(w i-W i)^2)+L*(S w-μ)^2+2*∑ i ∈ range M,g i*(w i-W i) := by
    dsimp only [R]; rw [center,grad]
    have row i : (w i)^2-(W i)^2=(w i-W i)^2+2*(W i*(w i-W i)) := by ring
    have e := sum_congr (rfl : range M=range M) (fun i _ => row i)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at e; dsimp only [b]; linear_combination e
  have err := sum_nonneg (s:=range M) (fun i _ => sq_nonneg (w i-W i))
  have pos := sum_nonneg pn; have bias := mul_nonneg lp.le (sq_nonneg (S w-μ))
  refine ⟨by linarith only [gap,err,pos,bias],⟨?_,?_⟩⟩
  · intro eq i hi; have z : (∑ i ∈ range M,(w i-W i)^2)=0 := by linarith only [eq,gap,err,pos,bias]
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j-W j))).mp z i (mem_range.mpr hi)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro agree; dsimp only [R,S]; congr 1
    · apply sum_congr rfl; intro i hi; rw [agree i (mem_range.mp hi)]
    · congr 2; apply sum_congr rfl; intro i hi; rw [agree i (mem_range.mp hi)]

end InformationTheory
