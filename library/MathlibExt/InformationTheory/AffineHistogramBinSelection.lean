/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace InformationTheory
open Finset MeasureTheory

/-- **Choosing the number of equal histogram bins for an affine density.**
On the unit interval let the density be $1+b(2x-1)$, with $|b|\le1$. For positive integers
$N,K$ and $N$ independent draws from this density, set the height on each of $K$ equal
bins to $K$ times its observed count divided by $N$. The mean integrated squared error
is $(K-1-b^2/3)/N+(1+1/N)b^2/(3K^2)$. Adding a bin strictly helps precisely when
$(N+1)b^2(2K+1)>3K^2(K+1)^2$. In particular the single-bin estimate is a global minimizer
exactly for $(N+1)b^2\le4$, not only for a constant density.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, p. 561 (risk of a statistical estimate).
Proved here: exact integrated histogram risk and the finite-sample bin thresholds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem affine_histogram_bin_selection (n : ℕ) (b : ℝ) :
    let N : ℝ := n+1
    let F := fun K : ℝ => (K-1-b^2/3)/N+(1+1/N)*b^2/(3*K^2)
    let f := fun x : ℝ => 1+b*(2*x-1)
    (∀ k : ℕ,let K : ℝ := k+1
      let p := fun i : ℕ => (1+b*((2*i+1:ℝ)/K-1))/K
      let cellRisk :=  fun i => ∫ x in ((i:ℝ)/K)..((i+1:ℝ)/K),
        (K*p i-f x)^2+K^2*p i*(1-p i)/N
      (∑ i ∈ range (k+1),cellRisk i)=F K) ∧
      (∀ k : ℕ,let K : ℝ := k+1
        (F (K+1)<F K ↔ 3*K^2*(K+1)^2<(N+1)*b^2*(2*K+1))) ∧
      ((∀ j : ℕ,F 1≤F (j+1:ℕ)) ↔ (N+1)*b^2≤4) := by
  intro N F f
  have np : 0<N := by dsimp [N]; positivity
  have sums (m : ℕ) : (∑ i ∈ range m,(i:ℝ))=m*(m-1:ℝ)/2 ∧
      (∑ i ∈ range m,(i:ℝ)^2)=m*(m-1:ℝ)*(2*m-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,sum_range_succ,ih.1,ih.2]; push_cast; constructor <;> ring
  have diff K (kp : 0<K) : (F (K+1)-F K)*(3*N*K^2*(K+1)^2)=
      3*K^2*(K+1)^2-(N+1)*b^2*(2*K+1) := by dsimp only [F]; field_simp; ring
  refine ⟨?_,?_,?_⟩
  · intro k K p loc; have kp : 0<K := by dsimp [K]; positivity
    let c := fun i : ℕ => (2*i+1:ℝ)/K-1
    have cell i : loc i=b^2/(3*K^3)+K*p i*(1-p i)/N := by
      let g := fun x : ℝ => (2*b*x-b*(2*i+1:ℝ)/K)^2+K^2*p i*(1-p i)/N
      let G := fun x : ℝ => (4/3)*b^2*x^3-2*b^2*(2*i+1:ℝ)/K*x^2+
        ((b*(2*i+1:ℝ)/K)^2+K^2*p i*(1-p i)/N)*x
      have der x : HasDerivAt G (g x) x := by
        dsimp only [G,g]; convert ((((hasDerivAt_id x).pow 3).const_mul ((4/3)*b^2)).sub
          (((hasDerivAt_id x).pow 2).const_mul (2*b^2*(2*i+1:ℝ)/K))).add
          ((hasDerivAt_id x).const_mul ((b*(2*i+1:ℝ)/K)^2+K^2*p i*(1-p i)/N)) using 1
        · rfl
        · simp; ring
      dsimp only [loc]; rw [intervalIntegral.integral_congr (g:=g) ?_,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
          (by apply Continuous.intervalIntegrable; dsimp only [g]; fun_prop)]
      · dsimp only [G]; field_simp; ring
      · intro x _; dsimp only [f,p,g]; field_simp; ring
    have c1 : (∑ i ∈ range (k+1),c i)=0 := by
      dsimp only [c]; simp_rw [sum_sub_distrib,←sum_div,sum_add_distrib,←mul_sum]
      simp [sums,K]; field_simp; ring
    have c2 : (∑ i ∈ range (k+1),c i^2)=(K^2-1)/(3*K) := by
      have pt i : c i^2=(4/K^2)*(i:ℝ)^2+(4/K^2-4/K)*i+(1/K-1)^2 := by
        dsimp only [c]; field_simp; ring
      simp_rw [pt,sum_add_distrib,←mul_sum]; rw [(sums _).1,(sums _).2]; simp [K]; field_simp; ring
    have pt i : K*p i*(1-p i)/N=(1-1/K)/N+(b-2*b/K)/N*c i-b^2/(K*N)*c i^2 := by
      dsimp only [p,c]; field_simp; ring
    simp only [cell,pt,sum_add_distrib,sum_sub_distrib,←mul_sum,c1,c2]
    dsimp only [F]; simp [K]; field_simp; ring
  · intro k K; have kp : 0<K := by dsimp [K]; positivity
    have dpos : 0<3*N*K^2*(K+1)^2 := by positivity
    have d := diff K kp; constructor
    · intro h; linarith only [d,mul_neg_of_neg_of_pos (sub_neg.mpr h) dpos]
    · intro h; by_contra! no; linarith only [d,h,mul_nonneg (sub_nonneg.mpr no) dpos.le]
  · constructor
    · intro h; have e := h 1; have z : 0≤(F (1+1)-F 1)*(3*N*1^2*(1+1)^2) :=
        mul_nonneg (sub_nonneg.mpr (by convert e using 1; norm_num)) (by positivity)
      rw [diff 1 (by norm_num)] at z; linarith only [z]
    · intro h j; have start : F ((0:ℕ)+1:ℝ)≤F ((j:ℝ)+1) := by
        apply monotone_nat_of_le_succ (f:=fun j : ℕ => F ((j:ℝ)+1)) _ (Nat.zero_le j)
        intro j; let K : ℝ := j+1
        have kp : 1≤K := by dsimp [K]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
        have large : 4*(2*K+1)≤3*K^2*(K+1)^2 := by
          have factor : 3*K^2*(K+1)^2-4*(2*K+1)=(K-1)*(3*K^3+9*K^2+12*K+4) := by ring
          rw [←sub_nonneg,factor]; exact mul_nonneg (sub_nonneg.mpr kp) (by positivity)
        push_cast; change F K≤F (K+1); rw [←sub_nonneg,←mul_nonneg_iff_of_pos_right
          (by positivity : 0<3*N*K^2*(K+1)^2),diff _ (by positivity)]
        linarith only [large,mul_le_mul_of_nonneg_right h (by positivity : 0≤2*K+1)]
      simpa using start

end InformationTheory
