/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Integer replication with shared pilot variation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle sampling, p. 24; §3.5.4, second moments of sample averages, pp. 68–69. Vadhan
expands the variance of a sample average. Shared-pilot covariance, setup work and the exact
replication rule are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SeedReplicationIntegerDesign
open Finset

/-- **Variance times block work.** Average over a positive number of independent blocks of
equal size $m\ge1$. Each block starts by paying a setup cost $c$, then makes $m$ observations
of unit cost. Between-block and within-block components are the two coefficients $a,b$ of the
block-average variance $a+b/m$. The number of blocks cancels from the variance of the overall
mean times the total work, which leaves this value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle sampling, p. 24; §3.5.4, second moments of sample averages, pp. 68–69. Vadhan
studies variance of averages of repeated oracle scores. Here setup cost is charged separately per
pilot seed. -/
noncomputable def loss (a b c : ℝ) (m : ℕ) := (c+m)*(a+b/m)

/-- **Optimal positive integer replication at shared-pilot covariance.** Let $p$ be a
probability law and $m\ge1$. Assume the first $m$ replicate scores are centered, with pair
moment $a$ at distinct reads and $a+b$ on the diagonal. Then $m$ reads on one pilot have
average variance $a+b/m$. Across a positive number of independent blocks of this size, the
product of mean variance and total work therefore has the displayed objective with unit
per-read cost. The two weighted identities themselves do not use that $p$ has total mass one.
For $a>0$, $b,c\ge0$, an integer $m\ge1$ minimizes the model
loss $(c+k)(a+b/k)$ over positive integers $k$ exactly when $a(m-1)m\le cb\le am(m+1)$. At equality
with the upper bound the next integer is tied. Comparison of actual experiments requires the same
moment model at each candidate size. This is not a rounding rule for a hard finite budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle sampling, p. 24; §3.5.4, second moments of sample averages, pp. 68–69. Vadhan
expands variances by pair moments. The covariance-sharing design and exact integer setup tradeoff
are proved here. -/
theorem design {U : Type*} [Fintype U] (p : U → ℝ) (y : U → ℕ → ℝ) (a b c : ℝ)
    (m : ℕ) (center : ∀ i < m, (∑ u, p u * y u i) = 0)
    (pair : ∀ i < m, ∀ j < m, (∑ u, p u * (y u i * y u j)) = a + if i = j then b else 0)
    (pa : 0 < a) (nb : 0 ≤ b) (nc : 0 ≤ c) (pm : 0 < m) :
    let mean := fun u ↦ (∑ i ∈ range m,y u i)/(m:ℝ)
    (∑ u,p u*mean u)=0 ∧ (∑ u,p u*(mean u)^2)=a+b/m ∧
      ((∀ k : ℕ,0<k → loss a b c m≤loss a b c k) ↔
        a*((m:ℝ)-1)*m≤c*b ∧ c*b≤a*m*(m+1)) ∧
      (loss a b c (m+1)=loss a b c m ↔ c*b=a*m*(m+1)) := by
  intro mean; have mp : 0<(m:ℝ) := by exact_mod_cast pm
  have avg : (∑ u,p u*mean u)=0 := by
    dsimp only [mean]; simp_rw [mul_div_assoc',mul_sum,← sum_div]; rw [sum_comm]
    rw [sum_eq_zero fun i hi ↦ center i (mem_range.mp hi),zero_div]
  have raw : (∑ u,p u*(∑ i ∈ range m,y u i)^2)=(m:ℝ)*((m:ℝ)*a+b) := by
    simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; calc
      _ = ∑ i ∈ range m,∑ j ∈ range m,(a+if i=j then b else 0) := by
        apply sum_congr rfl; intro i hi; rw [sum_comm]; apply sum_congr rfl; intro j hj
        exact pair i (mem_range.mp hi) j (mem_range.mp hj)
      _ = ∑ _i ∈ range m,((m:ℝ)*a+b) := by
        apply sum_congr rfl; intro i hi; rw [sum_add_distrib]; simp [mem_range.mp hi]
      _ = _ := by simp; ring
  have var : (∑ u,p u*(mean u)^2)=a+b/m := by
    dsimp only [mean]; simp_rw [div_pow,mul_div_assoc',← sum_div,raw]; field_simp [mp.ne']
  have order (j k : ℕ) (pj : 0<j) (pk : 0<k) : loss a b c j≤loss a b c k ↔
      0≤((k:ℝ)-j)*(a*j*k-c*b) := by
    dsimp [loss]; have jpos : 0<(j:ℝ) := by exact_mod_cast pj
    have kpos : 0<(k:ℝ) := by exact_mod_cast pk
    rw [← mul_le_mul_iff_of_pos_right (mul_pos jpos kpos)]
    field_simp [jpos.ne',kpos.ne']; constructor <;> intro h <;> nlinarith only [h]
  have succp : 0<m+1 := by omega
  refine ⟨avg,var,⟨?_,?_⟩,?_⟩
  · intro opt; have hi := (order _ _ pm succp).mp (opt (m+1) succp); push_cast at hi
    refine ⟨?_,by nlinarith only [hi]⟩
    by_cases one : m=1; · simp [one,mul_nonneg nc nb]
    have pp : 0<m-1 := by omega
    have lo := (order _ _ pm pp).mp (opt (m-1) pp); rw [Nat.cast_sub (by omega : 1≤m)] at lo
    norm_num at lo; nlinarith only [lo]
  · rintro ⟨lo,hi⟩ k pk; rw [order _ _ pm pk]; rcases lt_trichotomy k m with km|rfl|mk
    · have le : (k:ℝ)≤(m:ℝ)-1 := by
        have h : (k:ℝ)+1≤m := by exact_mod_cast (show k+1≤m by omega)
        linarith
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast km.le))
      nlinarith [mul_nonneg (mul_nonneg pa.le mp.le) (sub_nonneg.mpr le)]
    · simp
    · have le : (m:ℝ)+1≤k := by exact_mod_cast (show m+1≤k by omega)
      apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast mk.le))
      nlinarith [mul_nonneg (mul_nonneg pa.le mp.le) (sub_nonneg.mpr le)]
  · rw [le_antisymm_iff,order _ _ succp pm,order _ _ pm succp]; push_cast; constructor
    · rintro ⟨h,j⟩; nlinarith only [h,j]
    · intro h; constructor <;> nlinarith only [h]

end MathlibExt.Probability.SeedReplicationIntegerDesign
