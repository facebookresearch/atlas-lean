/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Signed load gaps from key and address probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash table addresses, pp. 66–67; §3.6, frequency moments, p. 76. Vadhan studies dictionary
hashing and frequency moments. The size-biased load comparison and triangular inverse are proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SizeBiasedBucketGapMoments
open Finset

/-- **Mean-scaled signed load-gap moment.** At load level $x_i$ the fraction
of buckets is $p_i$. A resident key sees a size-biased bucket and an independent uniform
address sees the ordinary distribution. Multiply the moment of the first load minus the
second load by the mean to avoid division. Empty buckets remain possible for the second draw.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash table addresses, pp. 66–67; §3.6, frequency moments, p. 76. Vadhan discusses
dictionary addresses and frequency moments. The signed two-probe moment is defined here. -/
def gap {n : ℕ} (x p : Fin n → ℝ) (k : ℕ) :=
  ∑ i,∑ j,p i*x i*p j*(x i-x j)^k

/-- **Signed key-versus-address gaps recover the ordinary bucket inventory.**
With known positive mean load, compare two normalized bucket laws on $n$ known distinct
levels. The signed gap moments through order $n-2$ determine all the bucket probabilities.
In the binomial expansion at order $k$, the only new raw moment has order $k+1$ and unit
coefficient. Without the mean, distinct point loads have identical signed gap distributions.
The triangular identity itself holds for any real level table and normalized signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash table addresses, pp. 66–67; §3.6, frequency moments, p. 76. Vadhan considers hash
loads and moments. The triangular recovery from differences of differently sampled loads is
proved here. -/
theorem invert (n : ℕ) (x p q : Fin n → ℝ) (ix : Function.Injective x)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    let m := fun (r : Fin n → ℝ) k ↦ ∑ i,r i*x i^k
    let coef := fun k j : ℕ ↦ (-1:ℝ)^(j+k)*(k.choose j:ℝ)
    (∀ k,gap x p k=m p (k+1)+∑ j ∈ range k,coef k j*m p (j+1)*m p (k-j)) ∧
      ((m p 1=m q 1 ∧ ∀ k,k+2 ≤ n → gap x p k=gap x q k) ↔ p=q) ∧
      (∀ a b : ℝ,∀ k : ℕ,0 < k → gap (fun _ : Fin 1 ↦ a) (fun _ ↦ 1) k=
        gap (fun _ : Fin 1 ↦ b) (fun _ ↦ 1) k) := by
  classical
  intro m coef
  have tri (r : Fin n → ℝ) (sr : (∑ i,r i)=1) k : gap x r k=
      m r (k+1)+∑ j ∈ range k,coef k j*m r (j+1)*m r (k-j) := by
    have e i b : r i*x i*r b*(x i-x b)^k=
        ∑ j ∈ range (k+1),coef k j*(r i*x i^(j+1))*(r b*x b^(k-j)) := by
      rw [sub_pow,mul_sum]; apply sum_congr rfl; intro j _; dsimp [coef]; rw [pow_succ]; ring
    dsimp only [gap]; simp_rw [e]
    simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := range (k+1))]
    have f j : (∑ i,∑ b,coef k j*(r i*x i^(j+1))*(r b*x b^(k-j)))=coef k j*m r (j+1)*m r (k-j) := by
      dsimp [m]; simp only [← mul_sum,← sum_mul]
    rw [sum_congr rfl (fun j _ ↦ f j),sum_range_succ]; have z : m r 0=1 := by simpa [m] using sr
    simp [coef,Nat.choose_self,z,pow_add,add_comm,← mul_pow]
  refine ⟨tri p sp,⟨?_,?_⟩,?_⟩
  · rintro ⟨mean,same⟩; have moments (k : ℕ) (lt : k < n) : m p k=m q k := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        cases k with
        | zero => simp [m,sp,sq]
        | succ k =>
          by_cases small : k=0; · subst k; exact mean
          have z := same k (by omega); rw [tri p sp,tri q sq] at z
          have sub : (∑ j ∈ range k,coef k j*m p (j+1)*m p (k-j))=
              ∑ j ∈ range k,coef k j*m q (j+1)*m q (k-j) := by
            apply sum_congr rfl; intro j hj; have h := mem_range.mp hj
            rw [ih (j+1) (by omega) (by omega),ih (k-j) (by omega) (by omega)]
          rw [sub] at z; exact add_right_cancel z
    have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (v := fun i ↦ p i-q i) ix (fun k ↦ by
      simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (moments k k.isLt))
    funext i; exact sub_eq_zero.mp (congrFun zero i)
  · rintro rfl; exact ⟨rfl,fun _ _ ↦ rfl⟩
  · intro a b k pos; simp [gap,zero_pow pos.ne']

end MathlibExt.Combinatorics.SizeBiasedBucketGapMoments
