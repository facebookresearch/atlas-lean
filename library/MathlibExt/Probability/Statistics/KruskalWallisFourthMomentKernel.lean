/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisFourthMoments
public import MathlibExt.Probability.Statistics.ExchangeableQuadraticForm
import Mathlib.Tactic.Ring

/-!
# The fourth-moment tensor of centered ranks

The five centered-rank moments determine a symmetric Kronecker-delta kernel.
Checking the fifteen equality partitions of four indices identifies the pointwise
permutation average with that kernel, including populations of sizes two and three.
-/

set_option autoImplicit false

open MathlibExt.Probability.Statistics.ExchangeableQuadraticForm

namespace MathlibExt.Probability.Statistics.KruskalWallis

variable {N : ℕ}

private theorem kernel_of_pattern_moments
    (u : Equiv.Perm (Fin N) → Fin N → ℝ) (m4 m31 m22 m211 m1111 : ℝ)
    (h4 : ∀ i, permAverage (fun σ => u σ i ^ 4) = m4)
    (h31 : ∀ i j, i ≠ j → permAverage (fun σ => u σ i ^ 3 * u σ j) = m31)
    (h22 : ∀ i j, i ≠ j → permAverage (fun σ => u σ i ^ 2 * u σ j ^ 2) = m22)
    (h211 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      permAverage (fun σ => u σ i ^ 2 * u σ j * u σ k) = m211)
    (h1111 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      permAverage (fun σ => u σ i * u σ j * u σ k * u σ l) = m1111)
    (i j k l : Fin N) :
    permAverage (fun σ => u σ i * u σ j * u σ k * u σ l) =
      fourthMomentKernel m4 m31 m22 m211 m1111 i j k l := by
  classical
  let E (i j k l : Fin N) := permAverage (fun σ => u σ i * u σ j * u σ k * u σ l)
  change E i j k l = _
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      by_cases hil : i = l
      · subst l
        have hm : E i i i i = m4 := by
          simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
            using h4 i
        rw [hm]
        simp [fourthMomentKernel]
        ring
      · have hm : E i i i l = m31 := by
          simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
            using h31 i l hil
        rw [hm]
        simp [fourthMomentKernel, hil]
        ring
    · by_cases hil : i = l
      · subst l
        have hm : E i i k i = m31 := by
          simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
            using h31 i k hik
        rw [hm]
        simp [fourthMomentKernel, hik, Ne.symm hik]
        ring
      · by_cases hkl : k = l
        · subst l
          have hm : E i i k k = m22 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h22 i k hik
          rw [hm]
          simp [fourthMomentKernel, hik]
          ring
        · have hm : E i i k l = m211 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h211 i k l hik hil hkl
          rw [hm]
          simp [fourthMomentKernel, hik, hil, hkl]
  · by_cases hik : i = k
    · subst k
      by_cases hil : i = l
      · subst l
        have hm : E i j i i = m31 := by
          simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
            using h31 i j hij
        rw [hm]
        simp [fourthMomentKernel, hij, Ne.symm hij]
        ring
      · by_cases hjl : j = l
        · subst l
          have hm : E i j i j = m22 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h22 i j hij
          rw [hm]
          simp [fourthMomentKernel, hij, Ne.symm hij]
          ring
        · have hm : E i j i l = m211 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h211 i j l hij hil hjl
          rw [hm]
          simp [fourthMomentKernel, hij, hil, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          have hm : E i j j i = m22 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h22 i j hij
          rw [hm]
          simp [fourthMomentKernel, hij, Ne.symm hij]
          ring
        · have hm : E i j k i = m211 := by
            simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
              using h211 i j k hij hik hjk
          rw [hm]
          simp [fourthMomentKernel, hij, hik, hjk, Ne.symm hij, Ne.symm hik]
      · by_cases hjk : j = k
        · subst k
          by_cases hjl : j = l
          · subst l
            have hm : E i j j j = m31 := by
              simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
                using h31 j i (Ne.symm hij)
            rw [hm]
            simp [fourthMomentKernel, hij]
            ring
          · have hm : E i j j l = m211 := by
              simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
                using h211 j i l (Ne.symm hij) hjl hil
            rw [hm]
            simp [fourthMomentKernel, hij, hil, hjl]
        · by_cases hjl : j = l
          · subst l
            have hm : E i j k j = m211 := by
              simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
                using h211 j i k (Ne.symm hij) hjk hik
            rw [hm]
            simp [fourthMomentKernel, hij, hik, hjk, Ne.symm hjk]
          · by_cases hkl : k = l
            · subst l
              have hm : E i j k k = m211 := by
                simpa only [E, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]
                  using h211 k i j (Ne.symm hik) (Ne.symm hjk) hij
              rw [hm]
              simp [fourthMomentKernel, hij, hik, hjk]
            · have hm : E i j k l = m1111 := h1111 i j k l hij hik hil hjk hjl hkl
              rw [hm]
              simp [fourthMomentKernel, hij, hik, hil, hjk, hjl, hkl]

/-- **The fourth-moment tensor of centered ranks.** Let $N \ge 2$, and define
$y(a) = a + 1 - (N+1)/2$ for positions $a \in \{0, \ldots, N-1\}$, with real arithmetic.
For any four positions $i,j,k,l$, the uniform permutation average of
$y(\sigma(i))y(\sigma(j))y(\sigma(k))y(\sigma(l))$ equals the symmetric
Kronecker-delta kernel with these coefficients.

* For four equal positions, $m_4 = (N^2-1)(3N^2-7)/240$.
* For three equal positions and a fourth distinct position, $m_{31} = -(N+1)(3N^2-7)/240$.
* For two distinct pairs, $m_{22} = (N+1)(5N^3-9N^2-5N+21)/720$.
* For one pair and two distinct singletons, $m_{211} = -(N+1)(N-3)(5N+7)/720$.
* For four distinct positions, $m_{1111} = (N+1)(5N+7)/240$. -/
public theorem centered_rank_fourth_moment_kernel (hN : 2 ≤ N) (i j k l : Fin N) :
    let y : Fin N → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2
    permAverage (fun σ => y (σ i) * y (σ j) * y (σ k) * y (σ l)) =
      fourthMomentKernel
        (((N : ℝ) ^ 2 - 1) * (3 * N ^ 2 - 7) / 240)
        (-((N : ℝ) + 1) * (3 * N ^ 2 - 7) / 240)
        (((N : ℝ) + 1) * (5 * N ^ 3 - 9 * N ^ 2 - 5 * N + 21) / 720)
        (-((N : ℝ) + 1) * (N - 3) * (5 * N + 7) / 720)
        (((N : ℝ) + 1) * (5 * N + 7) / 240) i j k l := by
  have h := centered_rank_fourth_moments_polynomial hN
  exact kernel_of_pattern_moments
    (fun σ a => (((σ a : Fin N) : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2)
    _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i j k l

end MathlibExt.Probability.Statistics.KruskalWallis
