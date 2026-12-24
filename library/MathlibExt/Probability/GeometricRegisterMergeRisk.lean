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
# Optimal merging of geometric count registers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76; §3.5.4, Lemma 3.27, p. 68. Vadhan asks about streaming frequency
moments and uses variance for sampling. The finite merge operator and its sharp conditional
rounding error are derived here, not presented as a solution to that exercise.
-/

@[expose] public section
namespace MathlibExt.Probability.GeometricRegisterMergeRisk
open Finset

/-- **Decoded register.** Level $j$ represents the nonnegative integer $2^j-1$. We use
its real value so conditional means and rounding errors can be compared directly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76; §3.5.4, Lemma 3.27, p. 68. The source considers streaming
computations. This geometric register scale specifies the representation used for merging here.
-/
noncomputable def value (j : ℕ) : ℝ := 2^j-1

/-- **Minimal-risk merge of two geometric levels.** Suppose the larger level is $a$ and
the smaller one $b$. To preserve the sum of the decoded estimates in expectation, use level
$a+1$ with probability $(2^b-1)/2^a$ and $a$ otherwise. This gives the least possible
conditional quadratic error over all unbiased finite output laws on register levels. Its
error is the product of the distances from the target to the two bracketing values; equality
forces all positive mass onto those two levels. The result conditions on the incoming levels,
so independence or a particular process generating them is not required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76; §3.5.4, Lemma 3.27, p. 68. Problem 3.6 asks about a different
stream statistic. This optimal re-encoding of a sum on a geometric register grid is derived here.
-/
theorem merge {S : Type*} [Fintype S] (a b : ℕ) (order : b ≤ a) :
    let l := value a; let u := value (a+1); let m := l+value b; let p := value b/(2:ℝ)^a
    0 ≤ p ∧ p ≤ 1 ∧ (1-p)*l+p*u=m ∧ (1-p)*(l-m)^2+p*(u-m)^2=(m-l)*(u-m) ∧
      ∀ (w : S → ℝ) (j : S → ℕ), (∀ s,0 ≤ w s) → (∑ s,w s)=1 → (∑ s,w s*value (j s))=m →
        (m-l)*(u-m) ≤ ∑ s,w s*(value (j s)-m)^2 ∧
          ((m-l)*(u-m) = ∑ s,w s*(value (j s)-m)^2 ↔ ∀ s, 0 < w s → j s=a ∨ j s=a+1) := by
  intro l u m p
  have mono : StrictMono value := fun i j h ↦ by unfold value; gcongr; norm_num
  have gap : u-l=(2:ℝ)^a := by dsimp [u,l,value]; rw [pow_succ]; ring
  have d : 0 ≤ value b := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hi : value b ≤ (2:ℝ)^a := by have z := mono.monotone order; dsimp [value] at z ⊢; linarith
  have mul : p*(u-l)=m-l := by rw [gap]; dsimp [p,m]; field_simp; ring
  have mean : (1-p)*l+p*u=m := by linarith only [mul]
  refine ⟨div_nonneg d (by positivity),(div_le_one₀ (by positivity)).mpr hi,mean,?_,?_⟩
  · nlinarith only [congrArg (fun z : ℝ ↦ z*(l+u-2*m)) mul]
  intro w j nn unit unbiased
  let rem := fun s ↦ w s*((value (j s)-l)*(value (j s)-u))
  have non s : 0 ≤ rem s := by
    apply mul_nonneg (nn s); rcases le_or_gt (j s) a with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono.monotone h))
        (sub_nonpos.mpr (mono.monotone (by omega)))
    · exact mul_nonneg (sub_nonneg.mpr (mono.monotone h.le)) (sub_nonneg.mpr (mono.monotone h))
  have e : (∑ s,w s*(value (j s)-m)^2)-(m-l)*(u-m) = ∑ s,rem s := by
    have row s : w s*(value (j s)-m)^2 = rem s +
        (w s*value (j s))*(l+u-2*m) + w s*(m^2-l*u) := by dsimp [rem]; ring
    simp_rw [row,sum_add_distrib,← sum_mul]; rw [unit,unbiased]; ring
  refine ⟨sub_nonneg.mp (e ▸ sum_nonneg fun s _ ↦ non s),?_⟩; constructor
  · intro h s hs
    have all := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ non s)).mp (show ∑ s,rem s = 0 by linarith)
    have z := (mul_eq_zero.mp (all s (mem_univ _))).resolve_left hs.ne'
    rcases mul_eq_zero.mp z with z|z
    · exact Or.inl (mono.injective (sub_eq_zero.mp z))
    · exact Or.inr (mono.injective (sub_eq_zero.mp z))
  · intro h; have z : (∑ s,rem s)=0 := by
      apply sum_eq_zero; intro s _; by_cases k : w s=0
      · simp [rem,k]
      · rcases h s ((nn s).lt_of_ne (Ne.symm k)) with a|a <;> simp [rem,a,l,u]
    linarith

end MathlibExt.Probability.GeometricRegisterMergeRisk
