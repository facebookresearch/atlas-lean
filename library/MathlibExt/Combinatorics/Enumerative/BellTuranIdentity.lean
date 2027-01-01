/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace MetaMathlibExt

/-- **Dobiński's formula**: for all `m : ℕ`, the series `k ↦ k ^ m / k !` has sum `e * B_m`,
where `B_m` is the `m`-th Bell number. -/
private lemma hasSum_dobinski (m : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ m / (k.factorial : ℝ)) (Real.exp 1 * (Nat.bell m : ℝ)) := by
  induction m using Nat.strong_induction_on with | _ m ih
  cases m with
  | zero => simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  | succ m =>
    rw [← hasSum_nat_add_iff' 1]
    convert hasSum_sum (s := Finset.Iic m) fun i _ =>
      (ih (m - i) (by omega)).mul_left (m.choose i : ℝ) using 1
    · funext k
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      rw [Nat.factorial_succ, pow_succ, Nat.cast_succ, add_comm (k : ℝ) 1, add_pow,
        Nat.range_succ_eq_Iic]
      push_cast
      field_simp
      simp [mul_comm, add_comm]
    · simp [Nat.bell_succ, Finset.mul_sum, mul_left_comm]

/-- summand of the regrouped double sum, in the exact shape of the goal. -/
private noncomputable def fiberTerm (m s k : ℕ) : ℝ :=
  (((k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 1))
    / ((Nat.factorial k : ℝ) * (Nat.factorial (s - k) : ℝ)))
    * (((s : ℝ) - 2 * (k : ℝ)) ^ 2)

private lemma fiber_swap (m s : ℕ) :
    (∑ k ∈ Finset.range (s + 1),
      ((k : ℝ) ^ (m + 3) * ((s - k : ℕ) : ℝ) ^ (m + 1)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ))))
    = (∑ k ∈ Finset.range (s + 1),
      ((k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 3)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))) := by
  rw [← Finset.sum_range_reflect
    (fun j => ((j : ℝ) ^ (m + 3) * ((s - j : ℕ) : ℝ) ^ (m + 1)
      / ((j.factorial : ℝ) * ((s - j).factorial : ℝ)))) (s + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hss : s - (s - k) = k := by
    have hks : k ≤ s := by
      have := Finset.mem_range_succ_iff.mp hk
      omega
    omega
  rw [hss]
  ring

private lemma fiber_identity (m s k : ℕ) (hks : k ≤ s) :
    ((k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 3)
      / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))
    + ((k : ℝ) ^ (m + 3) * ((s - k : ℕ) : ℝ) ^ (m + 1)
      / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))
    - 2 * ((k : ℝ) ^ (m + 2) * ((s - k : ℕ) : ℝ) ^ (m + 2)
      / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))
    = fiberTerm m s k := by
  have hcast : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub hks
  have e1 : (k : ℝ) ^ (m + 3) = (k : ℝ) ^ (m + 1) * (k : ℝ) ^ 2 :=
    pow_add _ (m + 1) 2
  have e2 : ((s - k : ℕ) : ℝ) ^ (m + 3)
      = ((s - k : ℕ) : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ 2 :=
    pow_add _ (m + 1) 2
  have e3 : (k : ℝ) ^ (m + 2) = (k : ℝ) ^ (m + 1) * (k : ℝ) :=
    pow_succ _ (m + 1)
  have e4 : ((s - k : ℕ) : ℝ) ^ (m + 2)
      = ((s - k : ℕ) : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) :=
    pow_succ _ (m + 1)
  have hD : ((k.factorial : ℝ) * ((s - k).factorial : ℝ)) ≠ 0 := by positivity
  unfold fiberTerm
  rw [e1, e2, e3, e4, hcast]
  field_simp
  ring

private lemma fiber_sum_eq (m s : ℕ) :
    (∑ k ∈ Finset.range (s + 1),
      ((k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 3)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ))))
    - (∑ k ∈ Finset.range (s + 1),
      ((k : ℝ) ^ (m + 2) * ((s - k : ℕ) : ℝ) ^ (m + 2)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ))))
    = (1 / 2) * (∑ k ∈ Finset.range (s + 1), fiberTerm m s k) := by
  have hswap := fiber_swap m s
  have hid : ∀ k ∈ Finset.range (s + 1),
      (((k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 3)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))
      + ((k : ℝ) ^ (m + 3) * ((s - k : ℕ) : ℝ) ^ (m + 1)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)))
      - 2 * ((k : ℝ) ^ (m + 2) * ((s - k : ℕ) : ℝ) ^ (m + 2)
        / ((k.factorial : ℝ) * ((s - k).factorial : ℝ))))
      = fiberTerm m s k := by
    intro k hk
    have hks : k ≤ s := by
      have := Finset.mem_range_succ_iff.mp hk
      omega
    exact fiber_identity m s k hks
  have hsum := Finset.sum_congr rfl hid
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hswap] at hsum
  linear_combination hsum / 2

private lemma fiberTerm_eq_zero (m s k : ℕ) (h : k = 0 ∨ k = s) :
    fiberTerm m s k = 0 := by
  have hpow : (k : ℝ) ^ (m + 1) * ((s - k : ℕ) : ℝ) ^ (m + 1) = 0 := by
    rcases h with rfl | rfl
    · rw [Nat.cast_zero, zero_pow (by omega : m + 1 ≠ 0)]
      exact zero_mul _
    · rw [Nat.sub_self, Nat.cast_zero, zero_pow (by omega : m + 1 ≠ 0)]
      exact mul_zero _
  unfold fiberTerm
  rw [hpow, zero_div, zero_mul]

private lemma fiberTerm_Icc_eq_zero (m s : ℕ) (hs : s < 2) :
    (∑ j ∈ Finset.Icc 1 (s - 1), fiberTerm m s j) = 0 := by
  have hempty : Finset.Icc 1 (s - 1) = ∅ := by
    interval_cases s <;> decide
  rw [hempty, Finset.sum_empty]

private lemma fiber_eq_Icc (m s : ℕ) (hs : 2 ≤ s) :
    (∑ k ∈ Finset.range (s + 1), fiberTerm m s k)
    = ∑ j ∈ Finset.Icc 1 (s - 1), fiberTerm m s j := by
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hkn => ?_)
  · simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    omega
  · simp only [Finset.mem_Icc, not_and, not_le] at hkn
    have hks : k ≤ s := by
      have := Finset.mem_range_succ_iff.mp hk
      omega
    apply fiberTerm_eq_zero m s k
    by_cases h1 : k < 1
    · left; omega
    · right
      have := hkn (by omega : 1 ≤ k)
      omega

private lemma fiber_main (m s : ℕ) :
    (∑ k ∈ Finset.range (s + 1),
      (((k : ℝ) ^ (m + 1) / (k.factorial : ℝ))
        * (((s - k : ℕ) : ℝ) ^ (m + 3) / ((s - k).factorial : ℝ))))
    - (∑ k ∈ Finset.range (s + 1),
      (((k : ℝ) ^ (m + 2) / (k.factorial : ℝ))
        * (((s - k : ℕ) : ℝ) ^ (m + 2) / ((s - k).factorial : ℝ))))
    = (1 / 2) * (∑ k ∈ Finset.range (s + 1), fiberTerm m s k) := by
  simp only [div_mul_div_comm]
  exact fiber_sum_eq m s

/-- Cauchy product of two Dobiński sums: for all `a b : ℕ`, the series
`n ↦ ∑ k ∈ range (n + 1), (k ^ a / k !) * ((n - k) ^ b / (n - k)!)` has sum
`(e * B_a) * (e * B_b)`. -/
private lemma hasSum_dobinski_mul (a b : ℕ) :
    HasSum (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
        (((k : ℝ) ^ a / (k.factorial : ℝ))
          * (((n - k : ℕ) : ℝ) ^ b / ((n - k).factorial : ℝ))))
      (Real.exp 1 * (Nat.bell a : ℝ) * (Real.exp 1 * (Nat.bell b : ℝ))) := by
  have hnorm : ∀ c : ℕ, Summable (fun k : ℕ => ‖(k : ℝ) ^ c / (k.factorial : ℝ)‖) := fun c =>
    (hasSum_dobinski c).summable.abs
  rw [← (hasSum_dobinski a).tsum_eq, ← (hasSum_dobinski b).tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ => (k : ℝ) ^ a / (k.factorial : ℝ))
    (g := fun k : ℕ => (k : ℝ) ^ b / (k.factorial : ℝ)) (hnorm a) (hnorm b)

/--
**Turán-type identity for the Bell numbers.** For every natural number $n \ge 2$, the Bell
numbers $B_m$ satisfy

$$B_{n-1} B_{n+1} - B_n^2 = \frac{1}{2e^2} \sum_{k=2}^{\infty} \sum_{j=1}^{k-1}
\frac{j^{n-1} (k-j)^{n-1}}{j! \, (k-j)!} \, (k-2j)^2,$$

where $e = \exp(1)$.

Every summand is nonnegative and the summand with $k = 3$, $j = 1$ is positive, so the identity
refines Engel's inequality $B_n^2 \le B_{n-1} B_{n+1}$ to a strict inequality.

Proves `Wanted` entry `bell_turan_identity`.

Source: Horst Alzer, "On Engel's Inequality for Bell Numbers,"
Journal of Integer Sequences 22 (2019), Article 19.7.1,
Theorem with Equation (E3), lines 114–120,
<https://cs.uwaterloo.ca/journals/JIS/VOL22/Alzer/alzer6.tex>.
-/
theorem bell_turan_identity
    (n : ℕ) (hn : 2 ≤ n) :
    (Nat.bell (n - 1) : ℝ) * (Nat.bell (n + 1) : ℝ) -
        (Nat.bell n : ℝ) ^ 2 =
      (1 / (2 * Real.exp 1 ^ 2)) *
        ∑' k : {k : ℕ // 2 ≤ k},
          ∑ j ∈ Finset.Icc 1 (k.1 - 1),
            (((j : ℝ) ^ (n - 1) * ((k.1 - j : ℕ) : ℝ) ^ (n - 1)) /
                ((Nat.factorial j : ℝ) * (Nat.factorial (k.1 - j) : ℝ))) *
              ((k.1 : ℝ) - 2 * (j : ℝ)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega]
  have hval : Real.exp 1 ^ 2 *
        ((Nat.bell (m + 1) : ℝ) * (Nat.bell (m + 3) : ℝ) - (Nat.bell (m + 2) : ℝ) ^ 2)
      = (1 / 2) * ∑' s : ℕ, (∑ k ∈ Finset.range (s + 1), fiberTerm m s k) := by
    have hA := hasSum_dobinski_mul (m + 1) (m + 3)
    have hB := hasSum_dobinski_mul (m + 2) (m + 2)
    rw [← tsum_mul_left, ← tsum_congr (fiber_main m), (hA.sub hB).tsum_eq]
    ring
  have hbridge : (∑' s : ℕ, ∑ k ∈ Finset.range (s + 1), fiberTerm m s k)
      = ∑' st : {s : ℕ // 2 ≤ s},
        ∑ j ∈ Finset.Icc 1 (st.1 - 1), fiberTerm m st.1 j := by
    have hper : ∀ s : ℕ, (∑ k ∈ Finset.range (s + 1), fiberTerm m s k)
        = ∑ j ∈ Finset.Icc 1 (s - 1), fiberTerm m s j := by
      intro s
      rcases lt_or_ge s 2 with hs | hs
      · interval_cases s <;> simp [Finset.sum_range_succ, fiberTerm_eq_zero]
      · exact fiber_eq_Icc m s hs
    rw [tsum_congr hper]
    have hsupp : Function.support
        (fun s : ℕ => ∑ j ∈ Finset.Icc 1 (s - 1), fiberTerm m s j)
        ⊆ {s : ℕ | 2 ≤ s} := by
      rw [Function.support_subset_iff]
      intro s hs
      change 2 ≤ s
      by_contra hcon
      exact hs (fiberTerm_Icc_eq_zero m s (lt_of_not_ge hcon))
    have hsub := tsum_subtype_eq_of_support_subset
      (f := fun s : ℕ => ∑ j ∈ Finset.Icc 1 (s - 1), fiberTerm m s j)
      (s := {s : ℕ | 2 ≤ s}) hsupp
    exact hsub.symm
  rw [hbridge] at hval
  simp only [fiberTerm] at hval
  rw [one_div_mul_eq_div, eq_div_iff (by positivity)]
  linear_combination 2 * hval

end MetaMathlibExt
