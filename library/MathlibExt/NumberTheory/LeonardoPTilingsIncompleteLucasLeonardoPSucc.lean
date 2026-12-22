/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.IncompleteLeonardoP
public import MathlibExt.NumberTheory.IncompleteLeonardoPBinomialSum
public import MathlibExt.NumberTheory.IncompleteLeonardoPPartialSum
public import MathlibExt.NumberTheory.HyperLeonardoPRec
public import MathlibExt.NumberTheory.LeonardoPTilings
public import MathlibExt.NumberTheory.LucasLeonardoPFromLucas
public import MathlibExt.NumberTheory.LucasLeonardoPIdentity
public import MathlibExt.NumberTheory.LucasLeonardoPPrefixSum
public import MathlibExt.NumberTheory.LucasLeonardoPStrideSum
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryRelation
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryConvolution
public import MathlibExt.NumberTheory.LeonardoPAuxiliarySums
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger
public import MathlibExt.NumberTheory.LeonardoPStrideSum
public import MathlibExt.NumberTheory.LeonardoPTilingsCardLeonardoPTilings
public import MathlibExt.NumberTheory.LucasLeonardoPHyperIncomplete
public import MathlibExt.NumberTheory.LucasLeonardoBraceletCount
public import MathlibExt.NumberTheory.LeonardoPHomogeneous
public import MathlibExt.NumberTheory.LeonardoPHyperSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Recurrence for incomplete Lucas–Leonardo p-numbers

`MetaMathlibExt.incompleteLucasLeonardoP_succ` follows by applying Pascal's rule to
the two ordinary binomial sums obtained from the weighted sum.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private def chooseSum (p n k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), ((n - p * i).choose i : ℚ)

private theorem weighted_choose_eq (p n i : ℕ) (hn : 0 < n) :
    (n : ℚ) / ((n - p * i : ℕ) : ℚ) * ((n - p * i).choose i : ℚ) =
      (p + 1) * ((n - p * i).choose i : ℚ) - p * ((n - 1 - p * i).choose i : ℚ) := by
  by_cases hi : i ≤ n - p * i
  · have hpos : 0 < n - p * i := by
      by_cases h : i = 0
      · simpa [h] using hn
      · omega
    obtain ⟨a, ha⟩ : ∃ a, n - p * i = a + 1 := ⟨n - p * i - 1, by omega⟩
    rw [ha] at hi
    have hchoose := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq a i)
    push_cast [Nat.cast_sub hi] at hchoose
    have htotal : (n : ℚ) = (a : ℚ) + 1 + (p : ℚ) * i := by
      exact_mod_cast (show n = a + 1 + p * i by omega)
    have ha₀ : (a : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    rw [show n - 1 - p * i = a by omega, ha, Nat.cast_add, Nat.cast_one, htotal]
    field_simp [ha₀]
    linear_combination (p : ℚ) * hchoose
  · have hprev : n - 1 - p * i < i := by omega
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), Nat.choose_eq_zero_of_lt hprev]

private theorem incompleteLucasLeonardoP_eq_chooseSum (p n k : ℕ) (hn : 0 < n) :
    incompleteLucasLeonardoP p n k =
      (p + 1) * ((p + 1) * chooseSum p n k - p * chooseSum p (n - 1) k) - p := by
  unfold incompleteLucasLeonardoP chooseSum
  simp_rw [weighted_choose_eq p n _ hn]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem chooseSum_succ (p n k : ℕ) (hn : p < n) :
    chooseSum p n (k + 1) = chooseSum p (n - 1) (k + 1) + chooseSum p (n - p - 1) k := by
  have pascal (i : ℕ) :
      (n - p * (i + 1)).choose (i + 1) =
        (n - p - 1 - p * i).choose i + (n - 1 - p * (i + 1)).choose (i + 1) := by
    rw [Nat.mul_succ, show n - p - 1 - p * i = n - (p * i + p) - 1 by omega,
      show n - 1 - (p * i + p) = n - (p * i + p) - 1 by omega]
    by_cases h : 0 < n - (p * i + p)
    · exact Nat.choose_succ_right _ _ h
    · have hi : i ≠ 0 := by
        rintro rfl
        exact h (by simpa using Nat.sub_pos_of_lt hn)
      rw [show n - (p * i + p) = 0 by omega]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  unfold chooseSum
  rw [Finset.sum_range_succ' _ (k + 1),
    Finset.sum_range_succ' (fun i => ((n - 1 - p * i).choose i : ℚ)) (k + 1)]
  simp only [pascal, Nat.cast_add, Finset.sum_add_distrib, Nat.choose_zero_right, Nat.cast_one]
  ac_rfl

end Helpers

/-- **Recurrence for incomplete Lucas-Leonardo p-numbers.** For natural numbers $p \ge 1$,
$n > p + 1$ and $k \le \lfloor n/(p+1) \rfloor$, the incomplete Lucas-Leonardo $p$-numbers
$R_{p,m}(j)$ satisfy
$$
R_{p,n}(k + 1) = R_{p,n-1}(k + 1) + R_{p,n-p-1}(k) + p.
$$

At $n = p + 1$ the term $R_{p,0}(k)$ would contain the undefined summand
$\frac{0}{0} \binom{0}{0}$, so that case is excluded.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 17. -/
public theorem incompleteLucasLeonardoP_succ (p n k : ℕ) (hp : 1 ≤ p)
    (hn : p + 1 < n) (hk : k ≤ n / (p + 1)) :
    incompleteLucasLeonardoP p n (k + 1) =
      incompleteLucasLeonardoP p (n - 1) (k + 1) + incompleteLucasLeonardoP p (n - p - 1) k +
        p
    := by
  have h := congrArg (Int.cast : ℤ → ℚ) (incompleteLeonardoP_succ p n k hp (by omega) hk)
  simp only [incompleteLeonardoP, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_one, Int.cast_sum] at h
  change ((p : ℚ) + 1) * chooseSum p n (k + 1) - p =
    (((p : ℚ) + 1) * chooseSum p (n - 1) (k + 1) - p) +
      (((p : ℚ) + 1) * chooseSum p (n - p - 1) k - p) + p at h
  -- The same cutoff can exceed the quotient at the preceding index.
  have hprev := chooseSum_succ p (n - 1) k (by omega)
  rw [incompleteLucasLeonardoP_eq_chooseSum p n _ (by omega),
    incompleteLucasLeonardoP_eq_chooseSum p (n - 1) _ (by omega),
    incompleteLucasLeonardoP_eq_chooseSum p (n - p - 1) _ (by omega),
    show n - p - 1 - 1 = n - 1 - p - 1 by omega]
  linear_combination ((p : ℚ) + 1) * h - (((p : ℚ) + 1) * p) * hprev

end

end MetaMathlibExt
