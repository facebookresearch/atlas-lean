/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distinct consecutive sums of permutations (Erdős Problem 34)

The alternating permutation $1,n,2,n-1,\ldots$ gives a quadratic lower bound on the number
of distinct consecutive sums along $n=4m$ with $m>0$. Thus the maximum over permutations of
$\{1,\ldots,n\}$ is not $o(n^2)$. We use the construction in Konieczny's Proposition 1.1,
restricting to a family of odd-length intervals with both endpoints at odd one-based positions.

## References

* N. Hegyvári, *On consecutive sums in sequences*, Acta Mathematica Hungarica 48 (1986),
  193–200. The earlier counterexample is explained in Konieczny, Section 1.5.
* Jakub Konieczny, *On consecutive sums in permutations*, Journal of Combinatorics 12 (2021),
  413–477, Question 1 and Proposition 1.1, https://doi.org/10.4310/joc.2021.v12.n3.a3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PermutationConsecutiveSumsErdosProblem34Wanted

open Filter

/-- `S(π)`: the number of distinct consecutive sums `π(u) + ⋯ + π(v)`, `1 ≤ u ≤ v ≤ n`, of a
permutation `π` of `{1, …, n}` (position `i : Fin n` holds the value `p i + 1`). -/
def consecutiveSumCount (n : ℕ) (p : Equiv.Perm (Fin n)) : ℕ :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≤ q.2).image
    fun q => ∑ i ∈ Finset.Icc q.1 q.2, ((p i : ℕ) + 1)).card

/-- Erdős Problem 34: `S(π) = o(n²)` for all `π ∈ S_n`, i.e. `max_{π ∈ S_n} S(π) = o(n²)`. -/
def consecutiveSumCountLittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : Equiv.Perm (Fin n),
    (consecutiveSumCount n p : ℝ) ≤ ε * n ^ 2

/-- **Lower bound from a family of distinct sums.** If a finite type indexes nonempty intervals
of a permutation and their sums are pairwise distinct, its cardinality is a lower bound for
`consecutiveSumCount`. -/
theorem le_consecutiveSumCount_of_injective {n : ℕ} {ι : Type*} [Fintype ι]
    (p : Equiv.Perm (Fin n)) (ends : ι → Fin n × Fin n)
    (hends : ∀ k, (ends k).1 ≤ (ends k).2)
    (hinj : Function.Injective fun k => ∑ i ∈ Finset.Icc (ends k).1 (ends k).2, ((p i : ℕ) + 1)) :
    Fintype.card ι ≤ consecutiveSumCount n p := by
  classical
  unfold consecutiveSumCount
  rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨ends k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hends k⟩, rfl⟩

-- The permutation values are zero-based, just like the indices.
private def alternatingValue (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else n - 1 - i / 2

private theorem alternatingValue_even (n k : ℕ) : alternatingValue n (2 * k) = k := by
  simp [alternatingValue, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]

private theorem alternatingValue_odd (n k : ℕ) :
    alternatingValue n (2 * k + 1) = n - 1 - k := by
  simp [alternatingValue, show (2 * k + 1) / 2 = k by omega]

private noncomputable def alternatingPerm (m : ℕ) : Equiv.Perm (Fin (4 * m)) := by
  let f (i : Fin (4 * m)) : Fin (4 * m) :=
    ⟨alternatingValue (4 * m) i, by
      have hi := i.isLt
      unfold alternatingValue
      split <;> omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : alternatingValue (4 * m) i = alternatingValue (4 * m) j :=
      congrArg Fin.val hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    -- Even positions map to the lower half, odd positions to the upper half.
    unfold alternatingValue at heq
    split at heq <;> split at heq <;> omega
  exact Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩

-- Pair the first `2*d` positions and leave the final even position unpaired.
private theorem sum_alternatingValue (n a d : ℕ) (h : 2 * (a + d) < n) :
    ∑ i ∈ Finset.Ico (2 * a) (2 * (a + d) + 1), (alternatingValue n i + 1) =
      d * (n + 1) + (a + d + 1) := by
  induction d with
  | zero => simp [alternatingValue_even]
  | succ d ih =>
    have hs : 2 * (a + (d + 1)) + 1 = (2 * (a + d) + 1) + 1 + 1 := by omega
    have he : 2 * (a + d) + 1 + 1 = 2 * (a + d + 1) := by omega
    rw [hs, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      ih (by omega), alternatingValue_odd, he, alternatingValue_even, Nat.add_mul]
    omega

private theorem sum_alternatingPerm (m a b : ℕ) (hab : a ≤ b) (hb : 2 * b < 4 * m) :
    ∑ i ∈ Finset.Icc (⟨2 * a, by omega⟩ : Fin (4 * m)) ⟨2 * b, hb⟩,
        ((alternatingPerm m i : ℕ) + 1) = (b - a) * (4 * m + 1) + (b + 1) := by
  calc
    _ = ∑ i ∈ Finset.Ico (2 * a) (2 * b + 1), (alternatingValue (4 * m) i + 1) := by
      refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        have h := Finset.mem_Icc.mp hi
        exact Finset.mem_Ico.mpr ⟨h.1, Nat.lt_succ_of_le h.2⟩
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro i hi
        obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_Icc.mpr ⟨hl, Nat.le_of_lt_succ hr⟩, rfl⟩
    _ = _ := by
      have h := Nat.add_sub_of_le hab
      simpa only [h] using sum_alternatingValue (4 * m) a (b - a) (by omega)

private theorem sq_le_consecutiveSumCount_alternating (m : ℕ) :
    m ^ 2 ≤ consecutiveSumCount (4 * m) (alternatingPerm m) := by
  let ends (k : Fin m × Fin m) : Fin (4 * m) × Fin (4 * m) :=
    (⟨2 * (k.1 : ℕ), by have := k.1.isLt; omega⟩,
      ⟨2 * (m + (k.2 : ℕ)), by have := k.2.isLt; omega⟩)
  have hends (k : Fin m × Fin m) : (ends k).1 ≤ (ends k).2 := by
    change 2 * (k.1 : ℕ) ≤ 2 * (m + (k.2 : ℕ))
    have := k.1.isLt
    omega
  have hsum (k : Fin m × Fin m) :
      ∑ i ∈ Finset.Icc (ends k).1 (ends k).2, ((alternatingPerm m i : ℕ) + 1) =
        (m + (k.2 : ℕ) - (k.1 : ℕ)) * (4 * m + 1) + (m + (k.2 : ℕ) + 1) := by
    have := k.1.isLt
    exact sum_alternatingPerm m k.1 (m + (k.2 : ℕ)) (by omega) (ends k).2.isLt
  have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [Fintype.card_prod, pow_two]
  rw [← hcard]
  apply le_consecutiveSumCount_of_injective (alternatingPerm m) ends hends
  intro k l hkl
  change (∑ i ∈ Finset.Icc (ends k).1 (ends k).2, ((alternatingPerm m i : ℕ) + 1)) =
    ∑ i ∈ Finset.Icc (ends l).1 (ends l).2, ((alternatingPerm m i : ℕ) + 1) at hkl
  rw [hsum k, hsum l] at hkl
  have hk₁ := k.1.isLt
  have hl₁ := l.1.isLt
  have hk₂ := k.2.isLt
  have hl₂ := l.2.isLt
  -- The remainder identifies the right endpoint, and then the quotient identifies the left.
  have hrem := congrArg (fun s : ℕ => s % (4 * m + 1)) hkl
  simp only [Nat.mul_add_mod_of_lt (show m + (k.2 : ℕ) + 1 < 4 * m + 1 by omega),
    Nat.mul_add_mod_of_lt (show m + (l.2 : ℕ) + 1 < 4 * m + 1 by omega)] at hrem
  have hright : (k.2 : ℕ) = (l.2 : ℕ) := by omega
  rw [hright] at hkl
  have hquot := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hkl)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext hright)

/--
Resolved false: Hegyvári constructed permutations with `S(π) ≥ (1/18 + o(1)) n²`, and Konieczny
showed that a random permutation has `((1 + e^{-2})/4 + o(1)) n²` distinct consecutive sums with
high probability. erdosproblems.com/34 lists the problem as disproved. Source: T. F. Bloom, Erdős
Problems, Problem #34, https://www.erdosproblems.com/34 (status DISPROVED (LEAN)); resolution: N.
Hegyvári, On consecutive sums in sequences, Acta Math. Hungar. (1986), 193-200; J. Konieczny, On
consecutive sums in permutations, Journal of Combinatorics 12 (2021), 413–477, Proposition 1.1.
-/
theorem consecutiveSumCountLittleO_refuted : ¬ consecutiveSumCountLittleO := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (1 / 32) (by norm_num))
  let m := N + 1
  have hm : 0 < m := Nat.succ_pos N
  have hupper := hN (4 * m) (by dsimp [m]; omega) (alternatingPerm m)
  have hlower : (m : ℝ) ^ 2 ≤ consecutiveSumCount (4 * m) (alternatingPerm m) := by
    exact_mod_cast sq_le_consecutiveSumCount_alternating m
  have hhalf : (1 / 32 : ℝ) * ((4 * m : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 / 2 := by
    push_cast
    ring
  rw [hhalf] at hupper
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact (not_lt_of_ge (hlower.trans hupper)) (div_lt_self (pow_pos hmR _) (by norm_num))

end MathlibExt.NumberTheory.PermutationConsecutiveSumsErdosProblem34Wanted
