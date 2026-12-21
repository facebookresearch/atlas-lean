/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Growth bound for the degree of accessibility

Let $r \ge 2$ and let $D$ be the range of a strictly increasing sequence $(d_n)_{n \ge 0}$ of
positive integers. If $d_{n+1} \ge (2 + 1/(r-1) + \delta)d_n$ for some $\delta > 0$ and every
$n \ge N-1$, where $N \ge 1$, then $D$ is not $r$-accessible. We nest closed intervals to find a
scale for the tail, then use the initial interval to control the finitely many earlier gaps.

## References

* Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
  pp. 1–23, Theorem 1 (pp. 2, 7–8) and Theorem 12 (p. 9). The coloring step uses
  `coloring_avoids_diffsequence_of_fractional_bounds` in `MathlibExt.Combinatorics.AccessibleSets`.
* Artūras Dubickas, *On the fractional parts of lacunary sequences*, Mathematica Scandinavica 99
  (2006), pp. 136–146, §3, for the nested-interval construction noted by Quester.
* Quester also compares the argument to I. Z. Ruzsa, Z. Tuza, and M. Voigt,
  *Distance Graphs with Finite Chromatic Number*, Journal of Combinatorial Theory, Series B 85
  (2002), pp. 181–187, Theorem 2.
* For the two-color case in ATLAS, see `not_two_accessible_of_growth` and its scale construction
  in `MathlibExt.Combinatorics.AccessibleSetsGrowth` (Quester, Corollary 1).
-/

namespace MetaMathlibExt

/-- **Growth bound for the degree of accessibility.** Let $r \ge 2$, let $d_0 < d_1 < d_2 < \cdots$
be a strictly increasing sequence of natural numbers with $d_0 > 0$, and let
$D = \{d_n : n \ge 0\}$. If there are a real number $\delta > 0$ and an integer $N \ge 1$ such that
$d_{n+1} \ge \left(2 + \frac{1}{r-1} + \delta\right) d_n$ for every $n \ge N - 1$, then $D$ is not
$r$-accessible.

In the paper's terms, the degree of accessibility of $D$ is at most $r - 1$; the enumeration here
starts at index $0$, so $d_n$ is the paper's $d_{n+1}$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 1. -/
public theorem accessibility_degree_growth_bound (r : ℕ) (D : Set ℕ)
    (d : ℕ → ℕ) (hr : 2 ≤ r) (hmono : StrictMono d)
    (hD : D = Set.range d) (hd0 : 0 < d 0) (δ : ℝ) (hδ : 0 < δ)
    (N : ℕ) (hN : 0 < N)
    (hgrowth : ∀ n : ℕ, N ≤ n + 1 →
      (d (n + 1) : ℝ) ≥
        (2 + (((r - 1 : ℕ) : ℝ)⁻¹) + δ) * (d n : ℝ)) :
    ¬ IsRAccessible r D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let q (n : ℕ) : ℝ := d (m + n)
  have hd (n : ℕ) : 1 ≤ (d n : ℝ) := by
    exact_mod_cast hd0.trans_le (hmono.monotone (Nat.zero_le n))
  have hq (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hd (m + n))
  let t : ℝ := ((r - 1 : ℕ) : ℝ)
  let U : ℝ := t / r
  let C : ℝ := 2 + t⁻¹ + δ
  let ε : ℝ := U * δ / C
  have ht : 0 < t := by
    dsimp only [t]
    exact_mod_cast (show 0 < r - 1 by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have htadd : t + 1 = (r : ℝ) := by
    dsimp only [t]
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ r by omega)
  have hU : 0 < U := div_pos ht hr'
  have hU₁ : U < 1 := (div_lt_one hr').2 (by linarith only [htadd])
  have hC : 0 < C := by dsimp only [C]; positivity
  have hε : 0 < ε := div_pos (mul_pos hU hδ) hC
  -- This choice of width lets the scaled interval accommodate rounding and the new interval.
  have hUi : U * (1 + t⁻¹) = 1 := by
    dsimp only [U]
    rw [div_mul_eq_mul_div, div_eq_iff hr'.ne', mul_add, mul_one, mul_inv_cancel₀ ht.ne',
      htadd, one_mul]
  have hwidth : (U - ε) * C = 1 + U := calc
    (U - ε) * C = U * (1 + t⁻¹) + U + U * δ - ε * C := by dsimp only [C]; ring
    _ = 1 + U := by rw [hUi, div_mul_cancel₀ (U * δ) hC.ne', add_sub_cancel_right]
  have hspan : 0 < U - ε := by
    apply pos_of_mul_pos_left (b := C) _ hC.le
    rw [hwidth]
    positivity
  -- Round up after subtracting ε so that the next left endpoint is at least the current one.
  let z : ℕ → ℤ := Nat.rec 0 fun n (j : ℤ) => ⌈((j : ℝ) + ε) / q n * q (n + 1) - ε⌉
  let lo (n : ℕ) : ℝ := (Int.cast (z n) + ε) / q n
  let hi (n : ℕ) : ℝ := (Int.cast (z n) + U) / q n
  let I (n : ℕ) := Set.Icc (lo n) (hi n)
  have hnest (n : ℕ) : I (n + 1) ⊆ I n := by
    refine Set.Icc_subset_Icc ?_ ?_
    · apply (le_div_iff₀ (hq (n + 1))).2
      have hceil : lo n * q (n + 1) - ε ≤ (z (n + 1) : ℝ) := Int.le_ceil _
      linarith only [hceil]
    · apply (div_le_iff₀ (hq (n + 1))).2
      have hlen : 1 + U ≤ (hi n - lo n) * q (n + 1) := by
        dsimp only [hi, lo]
        rw [← sub_div, add_sub_add_left_eq_sub, div_mul_eq_mul_div]
        apply (le_div_iff₀ (hq n)).2
        rw [← hwidth, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hgrowth (m + n) (by omega)) hspan.le
      have hceil : (z (n + 1) : ℝ) < lo n * q (n + 1) - ε + 1 := Int.ceil_lt_add_one _
      linarith only [hceil, hlen, hε]
  have hne (n : ℕ) : (I n).Nonempty := Set.nonempty_Icc.mpr
    (div_le_div_of_nonneg_right (add_le_add_right (sub_pos.mp hspan).le _) (hq n).le)
  obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I hnest hne isCompact_Icc (fun _ => isClosed_Icc)
  have hb (n : ℕ) : α ∈ I n := Set.mem_iInter.mp hα n
  have hα₀ : α ∈ Set.Icc (ε / q 0) (U / q 0) := by simpa [I, lo, hi, z] using hb 0
  have hαpos : 0 < α := (div_pos hε (hq 0)).trans_le hα₀.1
  have hfrac (n : ℕ) : Int.fract (α * (d n : ℝ)) ∈ Set.Icc (min α ε) U := by
    by_cases h : m ≤ n
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hl : Int.cast (z j) + ε ≤ α * q j := (div_le_iff₀ (hq j)).1 (hb j).1
      have hu : α * q j ≤ Int.cast (z j) + U := (le_div_iff₀ (hq j)).1 (hb j).2
      have hlow : ε ≤ α * q j - Int.cast (z j) := by linarith only [hl]
      have hupp : α * q j - Int.cast (z j) ≤ U := by linarith only [hu]
      change Int.fract (α * q j) ∈ Set.Icc (min α ε) U
      rw [← Int.fract_sub_intCast (α * q j) (z j),
        Int.fract_eq_self.mpr ⟨hε.le.trans hlow, hupp.trans_lt hU₁⟩]
      exact ⟨(min_le_right ..).trans hlow, hupp⟩
    · -- The initial interval already gives upper and lower bounds for the unwrapped prefix.
      have hl : α ≤ α * (d n : ℝ) := le_mul_of_one_le_right hαpos.le (hd n)
      have hdq : (d n : ℝ) ≤ q 0 := by
        simpa [q] using (show (d n : ℝ) ≤ (d m : ℝ) by
          exact_mod_cast hmono.monotone (le_of_not_ge h))
      have hu : α * (d n : ℝ) ≤ U :=
        (mul_le_mul_of_nonneg_left hdq hαpos.le).trans ((le_div_iff₀ (hq 0)).1 hα₀.2)
      rw [Int.fract_eq_self.mpr ⟨hαpos.le.trans hl, hu.trans_lt hU₁⟩]
      exact ⟨(min_le_left ..).trans hl, hu⟩
  obtain ⟨c, hc⟩ := coloring_avoids_diffsequence_of_fractional_bounds r (by omega)
    D d hmono hD hd0 α (min α ε) (lt_min hαpos hε) hfrac
  exact fun h => hc ((isRAccessible_iff r D).1 h |>.2.2 c _ (Nat.le_add_left 1 _))

end MetaMathlibExt
