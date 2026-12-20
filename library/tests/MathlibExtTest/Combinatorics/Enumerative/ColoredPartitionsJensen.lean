/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Polynomial MetaMathlibExt MetaMathlibExt.ColoredPartitionsJensen

-- Ordinary partitions (`r = 1`), degree two: the quadratic Jensen polynomials of `p(n)` are
-- eventually real-rooted.
example : ∀ᶠ n in atTop,
    (∑ j ∈ Finset.range 3, C (((2 : ℕ).choose j : ℝ) *
        ((∑ x ∈ Finset.Nat.antidiagonalTuple 1 (n + j),
          ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).roots.card =
      (∑ j ∈ Finset.range 3, C (((2 : ℕ).choose j : ℝ) *
        ((∑ x ∈ Finset.Nat.antidiagonalTuple 1 (n + j),
          ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).natDegree :=
  eventually_jensen_hyperbolic_coloredPartitions (r := 1) le_rfl (d := 2) (by norm_num)

-- The bridge accepts a sequence whose log-ratio is bounded below but whose expansion has no
-- positive `A`: in degree one every sequence has the expansion, here `α n = 2⁻ⁿ`.
example : ∀ᶠ n in atTop,
    (∑ j ∈ Finset.range 2, C (((1 : ℕ).choose j : ℝ) * (2 : ℝ)⁻¹ ^ (n + j)) * X ^ j).roots.card =
      (∑ j ∈ Finset.range 2, C (((1 : ℕ).choose j : ℝ) * (2 : ℝ)⁻¹ ^ (n + j)) *
        X ^ j).natDegree :=
  (hasLogRatioExpansion_of_le_one _ le_rfl).eventually_card_roots le_rfl
    (Eventually.of_forall fun _ => by positivity)
    ⟨1, Eventually.of_forall fun n => by
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
      have := Real.log_two_lt_d9
      rw [Real.log_inv]
      linarith⟩

-- Direct check of `newtonPoly` on shifted quadratic data `L m = m²`, `d = 2`, `n = 3`:
-- the first two forward differences at `3` are `7` and `2`, giving `X² + 6X`, which is `16` at `2`.
example : (newtonPoly (fun m : ℕ => (m : ℝ) ^ 2) 2 3).eval 2 = 16 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, newtonPoly,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
  simp only [eval_add, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, fwdDiff]
  norm_num [Nat.descFactorial, Nat.factorial]

private lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have h1 : MonotoneOn (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun t ht => ne_of_gt (by change 0 < 1 + t; linarith [Set.mem_Ici.1 ht])).sub
        (continuous_id.sub (continuous_pow 2 |>.div_const 2)).continuousOn)
    · intro t ht
      have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
      have ht1 : 0 < 1 + t := by linarith
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
        simpa [one_div] using (hasDerivAt_id t |>.const_add 1 |>.log ht1.ne')
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact (hlog.sub ((hasDerivAt_id t).sub hp2)).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
      have ht1 : 0 < 1 + t := by linarith
      have hnum : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp; ring
      rw [hnum]
      positivity
  have h2 : MonotoneOn (fun t : ℝ => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t))
      (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact (((continuous_id.sub (continuous_pow 2 |>.div_const 2)).add
        (continuous_pow 3 |>.div_const 3)).continuousOn.sub
        (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          fun t ht => ne_of_gt (by change 0 < 1 + t; linarith [Set.mem_Ici.1 ht])))
    · intro t ht
      have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
      have ht1 : 0 < 1 + t := by linarith
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
        simpa [one_div] using (hasDerivAt_id t |>.const_add 1 |>.log ht1.ne')
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      exact ((((hasDerivAt_id t).sub hp2).add hp3).sub hlog).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
      have ht1 : 0 < 1 + t := by linarith
      have hnum : (1 - t + t ^ 2) - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp; ring
      rw [hnum]
      positivity
  have h10 := h1 (Set.self_mem_Ici) hx hx
  have h20 := h2 (Set.self_mem_Ici) hx hx
  simp only [add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h10 h20
  exact ⟨by linarith, by linarith⟩

-- Direct degree-two client of `hasLogRatioExpansion_of_Icc_one` with nonzero `g 2`:
-- for `α(n) = u = n + 1`, take `A = 1/u`, `δ² = 1/(2u²) + 1/u³`, and `g 2 = 1/u³ = o(δ²)`,
-- so the supplied quadratic coefficient is `−1/(2u²)` and the expansion holds for `k = 0, 1, 2`.
example : HasLogRatioExpansion (fun n : ℕ => (n : ℝ) + 1) 2 := by
  let u : ℕ → ℝ := fun n => (n : ℝ) + 1
  let A : ℕ → ℝ := fun n => 1 / u n
  let δ : ℕ → ℝ := fun n => Real.sqrt (1 / (2 * u n ^ 2) + 1 / u n ^ 3)
  let g : ℕ → ℕ → ℝ := fun i n => if i = 2 then 1 / u n ^ 3 else 0
  have hu : ∀ n, 0 < u n := fun n => by positivity
  have hδ2 : ∀ n, δ n ^ 2 = 1 / (2 * u n ^ 2) + 1 / u n ^ 3 := fun n =>
    Real.sq_sqrt (by positivity)
  have hδpos : ∀ n, 0 < δ n := fun n => Real.sqrt_pos.2 (by positivity)
  have hu_tend : Tendsto (fun n => 1 / u n) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : Tendsto δ atTop (nhds 0) := by
    have hsq : Tendsto (fun n => 1 / (2 * u n ^ 2) + 1 / u n ^ 3) atTop (nhds 0) := by
      have h2 : Tendsto (fun n => 1 / (2 * u n ^ 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (hu_tend.pow 2).div_const 2
      have h3 : Tendsto (fun n => 1 / u n ^ 3) atTop (nhds 0) := by
        simpa [div_pow, one_pow] using hu_tend.pow 3
      simpa using h2.add h3
    simpa [δ] using hsq.sqrt
  have ho3 : (fun n => 1 / u n ^ 3) =o[atTop] (fun n => δ n ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hu_tend.eventually (gt_mem_nhds (by positivity : 0 < c / 2))] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / u n ^ 3),
      abs_of_pos (pow_pos (hδpos n) 2), hδ2 n]
    have h1 : 1 / (2 * u n ^ 2) ≤ 1 / (2 * u n ^ 2) + 1 / u n ^ 3 := by
      linarith [show (0 : ℝ) ≤ 1 / u n ^ 3 by positivity]
    have h2 : 1 / u n ^ 3 ≤ c * (1 / (2 * u n ^ 2)) := by
      have hmul : 1 / u n * (1 / u n ^ 2) ≤ (c / 2) * (1 / u n ^ 2) :=
        mul_le_mul_of_nonneg_right hn.le (by positivity)
      have hun : u n ≠ 0 := (hu n).ne'
      calc 1 / u n ^ 3 = 1 / u n * (1 / u n ^ 2) := by field_simp
        _ ≤ (c / 2) * (1 / u n ^ 2) := hmul
        _ = c * (1 / (2 * u n ^ 2)) := by field_simp
    nlinarith
  refine hasLogRatioExpansion_of_Icc_one (α := u) (d := 2) (A := A) (δ := δ) (g := g)
    hδ hδpos ?_ ?_
  · intro i hi
    have hi' : i = 1 ∨ i = 2 := by rw [Finset.mem_Icc] at hi; omega
    rcases hi' with rfl | rfl
    · simp [g]
    · simpa [g] using ho3
  · intro j _hj
    have hsum : ∀ n, A n * (j : ℝ) - δ n ^ 2 * (j : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 1 2, g i n * (j : ℝ) ^ i =
        (j : ℝ) / u n - ((j : ℝ) / u n) ^ 2 / 2 := by
      intro n
      have hun : u n ≠ 0 := (hu n).ne'
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2), hδ2 n]
      simp only [A, g, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide]
      field_simp
      ring
    have hbound : (fun n => Real.log (u (n + j) / u n) -
        (A n * (j : ℝ) - δ n ^ 2 * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 1 2, g i n * (j : ℝ) ^ i))
        =O[atTop] (fun n => 1 / u n ^ 3) := by
      refine Asymptotics.IsBigO.of_bound ((j : ℝ) ^ 3 / 3) (Eventually.of_forall fun n => ?_)
      rw [hsum n, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / u n ^ 3)]
      have hrat : u (n + j) / u n = 1 + (j : ℝ) / u n := by
        have hun : u n ≠ 0 := (hu n).ne'
        simp only [u, Nat.cast_add]
        field_simp
        ring
      rw [hrat]
      have ⟨hlo, hhi⟩ := log_one_add_bounds (x := (j : ℝ) / u n) (by positivity)
      rw [abs_of_nonneg (by linarith)]
      have hun : u n ≠ 0 := (hu n).ne'
      calc Real.log (1 + (j : ℝ) / u n) - ((j : ℝ) / u n - ((j : ℝ) / u n) ^ 2 / 2)
          ≤ ((j : ℝ) / u n) ^ 3 / 3 := by linarith
        _ = (j : ℝ) ^ 3 / 3 * (1 / u n ^ 3) := by field_simp
    exact hbound.trans_isLittleO ho3

private lemma card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  let p1 : Nat.Partition 2 := ⟨{2}, by decide, by decide⟩
  let p2 : Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {p1, p2} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h2 : (2 : ℕ) ∈ q.parts
    · left
      apply Nat.Partition.ext
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
      have hsum : s.sum = 0 := by
        have := q.parts_sum
        rw [hs, Multiset.sum_cons] at this
        omega
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hxpos : 0 < x := q.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
        have hle : x ≤ s.sum := Multiset.le_sum_of_mem hx
        omega
      simp [p1, hs, hs0]
    · right
      apply Nat.Partition.ext
      have hall : ∀ x ∈ q.parts, x = 1 := by
        intro x hx
        have hpos : 0 < x := q.parts_pos hx
        have hle : x ≤ 2 := q.parts_sum ▸ Multiset.le_sum_of_mem hx
        have hne2 : x ≠ 2 := fun h => h2 (h ▸ hx)
        omega
      have hrep := Multiset.eq_replicate_card.mpr hall
      have hcard : q.parts.card = 2 := by
        have := congrArg Multiset.sum hrep
        rw [q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
        exact this.symm
      rw [hrep, hcard]
      decide
  rw [← Finset.card_univ, huniv, Finset.card_pair]
  intro h
  have := congrArg (fun p : Nat.Partition 2 => Multiset.count 2 p.parts) h
  simp [p1, p2] at this

private lemma card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  let p1 : Nat.Partition 3 := ⟨{3}, by decide, by decide⟩
  let p2 : Nat.Partition 3 := ⟨{2, 1}, by decide, by decide⟩
  let p3 : Nat.Partition 3 := ⟨{1, 1, 1}, by decide, by decide⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {p1, p2, p3} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h3 : (3 : ℕ) ∈ q.parts
    · left
      apply Nat.Partition.ext
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h3
      have hsum : s.sum = 0 := by
        have := q.parts_sum
        rw [hs, Multiset.sum_cons] at this
        omega
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hxpos : 0 < x := q.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
        have hle : x ≤ s.sum := Multiset.le_sum_of_mem hx
        omega
      simp [p1, hs, hs0]
    · by_cases h2 : (2 : ℕ) ∈ q.parts
      · right; left
        apply Nat.Partition.ext
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
        have hsum : s.sum = 1 := by
          have := q.parts_sum
          rw [hs, Multiset.sum_cons] at this
          omega
        have hall : ∀ x ∈ s, x = 1 := by
          intro x hx
          have hpos : 0 < x := q.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
          have hle : x ≤ s.sum := Multiset.le_sum_of_mem hx
          omega
        have hrep := Multiset.eq_replicate_card.mpr hall
        have hcard : s.card = 1 := by
          have := congrArg Multiset.sum hrep
          rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          exact this.symm
        rw [hs, hrep, hcard]
        decide
      · right; right
        apply Nat.Partition.ext
        have hall : ∀ x ∈ q.parts, x = 1 := by
          intro x hx
          have hpos : 0 < x := q.parts_pos hx
          have hle : x ≤ 3 := q.parts_sum ▸ Multiset.le_sum_of_mem hx
          have hne3 : x ≠ 3 := fun h => h3 (h ▸ hx)
          have hne2 : x ≠ 2 := fun h => h2 (h ▸ hx)
          omega
        have hrep := Multiset.eq_replicate_card.mpr hall
        have hcard : q.parts.card = 3 := by
          have := congrArg Multiset.sum hrep
          rw [q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          exact this.symm
        rw [hrep, hcard]
        decide
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have := congrArg (fun p : Nat.Partition 3 => Multiset.count 2 p.parts) h
    simp [p2, p3] at this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg (fun p : Nat.Partition 3 => Multiset.count 3 p.parts) h
      simp [p1, p2] at this
    · intro h
      have := congrArg (fun p : Nat.Partition 3 => Multiset.count 3 p.parts) h
      simp [p1, p3] at this

-- Concrete numerical check of the `r`-colored partition count: `C_2(3) = 10`
-- (`p(0)p(3) + p(1)p(2) + p(2)p(1) + p(3)p(0) = 1·3 + 1·2 + 2·1 + 3·1 = 10`).
example : cnt 2 3 = 10 := by
  have hsum : cnt 2 3 = ∑ a ∈ Finset.range 4,
      Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition (3 - a)) := by
    unfold cnt
    refine Finset.sum_bij (fun x _ => x 0) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hx
      rw [Finset.mem_range]
      omega
    · intro x hx y hy hxy
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hx hy
      ext i
      fin_cases i
      · exact hxy
      · dsimp; omega
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨![a, 3 - a], ?_, rfl⟩
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
      simp; omega
    · intro x hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hx
      rw [Fin.prod_univ_two, show x 1 = 3 - x 0 by omega]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide, Nat.sub_self,
    Fintype.card_unique, card_partition_two, card_partition_three]
