/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens

/-!
# Almost covering systems with moduli in a short range (Erdős Problem 27)

Erdős Problem 27: an `ε`-almost covering system is a set of congruences `a_i (mod n_i)` with
distinct moduli `n₁ < ⋯ < n_k` whose uncovered integers have density at most `ε`. Is there `C > 1`
such that for every `ε > 0` and `N ≥ 1` there is an `ε`-almost covering system with `N ≤ n₁ < ⋯ <
n_k ≤ C N`?

`almostCoveringInShortRange` states that there is, and `almostCoveringInShortRange_refuted` proves
that there is not.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AlmostCoveringShortRangeErdosProblem27Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #27, https://www.erdosproblems.com/27 (status
DISPROVED). UnsolvedMath record UM-30006688 (`EP-27`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A system is a finite set `S` of distinct moduli with one residue `a n` for each `n ∈ S`. When all
moduli are positive, the uncovered set is periodic modulo `∏_{n ∈ S} n`, so its density is its
proportion in one period (not proved here). No formal-conjectures statement exists for 27.
-/

open Classical in
/-- The proportion of the integers in `[0, ∏_{n ∈ S} n)` satisfying none of the congruences
`x ≡ a n (mod n)`, `n ∈ S`. When every `n ∈ S` is positive, the uncovered set is periodic modulo
`∏_{n ∈ S} n`, so this is its density (not proved here); if `0 ∈ S` the value is `0`. -/
noncomputable def uncoveredDensity (S : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  (((Finset.range (∏ n ∈ S, n)).filter fun x => ∀ n ∈ S, ¬ (x : ℤ) ≡ a n [ZMOD n]).card : ℝ) /
    ((∏ n ∈ S, n : ℕ) : ℝ)

/-- Erdős Problem 27: there is `C > 1` such that for every `ε > 0` and `N ≥ 1` there is an
`ε`-almost covering system (one congruence `a n (mod n)` for each modulus `n` in a set `S` of
distinct moduli, uncovered density at most `ε`) with all moduli in `[N, C N]`. -/
def almostCoveringInShortRange : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 1 ≤ N →
    ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) ∧
      uncoveredDensity S a ≤ ε

open Finset

/-- In a set of residues stable under a shift coprime to `d`, every class modulo `d` has the same
number of elements. -/
private lemma mul_card_filter_cast_eq {Q d L : ℕ} [NeZero Q] (hd : d ∣ Q) (hL : L.Coprime d)
    {V : Finset (ZMod Q)} (hV : ∀ t : ZMod Q, t + L ∈ V ↔ t ∈ V) (c : ZMod d) :
    d * #{t ∈ V | (t.cast : ZMod d) = c} = #V := by
  have : NeZero d := ⟨fun h => NeZero.ne Q (by simpa [h] using hd)⟩
  have hstep (j : ℕ) (b : ZMod d) :
      #{t ∈ V | (t.cast : ZMod d) = b + j * L} = #{t ∈ V | (t.cast : ZMod d) = b} := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      refine card_nbij' (· - (L : ZMod Q)) (· + (L : ZMod Q)) (fun t ht => ?_) (fun t ht => ?_)
        (fun t _ => sub_add_cancel _ _) (fun t _ => add_sub_cancel_right _ _)
      · simp only [coe_filter, Set.mem_ofPred_eq] at ht ⊢
        refine ⟨(hV _).mp (by simpa using ht.1), ?_⟩
        rw [ZMod.cast_sub hd, ZMod.cast_natCast hd, ht.2]
        push_cast
        ring
      · simp only [coe_filter, Set.mem_ofPred_eq] at ht ⊢
        refine ⟨(hV _).mpr ht.1, ?_⟩
        rw [ZMod.cast_add hd, ZMod.cast_natCast hd, ht.2]
        push_cast
        ring
  have hconst (b : ZMod d) :
      #{t ∈ V | (t.cast : ZMod d) = b} = #{t ∈ V | (t.cast : ZMod d) = c} := by
    have h := hstep ((b - c) * (L : ZMod d)⁻¹).val c
    rwa [ZMod.natCast_zmod_val, mul_assoc, mul_comm (L : ZMod d)⁻¹,
      ZMod.coe_mul_inv_eq_one L hL, mul_one, add_sub_cancel] at h
  rw [card_eq_sum_card_fiberwise (s := V) (f := fun t : ZMod Q => (t.cast : ZMod d)) (t := univ)
    (by simp), sum_congr rfl fun b _ => hconst b]
  simp [ZMod.card]

private lemma mul_card_cast_eq {Q d : ℕ} [NeZero Q] (hd : d ∣ Q) (c : ZMod d) :
    d * #{t : ZMod Q | (t.cast : ZMod d) = c} = Q := by
  have h := mul_card_filter_cast_eq (L := 1) hd (by simp) (V := univ) (by simp) c
  rwa [card_univ, ZMod.card] at h

private lemma lcm_mul_card_le {Q d e : ℕ} [NeZero Q] (hd : d ∣ Q) (he : e ∣ Q) (b : ZMod d)
    (c : ZMod e) :
    d.lcm e * #{t : ZMod Q | (t.cast : ZMod d) = b ∧ (t.cast : ZMod e) = c} ≤ Q := by
  obtain h | ⟨u, hu⟩ :=
    eq_empty_or_nonempty {t : ZMod Q | (t.cast : ZMod d) = b ∧ (t.cast : ZMod e) = c}
  · simp [h]
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
      (mul_card_cast_eq (Nat.lcm_dvd hd he) (u.cast : ZMod (d.lcm e))).le
    simp only [mem_filter, mem_univ, true_and] at hu ht ⊢
    rw [← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff]
    refine Nat.mod_lcm ?_ ?_
    · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_val, ht.1, hu.1]
    · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_val, ht.2, hu.2]

/-- A lower bound for the number of residues avoiding one class modulo each `m i`, in terms of the
pairs of moduli which are not coprime. -/
private lemma mul_prod_sub_sum_le_card {ι : Type*} [DecidableEq ι] {Q : ℕ} [NeZero Q]
    (m : ι → ℕ) (a : ι → ℤ) (A : Finset ι) (hm : ∀ i ∈ A, m i ∣ Q) :
    (Q : ℝ) * (∏ i ∈ A, (1 - 1 / (m i : ℝ)) -
      ∑ i ∈ A, ∑ j ∈ A, if i ≠ j ∧ ¬ (m i).Coprime (m j) then 1 / ((m i : ℝ) * m j) else 0) ≤
      #{t : ZMod Q | ∀ i ∈ A, (t.cast : ZMod (m i)) ≠ a i} := by
  induction A using Finset.induction_on with
  | empty => simp [ZMod.card]
  | insert k A hk ih =>
    have hkQ : m k ∣ Q := hm k (mem_insert_self _ _)
    have hmA (i : ι) (hi : i ∈ A) : m i ∣ Q := hm i (mem_insert_of_mem hi)
    have hpos {n : ℕ} (h : n ∣ Q) : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos h (NeZero.pos Q))
    specialize ih hmA
    set U : Finset (ZMod Q) := {t : ZMod Q | ∀ i ∈ A, (t.cast : ZMod (m i)) ≠ a i} with hU
    set W : Finset (ZMod Q) :=
      {t : ZMod Q | ∀ i ∈ A, (m i).Coprime (m k) → (t.cast : ZMod (m i)) ≠ a i} with hW
    set f : ι → ι → ℝ := fun i j =>
      if i ≠ j ∧ ¬ (m i).Coprime (m j) then 1 / ((m i : ℝ) * m j) else 0 with hf
    set σ := ∑ i ∈ A with ¬ (m i).Coprime (m k), 1 / (m i : ℝ)
    have hf0 (i j : ι) : 0 ≤ f i j := by
      simp only [hf]
      split_ifs <;> positivity
    -- The class of `k` contains exactly `#W / m k` elements of `W`.
    have h1 : (m k : ℝ) * #{t ∈ W | (t.cast : ZMod (m k)) = a k} = #W := by
      have h := mul_card_filter_cast_eq (L := ∏ i ∈ A with (m i).Coprime (m k), m i) hkQ
        (Nat.Coprime.prod_left fun i hi => (mem_filter.mp hi).2) (V := W) (fun t => ?_)
        (a k : ZMod (m k))
      · exact_mod_cast h
      · simp only [hW, mem_filter, mem_univ, true_and]
        refine forall₂_congr fun i hi => forall_congr' fun hc => ?_
        have h0 : ((∏ i ∈ A with (m i).Coprime (m k), m i : ℕ) : ZMod (m i)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem _ (mem_filter.mpr ⟨hi, hc⟩))
        rw [ZMod.cast_add (hmA i hi), ZMod.cast_natCast (hmA i hi), h0, add_zero]
    have h2 : (#W : ℝ) ≤ #U + Q * σ := by
      have hsub : W ⊆ U ∪ {i ∈ A | ¬ (m i).Coprime (m k)}.biUnion
          fun i => {t : ZMod Q | (t.cast : ZMod (m i)) = a i} := by
        intro t ht
        by_cases htU : t ∈ U
        · exact mem_union_left _ htU
        · simp only [hU, mem_filter, mem_univ, true_and, not_forall, not_not] at htU
          obtain ⟨i, hi, hti⟩ := htU
          exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr
            ⟨hi, fun hc => (mem_filter.mp ht).2 i hi hc hti⟩, by simpa using hti⟩)
      refine (Nat.cast_le.mpr ((card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _)))).trans ?_
      push_cast
      rw [mul_sum]
      refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
      have hi' := hmA i (mem_filter.mp hi).1
      rw [mul_one_div, le_div_iff₀ (hpos hi'), mul_comm]
      exact_mod_cast (mul_card_cast_eq hi' (a i : ZMod (m i))).le
    have h3 : (#U : ℝ) = #{t ∈ U | (t.cast : ZMod (m k)) = a k} +
        #{t : ZMod Q | ∀ i ∈ insert k A, (t.cast : ZMod (m i)) ≠ a i} := by
      rw [← card_filter_add_card_filter_not (fun t : ZMod Q => (t.cast : ZMod (m k)) = a k)]
      push_cast
      congr 3
      ext t
      simp [hU, and_comm]
    have h4 : (#{t ∈ U | (t.cast : ZMod (m k)) = a k} : ℝ) ≤ (#U + Q * σ) / m k := by
      rw [le_div_iff₀ (hpos hkQ), mul_comm]
      refine le_trans ?_ (h1.le.trans h2)
      gcongr
      exact fun t ht => mem_filter.mpr ⟨mem_univ _, fun i hi _ => (mem_filter.mp ht).2 i hi⟩
    have h5 : ∑ i ∈ A, ∑ j ∈ A, f i j + σ / m k ≤
        ∑ i ∈ insert k A, ∑ j ∈ insert k A, f i j := by
      have h6 : ∑ i ∈ A, f i k = σ / m k := by
        rw [sum_div, sum_filter]
        refine sum_congr rfl fun i hi => ?_
        have : i ≠ k := fun h => hk (h ▸ hi)
        simp only [hf, this, ne_eq, not_false_eq_true, true_and, div_div]
      rw [sum_insert hk]
      simp_rw [sum_insert hk]
      rw [sum_add_distrib, h6]
      linarith [hf0 k k, sum_nonneg fun j (_ : j ∈ A) => hf0 k j]
    have h7 : (0 : ℝ) ≤ 1 - 1 / m k := by
      rw [sub_nonneg, div_le_one (hpos hkQ)]
      exact_mod_cast hpos hkQ
    have h8 : 0 ≤ (Q : ℝ) * (1 / m k * ∑ i ∈ A, ∑ j ∈ A, f i j) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
        (sum_nonneg fun i _ => sum_nonneg fun j _ => hf0 i j))
    calc (Q : ℝ) * (∏ i ∈ insert k A, (1 - 1 / (m i : ℝ)) -
          ∑ i ∈ insert k A, ∑ j ∈ insert k A, f i j)
        ≤ Q * ((1 - 1 / m k) * ∏ i ∈ A, (1 - 1 / (m i : ℝ)) -
          (∑ i ∈ A, ∑ j ∈ A, f i j + σ / m k)) := by
          rw [prod_insert hk]
          gcongr
      _ ≤ (1 - 1 / m k) * (Q * (∏ i ∈ A, (1 - 1 / (m i : ℝ)) - ∑ i ∈ A, ∑ j ∈ A, f i j)) -
          Q * σ / m k := by linarith [h8, mul_div_assoc (Q : ℝ) σ (m k)]
      _ ≤ (1 - 1 / m k) * #U - Q * σ / m k := by gcongr
      _ = #U - (#U + Q * σ) / m k := by ring
      _ ≤ _ := by linarith

private lemma exp_neg_two_mul_sum_le_prod {ι : Type*} (A : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ A, 0 ≤ x i) (h1 : ∀ i ∈ A, x i ≤ 1 / 2) :
    Real.exp (-(2 * ∑ i ∈ A, x i)) ≤ ∏ i ∈ A, (1 - x i) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
  have h2 := h0 i hi
  have h3 := h1 i hi
  have h4 : 0 < 1 - x i := by linarith
  rw [← Real.le_log_iff_exp_le h4]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h4)
  have h5 : (1 - x i)⁻¹ ≤ 1 + 2 * x i := by
    rw [inv_le_iff_one_le_mul₀ h4]
    nlinarith
  linarith

/-- Some residue avoids one class modulo each `m i`, if the pairs of moduli which are not coprime
have a small total weight. -/
private lemma exists_forall_cast_ne {ι : Type*} [DecidableEq ι] {Q : ℕ} [NeZero Q] (m : ι → ℕ)
    (a : ι → ℤ) {A : Finset ι} (hm : ∀ i ∈ A, m i ∣ Q) (hm2 : ∀ i ∈ A, 2 ≤ m i) {B : ℝ}
    (hB : ∑ i ∈ A, 1 / (m i : ℝ) ≤ B)
    (h : ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j ∧ ¬ (m i).Coprime (m j) then 1 / ((m i : ℝ) * m j) else 0) <
      Real.exp (-(2 * B))) :
    ∃ t : ZMod Q, ∀ i ∈ A, (t.cast : ZMod (m i)) ≠ a i := by
  have h1 : Real.exp (-(2 * B)) ≤ ∏ i ∈ A, (1 - 1 / (m i : ℝ)) := by
    refine le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_neg_two_mul_sum_le_prod A _
      (fun i _ => by positivity) fun i hi => ?_)
    have : (2 : ℝ) ≤ m i := by exact_mod_cast hm2 i hi
    gcongr
  have h2 := (mul_pos (Nat.cast_pos.mpr (NeZero.pos Q)) (sub_pos.mpr (h.trans_le h1))).trans_le
    (mul_prod_sub_sum_le_card m a A hm)
  obtain ⟨t, ht⟩ := card_pos.mp (Nat.cast_pos.mp h2)
  exact ⟨t, (mem_filter.mp ht).2⟩

/-- Averaging over the residues modulo `Q`: one class modulo each `s i` has the weight `w i` and
each pair of these classes the weight `v i j`. If the mean weight is less than `1`, then some
residue lies in classes and pairs of classes of total weight less than `1`. -/
private lemma exists_residue_of_sum_lt {ι : Type*} {Q : ℕ} [NeZero Q] (S : Finset ι) (s : ι → ℕ)
    (a : ι → ℤ) (hs : ∀ i ∈ S, s i ∣ Q) {w : ι → ℝ} {v : ι → ι → ℝ} (hv : ∀ i j, 0 ≤ v i j)
    (h : ∑ i ∈ S, w i / s i +
      ∑ i ∈ S, ∑ j ∈ S, v i j * ((s i).gcd (s j) / (s i * s j)) < 1) :
    ∃ r : ZMod Q, ∑ i ∈ S with (r.cast : ZMod (s i)) = a i, w i +
      ∑ i ∈ S with (r.cast : ZMod (s i)) = a i,
        ∑ j ∈ S with (r.cast : ZMod (s j)) = a j, v i j < 1 := by
  by_contra! hcon
  have hpos {i : ι} (hi : i ∈ S) : (0 : ℝ) < s i :=
    Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (hs i hi) (NeZero.pos Q))
  have h1 : ∑ r : ZMod Q, ∑ i ∈ S with (r.cast : ZMod (s i)) = a i, w i =
      Q * ∑ i ∈ S, w i / s i := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h2 : (s i : ℝ) * #{r : ZMod Q | (r.cast : ZMod (s i)) = a i} = Q := by
      exact_mod_cast mul_card_cast_eq (hs i hi) (a i : ZMod (s i))
    have := hpos hi
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← h2]
    field_simp
  have h2 (r : ZMod Q) : ∑ i ∈ S with (r.cast : ZMod (s i)) = a i,
      ∑ j ∈ S with (r.cast : ZMod (s j)) = a j, v i j = ∑ i ∈ S, ∑ j ∈ S,
        if (r.cast : ZMod (s i)) = a i ∧ (r.cast : ZMod (s j)) = a j then v i j else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · simp [sum_filter, hi]
    · simp [hi]
  have h3 : ∑ r : ZMod Q, ∑ i ∈ S with (r.cast : ZMod (s i)) = a i,
        ∑ j ∈ S with (r.cast : ZMod (s j)) = a j, v i j ≤
      Q * ∑ i ∈ S, ∑ j ∈ S, v i j * ((s i).gcd (s j) / (s i * s j)) := by
    simp_rw [h2]
    rw [← sum_comm_cycle, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_left_comm, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hv i j)
    have h4 : ((s i).lcm (s j) : ℝ) * #{r : ZMod Q | (r.cast : ZMod (s i)) = a i ∧
        (r.cast : ZMod (s j)) = a j} ≤ Q := by
      exact_mod_cast lcm_mul_card_le (hs i hi) (hs j hj) (a i : ZMod (s i)) (a j : ZMod (s j))
    have h5 : ((s i).gcd (s j) : ℝ) * (s i).lcm (s j) = s i * s j := by
      exact_mod_cast Nat.gcd_mul_lcm (s i) (s j)
    rw [mul_div_assoc', le_div_iff₀ (mul_pos (hpos hi) (hpos hj)), ← h5]
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg ((s i).gcd (s j)))]
  have h4 := card_nsmul_le_sum univ _ 1 fun r _ => hcon r
  rw [sum_add_distrib, h1, card_univ, ZMod.card, nsmul_one] at h4
  linarith [mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr (NeZero.pos Q) : (0 : ℝ) < Q)]

private lemma exists_mul_prod_primesLE_le (K : ℕ) {E : ℝ} (hE : 0 < E) : ∃ k : ℕ,
    E * (K ^ 2 * (2 / (k + 1)) * ∏ p ∈ Nat.primesLE k, (1 - (p : ℝ)⁻¹)⁻¹) ≤ 1 / 4 := by
  obtain ⟨C, -, hC⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  have hlim := ((Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).const_mul (2 * E * K ^ 2 * C)
  rw [mul_zero] at hlim
  obtain ⟨k, hk, hk2⟩ := ((hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    (Filter.eventually_ge_atTop 2)).exists
  refine ⟨k, le_trans ?_ hk⟩
  have h : ∏ p ∈ Nat.primesLE k, (1 - (p : ℝ)⁻¹)⁻¹ ≤ C * Real.log k := by
    refine (prod_congr rfl fun p hp => ?_).trans_le (hC k hk2)
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero
    rw [← inv_div, sub_div, div_self this, one_div]
  calc _ ≤ E * (K ^ 2 * (2 / (k + 1)) * (C * Real.log k)) := by gcongr
    _ = _ := by
      simp only [Function.comp_apply, pow_one, one_mul]
      ring

private lemma exists_smooth_mul_rough (P n : ℕ) : ∃ s ρ : ℕ, n ≠ 0 →
    n = s * ρ ∧ s ∈ P.smoothNumbers ∧ ∀ q, q.Prime → q ∣ ρ → P ≤ q := by
  refine ⟨(n.primeFactorsList.filter (· < P)).prod, (n.primeFactorsList.filter (¬ · < P)).prod,
    fun hn => ⟨?_, Nat.prod_mem_smoothNumbers n P, fun q hq hqρ => ?_⟩⟩
  · simpa [Nat.prod_primeFactorsList hn] using
      (List.prod_map_filter_mul_prod_map_filter_not (· < P) id n.primeFactorsList).symm
  · obtain ⟨p, hp, hqp⟩ := hq.prime.dvd_prod_iff.mp hqρ
    obtain ⟨hp, hpP⟩ := List.mem_filter.mp hp
    rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactorsList hp)).mp hqp]
    simpa using hpP

/-- The reciprocal as a multiplicative map on the natural numbers. -/
private noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; exact mul_inv _ _

private lemma norm_invHom_lt_one {p : ℕ} (hp : p.Prime) : ‖invHom p‖ < 1 := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  simpa [invHom] using inv_lt_one_of_one_lt₀ this

private lemma sum_inv_le_prod_primesLE {k : ℕ} {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∈ (k + 1).smoothNumbers) :
    ∑ d ∈ D, (d : ℝ)⁻¹ ≤ ∏ p ∈ Nat.primesLE k, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have h0 (i : (k + 1).smoothNumbers) : 0 ≤ invHom i := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1 := sum_le_hasSum (D.subtype (· ∈ (k + 1).smoothNumbers)) (fun i _ => h0 i)
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      norm_invHom_lt_one (k + 1)).2
  rwa [sum_subtype_of_mem (fun n => invHom n) hD] at h1

private lemma exists_sum_inv_lt (P : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ D : Finset ℕ,
    (∀ d ∈ D, N < d ∧ d ∈ P.smoothNumbers) → ∑ d ∈ D, (d : ℝ)⁻¹ < ε := by
  classical
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      norm_invHom_lt_one P).1 ε hε
  refine ⟨s.sup (fun x => (x : ℕ)), fun D hD => ?_⟩
  have h := hs (D.subtype (· ∈ P.smoothNumbers)) (disjoint_left.mpr fun x hx hxs =>
    (hD x (mem_subtype.mp hx)).1.not_ge (le_sup (f := fun x : P.smoothNumbers => (x : ℕ)) hxs))
  rw [sum_subtype_of_mem (fun n => ‖invHom n‖) (fun d hd => (hD d hd).2)] at h
  exact ((sum_le_sum fun d _ => le_abs_self _).trans (le_abs_self _)).trans_lt h

/-- A bound for the pairs of moduli in `[N, K N]` whose parts `ρ` without prime factors up to `k`
are not coprime. -/
private lemma sum_gcd_div_le {N K k : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ n ∈ S, N ≤ n ∧ n ≤ K * N) {s ρ : ℕ → ℕ}
    (h : ∀ n ∈ S, n = s n * ρ n ∧ s n ∈ (k + 1).smoothNumbers ∧
      ∀ q, q.Prime → q ∣ ρ n → k + 1 ≤ q) :
    ∑ n ∈ S, ∑ n' ∈ S,
      (if ¬ (ρ n).Coprime (ρ n') then ((s n).gcd (s n') : ℝ) / (n * n') else 0) ≤
      K ^ 2 * (2 / (k + 1)) * ∏ p ∈ Nat.primesLE k, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set T := Ioo k (K * N + 1)
  set D := {d ∈ Ioc 0 (K * N) | d ∈ (k + 1).smoothNumbers}
  have hnn {n n' q d : ℕ} : 0 ≤ d / (N : ℝ) ^ 2 * ((if q * d ∣ n then 1 else 0) *
      if q * d ∣ n' then 1 else 0) := by split_ifs <;> positivity
  have hterm {n n' : ℕ} (hn : n ∈ S) (hn' : n' ∈ S) :
      (if ¬ (ρ n).Coprime (ρ n') then ((s n).gcd (s n') : ℝ) / (n * n') else 0) ≤
      ∑ q ∈ T, ∑ d ∈ D, d / (N : ℝ) ^ 2 * ((if q * d ∣ n then 1 else 0) *
        if q * d ∣ n' then 1 else 0) := by
    split_ifs with hc
    · exact sum_nonneg fun q _ => sum_nonneg fun d _ => hnn
    · obtain ⟨q, hq, hqn, hqn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      obtain ⟨hn1, hs, hρ⟩ := h n hn
      have hg : (s n).gcd (s n') ∈ (k + 1).smoothNumbers :=
        Nat.mem_smoothNumbers_of_dvd hs (Nat.gcd_dvd_left _ _)
      have hdvd : (s n).gcd (s n') * q ∣ n :=
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hqn).trans hn1.symm.dvd
      have hdvd' : (s n).gcd (s n') * q ∣ n' :=
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hqn').trans (h n' hn').1.symm.dvd
      have hn0 : 0 < n := hN.trans (hS n hn).1
      have hqT : q ∈ T := mem_Ioo.mpr ⟨hρ q hq hqn, Nat.lt_succ_of_le
        ((Nat.le_of_dvd hn0 (dvd_of_mul_left_dvd hdvd)).trans (hS n hn).2)⟩
      have hgD : (s n).gcd (s n') ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hg),
          (Nat.le_of_dvd hn0 (dvd_of_mul_right_dvd hdvd)).trans (hS n hn).2⟩, hg⟩
      refine le_trans ?_ ((single_le_sum (fun d _ => hnn) hgD).trans (single_le_sum
        (f := fun q => ∑ d ∈ D, d / (N : ℝ) ^ 2 * ((if q * d ∣ n then 1 else 0) *
          if q * d ∣ n' then 1 else 0)) (fun q _ => sum_nonneg fun d _ => hnn) hqT))
      rw [mul_comm q, ite_eq_left hdvd, ite_eq_left hdvd', mul_one, mul_one, sq]
      have h1 : (N : ℝ) ≤ n := by exact_mod_cast (hS n hn).1
      have h2 : (N : ℝ) ≤ n' := by exact_mod_cast (hS n' hn').1
      gcongr
  have hcount (e : ℕ) : ∑ n ∈ S, (if e ∣ n then (1 : ℝ) else 0) ≤ (K * N : ℕ) / e := by
    rw [sum_boole]
    refine le_trans ?_ Nat.cast_div_le
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    gcongr
    exact fun n hn => mem_Ioc.mpr ⟨hN.trans (hS n hn).1, (hS n hn).2⟩
  calc _ ≤ ∑ n ∈ S, ∑ n' ∈ S, ∑ q ∈ T, ∑ d ∈ D, d / (N : ℝ) ^ 2 *
          ((if q * d ∣ n then 1 else 0) * if q * d ∣ n' then 1 else 0) :=
        sum_le_sum fun n hn => sum_le_sum fun n' hn' => hterm hn hn'
    _ = ∑ q ∈ T, ∑ d ∈ D, d / (N : ℝ) ^ 2 * ((∑ n ∈ S, if q * d ∣ n then 1 else 0) *
          ∑ n' ∈ S, if q * d ∣ n' then 1 else 0) := by
        simp_rw [sum_mul_sum, mul_sum]
        rw [sum_comm_cycle]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm_cycle]
    _ ≤ ∑ q ∈ T, ∑ d ∈ D, (K : ℝ) ^ 2 * (((q : ℝ) ^ 2)⁻¹ * (d : ℝ)⁻¹) := by
        refine sum_le_sum fun q hq => sum_le_sum fun d hd => ?_
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le k).trans_lt (mem_Ioo.mp hq).1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).1
        have h0 : 0 ≤ ∑ n ∈ S, (if q * d ∣ n then (1 : ℝ) else 0) :=
          sum_nonneg fun n _ => by split_ifs <;> norm_num
        have h1 := hcount (q * d)
        calc _ ≤ d / (N : ℝ) ^ 2 * (((K * N : ℕ) / (q * d : ℕ)) * ((K * N : ℕ) / (q * d : ℕ))) := by
              gcongr
          _ = _ := by
              push_cast
              field_simp
    _ = K ^ 2 * (∑ q ∈ T, ((q : ℝ) ^ 2)⁻¹) * ∑ d ∈ D, (d : ℝ)⁻¹ := by
        simp_rw [← mul_sum, ← sum_mul]
        ring
    _ ≤ _ := by
        gcongr
        · exact sum_nonneg fun d _ => by positivity
        · exact sum_Ioo_inv_sq_le k (K * N + 1)
        · exact sum_inv_le_prod_primesLE fun d hd => (mem_filter.mp hd).2

/-- For a suitable `N`, no system with distinct moduli in `[N, K N]` covers the integers. -/
private lemma exists_forall_not_modEq {K : ℕ} (hK : 1 ≤ K) :
    ∃ N, 1 ≤ N ∧ ∀ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, N ≤ n ∧ n ≤ K * N) →
      ∃ x : ℤ, ∀ n ∈ S, ¬ x ≡ a n [ZMOD n] := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set E := Real.exp (2 * (4 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨k, hk⟩ := exists_mul_prod_primesLE_le K hE0
  obtain ⟨N₀, hN₀⟩ := exists_sum_inv_lt (k + 1) (ε := 1 / 4) (by norm_num)
  -- `n = s n * ρ n`, the prime factors of `s n` being at most `k` and those of `ρ n` above `k`.
  choose s ρ hsρ using exists_smooth_mul_rough (k + 1)
  refine ⟨N₀ + 1, by omega, fun S a hS => ?_⟩
  have hn0 {n : ℕ} (hn : n ∈ S) : n ≠ 0 := by have := (hS n hn).1; omega
  replace hsρ (n : ℕ) (hn : n ∈ S) := hsρ n (hn0 hn)
  have hs0 {n : ℕ} (hn : n ∈ S) : s n ≠ 0 := fun h => hn0 hn (by rw [(hsρ n hn).1, h, zero_mul])
  have hρ0 {n : ℕ} (hn : n ∈ S) : ρ n ≠ 0 := fun h => hn0 hn (by rw [(hsρ n hn).1, h, mul_zero])
  have hcast {n : ℕ} (hn : n ∈ S) : (n : ℝ) = s n * ρ n := by exact_mod_cast (hsρ n hn).1
  have : NeZero (∏ n ∈ S, s n) := ⟨prod_ne_zero_iff.mpr fun n hn => hs0 hn⟩
  have : NeZero (∏ n ∈ S, ρ n) := ⟨prod_ne_zero_iff.mpr fun n hn => hρ0 hn⟩
  let u (n : ℕ) : ℝ := if ρ n = 1 then 1 else 0
  let v (n n' : ℕ) : ℝ :=
    if n ≠ n' ∧ ¬ (ρ n).Coprime (ρ n') then 1 / ((ρ n : ℝ) * ρ n') else 0
  have hu (n : ℕ) : 0 ≤ u n := by simp only [u]; split_ifs <;> norm_num
  have hv (n n' : ℕ) : 0 ≤ v n n' := by simp only [v]; split_ifs <;> positivity
  have hmean : ∑ n ∈ S, (u n + (4 * (K : ℝ))⁻¹ * (1 / ρ n)) / s n +
      ∑ n ∈ S, ∑ n' ∈ S, E * v n n' * ((s n).gcd (s n') / (s n * s n')) < 1 := by
    have h1 : ∑ n ∈ S, u n / s n < 1 / 4 := by
      have h (n : ℕ) (hn : n ∈ S) : u n / s n = if ρ n = 1 then (n : ℝ)⁻¹ else 0 := by
        simp only [u]
        split_ifs with h
        · rw [hcast hn, h, Nat.cast_one, mul_one, one_div]
        · exact zero_div _
      rw [sum_congr rfl h, ← sum_filter]
      refine hN₀ _ fun n hn => ?_
      obtain ⟨hn, h1⟩ := mem_filter.mp hn
      have h2 := (hsρ n hn).1
      rw [h1, mul_one] at h2
      exact ⟨(hS n hn).1, h2 ▸ (hsρ n hn).2.1⟩
    have h2 : ∑ n ∈ S, (n : ℝ)⁻¹ ≤ K := by
      have hcard : #S ≤ K * (N₀ + 1) := by
        simpa using card_le_card fun n hn =>
          mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (hn0 hn), (hS n hn).2⟩
      calc ∑ n ∈ S, (n : ℝ)⁻¹ ≤ #S • ((N₀ + 1 : ℕ) : ℝ)⁻¹ :=
            sum_le_card_nsmul _ _ _ fun n hn => by
              have := (hS n hn).1
              gcongr
        _ ≤ (K * (N₀ + 1) : ℕ) * ((N₀ + 1 : ℕ) : ℝ)⁻¹ := by
            rw [nsmul_eq_mul]
            gcongr
        _ = K := by push_cast; field_simp
    have h3 : ∑ n ∈ S, (4 * (K : ℝ))⁻¹ * (1 / ρ n) / s n ≤ 1 / 4 := by
      have h (n : ℕ) (hn : n ∈ S) :
          (4 * (K : ℝ))⁻¹ * (1 / ρ n) / s n = (4 * (K : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
        rw [hcast hn]
        ring
      rw [sum_congr rfl h, ← mul_sum, inv_mul_le_iff₀ (by positivity)]
      linarith
    have h4 : ∑ n ∈ S, ∑ n' ∈ S, E * v n n' * ((s n).gcd (s n') / (s n * s n')) ≤ 1 / 4 := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left
        (sum_gcd_div_le (by omega) hS hsρ) hE0.le).trans hk)
      simp_rw [mul_sum]
      refine sum_le_sum fun n hn => sum_le_sum fun n' hn' => ?_
      simp only [v]
      rw [hcast hn, hcast hn', mul_assoc]
      gcongr
      split_ifs with h h' h'
      · exact (h.2 h').elim
      · exact le_of_eq (by ring)
      · simp
      · rw [zero_mul]
        positivity
    simp_rw [add_div]
    rw [sum_add_distrib]
    linarith
  -- The residue `r` settles the congruences modulo the `s n`: those with `n ∈ A` hold.
  obtain ⟨r, hr⟩ := exists_residue_of_sum_lt (Q := ∏ n ∈ S, s n) S s a
    (fun n hn => dvd_prod_of_mem _ hn) (fun n n' => mul_nonneg hE0.le (hv n n')) hmean
  set A := {n ∈ S | (r.cast : ZMod (s n)) = a n}
  have hAS {n : ℕ} (hn : n ∈ A) : n ∈ S := (mem_filter.mp hn).1
  simp_rw [← mul_sum] at hr
  rw [sum_add_distrib, ← mul_sum] at hr
  have h1 := sum_nonneg fun n (_ : n ∈ A) => hu n
  have h2 : 0 ≤ (4 * (K : ℝ))⁻¹ * ∑ n ∈ A, 1 / (ρ n : ℝ) :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => by positivity)
  have h3 : 0 ≤ E * ∑ n ∈ A, ∑ n' ∈ A, v n n' :=
    mul_nonneg hE0.le (sum_nonneg fun n _ => sum_nonneg fun n' _ => hv n n')
  have hρ2 (n : ℕ) (hn : n ∈ A) : 2 ≤ ρ n := by
    have h4 := hρ0 (hAS hn)
    have h5 : ρ n ≠ 1 := fun h => by
      have := single_le_sum (fun n _ => hu n) hn
      simp only [u, h, ite_true] at this
      linarith
    omega
  have hB : ∑ n ∈ A, 1 / (ρ n : ℝ) ≤ 4 * K := by
    rw [← mul_one (4 * (K : ℝ)), ← inv_mul_le_iff₀ (by positivity)]
    linarith
  have hpair : ∑ n ∈ A, ∑ n' ∈ A, v n n' < Real.exp (-(2 * (4 * K))) := by
    rw [Real.exp_neg, ← hE, ← one_div, lt_div_iff₀ hE0, mul_comm]
    linarith
  -- The residue `t` avoids the remaining congruences modulo the `ρ n`.
  obtain ⟨t, ht⟩ := exists_forall_cast_ne (Q := ∏ n ∈ S, ρ n) ρ a
    (fun n hn => dvd_prod_of_mem _ (hAS hn)) hρ2 hB hpair
  have hcop : (∏ n ∈ S, s n).Coprime (∏ n ∈ S, ρ n) :=
    Nat.Coprime.prod_left fun n hn => Nat.Coprime.prod_right fun n' hn' =>
      Nat.coprime_of_dvd fun q hq hqs hqρ =>
        (Nat.mem_smoothNumbers'.mp (hsρ n hn).2.1 q hq hqs).not_ge ((hsρ n' hn').2.2 q hq hqρ)
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop r.val t.val
  refine ⟨x, fun n hn hmod => ?_⟩
  have hmod' {d : ℕ} (hd : d ∣ n) : (x : ZMod d) = a n := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ d).mpr
      (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hd))
  refine ht n (mem_filter.mpr ⟨hn, ?_⟩) ?_
  · rw [← hmod' ⟨ρ n, (hsρ n hn).1⟩, ← ZMod.natCast_val r, ZMod.natCast_eq_natCast_iff]
    exact (hx1.of_dvd (dvd_prod_of_mem _ hn)).symm
  · rw [← hmod' ⟨s n, by rw [mul_comm]; exact (hsρ n hn).1⟩, ← ZMod.natCast_val t,
      ZMod.natCast_eq_natCast_iff]
    exact (hx2.of_dvd (dvd_prod_of_mem _ hn)).symm

/--
Resolved false: Filaseta, Ford, Konyagin, Pomerance and Yu proved (Theorem B, Conjecture 2 of their
paper) that for each `K > 1` there is `d_K > 0` such that for all large `N` any classes modulo
distinct `n ∈ (N, K N]` leave density at least `d_K` uncovered (a stronger result, not proved here);
since `[N, C N] ⊆ (N - 1, 2 C (N - 1)]` for `N ≥ 2` and dropping moduli only enlarges the uncovered
set, every `C > 1` fails with `ε = d_{2C} / 2`. erdosproblems.com/27 lists the problem as
disproved. Source: T. F. Bloom, Erdős Problems, Problem #27, https://www.erdosproblems.com/27
(status DISPROVED); resolution: M. Filaseta, K. Ford, S. Konyagin, C. Pomerance and G. Yu, Sieving
by large integers and covering systems of congruences, J. Amer. Math. Soc. 20 (2007), 495-517,
arXiv:math/0507374, Theorem B, which proves the Erdős-Graham Conjecture 2: for each K > 1 there is
d_K > 0 such that for all large N, residue classes r(n) (mod n) for distinct n ∈ (N, KN] leave
uncovered a set of density at least d_K.
-/
public theorem almostCoveringInShortRange_refuted : ¬ almostCoveringInShortRange := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, hN, hcov⟩ := exists_forall_not_modEq (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans hC))
  have hpos {n : ℕ} (hn : n ∈ Icc N (⌈C⌉₊ * N)) : 0 < n := hN.trans (mem_Icc.mp hn).1
  -- The uncovered density of a system which is not a covering is at least `1 / P`.
  set P := ∏ n ∈ Icc N (⌈C⌉₊ * N), n
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (prod_pos fun n hn => hpos hn)
  obtain ⟨S, a, hS, hd⟩ := h (1 / (2 * P)) (by positivity) N hN
  have hS' (n : ℕ) (hn : n ∈ S) : N ≤ n ∧ n ≤ ⌈C⌉₊ * N := by
    refine ⟨(hS n hn).1, ?_⟩
    have h1 : C * N ≤ ⌈C⌉₊ * N := by gcongr; exact Nat.le_ceil C
    exact_mod_cast (hS n hn).2.trans h1
  have hSI : S ⊆ Icc N (⌈C⌉₊ * N) := fun n hn => mem_Icc.mpr (hS' n hn)
  have hS0 : 0 < ∏ n ∈ S, n := prod_pos fun n hn => hpos (hSI hn)
  have hSP : ∏ n ∈ S, n ≤ P := prod_le_prod_of_subset_of_one_le hSI fun n hn _ => hpos hn
  obtain ⟨x, hx⟩ := hcov S a hS'
  have h1 : 1 / (P : ℝ) ≤ uncoveredDensity S a := by
    unfold uncoveredDensity
    refine div_le_div₀ (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (card_pos.mpr
      ⟨x % (∏ n ∈ S, n : ℕ), mem_filter.mpr ⟨?_, fun n hn hmod => hx n hn ?_⟩⟩))
      (Nat.cast_pos.mpr hS0) (Nat.cast_le.mpr hSP)
    · have hx0 := Int.emod_nonneg x (b := (∏ n ∈ S, n : ℕ)) (by exact_mod_cast hS0.ne')
      have hx1 := Int.emod_lt_of_pos x (b := (∏ n ∈ S, n : ℕ)) (by exact_mod_cast hS0)
      simp only [bind_def, mem_sup, pure_def, mem_singleton]
      exact ⟨_, mem_range.mpr ((Int.toNat_lt hx0).mpr hx1), (Int.toNat_of_nonneg hx0).symm⟩
    · exact ((Int.mod_modEq _ _).of_dvd
        (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem _ hn))).symm.trans hmod
  have h2 : 1 / (2 * (P : ℝ)) < 1 / P := by
    gcongr
    linarith
  linarith

end MathlibExt.NumberTheory.AlmostCoveringShortRangeErdosProblem27Wanted
