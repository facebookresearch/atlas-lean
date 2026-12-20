/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.PiLex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fundamental sequences for real Zeckendorf expansions

For a positive root `ω` of the characteristic equation, weight digit `i` by `ω ^ (i + 1)`.
Then a maximal block starting at `s` has weight `ω ^ s`. At each digit the remaining
weight of the open maximal block gives the width of the interval available to the
expansion. A smaller digit ends the block, strictly decreasing the upper endpoint.
The greedy construction keeps the given real in these half-open intervals. Uniqueness
follows from `geometric_of_bijOn_lStarCollection` and the strict increase of the weight
of the initial maximal block as a function of `ω` in `(0, 1)`.
-/

namespace MetaMathlibExt

open Finset Filter Topology

namespace RealExpansion

variable {L : List ℕ} {ω : ℝ} {x y : ℕ → ℕ}

private noncomputable def term (ω : ℝ) (x : ℕ → ℕ) (i : ℕ) := (x i : ℝ) * ω ^ (i + 1)

private noncomputable def partialSum (ω : ℝ) (x : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, term ω x i

private theorem nonneg (h : 0 < ω) (x : ℕ → ℕ) (i : ℕ) : 0 ≤ term ω x i :=
  mul_nonneg (Nat.cast_nonneg _) (pow_pos h _).le

private theorem partial_succ (ω : ℝ) (x : ℕ → ℕ) (i : ℕ) :
    partialSum ω x (i + 1) = partialSum ω x i + (x i : ℝ) * ω ^ (i + 1) :=
  sum_range_succ _ _

private structure Radix (L : List ℕ) (ω : ℝ) : Prop where
  pos : 0 < ω
  lt : ω < 1
  full : ∀ s, HasSum (term ω (maxLStarBlock L s)) (ω ^ s)

private noncomputable def polynomial (L : List ℕ) (ω : ℝ) :=
  (∑ i ∈ range L.length, (L.getD i 0 : ℝ) * ω ^ (i + 1)) + ω ^ L.length

private theorem radix_of_root (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hω : 0 < ω) (hr : polynomial L ω = 1) : Radix L ω := by
  have hN : 0 < L.length := by omega
  have hsum : 0 < ∑ i ∈ range L.length, (L.getD i 0 : ℝ) * ω ^ (i + 1) :=
    sum_pos' (fun i _ => by positivity) ⟨0, mem_range.mpr hN, by positivity⟩
  have hlt : ω < 1 := by
    by_contra! h
    unfold polynomial at hr
    linarith [one_le_pow₀ h (n := L.length)]
  let β := maxLStarBlock L 0
  have hs : Summable (term ω β) := by
    let C := ∑ i ∈ range L.length, (L.getD i 0 : ℝ)
    refine ((summable_geometric_of_lt_one hω.le hlt).mul_right (C * ω)).of_nonneg_of_le
      (nonneg hω _) fun i => ?_
    have hc : (β i : ℝ) ≤ C := by
      simp only [β, maxLStarBlock_of_le (Nat.zero_le _), Nat.sub_zero]
      exact single_le_sum (f := fun j => (L.getD j 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_range.mpr (Nat.mod_lt i hN))
    calc term ω β i ≤ C * ω ^ (i + 1) := mul_le_mul_of_nonneg_right hc (pow_pos hω _).le
      _ = ω ^ i * (C * ω) := by ring
  have hbase : HasSum (term ω β) 1 := by
    have hp : partialSum ω β L.length + ω ^ L.length = 1 := by
      refine Eq.trans ?_ hr
      unfold partialSum polynomial
      congr 1
      refine sum_congr rfl fun i hi => ?_
      simp [term, β, maxLStarBlock, Nat.mod_eq_of_lt (mem_range.mp hi)]
    have ht : (fun i => term ω β (i + L.length)) = fun i => ω ^ L.length * term ω β i := by
      funext i
      simp only [term, β, maxLStarBlock, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        Nat.add_mod_right]
      ring
    have eq := hs.sum_add_tsum_nat_add L.length
    rw [ht, tsum_mul_left] at eq
    change partialSum ω β L.length + _ = _ at eq
    suffices hv : ∑' i, term ω β i = 1 by exact hv ▸ hs.hasSum
    apply mul_left_cancel₀ (sub_ne_zero.mpr (pow_lt_one₀ hω.le hlt hN.ne').ne)
    linarith
  refine ⟨hω, hlt, fun s => ?_⟩
  rw [← hasSum_nat_add_iff' s, sum_eq_zero (fun i hi => by
    simp [term, maxLStarBlock_of_lt (mem_range.mp hi)]), sub_zero]
  convert hbase.mul_left (ω ^ s) using 1
  · funext i
    simp [term, β, maxLStarBlock]
    ring
  · simp

private theorem exists_radix (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) : ∃ ω, Radix L ω := by
  have hN : L.length ≠ 0 := by omega
  have hcont : Continuous (polynomial L) := by unfold polynomial; fun_prop
  have hzero : polynomial L 0 = 0 := by simp [polynomial, hN]
  have hone : 1 ≤ polynomial L 1 := by simp [polynomial, sum_nonneg]
  obtain ⟨ω, hω, hr⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (polynomial L 0) (polynomial L 1) from
      ⟨by rw [hzero]; norm_num, hone⟩)
  refine ⟨ω, radix_of_root hL he (lt_of_le_of_ne hω.1 ?_) hr⟩
  rintro rfl
  exact zero_ne_one (hzero.symm.trans hr)

private theorem Radix.unique (h : Radix L ω) (he : L.getD 0 0 ≠ 0) {r : ℝ} (hr : 0 < r)
    (hs : ∑' i, term r (maxLStarBlock L 0) i = 1) : r = ω := by
  let β := maxLStarBlock L 0
  have mono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : ∑' i, term b β i = 1) :
      ∑' i, term a β i < 1 := by
    have hb' : Summable (term b β) := by
      by_contra hn
      exact zero_ne_one ((tsum_eq_zero_of_not_summable hn).symm.trans hb)
    rw [← hb]
    refine hb'.tsum_lt_tsum_of_nonneg (nonneg ha _) (fun i =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le _) (Nat.cast_nonneg _))
      (i := 0) ?_
    simpa [term, β, maxLStarBlock] using mul_lt_mul_of_pos_left hab
      (show 0 < (L.getD 0 0 : ℝ) by positivity)
  have hw : ∑' i, term ω β i = 1 := (h.full 0).tsum_eq.trans (pow_zero _)
  exact le_antisymm (le_of_not_gt fun hlt => (mono h.pos hlt hs).ne hw)
    (le_of_not_gt fun hlt => (mono hr hlt hw).ne hs)

private def cap (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  maxLStarBlock L (blockStartAfter L x i) i

private theorem admissible (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L) (i : ℕ) :
    x i ≤ cap L x i ∧ ∃ k ≥ i, x k < cap L x k := by
  obtain ⟨I, hI⟩ := hx.2
  have hs := blockStartAfter_eq_of_isLStarBlockSum he hI
  by_cases hi : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hpi⟩ := hi
    obtain ⟨hmid, hend⟩ := hI.2.2.1 p hp
    refine ⟨?_, p.2, hpi.2, ?_⟩
    · rw [cap, (hs i).1 p hp hpi]
      rcases hpi.2.eq_or_lt with rfl | hlt
      · exact hend.le
      · exact (hmid i hpi.1 hlt).le
    · rwa [cap, (hs p.2).1 p hp ⟨hI.1 p hp, le_rfl⟩]
  · push Not at hi
    have hlt : x i < cap L x i := by
      rw [cap, (hs i).2 hi, hI.2.2.2 i hi, maxLStarBlock_of_le le_rfl]
      simpa using Nat.pos_of_ne_zero he
    exact ⟨hlt.le, i, le_rfl, hlt⟩

private theorem steady {i k : ℕ} (hik : i ≤ k)
    (h : ∀ j, i ≤ j → j < k → x j = cap L x j) :
    blockStartAfter L x k = blockStartAfter L x i := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    unfold cap at h
    rw [blockStartAfter, ite_eq_left (h k hik (Nat.lt_succ_self _))]
    exact ih fun j hj hjk => h j hj (by omega)

/-- The intervals ending at strict digits partition the indices. -/
private theorem blocks_of_admissible (hle : ∀ i, x i ≤ cap L x i)
    (hstop : ∀ i, ∃ k ≥ i, x k < cap L x k) : ∃ I, IsLStarBlockSum L I x := by
  classical
  let s := blockStartAfter L x
  have hs (i : ℕ) : s (i + 1) = if x i = cap L x i then s i else i + 1 := by
    rw [show s = blockStartAfter L x from rfl, blockStartAfter]; rfl
  have hle' (i : ℕ) : s i ≤ i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hs]; split <;> omega
  have hm : Monotone s := monotone_nat_of_le_succ fun i => by
    rw [hs]; split <;> have := hle' i <;> omega
  have sep {i k : ℕ} (hi : x i < cap L x i) (hik : i < k) : i < s k := by
    have h := hm (show i + 1 ≤ k from hik)
    rwa [hs, ite_eq_right hi.ne] at h
  let I := (fun k => (s k, k)) '' {k | x k < cap L x k}
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact hle' k
  · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro i hij hik
    rcases lt_trichotomy j k with h | rfl | h
    · exact (sep hj h).not_ge (hik.1.trans hij.2)
    · exact hne rfl
    · exact (sep hk h).not_ge (hij.1.trans hik.2)
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨fun i hi hik => ?_, hk⟩
    change s k ≤ i at hi
    change i < k at hik
    have heq (j : ℕ) (hij : i ≤ j) (hjk : j < k) : x j = cap L x j :=
      (hle j).eq_or_lt.resolve_right fun h => (sep h hjk).not_ge (hi.trans hij)
    change x i = maxLStarBlock L (s k) i
    rw [show s k = s i from steady hik.le heq]
    exact heq i le_rfl hik
  · intro i hi
    let k := Nat.find (hstop i)
    have hk : i ≤ k ∧ x k < cap L x k := Nat.find_spec (hstop i)
    have hki : s k ≤ i := by
      rw [show s k = s i from steady hk.1 (fun j hij hjk =>
        (hle j).eq_or_lt.resolve_right fun h => Nat.find_min (hstop i) hjk ⟨hij, h⟩)]
      exact hle' i
    exact (hi (s k, k) ⟨k, hk.2, rfl⟩ ⟨hki, hk.1⟩).elim

/-- Upper endpoint of the interval for a prefix of length `n`. -/
private noncomputable def upper (L : List ℕ) (ω : ℝ) (x : ℕ → ℕ) (n : ℕ) :=
  let s := blockStartAfter L x n
  partialSum ω x n + (ω ^ s - partialSum ω (maxLStarBlock L s) n)

private theorem upper_zero (L : List ℕ) (ω : ℝ) (x : ℕ → ℕ) : upper L ω x 0 = 1 := by
  simp [upper, partialSum, blockStartAfter]

private theorem upper_eq {i : ℕ} (hi : x i = cap L x i) :
    upper L ω x (i + 1) = upper L ω x i := by
  unfold cap at hi
  simp only [upper, blockStartAfter, ite_true, partial_succ, hi]
  ring

private theorem upper_reset {i : ℕ} (hi : x i < cap L x i) :
    upper L ω x (i + 1) = partialSum ω x (i + 1) + ω ^ (i + 1) := by
  have hz : partialSum ω (maxLStarBlock L (i + 1)) (i + 1) = 0 :=
    sum_eq_zero fun j hj => by simp [term, maxLStarBlock_of_lt (mem_range.mp hj)]
  unfold cap at hi
  simp only [upper, blockStartAfter, ite_eq_right hi.ne, hz, sub_zero]

private theorem Radix.room (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (s n : ℕ) : partialSum ω (maxLStarBlock L s) n < ω ^ s := by
  let k := s + n * L.length
  have hnk : n ≤ k := by
    have := Nat.mul_le_mul_left n (show 1 ≤ L.length by omega)
    unfold k
    omega
  have hpos : 0 < term ω (maxLStarBlock L s) k := by
    apply mul_pos _ (pow_pos h.pos _)
    simpa [k, maxLStarBlock] using Nat.pos_of_ne_zero he
  rw [← (h.full s).tsum_eq]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ hpos) (by
    unfold partialSum
    rw [← sum_insert (show k ∉ range n from fun hk => hnk.not_gt (mem_range.mp hk))]
    exact (h.full s).summable.sum_le_tsum _ fun i _ => nonneg h.pos _ i)

private theorem Radix.upper_lt (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {i : ℕ} (hi : x i < cap L x i) : upper L ω x (i + 1) < upper L ω x i := by
  rw [upper_reset hi, partial_succ]
  have hw := h.room hL he (blockStartAfter L x i) (i + 1)
  rw [partial_succ] at hw
  have hc : (x i : ℝ) + 1 ≤ cap L x i := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_right hc (pow_pos h.pos (i + 1)).le
  unfold cap at hm
  simp only [upper]
  linarith

/-- At every prefix the value lies in its half-open interval. -/
private theorem Radix.interval (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ lStarCollection L) : Summable (term ω x) ∧
      ∀ i, partialSum ω x i ≤ ∑' j, term ω x j ∧ ∑' j, term ω x j < upper L ω x i := by
  have hm : Antitone (upper L ω x) := by
    apply antitone_nat_of_succ_le
    intro i
    rcases (admissible he hx i).1.eq_or_lt with hi | hi
    · exact (upper_eq hi).le
    · exact (h.upper_lt hL he hi).le
  have hle (i : ℕ) : partialSum ω x i ≤ upper L ω x i :=
    le_add_of_nonneg_right (sub_nonneg.mpr (h.room hL he _ i).le)
  have hs := summable_of_sum_range_le (nonneg h.pos x) fun i => (hle i).trans (hm (Nat.zero_le i))
  refine ⟨hs, fun i => ⟨hs.sum_le_tsum _ (fun j _ => nonneg h.pos _ j), ?_⟩⟩
  obtain ⟨k, hik, hk⟩ := (admissible he hx i).2
  refine lt_of_le_of_lt ?_ ((h.upper_lt hL he hk).trans_le (hm hik))
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat <|
    (eventually_ge_atTop (k + 1)).mono fun n hn => (hle n).trans (hm hn)

private theorem Radix.compare (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ lStarCollection L) (hy : y ∈ lStarCollection L) (hxy : DescLexLT x y) :
    ∑' i, term ω x i < ∑' i, term ω y i := by
  obtain ⟨i, hi, hp⟩ := hxy
  have hc : x i < cap L x i := by
    rw [cap, blockStartAfter_congr (L := L) i hp]
    exact hi.trans_le (admissible he hy i).1
  have heq : partialSum ω x i = partialSum ω y i :=
    sum_congr rfl fun j hj => by rw [term, term, hp j (mem_range.mp hj)]
  refine lt_of_lt_of_le ((h.interval hL he hx).2 (i + 1)).2 <|
    le_trans ?_ ((h.interval hL he hy).2 (i + 1)).1
  rw [upper_reset hc, partial_succ, partial_succ, heq]
  have hd : (x i : ℝ) + 1 ≤ y i := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonneg_right hd (pow_pos h.pos (i + 1)).le]

/-- Cap the floor of the scaled remainder at the next digit of the open maximal block. -/
private theorem greedy (L : List ℕ) (ω z : ℝ) : ∃ x : ℕ → ℕ, ∀ i,
    x i = min (cap L x i) ⌊(z - partialSum ω x i) / ω ^ (i + 1)⌋₊ := by
  let digit (i : ℕ) (p : ℕ × ℝ) :=
    min (maxLStarBlock L p.1 i) ⌊(z - p.2) / ω ^ (i + 1)⌋₊
  let state : ℕ → ℕ × ℝ := Nat.rec (0, 0) fun i p =>
    (if digit i p = maxLStarBlock L p.1 i then p.1 else i + 1,
      p.2 + (digit i p : ℝ) * ω ^ (i + 1))
  let x (i : ℕ) := digit i (state i)
  have hs (i : ℕ) : state i = (blockStartAfter L x i, partialSum ω x i) := by
    induction i with
    | zero => simp [state, blockStartAfter, partialSum]
    | succ i ih =>
      change (if x i = maxLStarBlock L (state i).1 i then (state i).1 else i + 1,
        (state i).2 + (x i : ℝ) * ω ^ (i + 1)) = _
      rw [ih, partial_succ, blockStartAfter]
  refine ⟨x, fun i => ?_⟩
  change digit i (state i) = _
  rw [hs]; rfl

private theorem Radix.surj (h : Radix L ω) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ lStarCollection L, ∑' i, term ω x i = z := by
  obtain ⟨x, hx⟩ := greedy L ω z
  have hle (i : ℕ) : x i ≤ cap L x i := (hx i).le.trans (min_le_left _ _)
  have bounds (i : ℕ) : partialSum ω x i ≤ z ∧ z < upper L ω x i := by
    induction i with
    | zero => simpa [partialSum, upper_zero] using And.intro hz.1.le hz.2
    | succ i ih =>
      have hw := pow_pos h.pos (i + 1)
      constructor
      · have hd : (x i : ℝ) ≤ (z - partialSum ω x i) / ω ^ (i + 1) :=
          (Nat.cast_le.mpr ((hx i).le.trans (min_le_right _ _))).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr ih.1) hw.le))
        rw [partial_succ]
        linarith [(le_div_iff₀ hw).mp hd]
      · rcases (hle i).eq_or_lt with hi | hi
        · rw [upper_eq hi]
          exact ih.2
        · have hd : x i = ⌊(z - partialSum ω x i) / ω ^ (i + 1)⌋₊ := by
            have := hx i
            omega
          have hf := Nat.lt_floor_add_one ((z - partialSum ω x i) / ω ^ (i + 1))
          rw [← hd, div_lt_iff₀ hw] at hf
          rw [upper_reset hi, partial_succ]
          linarith
  -- If the construction never reset again, the lower endpoints would converge
  -- to the fixed upper endpoint, which is strictly larger than `z`.
  have hstop (i : ℕ) : ∃ k ≥ i, x k < cap L x k := by
    by_contra! hn
    have heq (j : ℕ) (hj : i ≤ j) := le_antisymm (hle j) (hn j hj)
    have same (j : ℕ) (hj : i ≤ j) : upper L ω x j = upper L ω x i := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hij ih => exact (upper_eq (heq j hij)).trans ih
    let s := blockStartAfter L x i
    have hlim := (h.full s).tendsto_sum_nat
    have hbound : ω ^ s ≤ z + ω ^ s - upper L ω x i := by
      apply le_of_tendsto hlim
      filter_upwards [eventually_ge_atTop i] with j hj
      have hu := same j hj
      simp only [upper] at hu
      rw [steady hj (fun k hk _ => heq k hk)] at hu
      change partialSum ω (maxLStarBlock L (blockStartAfter L x i)) j ≤ _
      dsimp [s, upper]
      linarith [(bounds j).1]
    linarith [(bounds i).2]
  have hs := summable_of_sum_range_le (nonneg h.pos x) fun i => (bounds i).1
  have value : ∑' i, term ω x i = z := by
    refine le_antisymm (Real.tsum_le_of_sum_range_le (nonneg h.pos x) fun i => (bounds i).1) ?_
    by_contra! hlt
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) h.lt
    obtain ⟨k, hik, hk⟩ := hstop i
    have hu := (bounds (k + 1)).2
    rw [upper_reset hk] at hu
    have hp : partialSum ω x (k + 1) ≤ ∑' j, term ω x j :=
      hs.sum_le_tsum _ fun j _ => nonneg h.pos _ j
    have hw : ω ^ (k + 1) < ω ^ i := pow_right_strictAnti₀ h.pos h.lt (by omega)
    linarith
  refine ⟨x, ⟨?_, blocks_of_admissible hle hstop⟩, value⟩
  rintro rfl
  exact hz.1.ne (by simpa [term] using value)

private theorem lex_of_lt (h : toLex x < toLex y) : DescLexLT x y := by
  obtain ⟨i, hp, hi⟩ := h
  exact ⟨i, hi, hp⟩

private theorem Radix.bij (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) :
    Set.BijOn (fun x => ∑' i, term ω x i) (lStarCollection L) (Set.Ioo 0 1) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun _ hz => h.surj hz⟩
  · obtain ⟨hs, hb⟩ := h.interval hL he hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.1
    refine ⟨hs.tsum_pos (nonneg h.pos x) i (mul_pos ?_ (pow_pos h.pos _)), ?_⟩
    · exact_mod_cast Nat.pos_of_ne_zero hi
    · simpa only [upper_zero] using (hb 0).2
  · rcases lt_trichotomy (toLex x) (toLex y) with hlt | heq | hgt
    · exact ((h.compare hL he hx hy (lex_of_lt hlt)).ne hxy).elim
    · exact toLex_inj.mp heq
    · exact ((h.compare hL he hy hx (lex_of_lt hgt)).ne hxy.symm).elim

private theorem Radix.forced (h : Radix L ω) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {Q : ℕ → ℝ} (ha : StrictAnti Q) (hp : ∀ n, 0 < Q n ∧ Q n < 1)
    (hb : Set.BijOn (fun x : ℕ → ℕ => ∑' i, (x i : ℝ) * Q i) (lStarCollection L) (Set.Ioo 0 1)) :
    Q = fun i => ω ^ (i + 1) := by
  obtain ⟨hq, hm⟩ := geometric_of_bijOn_lStarCollection hL he ha hp hb
  have h0 : Q 0 = ω := by
    apply h.unique he (hp 0).1
    exact (tsum_congr fun i => congrArg ((maxLStarBlock L 0 i : ℝ) * ·) (hq i).symm).trans
      ((hm 0).trans (pow_zero _))
  exact funext fun i => (hq i).trans (by rw [h0])

private theorem polynomial_eq_one (hL : 2 ≤ L.length)
    (hr : -1 + ∑ k ∈ Ico 1 L.length, (L.getD (k - 1) 0 : ℝ) * ω ^ k +
      (1 + (L.getD (L.length - 1) 0 : ℝ)) * ω ^ L.length = 0) : polynomial L ω = 1 := by
  rw [sum_Ico_eq_sum_range] at hr
  simp only [Nat.add_comm 1, Nat.add_sub_cancel] at hr
  have hn : L.length - 1 + 1 = L.length := by omega
  have hs := sum_range_succ (fun i => (L.getD i 0 : ℝ) * ω ^ (i + 1)) (L.length - 1)
  rw [hn] at hs
  unfold polynomial
  rw [hs]
  linarith

end RealExpansion

open RealExpansion

/-- **Real Zeckendorf expansions.** Let $L = (e_1, \dots, e_N)$ be a list of natural numbers with
$N \ge 2$ and $e_1 \ne 0$, and let $E^*$ be its $L^*$-collection; indices of coefficient functions
and sequences start at $0$. There is a unique strictly decreasing sequence $(Q_m)_{m \ge 0}$ in
$(0, 1)$ such that $\varepsilon \mapsto \sum_k \varepsilon_k Q_k$ is a bijection from $E^*$ onto
$(0, 1)$. Moreover, every such sequence $Q$ has the following properties: for
$\varepsilon, \delta \in E^*$, $\varepsilon <_d \delta$ (that is, $\varepsilon_k < \delta_k$ at
the smallest index $k$ where $\varepsilon$ and $\delta$ differ) if and only if
$\sum_k \varepsilon_k Q_k < \sum_k \delta_k Q_k$; for every $m$, $Q_m = \sum_k \bar\beta_k Q_k$,
where $\bar\beta$ is the maximal $L^*$-block starting at index $m + 1$; and if $\omega > 0$
satisfies $-1 + \sum_{k=1}^{N-1} e_k \omega^k + (1 + e_N) \omega^N = 0$, then
$Q_m = \omega^{m+1}$ for every $m$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 6 (`integers-2025-A25-thm-6`; arXiv:2308.12872v1, Section 2.3, quoting Chang 2021). -/
public theorem existsUnique_lStar_fundamentalSequence (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) :
    (∃! Q : ℕ → ℝ, StrictAnti Q ∧ (∀ n, 0 < Q n ∧ Q n < 1) ∧
      Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L) (Set.Ioo 0 1)) ∧
    ∀ Q : ℕ → ℝ, StrictAnti Q → (∀ n, 0 < Q n ∧ Q n < 1) →
      Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L) (Set.Ioo 0 1) →
      (∀ ε ∈ lStarCollection L, ∀ δ ∈ lStarCollection L,
        DescLexLT ε δ ↔ ∑' k, (ε k : ℝ) * Q k < ∑' k, (δ k : ℝ) * Q k) ∧
      (∀ m, Q m = ∑' k, (maxLStarBlock L (m + 1) k : ℝ) * Q k) ∧
      ∀ ω : ℝ, 0 < ω →
        -1 + ∑ k ∈ Finset.Ico 1 L.length, (L.getD (k - 1) 0 : ℝ) * ω ^ k +
          (1 + (L.getD (L.length - 1) 0 : ℝ)) * ω ^ L.length = 0 →
        ∀ m, Q m = ω ^ (m + 1) := by
  obtain ⟨r, h⟩ := exists_radix hL he
  constructor
  · refine ⟨fun n => r ^ (n + 1), ⟨?_, ?_, h.bij hL he⟩, fun _ hQ =>
      h.forced hL he hQ.1 hQ.2.1 hQ.2.2⟩
    · exact fun _ _ hij => pow_right_strictAnti₀ h.pos h.lt (Nat.succ_lt_succ hij)
    · exact fun n => ⟨pow_pos h.pos _, pow_lt_one₀ h.pos.le h.lt (Nat.succ_ne_zero n)⟩
  · intro Q ha hp hb
    rw [h.forced hL he ha hp hb]
    refine ⟨fun x hx y hy => ⟨h.compare hL he hx hy, fun hlt => ?_⟩,
      fun m => (h.full (m + 1)).tsum_eq.symm, fun ω hω hr m => ?_⟩
    · rcases lt_trichotomy (toLex x) (toLex y) with hxy | heq | hyx
      · exact lex_of_lt hxy
      · rw [toLex_inj.mp heq] at hlt
        exact hlt.false.elim
      · exact (h.compare hL he hy hx (lex_of_lt hyx)).not_ge hlt.le |>.elim
    · exact congrArg (· ^ (m + 1)) <|
        (radix_of_root hL he hω (polynomial_eq_one hL hr)).unique he h.pos
          ((h.full 0).tsum_eq.trans (pow_zero _))

end MetaMathlibExt
