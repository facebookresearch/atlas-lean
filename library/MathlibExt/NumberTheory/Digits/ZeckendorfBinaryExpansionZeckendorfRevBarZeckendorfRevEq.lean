/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Digits.BinaryFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryRank
public import MathlibExt.NumberTheory.Digits.ZeckendorfBlockCountRecurrence
public import MathlibExt.NumberTheory.Digits.ZeckendorfFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockCount
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockLex
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
public import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal
import Mathlib.Data.Finsupp.Lex

/-!
# Reversing the bar of a reversed Zeckendorf prefix

This module proves `MetaMathlibExt.zeckendorfRev_bar_zeckendorfRev_eq`
for periodic Zeckendorf pairs.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers


variable {L : List ℕ} {x y : ℕ → ℕ} {n : ℕ}

private theorem rev_apply (n : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    zeckendorfRev n x j = if j < n then x (n - 1 - j) else 0 := by
  classical
  simp [zeckendorfRev, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private theorem rev_rev (n : ℕ) (x : ℕ → ℕ) :
    ⇑(zeckendorfRev n (zeckendorfRev n x)) = fun i => if i < n then x i else 0 := by
  funext i
  by_cases hi : i < n
  · simp [rev_apply, hi, show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega]
  · simp [rev_apply, hi]

private theorem theta_apply (L : List ℕ) (m j : ℕ) :
    periodicTheta L m j = if j < m then L.getD ((m - 1 - j) % L.length) 0 else 0 := by
  change zeckendorfRev m (fun i => L.getD (i % L.length) 0) j = _
  exact rev_apply _ _ _

private def blockStart (L : List ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if x i = maxLStarBlock L (blockStart L x i) i then blockStart L x i else i + 1

private theorem blockStart_le (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) : blockStart L x i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blockStart]
    split <;> omega

private theorem blockStart_congr {k : ℕ} (h : ∀ i < k, x i = y i) :
    blockStart L x k = blockStart L y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockStart, blockStart, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem blockStart_eq_of_match {s k : ℕ} (hs : blockStart L x s = s) (hsk : s ≤ k)
    (h : ∀ i, s ≤ i → i < k → x i = maxLStarBlock L s i) : blockStart L x k = s := by
  induction k, hsk using Nat.le_induction with
  | base => exact hs
  | succ k hsk ih =>
    rw [blockStart, ih (fun i hi hik => h i hi (by omega)), ite_eq_left (h k hsk (by omega))]

private abbrev Fits (L : List ℕ) (x : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, x i ≤ maxLStarBlock L (blockStart L x i) i

-- A maximal block may remain open at the end of a finite word.
private theorem start_of_intervals (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    (hdisj : I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2))
    (hmatch : ∀ p ∈ I, ∀ i, p.1 ≤ i → i < p.2 → i < n → x i = maxLStarBlock L p.1 i)
    (hstop : ∀ p ∈ I, p.2 + 1 < n → x p.2 ≠ maxLStarBlock L p.1 p.2)
    (hzero : ∀ i < n, (∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → x i = 0)
    {i : ℕ} (hi : i < n) :
    (∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → blockStart L x i = p.1) ∧
      ((∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → blockStart L x i = i) := by
  induction i with
  | zero => exact ⟨fun _ _ hip => (Nat.eq_zero_of_le_zero hip.1).symm, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨hinside, houtside⟩ := ih (by omega)
    have reset (hend : ∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → p.2 = i) :
        blockStart L x (i + 1) = i + 1 := by
      classical
      rw [blockStart, ite_eq_right]
      by_cases h : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
      · obtain ⟨p, hp, hip⟩ := h
        have hpi := hend p hp hip
        rw [hinside p hp hip, ← hpi]
        exact hstop p hp (by omega)
      · push Not at h
        rw [houtside h, hzero i (by omega) h, maxLStarBlock_of_le le_rfl]
        simpa using he.symm
    constructor
    · intro p hp hip
      by_cases hpi : p.1 ≤ i
      · rw [blockStart, hinside p hp ⟨hpi, by have := hip.2; omega⟩,
          ite_eq_left (hmatch p hp i hpi (by have := hip.2; omega) (by omega))]
      · have hpstart : p.1 = i + 1 := by have := hip.1; omega
        rw [hpstart]
        apply reset
        intro q hq hiq
        by_contra hqi
        have hqp : q ≠ p := fun h => hpi (h ▸ hiq.1)
        exact Set.disjoint_left.mp (hdisj hq hp hqp)
          ⟨hiq.1.trans (Nat.le_succ _), by have := hiq.2; omega⟩ hip
    · intro h
      apply reset
      intro p hp hip
      by_contra hpi
      exact h p hp ⟨hip.1.trans (Nat.le_succ _), by have := hip.2; omega⟩

private theorem fits_of_intervals (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    (hdisj : I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2))
    (hmatch : ∀ p ∈ I, ∀ i, p.1 ≤ i → i < p.2 → i < n → x i = maxLStarBlock L p.1 i)
    (hend : ∀ p ∈ I, p.2 < n → x p.2 ≤ maxLStarBlock L p.1 p.2)
    (hstop : ∀ p ∈ I, p.2 + 1 < n → x p.2 ≠ maxLStarBlock L p.1 p.2)
    (hzero : ∀ i < n, (∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → x i = 0) : Fits L x n := by
  classical
  intro i hi
  by_cases h : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hip⟩ := h
    rw [(start_of_intervals he hdisj hmatch hstop hzero hi).1 p hp hip]
    rcases hip.2.eq_or_lt with h | h
    · simpa [h] using hend p hp (h ▸ hi)
    · exact (hmatch p hp i hip.1 h hi).le
  · push Not at h
    rw [hzero i hi h]
    exact Nat.zero_le _

private theorem start_of_blockSum (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    (h : IsLStarBlockSum L I x) {i : ℕ} :
    (∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → blockStart L x i = p.1) ∧
      ((∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → blockStart L x i = i) :=
  start_of_intervals he h.2.1 (fun p hp j hlo hhi _ => (h.2.2.1 p hp).1 j hlo hhi)
    (fun p hp _ => (h.2.2.1 p hp).2.ne) (fun j _ => h.2.2.2 j) (Nat.lt_succ_self i)

private theorem fits_of_blockSum (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    (h : IsLStarBlockSum L I x) : Fits L x n :=
  fits_of_intervals he h.2.1 (fun p hp j hlo hhi _ => (h.2.2.1 p hp).1 j hlo hhi)
    (fun p hp _ => (h.2.2.1 p hp).2.le) (fun p hp _ => (h.2.2.1 p hp).2.ne)
    (fun j _ => h.2.2.2 j)


private noncomputable def piece (n : ℕ) (x : ℕ → ℕ) (s t : ℕ) : ℕ →₀ ℕ :=
  zeckendorfRev n (fun i => if s ≤ i ∧ i < t then x i else 0)

private theorem theta_reflect {s i : ℕ} (hsi : s ≤ i) (hi : i < n) :
    periodicTheta L (n - s) (n - 1 - i) = maxLStarBlock L s i := by
  rw [theta_apply, ite_eq_left (by omega), maxLStarBlock_of_le hsi,
    show n - s - 1 - (n - 1 - i) = i - s by omega]

private theorem isLBlock_piece {s k : ℕ} (hsk : s ≤ k) (hk : k < n)
    (hm : ∀ i, s ≤ i → i < k → x i = maxLStarBlock L s i)
    (he : x k < maxLStarBlock L s k ∨ k + 1 = n ∧ x k = maxLStarBlock L s k) :
    IsLBlock L (piece n x s (k + 1)) (n - 1 - k) (n - s) := by
  have hd {j : ℕ} (hj : j < n) : piece n x s (k + 1) j =
      if s ≤ n - 1 - j ∧ n - 1 - j < k + 1 then x (n - 1 - j) else 0 := by
    rw [piece, rev_apply, ite_eq_left hj]
  have htop {j : ℕ} (hj : n - 1 - k < j) :
      piece n x s (k + 1) j = periodicTheta L (n - s) j := by
    by_cases hj' : j < n - s
    · have hi : s ≤ n - 1 - j := by omega
      rw [hd (by omega), ite_eq_left ⟨hi, by omega⟩, hm _ hi (by omega),
        ← theta_reflect (n := n) hi (by omega), show n - 1 - (n - 1 - j) = j by omega]
    · rw [theta_apply, ite_eq_right hj']
      by_cases h : j < n
      · rw [hd h, ite_eq_right (by omega)]
      · simp [piece, rev_apply, h]
  have hlast : piece n x s (k + 1) (n - 1 - k) = x k := by
    rw [hd (by omega), show n - 1 - (n - 1 - k) = k by omega, ite_eq_left ⟨hsk, by omega⟩]
  refine ⟨by omega, by omega, ?_⟩
  rcases he with hlt | ⟨hn, heq⟩
  · refine Or.inr ⟨?_, by rwa [hlast, theta_reflect hsk hk], ?_⟩
    · ext j
      by_cases hj : n - 1 - k < j
      · simpa [Finsupp.filter_apply, hj] using htop hj
      · simp [hj]
    · ext j
      by_cases hj : j < n - 1 - k
      · rw [Finsupp.filter_apply, ite_eq_left hj, hd (by omega), ite_eq_right (by omega),
          Finsupp.zero_apply]
      · simp [hj]
  · refine Or.inl ⟨by omega, ?_⟩
    ext j
    by_cases hj : n - 1 - k < j
    · exact htop hj
    · have eq : j = n - 1 - k := by omega
      rw [eq, hlast, theta_reflect hsk hk, heq]

private abbrev IntegerBlock := (ℕ →₀ ℕ) × ℕ × ℕ

private def HasBlocks (L : List ℕ) (n : ℕ) (x : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ B : List IntegerBlock, (∀ p ∈ B, IsLBlock L p.1 p.2.1 p.2.2 ∧ n - t ≤ p.2.1) ∧
    B.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
    piece n x 0 t = (B.map Prod.fst).sum

private theorem hasBlocks_append {s k : ℕ} (hs : HasBlocks L n x s) (hsk : s ≤ k)
    (hk : k < n) (hm : ∀ i, s ≤ i → i < k → x i = maxLStarBlock L s i)
    (he : x k < maxLStarBlock L s k ∨ k + 1 = n ∧ x k = maxLStarBlock L s k) :
    HasBlocks L n x (k + 1) := by
  obtain ⟨B, hB, hd, hsum⟩ := hs
  let p : IntegerBlock := (piece n x s (k + 1), n - 1 - k, n - s)
  refine ⟨p :: B, ?_, List.pairwise_cons.mpr ⟨fun q hq => Or.inl (hB q hq).2, hd⟩, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨isLBlock_piece hsk hk hm he, by dsimp [p]; omega⟩
    · exact ⟨(hB q hq).1, (by omega : n - (k + 1) ≤ n - s).trans (hB q hq).2⟩
  · simp only [List.map_cons, List.sum_cons, ← hsum]
    ext j
    simp only [p, piece, Finsupp.add_apply, rev_apply, Nat.zero_le, true_and]
    by_cases hj : j < n
    · simp only [ite_eq_left hj]
      by_cases h : n - 1 - j < s
      · simp [h, show n - 1 - j < k + 1 by omega, show ¬ s ≤ n - 1 - j by omega]
      · simp [h, Nat.le_of_not_gt h]
    · simp [hj]

private theorem mem_of_fits (h : Fits L x n) :
    zeckendorfRev n x ∈ periodicZeckendorfCollection L := by
  have aux (i : ℕ) (hi : i ≤ n) :
      HasBlocks L n x (blockStart L x i) ∧
        ∀ j, blockStart L x i ≤ j → j < i → x j = maxLStarBlock L (blockStart L x i) j := by
    induction i with
    | zero =>
      exact ⟨⟨[], by simp, by simp, by ext j; simp [blockStart, piece, rev_apply]⟩,
        fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ i ih =>
      obtain ⟨hB, hm⟩ := ih (by omega)
      by_cases he : x i = maxLStarBlock L (blockStart L x i) i
      · rw [blockStart, ite_eq_left he]
        refine ⟨hB, fun j hj hji => ?_⟩
        rcases (show j ≤ i by omega).eq_or_lt with rfl | hj'
        · exact he
        · exact hm j hj hj'
      · rw [blockStart, ite_eq_right he]
        exact ⟨hasBlocks_append hB (blockStart_le L x i) (by omega) hm
          (Or.inl (lt_of_le_of_ne (h i (by omega)) he)), fun _ hj hj' => (hj'.not_ge hj).elim⟩
  obtain ⟨hB, hm⟩ := aux n le_rfl
  have hfull : HasBlocks L n x n := by
    by_cases hs : blockStart L x n = n
    · rwa [hs] at hB
    · have hsn := lt_of_le_of_ne (blockStart_le L x n) hs
      obtain ⟨B, hB', hd, hsum⟩ := hasBlocks_append hB (by omega : blockStart L x n ≤ n - 1)
        (by omega : n - 1 < n) (fun j hj hj' => hm j hj (by omega))
        (Or.inr ⟨by omega, hm (n - 1) (by omega) (by omega)⟩)
      rw [show n - 1 + 1 = n by omega] at hB' hsum
      exact ⟨B, hB', hd, hsum⟩
  obtain ⟨B, hB, hd, hsum⟩ := hfull
  refine ⟨B, fun p hp => (hB p hp).1, hd, ?_⟩
  rw [← hsum]
  ext j
  by_cases hj : j < n
  · simp [piece, rev_apply, hj, show n - 1 - j < n by omega]
  · simp [piece, rev_apply, hj]


private theorem integerBlock_above {δ : ℕ →₀ ℕ} {lo m : ℕ} (h : IsLBlock L δ lo m)
    {j : ℕ} (hj : lo < j) : δ j = periodicTheta L m j := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨hf, _, _⟩
  · rfl
  · simpa [Finsupp.filter_apply, hj] using DFunLike.congr_fun hf j

private theorem integerBlock_zero {δ : ℕ →₀ ℕ} {lo m : ℕ} (h : IsLBlock L δ lo m)
    {j : ℕ} (hj : j ∉ Set.Ico lo m) : δ j = 0 := by
  by_cases hjlo : j < lo
  · rcases h.2.2 with ⟨hl, _⟩ | ⟨_, _, hf⟩
    · omega
    · simpa [Finsupp.filter_apply, hjlo] using DFunLike.congr_fun hf j
  · have hjm : m ≤ j := le_of_not_gt (fun hlt => hj ⟨le_of_not_gt hjlo, hlt⟩)
    rw [integerBlock_above h (h.2.1.trans_le hjm), theta_apply, ite_eq_right (not_lt.mpr hjm)]

private theorem fits_of_mem (he : L.getD 0 0 ≠ 0)
    (h : zeckendorfRev n x ∈ periodicZeckendorfCollection L) : Fits L x n := by
  classical
  obtain ⟨B, hB, hpair, hsum⟩ := h
  have hnodup : B.Nodup := hpair.imp_of_mem fun {a b} ha _ hsep heq => by
    subst b
    exact (not_le_of_gt (hB a ha).2.1) (hsep.elim id id)
  let S := B.toFinset
  have hb (p : IntegerBlock) (hp : p ∈ S) := hB p (List.mem_toFinset.mp hp)
  let : Std.Symm (fun a b : IntegerBlock => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) :=
    ⟨fun _ _ h => h.symm⟩
  have hd (p : IntegerBlock) (hp : p ∈ S) (q : IntegerBlock) (hq : q ∈ S) (hne : p ≠ q) :
      Disjoint (Set.Ico p.2.1 p.2.2) (Set.Ico q.2.1 q.2.2) := by
    have hs := hpair.forall (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) hne
    exact Set.disjoint_left.mpr fun j hj hj' => hs.elim
      (fun h => hj.2.not_ge (h.trans hj'.1)) (fun h => hj'.2.not_ge (h.trans hj.1))
  have hs (j : ℕ) : zeckendorfRev n x j = ∑ p ∈ S, p.1 j := by
    rw [hsum, ← List.sum_toFinset Prod.fst hnodup, Finsupp.finsetSum_apply]
  have digit (p : IntegerBlock) (hp : p ∈ S) {j : ℕ} (hj : j ∈ Set.Ico p.2.1 p.2.2) :
      zeckendorfRev n x j = p.1 j := by
    rw [hs]
    exact Finset.sum_eq_single_of_mem p hp fun q hq hne =>
      integerBlock_zero (hb q hq) (fun hj' => Set.disjoint_left.mp (hd q hq p hp hne) hj' hj)
  have bounded (p : IntegerBlock) (hp : p ∈ S) (hlo : p.2.1 < n) : p.2.2 ≤ n := by
    by_contra! hm
    have hlt : p.2.1 < p.2.2 - 1 := by omega
    have ht := digit p hp (j := p.2.2 - 1) ⟨hlt.le, by omega⟩
    rw [rev_apply, ite_eq_right (by omega), integerBlock_above (hb p hp) hlt, theta_apply,
      ite_eq_left (by omega), Nat.sub_self, Nat.zero_mod] at ht
    exact he ht.symm
  let reflect (p : IntegerBlock) := (n - p.2.2, n - 1 - p.2.1)
  let I := reflect '' {p ∈ (S : Set IntegerBlock) | p.2.1 < n}
  have interval (p : IntegerBlock) (hp : p ∈ S) (hlo : p.2.1 < n) {i : ℕ} :
      i ∈ Set.Icc (reflect p).1 (reflect p).2 ↔
        i < n ∧ n - 1 - i ∈ Set.Ico p.2.1 p.2.2 := by
    have hm := bounded p hp hlo
    have ht := (hb p hp).2.1
    simp only [reflect, Set.mem_Icc, Set.mem_Ico]
    omega
  have reflectedDigit (p : IntegerBlock) (hp : p ∈ S) (hlo : p.2.1 < n) {i : ℕ}
      (hi : i ∈ Set.Icc (reflect p).1 (reflect p).2) :
      x i = p.1 (n - 1 - i) := by
    obtain ⟨hin, hji⟩ := (interval p hp hlo).mp hi
    simpa [rev_apply, show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega]
      using digit p hp hji
  have cap (p : IntegerBlock) (hp : p ∈ S) (hlo : p.2.1 < n) {i : ℕ}
      (hi : i ∈ Set.Icc (reflect p).1 (reflect p).2) :
      periodicTheta L p.2.2 (n - 1 - i) = maxLStarBlock L (reflect p).1 i := by
    have hpn := bounded p hp hlo
    have hin := ((interval p hp hlo).mp hi).1
    simpa [reflect, show n - (n - p.2.2) = p.2.2 by omega] using
      (theta_reflect (L := L) hi.1 hin)
  have end_mem (p : IntegerBlock) (hp : p ∈ S) (hlo : p.2.1 < n) :
      (reflect p).2 ∈ Set.Icc (reflect p).1 (reflect p).2 := by
    apply (interval p hp hlo).mpr
    have hpm := (hb p hp).2.1
    dsimp [reflect]
    exact ⟨by omega, by rw [show n - 1 - (n - 1 - p.2.1) = p.2.1 by omega]; exact ⟨le_rfl, hpm⟩⟩
  apply fits_of_intervals he (I := I)
  · rintro _ ⟨p, ⟨hp, hlo⟩, rfl⟩ _ ⟨q, ⟨hq, hqlo⟩, rfl⟩ hne
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp
      (hd p hp q hq (ne_of_apply_ne reflect hne))
      ((interval p hp hlo).mp hi).2 ((interval q hq hqlo).mp hj).2
  · rintro _ ⟨p, ⟨hp, hlo⟩, rfl⟩ i hi hk _
    have him : i ∈ Set.Icc (reflect p).1 (reflect p).2 := ⟨hi, hk.le⟩
    rw [reflectedDigit p hp hlo him, ← cap p hp hlo him]
    apply integerBlock_above (hb p hp)
    dsimp [reflect] at hk
    omega
  · rintro _ ⟨p, ⟨hp, hlo⟩, rfl⟩ _
    have hi := end_mem p hp hlo
    rw [reflectedDigit p hp hlo hi, ← cap p hp hlo hi]
    have hr : n - 1 - (reflect p).2 = p.2.1 := by dsimp [reflect]; omega
    rw [hr]
    rcases (hb p hp).2.2 with ⟨_, heq⟩ | ⟨_, hlt, _⟩
    · rw [heq]
    · exact hlt.le
  · rintro _ ⟨p, ⟨hp, hlo⟩, rfl⟩ hn
    have hi := end_mem p hp hlo
    rw [reflectedDigit p hp hlo hi, ← cap p hp hlo hi]
    have hr : n - 1 - (reflect p).2 = p.2.1 := by dsimp [reflect]; omega
    rw [hr]
    rcases (hb p hp).2.2 with ⟨hl, _⟩ | ⟨_, hlt, _⟩
    · dsimp [reflect] at hn
      omega
    · exact hlt.ne
  · intro i hi hz
    have hval := hs (n - 1 - i)
    rw [Finset.sum_eq_zero (fun p hp => integerBlock_zero (hb p hp) (fun hj => by
      have hlo : p.2.1 < n := by have := hj.1; omega
      exact hz (reflect p) ⟨p, ⟨hp, hlo⟩, rfl⟩ ((interval p hp hlo).mpr ⟨hi, hj⟩)))] at hval
    simpa [rev_apply, show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega]
      using hval


private abbrev Digits := ℕ →₀ ℕ

open scoped Finsupp in
private theorem asc_iff {a d : Digits} : AscLexLT a d ↔ toColex a < toColex d := by
  simp only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]

private theorem asc_rev_iff :
    AscLexLT (zeckendorfRev n x) (zeckendorfRev n y) ↔
      ∃ k < n, x k < y k ∧ ∀ i < k, x i = y i := by
  constructor
  · rintro ⟨j, hj, he⟩
    have hjn : j < n := by
      by_contra h
      simp [rev_apply, h] at hj
    refine ⟨n - 1 - j, by omega, by simpa [rev_apply, hjn] using hj, ?_⟩
    intro i hi
    simpa [rev_apply, show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega]
      using he (n - 1 - i) (by omega)
  · rintro ⟨k, hk, hlt, hbefore⟩
    refine ⟨n - 1 - k, ?_, ?_⟩
    · simpa [rev_apply, show n - 1 - k < n by omega, show n - 1 - (n - 1 - k) = k by omega]
        using hlt
    · intro j hj
      by_cases hjn : j < n
      · simpa [rev_apply, hjn] using hbefore (n - 1 - j) (by omega)
      · simp [rev_apply, hjn]

private theorem recover_below {z : Digits} (h : AscLexLT z (zeckendorfRev n x)) :
    zeckendorfRev n (zeckendorfRev n z) = z := by
  obtain ⟨k, hk, htail⟩ := h
  have hkn : k < n := by
    by_contra h
    simp [rev_apply, h] at hk
  ext j
  change (⇑(zeckendorfRev n (zeckendorfRev n (⇑z))) : ℕ → ℕ) j = z j
  rw [rev_rev]
  by_cases hj : j < n
  · simp [hj]
  · simpa [hj, rev_apply] using (htail j (by omega)).symm

private theorem finite_below (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0) :
    {z | z ∈ periodicZeckendorfCollection L ∧ AscLexLT z (zeckendorfRev n x)}.Finite := by
  classical
  let S := {z | z ∈ periodicZeckendorfCollection L ∧ AscLexLT z (zeckendorfRev n x)}
  let B := (Finset.range L.length).sup (fun j => L.getD j 0)
  let f (z : S) (i : Fin n) : Fin (B + 1) :=
    ⟨zeckendorfRev n (⇑z.val) i, by
      have hz := recover_below z.property.2
      have hm : zeckendorfRev n (zeckendorfRev n z.val) ∈ periodicZeckendorfCollection L := by
        rw [hz]
        exact z.property.1
      have h := fits_of_mem he hm
      have hi := h i i.isLt
      rw [maxLStarBlock_of_le (blockStart_le L _ i)] at hi
      have hb : L.getD ((i - blockStart L (⇑(zeckendorfRev n (⇑z.val))) i) % L.length) 0 ≤ B :=
        Finset.le_sup (f := fun j => L.getD j 0) (Finset.mem_range.mpr (Nat.mod_lt _ hL))
      omega⟩
  have hf : Function.Injective f := by
    intro a d h
    apply Subtype.ext
    rw [← recover_below a.property.2, ← recover_below d.property.2]
    congr 1
    funext j
    by_cases hj : j < n
    · exact congrArg Fin.val (congrFun h (⟨j, hj⟩ : Fin n))
    · simp [rev_apply, hj]
  let : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

open scoped Finsupp in
private theorem bar_eq_of_nonzero_cut (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hy : zeckendorfRev n y ∈ periodicZeckendorfCollection L) (hy0 : zeckendorfRev n y ≠ 0)
    (hcut : ∀ z ∈ periodicZeckendorfCollection L,
      AscLexLT z (zeckendorfRev n x) ↔ AscLexLT z (zeckendorfRev n y)) :
    zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x) = zeckendorfRev n y := by
  classical
  let E := periodicZeckendorfCollection L
  let S := {z | z ∈ E ∧ AscLexLT z (zeckendorfRev n y)}
  have hn : S.Nonempty := by
    have hzero : (0 : Digits) ∈ E := ⟨[], by simp, by simp, by simp⟩
    refine ⟨0, hzero, asc_iff.mpr ?_⟩
    exact lt_of_le_of_ne (Finsupp.toColex_monotone (zero_le : (0 : Digits) ≤ _))
      (toColex.injective.ne (Ne.symm hy0))
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image S toColex (finite_below hL he) hn
  have hpred : IsImmediatePredecessor E (zeckendorfRev n x) p := by
    refine ⟨hp.1, (hcut p hp.1).mpr hp.2, fun z hz hzx => ?_⟩
    exact (hmax z ⟨hz, (hcut z hz).mp hzx⟩).eq_or_lt.imp
      (fun h => toColex.injective h) asc_iff.mpr
  have hsucc : IsImmediateSuccessor E p (zeckendorfRev n y) := by
    refine ⟨hy, hp.2, fun z hz hpz => ?_⟩
    have hnlt : ¬ toColex z < toColex (zeckendorfRev n y) :=
      fun h => (asc_iff.mp hpz).not_ge (hmax z ⟨hz, asc_iff.mpr h⟩)
    exact (le_of_not_gt hnlt).eq_or_lt.imp (fun h => (toColex.injective h).symm) asc_iff.mpr
  have hex : ∃ a q, IsImmediatePredecessor E (zeckendorfRev n x) q ∧
      IsImmediateSuccessor E q a := ⟨_, p, hpred, hsucc⟩
  rw [zeckendorfBar, dite_eq_left hex]
  obtain ⟨q, hq, hs⟩ := hex.choose_spec
  have hpq : q = p := by
    apply toColex.injective
    apply le_antisymm
    · exact (hpred.2.2 q hq.1 hq.2.1).elim
        (fun h => (congrArg toColex h).le) (fun h => (asc_iff.mp h).le)
    · exact (hq.2.2 p hpred.1 hpred.2.1).elim
        (fun h => (congrArg toColex h).le) (fun h => (asc_iff.mp h).le)
  subst q
  apply toColex.injective
  apply le_antisymm
  · exact (hs.2.2 _ hy hsucc.2.1).elim
      (fun h => (congrArg toColex h.symm).le) (fun h => (asc_iff.mp h).le)
  · exact (hsucc.2.2 _ hs.1 hs.2.1).elim
      (fun h => (congrArg toColex h.symm).le) (fun h => (asc_iff.mp h).le)

private theorem bar_zero (E : Set Digits) : zeckendorfBar E 0 = 0 := by
  classical
  have hnone : ¬ ∃ a q, IsImmediatePredecessor E 0 q ∧ IsImmediateSuccessor E q a := by
    rintro ⟨a, q, ⟨_, ⟨k, hk, _⟩, _⟩, _⟩
    exact (Nat.not_lt_zero (q k)) hk
  rw [zeckendorfBar, dite_eq_right hnone]

private theorem desc_not_ge (h : DescLexLT x y) : ¬ (y = x ∨ DescLexLT y x) := by
  rintro (rfl | ⟨j, hj, hjpre⟩)
  · obtain ⟨k, hk, _⟩ := h
    exact hk.false
  · obtain ⟨k, hk, hkpre⟩ := h
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [hkpre j hjk] at hj
      exact hj.false
    · exact (hk.trans hj).false
    · rw [hjpre k hkj] at hk
      exact hk.false

private theorem prefix_fits {b : ℕ} {I : Set (ℕ × ℕ)} (he : L.getD 0 0 ≠ 0)
    (hI : IsLStarBlockSum L I (fun i => if i < b then x i else 0))
    (hIb : ∀ p ∈ I, p.2 < b) :
    Fits L x b ∧ blockStart L x b = b := by
  have hpre (i : ℕ) (hi : i < b) : (if i < b then x i else 0) = x i := ite_eq_left hi
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← blockStart_congr (L := L) (fun j hj => hpre j (hj.trans hi)), ← hpre i hi]
    exact fits_of_blockSum he hI i hi
  · rw [← blockStart_congr (L := L) hpre]
    exact (start_of_blockSum he hI).2 (fun p hp hi => (hIb p hp).not_ge hi.2)

private theorem digit_lt_before_reset {c : ℕ}
    (h : Fits L x (c + 1)) (hs : blockStart L x (c + 1) = c + 1) :
    x c < maxLStarBlock L (blockStart L x c) c := by
  apply lt_of_le_of_ne (h c (Nat.lt_succ_self c))
  intro heq
  rw [blockStart, ite_eq_left heq] at hs
  have := blockStart_le L x c
  omega

private def increment (x : ℕ → ℕ) (c i : ℕ) : ℕ :=
  if i < c then x i else if i = c then x i + 1 else 0

private theorem fits_increment {c : ℕ} (h : Fits L x (c + 1))
    (hlt : x c < maxLStarBlock L (blockStart L x c) c) : Fits L (increment x c) n := by
  have hagree (i : ℕ) (hi : i < c) : increment x c i = x i := by simp [increment, hi]
  intro i _
  rcases lt_trichotomy i c with hi | rfl | hi
  · rw [blockStart_congr (fun j hj => hagree j (hj.trans hi)), hagree i hi]
    exact h i (by omega)
  · rw [blockStart_congr hagree]
    simpa [increment] using Nat.succ_le_of_lt hlt
  · simp [increment, hi.not_gt, hi.ne']

private theorem first_difference_below {z : ℕ → ℕ} {b k : ℕ} (hn : k < n) (hbk : b ≤ k)
    (hstart : blockStart L x b = b) (hz : Fits L z n) (hpre : ∀ i < b, z i = x i)
    (hmatch : ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i)
    (hgt : maxLStarBlock L b k < x k) :
    ∃ j < n, z j < x j ∧ ∀ i < j, z i = x i := by
  classical
  have cap {j : ℕ} (hbj : b ≤ j) (hjk : j ≤ k) (heq : ∀ i < j, z i = x i) :
      z j ≤ maxLStarBlock L b j := by
    have hs := (blockStart_congr (L := L) hpre).trans hstart
    have hs' := blockStart_eq_of_match hs hbj (fun i hbi hij =>
      (heq i hij).trans (hmatch i hbi (hij.trans_le hjk)))
    simpa only [hs'] using hz j (hjk.trans_lt hn)
  have hd : ∃ j, j ≤ k ∧ z j ≠ x j := by
    by_contra! ha
    exact (hgt.not_ge (ha k le_rfl ▸ cap hbk le_rfl (fun i hi => ha i hi.le)))
  let j := Nat.find hd
  obtain ⟨hjk, hj⟩ := Nat.find_spec hd
  have hbefore (i : ℕ) (hi : i < j) : z i = x i := by
    by_contra he
    exact Nat.find_min hd hi ⟨hi.le.trans hjk, he⟩
  have hbj : b ≤ j := le_of_not_gt (fun h => hj (hpre j h))
  have hcap := cap hbj hjk hbefore
  refine ⟨j, hjk.trans_lt hn, ?_, hbefore⟩
  rcases hjk.eq_or_lt with h | h
  · exact hcap.trans_lt (by rw [show j = k from h]; exact hgt)
  · exact lt_of_le_of_ne (hcap.trans_eq (hmatch j hbj h).symm) hj

private theorem cut_increment (he : L.getD 0 0 ≠ 0) {c k : ℕ} (hn : k < n) (hck : c < k)
    (hs : blockStart L x (c + 1) = c + 1)
    (hmatch : ∀ i, c + 1 ≤ i → i < k → x i = maxLStarBlock L (c + 1) i)
    (hgt : maxLStarBlock L (c + 1) k < x k) :
    ∀ z ∈ periodicZeckendorfCollection L,
      AscLexLT z (zeckendorfRev n x) ↔ AscLexLT z (zeckendorfRev n (increment x c)) := by
  have hxy : AscLexLT (zeckendorfRev n x) (zeckendorfRev n (increment x c)) :=
    asc_rev_iff.mpr ⟨c, hck.trans hn, by simp [increment], fun i hi => by simp [increment, hi]⟩
  intro z hz
  refine ⟨fun h => asc_iff.mpr ((asc_iff.mp h).trans (asc_iff.mp hxy)), fun h => ?_⟩
  let w : ℕ → ℕ := zeckendorfRev n z
  have hw : zeckendorfRev n w = z := recover_below h
  rw [← hw, asc_rev_iff] at h ⊢
  obtain ⟨j, hjn, hj, hbefore⟩ := h
  rcases lt_trichotomy j c with hjc | rfl | hcj
  · exact ⟨j, hjn, by simpa [increment, hjc] using hj,
      fun i hi => by simpa [increment, hi.trans hjc] using hbefore i hi⟩
  · have hjle : w j ≤ x j := by simpa [increment, Nat.lt_succ_iff] using hj
    have hp (i : ℕ) (hi : i < j) : w i = x i := by simpa [increment, hi] using hbefore i hi
    rcases hjle.eq_or_lt with h | h
    · apply first_difference_below hn (by omega) hs (fits_of_mem he (hw ▸ hz)) ?_ hmatch hgt
      intro i hi
      rcases (show i ≤ j by omega).eq_or_lt with rfl | h'
      · exact h
      · exact hp i h'
    · exact ⟨j, hjn, h, hp⟩
  · simp [increment, hcj.not_gt, hcj.ne'] at hj

end Helpers

open Classical in
/-- **Lemma 10: $\mathrm{rev}_n$ of the bar of $\mathrm{rev}_n(\varepsilon)$.** Let
$(L, \tilde L)$ be a periodic Zeckendorf pair, $E$ the periodic Zeckendorf collection of $L$, and
$E^*$ and $\tilde E^*$ the $L^*$- and $\tilde L^*$-collections. Indices start at $0$. Write $<_d$
for the descending lexicographic order, $\bar\beta^{s+1}$ for the maximal $L^*$-block starting at
index $s$, $\mathrm{rev}_n$ for the reversal of the first $n$ entries, $\bar\mu$ for the bar of a
finitely supported $\mu$ relative to $E$, and $\mathrm{res}_n(\varepsilon)$ for $\varepsilon$
with every entry at an index $\ge n$ replaced by $0$. Let $\varepsilon \in \tilde E^*$ with
$\varepsilon <_d \bar\beta^1$. If $\varepsilon \in E^*$, then
$\mathrm{rev}_n(\overline{\mathrm{rev}_n(\varepsilon)}) = \mathrm{res}_n(\varepsilon)$ for every
$n \ge 1$. Moreover, let $b \ge 1$ be such that $\mathrm{res}_b(\varepsilon)$ is a sum of
disjoint proper $L^*$-blocks whose support intervals consist of indices below $b$, and such that
the coefficient function $\mu$ obtained from $\varepsilon$ by replacing every entry at an index
below $b$ by $0$ satisfies $\mu = \bar\beta^{b+1}$ or $\bar\beta^{b+1} <_d \mu$. Then for all
sufficiently large $n$, $\mathrm{rev}_n(\overline{\mathrm{rev}_n(\varepsilon)})$ equals
$\mathrm{res}_b(\varepsilon) + \beta^b$ if $\bar\beta^{b+1} <_d \mu$, where $\beta^b$ has entry
$1$ at index $b - 1$ and $0$ elsewhere, and equals $\mathrm{res}_n(\varepsilon)$ otherwise.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 10 (`integers-2025-A25-lem-10`). -/
public theorem zeckendorfRev_bar_zeckendorfRev_eq {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L')
    (hlt : DescLexLT ε (maxLStarBlock L 0)) :
    (ε ∈ lStarCollection L → ∀ n, 1 ≤ n →
      ⇑(zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε))) =
        fun i => if i < n then ε i else 0) ∧
    ∀ b I, 1 ≤ b → IsLStarBlockSum L I (fun i => if i < b then ε i else 0) →
      (∀ p ∈ I, p.2 < b) →
      (maxLStarBlock L b = (fun i => if i < b then 0 else ε i) ∨
        DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i)) →
      ∀ᶠ n in Filter.atTop,
        ⇑(zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε))) =
          if DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i) then
            (fun i => if i < b then ε i else 0) + ⇑(Finsupp.single (b - 1) 1)
          else fun i => if i < n then ε i else 0
    := by
  have hL : 0 < L.length := by have := hp.two_le_length; omega
  have he := hp.head_ne_zero
  have fixed {n : ℕ} (hn : Fits L ε n) (hne : zeckendorfRev n ε ≠ 0) :
      ⇑(zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε))) =
        fun i => if i < n then ε i else 0 := by
    rw [bar_eq_of_nonzero_cut hL he (mem_of_fits hn) hne (fun _ _ => Iff.rfl), rev_rev]
  constructor
  · intro h n _
    obtain ⟨I, hI⟩ := h.2
    by_cases hz : zeckendorfRev n ε = 0
    · rw [hz, bar_zero, ← hz, rev_rev]
    · exact fixed (fits_of_blockSum he hI) hz
  · intro b I _ hI hIb ht
    have hb : 1 ≤ b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      subst b
      exact desc_not_ge hlt (by simpa using ht)
    obtain ⟨hfit, hs⟩ := prefix_fits he hI hIb
    let c := b - 1
    have hcb : c + 1 = b := by dsimp [c]; omega
    rcases ht with heq | hgt
    · have hmatch (i : ℕ) (hi : b ≤ i) : ε i = maxLStarBlock L b i := by
        simpa [not_lt.mpr hi] using (congrFun heq i).symm
      have hnot : ¬ DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i) := by
        rw [← heq]
        rintro ⟨k, hk, _⟩
        exact hk.false
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hε.1
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
      rw [ite_eq_right hnot]
      have hne : zeckendorfRev n ε ≠ 0 := by
        intro hz
        apply hj
        have hzero := DFunLike.congr_fun hz (n - 1 - j)
        simpa [rev_apply, show n - 1 - j < n by omega,
          show n - 1 - (n - 1 - j) = j by omega] using hzero
      refine fixed (fun i hi => ?_) hne
      by_cases hib : i < b
      · exact hfit i hib
      · have hbi := le_of_not_gt hib
        rw [blockStart_eq_of_match hs hbi (fun j hj _ => hmatch j hj), hmatch i hbi]
    · obtain ⟨k, hk, hbefore⟩ := hgt
      have hbk : b ≤ k := by
        by_contra! hkb
        simp [hkb, maxLStarBlock_of_lt hkb] at hk
      have hmatch (i : ℕ) (hbi : b ≤ i) (hik : i < k) : ε i = maxLStarBlock L b i := by
        simpa [not_lt.mpr hbi] using (hbefore i hik).symm
      have hk' : maxLStarBlock L b k < ε k := by simpa [not_lt.mpr hbk] using hk
      have hstrict : DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i) :=
        ⟨k, hk, hbefore⟩
      have hcfit : Fits L ε (c + 1) := hcb ▸ hfit
      have hcs : blockStart L ε (c + 1) = c + 1 := by simpa only [hcb] using hs
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      have hkn : k < n := by omega
      have hne : zeckendorfRev n (increment ε c) ≠ 0 := by
        intro hz
        have hzero := DFunLike.congr_fun hz (n - 1 - c)
        simp [rev_apply, increment, show n - 1 - c < n by omega,
          show n - 1 - (n - 1 - c) = c by omega] at hzero
      rw [ite_eq_left hstrict, bar_eq_of_nonzero_cut hL he
        (mem_of_fits (fits_increment hcfit (digit_lt_before_reset hcfit hcs))) hne
        (cut_increment he hkn (by omega) hcs (by simpa only [hcb] using hmatch)
          (by simpa only [hcb] using hk')), rev_rev]
      funext i
      change (if i < n then increment ε c i else 0) =
        (if i < b then ε i else 0) + (Finsupp.single (b - 1) 1 : ℕ →₀ ℕ) i
      rcases lt_trichotomy i c with hi | rfl | hi
      · simp [increment, hi, show i < n by omega, show i < b by omega, ← show c = b - 1 by rfl,
          hi.ne']
      · simp [increment, show c < n by omega, show c < b by omega, ← show c = b - 1 by rfl]
      · by_cases hin : i < n <;>
          simp [increment, hi.not_gt, hi.ne', hin, show ¬ i < b by omega,
            ← show c = b - 1 by rfl]

end

end MetaMathlibExt
