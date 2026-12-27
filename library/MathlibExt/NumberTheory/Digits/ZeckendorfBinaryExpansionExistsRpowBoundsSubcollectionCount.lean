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

import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Set.Nat

/-!
# Power-law bounds for the subcollection count

This module proves `exists_rpow_bounds_subcollectionCount`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private abbrev digit (L : List ℕ) (s : ℕ) : ℕ := L.getD (s % L.length) 0

-- Read the digits from largest index to smallest. A smaller digit starts a fresh block.
private def Fits (L : List ℕ) (μ : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, s => (μ n < digit L s ∧ Fits L μ n 0) ∨
      (μ n = digit L s ∧ Fits L μ n (s + 1))

private theorem fits_congr {L : List ℕ} {μ ν : ℕ → ℕ} {n s : ℕ}
    (h : ∀ i < n, μ i = ν i) : Fits L μ n s ↔ Fits L ν n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Fits, Fits, h n (by omega), ih (fun i hi => h i (by omega)),
      ih (fun i hi => h i (by omega))]

private theorem fits_matched {L : List ℕ} {μ : ℕ → ℕ} {j d s : ℕ}
    (h : ∀ i, j ≤ i → i < j + d → μ i = digit L (s + (j + d - 1 - i))) :
    Fits L μ (j + d) s ↔ Fits L μ j (s + d) := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    have ht : μ (j + d) = digit L s := by
      simpa using h (j + d) (by omega) (by omega)
    rw [Nat.add_succ, Fits, ht, lt_self_iff_false, false_and, false_or, eq_self, true_and]
    rw [ih (s := s + 1) (fun i hi hi' => by
      rw [h i hi (by omega), show s + (j + (d + 1) - 1 - i) =
        s + 1 + (j + d - 1 - i) by omega]), show s + 1 + d = s + (d + 1) by omega]

private theorem fits_split {L : List ℕ} {μ : ℕ → ℕ} {n s : ℕ}
    (h : Fits L μ n s) :
    (∀ i < n, μ i = digit L (s + (n - 1 - i))) ∨
      ∃ j < n, (∀ i, j < i → i < n → μ i = digit L (s + (n - 1 - i))) ∧
        μ j < digit L (s + (n - 1 - j)) ∧ Fits L μ j 0 := by
  induction n generalizing s with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    rcases h with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
    · exact Or.inr ⟨n, by omega, by omega, by simpa using ht, ht'⟩
    rcases ih ht' with hall | ⟨j, hj, hagree, hlt, htail⟩
    · refine Or.inl fun i hi => ?_
      by_cases hin : i = n
      · simpa [hin] using ht
      · rw [hall i (by omega)]
        congr 1
        omega
    · refine Or.inr ⟨j, by omega, fun i hji hin => ?_, ?_, htail⟩
      · by_cases hi : i = n
        · simpa [hi] using ht
        · rw [hagree i hji (by omega)]
          congr 1
          omega
      · convert hlt using 2
        omega

private theorem theta_apply (L : List ℕ) (m i : ℕ) :
    periodicTheta L m i = if i < m then digit L (m - 1 - i) else 0 := by
  classical
  simp [periodicTheta, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem block_apply_above {L : List ℕ} {δ : ℕ →₀ ℕ} {j m i : ℕ}
    (h : IsLBlock L δ j m) (hi : j < i) : δ i = periodicTheta L m i := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨hf, _, _⟩
  · rfl
  · simpa only [Finsupp.filter_apply, ite_eq_left hi] using DFunLike.congr_fun hf i

private theorem block_zero {L : List ℕ} {δ : ℕ →₀ ℕ} {j m i : ℕ}
    (h : IsLBlock L δ j m) (hi : i < j ∨ m ≤ i) : δ i = 0 := by
  rcases hi with hi | hi
  · rcases h.2.2 with ⟨hj, _⟩ | ⟨_, _, hf⟩
    · omega
    · simpa only [Finsupp.filter_apply, ite_eq_left hi, Finsupp.zero_apply] using
        DFunLike.congr_fun hf i
  · rw [block_apply_above h (by have := h.2.1; omega), theta_apply, ite_eq_right (not_lt.mpr hi)]

private abbrev Block := (ℕ →₀ ℕ) × ℕ × ℕ

private theorem fits_blocks {L : List ℕ} (he : 0 < digit L 0) (n : ℕ)
    (bs : List Block) (hb : ∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2)
    (hd : bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1))
    (hn : ∀ b ∈ bs, b.2.2 ≤ n) :
    Fits L ((bs.map Prod.fst).sum : ℕ →₀ ℕ) n 0 := by
  classical
  induction n using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      by_cases hex : ∃ b ∈ bs, b.2.2 = n + 1
      · obtain ⟨b, hmem, htop⟩ := hex
        obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp hmem
        let cs := xs ++ ys
        have hcs : ∀ c ∈ cs, c ∈ xs ++ b :: ys := by simp [cs]; aesop
        have hcsp : cs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) :=
          hd.sublist (List.Sublist.append (List.Sublist.refl xs) (List.sublist_cons_self b ys))
        have hblock := hb b hmem
        have hsep : ∀ c ∈ cs, c.2.2 ≤ b.2.1 := by
          intro c hc
          have hc' := hcs c hc
          have hrel : c.2.2 ≤ b.2.1 ∨ b.2.2 ≤ c.2.1 := by
            rcases List.mem_append.mp hc with hcx | hcy
            · exact (List.pairwise_append.mp hd).2.2 c hcx b (by simp)
            · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).1 c hcy).symm
          have := (hb c hc').2.1
          have := hn c hc'
          omega
        let μ : ℕ →₀ ℕ := (cs.map Prod.fst).sum
        have hsum : (List.map Prod.fst (xs ++ b :: ys)).sum = b.1 + μ := by
          simp [μ, cs, add_left_comm]
        have hz (i : ℕ) (hi : b.2.1 ≤ i) : μ i = 0 := by
          change ((cs.map Prod.fst).sum : ℕ →₀ ℕ) i = 0
          change Finsupp.applyAddHom i ((cs.map Prod.fst).sum) = 0
          rw [map_list_sum, List.map_map]
          exact List.sum_eq_zero (by
            intro x hx
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            exact block_zero (hb c (hcs c hc)) (Or.inr ((hsep c hc).trans hi)))
        have hlo := hblock.2.1
        rw [hsum]
        rcases hblock.2.2 with ⟨hbot, htheta⟩ | ⟨_, hlt, _⟩
        · have hmatch (i : ℕ) (_ : 0 ≤ i) (hi : i < 0 + (n + 1)) :
              (b.1 + μ) i = digit L (0 + (0 + (n + 1) - 1 - i)) := by
            simp [htheta, theta_apply, hz i (by omega), htop, show i < n + 1 by omega]
          simpa [Fits] using (fits_matched hmatch).2 (by trivial)
        · have hj : b.2.1 < n + 1 := by omega
          have htail := ih b.2.1 hj cs (fun c hc => hb c (hcs c hc)) hcsp hsep
          have hmatch (i : ℕ) (hi : b.2.1 + 1 ≤ i)
              (hi' : i < b.2.1 + 1 + (n - b.2.1)) :
              (b.1 + μ) i = digit L (0 + (b.2.1 + 1 + (n - b.2.1) - 1 - i)) := by
            simp only [Finsupp.add_apply, hz i (by omega), add_zero, zero_add]
            rw [block_apply_above (hb b hmem) (by omega), theta_apply, ite_eq_left (by omega)]
            congr 1
            omega
          have ht : Fits L (b.1 + μ : ℕ →₀ ℕ) (b.2.1 + 1) (0 + (n - b.2.1)) := by
            refine Or.inl ⟨?_, (fits_congr (ν := μ) (fun i hi => by
              simp [block_zero (hb b hmem) (Or.inl hi)])).2 htail⟩
            rw [theta_apply, ite_eq_left hlo] at hlt
            simpa [hz _ le_rfl, show n - b.2.1 = b.2.2 - 1 - b.2.1 by omega] using hlt
          simpa only [show b.2.1 + 1 + (n - b.2.1) = n + 1 by omega] using
            (fits_matched hmatch).2 ht
      · have hle : ∀ b ∈ bs, b.2.2 ≤ n := by
          intro b h
          have := hn b h
          exact Nat.le_of_lt_succ (lt_of_le_of_ne this (fun hb => hex ⟨b, h, hb⟩))
        refine Or.inl ⟨?_, ih n (by omega) bs hb hd hle⟩
        have hz : ((bs.map Prod.fst).sum : ℕ →₀ ℕ) n = 0 := by
          change Finsupp.applyAddHom n ((bs.map Prod.fst).sum) = 0
          rw [map_list_sum, List.map_map]
          exact List.sum_eq_zero (by
            intro x hx
            obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hx
            exact block_zero (hb b hb') (Or.inr (hle b hb')))
        rwa [hz]

private def Supported (μ : ℕ →₀ ℕ) (n : ℕ) : Prop := ∀ i, n ≤ i → μ i = 0

private theorem fits_of_mem {L : List ℕ} (he : 0 < digit L 0) {μ : ℕ →₀ ℕ} {n : ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) (hn : Supported μ n) : Fits L μ n 0 := by
  obtain ⟨bs, hb, hd, heq⟩ := hμ
  let k := bs.foldr (fun b m => max b.2.2 m) n
  have hbound : n ≤ k ∧ ∀ b ∈ bs, b.2.2 ≤ k := by
    clear heq hb hd
    induction bs with
    | nil => simp [k]
    | cons b bs ih =>
      simp only [k, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact ⟨ih.1.trans (le_max_right _ _), le_max_left _ _,
        fun c hc => (ih.2 c hc).trans (le_max_right _ _)⟩
  have hk : Fits L μ k 0 := heq ▸ fits_blocks he k bs hb hd hbound.2
  have hle := hbound.1
  clear_value k
  clear hbound heq hb hd bs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    apply ih
    rw [Nat.add_succ, Fits, hn _ (by omega)] at hk
    exact hk.elim And.right (fun h => (he.ne h.1).elim)

private theorem mem_of_fits {L : List ℕ} {μ : ℕ →₀ ℕ} {n : ℕ}
    (hn : Supported μ n) (hfit : Fits L μ n 0) : μ ∈ periodicZeckendorfCollection L := by
  classical
  suffices ∃ bs : List Block, (∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2) ∧
      (∀ b ∈ bs, b.2.2 ≤ n) ∧
      bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
      μ = (bs.map Prod.fst).sum by
    obtain ⟨bs, hb, _, hd, hsum⟩ := this
    exact ⟨bs, hb, hd, hsum⟩
  induction n using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact ⟨[], by simp, by simp, by simp, by ext i; simpa using hn i (by omega)⟩
    rcases fits_split hfit with hm | ⟨j, hj, hm, hlt, ht⟩
    · have heq : μ = periodicTheta L n := by
        ext i
        by_cases hi : i < n
        · simpa [theta_apply, hi] using hm i hi
        · simp [theta_apply, hi, hn i (le_of_not_gt hi)]
      refine ⟨[(μ, 0, n)], ?_, by simp, by simp, by simp⟩
      simpa only [List.mem_singleton, forall_eq] using
        (show IsLBlock L μ 0 n from ⟨by omega, by omega, Or.inl ⟨rfl, heq⟩⟩)
    · let δ := μ.filter (j ≤ ·)
      let ν := μ.filter (· < j)
      have hν : Supported ν j := by
        intro i hi
        simp [ν, not_lt.mpr hi]
      have hfitν : Fits L ν j 0 := (fits_congr (ν := μ) (fun i hi => by
        simp [ν, hi])).2 ht
      obtain ⟨bs, hb, hbs, hd, hsum⟩ := ih j hj hν hfitν
      have hδ : IsLBlock L δ j n := by
        refine ⟨by omega, hj, Or.inr ⟨?_, ?_, ?_⟩⟩
        · ext i
          by_cases hi : j < i
          · by_cases hi' : i < n
            · simpa [δ, Finsupp.filter_apply, hi, hi.le, theta_apply, hi'] using hm i hi hi'
            · simp [δ, hi, hi.le, theta_apply, hi',
                hn i (le_of_not_gt hi')]
          · simp [hi]
        · simpa [δ, Finsupp.filter_apply, theta_apply, hj] using hlt
        · ext i
          by_cases hi : i < j
          · simp [δ, hi, not_le.mpr hi]
          · simp [hi]
      refine ⟨(δ, j, n) :: bs, ?_, ?_, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_⟩
      · intro b hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hδ
        · exact hb b hb'
      · intro b hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact le_rfl
        · exact (hbs b hb').trans hj.le
      · exact fun b hb' => Or.inr (hbs b hb')
      · simp only [List.map_cons, List.sum_cons, ← hsum]
        ext i
        by_cases hi : i < j
        · simp [δ, ν, hi, not_le.mpr hi]
        · simp [δ, ν, hi, le_of_not_gt hi]

private theorem single_mem {L : List ℕ} (he : 0 < digit L 0) (n : ℕ) :
    Finsupp.single n 1 ∈ periodicZeckendorfCollection L := by
  apply mem_of_fits (n := n + 1)
  · intro i hi
    simp [show n ≠ i by omega]
  · have hzero {s : ℕ} : Fits L (0 : ℕ → ℕ) n s := by
      induction n generalizing s with
      | zero => trivial
      | succ n ih =>
        by_cases hs : digit L s = 0
        · exact Or.inr ⟨hs.symm, ih⟩
        · exact Or.inl ⟨Nat.pos_of_ne_zero hs, ih⟩
    have ht (s : ℕ) : Fits L (Finsupp.single n 1 : ℕ →₀ ℕ) n s :=
      (fits_congr (ν := 0) (fun i hi => by simp [hi.ne'])).2 hzero
    rcases lt_or_eq_of_le (show 1 ≤ digit L 0 by omega) with h | h
    · exact Or.inl ⟨by simpa using h, ht 0⟩
    · exact Or.inr ⟨by simpa using h, ht 1⟩

private def cut (L : List ℕ) (H : ℕ → ℕ) (n s : ℕ) : ℕ :=
  1 + ∑ i : Fin n, digit L (s + (n - 1 - i)) * H i

private theorem cut_succ (L : List ℕ) (H : ℕ → ℕ) (n s : ℕ) :
    cut L H (n + 1) s = digit L s * H n + cut L H n (s + 1) := by
  unfold cut
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero]
  have heq : (∑ i : Fin n, digit L (s + (n - i)) * H i) =
      ∑ i : Fin n, digit L (s + 1 + (n - 1 - i)) * H i := by
    apply Finset.sum_congr rfl
    intro i _
    have h := i.isLt
    rw [show s + (n - (i : ℕ)) = s + 1 + (n - 1 - (i : ℕ)) by omega]
  rw [heq]
  omega

private def rankWeight (L : List ℕ) (n : ℕ) : ℕ :=
  1 + ∑ i : Fin n, digit L (n - 1 - i) * rankWeight L i
termination_by n
decreasing_by exact i.isLt

private theorem rankWeight_eq (L : List ℕ) (n : ℕ) :
    rankWeight L n = cut L (rankWeight L) n 0 := by
  rw [rankWeight]
  simp [cut]

private theorem eval_eq_sum {H : ℕ → ℕ} {μ : ℕ →₀ ℕ} {n : ℕ} (h : Supported μ n) :
    zeckendorfEval H μ = ∑ i ∈ Finset.range n, μ i * H i := by
  classical
  unfold zeckendorfEval
  exact Finsupp.sum_of_support_subset μ (by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hn => Finsupp.mem_support_iff.mp hi (h i hn)))
    _ (by simp)

private theorem eval_split {H : ℕ → ℕ} {μ : ℕ →₀ ℕ} {n : ℕ}
    (hn : Supported μ (n + 1)) :
    zeckendorfEval H μ = μ n * H n + zeckendorfEval H (μ.filter (· < n)) := by
  classical
  have hf : Supported (μ.filter (· < n)) n := fun i hi => by
    simp [not_lt.mpr hi]
  rw [eval_eq_sum hn, eval_eq_sum hf, Finset.sum_range_succ, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem fits_filter {L : List ℕ} {μ : ℕ →₀ ℕ} {n s : ℕ} :
    Fits L (μ.filter (· < n) : ℕ →₀ ℕ) n s ↔ Fits L μ n s :=
  fits_congr fun i hi => by simp [hi]

-- The smaller leading digits give equal-sized intervals. The maximal digit advances the state.
private theorem eval_range {L : List ℕ} {H : ℕ → ℕ} (hp : ∀ n, 0 < H n) {n : ℕ}
    (hcut : ∀ i < n, H i = cut L H i 0) (s : ℕ) :
    Set.BijOn (zeckendorfEval H) {μ | Supported μ n ∧ Fits L μ n s}
      (Set.Iio (cut L H n s)) := by
  classical
  induction n generalizing s with
  | zero =>
    have hd : {μ : ℕ →₀ ℕ | Supported μ 0 ∧ Fits L μ 0 s} = {0} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => by ext i; exact h.1 i (by omega), by rintro rfl; simp [Supported, Fits]⟩
    rw [hd, show Set.Iio (cut L H 0 s) = {0} by ext x; simp [cut]]
    simp [Set.BijOn, zeckendorfEval, Set.MapsTo, Set.InjOn, Set.SurjOn]
  | succ n ih =>
    have hprev : ∀ i < n, H i = cut L H i 0 := fun i hi => hcut i (by omega)
    have htop := hcut n (by omega)
    have hsplit (μ : ℕ →₀ ℕ) (hμ : Fits L μ (n + 1) s) :
        (μ n < digit L s ∧ Fits L (μ.filter (· < n) : ℕ →₀ ℕ) n 0) ∨
          (μ n = digit L s ∧ Fits L (μ.filter (· < n) : ℕ →₀ ℕ) n (s + 1)) := by
      simpa only [Fits, fits_filter] using hμ
    have hfiltered (μ : ℕ →₀ ℕ) : Supported (μ.filter (· < n)) n := fun i hi => by
      simp [not_lt.mpr hi]
    have hsmall (μ : ℕ →₀ ℕ) (hμ : Fits L (μ.filter (· < n) : ℕ →₀ ℕ) n 0) :
        zeckendorfEval H (μ.filter (· < n)) < H n := by
      rw [htop]
      exact (ih hprev 0).mapsTo ⟨hfiltered μ, hμ⟩
    have hlast (μ : ℕ →₀ ℕ) (hμ : Fits L (μ.filter (· < n) : ℕ →₀ ℕ) n (s + 1)) :
        zeckendorfEval H (μ.filter (· < n)) < cut L H n (s + 1) :=
      (ih hprev (s + 1)).mapsTo ⟨hfiltered μ, hμ⟩
    have hbound (μ : ℕ →₀ ℕ) (hμ : Fits L μ (n + 1) s) : μ n ≤ digit L s :=
      (hsplit μ hμ).elim (fun h => h.1.le) (fun h => h.1.le)
    have hordered {μ ν : ℕ →₀ ℕ} (hμ : Supported μ (n + 1))
        (hf : Fits L μ (n + 1) s) (hν : Supported ν (n + 1))
        (hlt : μ n < ν n) (hνle : ν n ≤ digit L s) :
        zeckendorfEval H μ < zeckendorfEval H ν := by
      have ht := (hsplit μ hf).resolve_right (fun h => by omega)
      rw [eval_split hμ, eval_split hν]
      calc
        _ < (μ n + 1) * H n := by
          rw [add_mul, one_mul]
          exact Nat.add_lt_add_left (hsmall μ ht.2) _
        _ ≤ ν n * H n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    refine ⟨?_, ?_, ?_⟩
    · intro μ hμ
      rcases show Supported μ (n + 1) ∧ Fits L μ (n + 1) s from hμ with ⟨hμ, hf⟩
      change zeckendorfEval H μ < cut L H (n + 1) s
      rw [eval_split hμ, cut_succ]
      rcases hsplit μ hf with ⟨hlt, ht⟩ | ⟨heq, ht⟩
      · have hh := Nat.mul_le_mul_right (H n) (show μ n + 1 ≤ digit L s by omega)
        have hc : 0 < cut L H n (s + 1) := by simp [cut]
        rw [add_mul, one_mul] at hh
        have := hsmall μ ht
        omega
      · rw [heq]
        exact Nat.add_lt_add_left (hlast μ ht) _
    · intro μ hμ ν hν heq
      rcases show Supported μ (n + 1) ∧ Fits L μ (n + 1) s from hμ with ⟨hμ, hf⟩
      rcases show Supported ν (n + 1) ∧ Fits L ν (n + 1) s from hν with ⟨hν, hg⟩
      have hd : μ n = ν n := by
        rcases lt_trichotomy (μ n) (ν n) with h | h | h
        · exact ((hordered hμ hf hν h (hbound ν hg)).ne heq).elim
        · exact h
        · exact ((hordered hν hg hμ h (hbound μ hf)).ne heq.symm).elim
      have hval : zeckendorfEval H (μ.filter (· < n)) =
          zeckendorfEval H (ν.filter (· < n)) := by
        rw [eval_split hμ, eval_split hν, hd] at heq
        omega
      have hfilter : μ.filter (· < n) = ν.filter (· < n) := by
        rcases hsplit μ hf with hlt | he
        · have ht := (hsplit ν hg).resolve_right (fun h => by omega)
          exact (ih hprev 0).injOn ⟨hfiltered μ, hlt.2⟩ ⟨hfiltered ν, ht.2⟩ hval
        · have ht := (hsplit ν hg).resolve_left (fun h => by omega)
          exact (ih hprev (s + 1)).injOn ⟨hfiltered μ, he.2⟩ ⟨hfiltered ν, ht.2⟩ hval
      ext i
      rcases lt_trichotomy i n with hi | rfl | hi
      · simpa [Finsupp.filter_apply, hi] using DFunLike.congr_fun hfilter i
      · exact hd
      · rw [hμ i (by omega), hν i (by omega)]
    · intro x hx
      change x < cut L H (n + 1) s at hx
      rw [cut_succ] at hx
      have hassemble (a : ℕ) (ν : ℕ →₀ ℕ) (hn : Supported ν n) :
          ∃ μ : ℕ →₀ ℕ, Supported μ (n + 1) ∧ μ n = a ∧
            μ.filter (· < n) = ν ∧ zeckendorfEval H μ = a * H n + zeckendorfEval H ν := by
        let μ := Finsupp.single n a + ν
        have hm : Supported μ (n + 1) := fun i hi => by
          simp [μ, show n ≠ i by omega, hn i (by omega)]
        have hmn : μ n = a := by simp [μ, hn n le_rfl]
        have hmf : μ.filter (· < n) = ν := by
          ext i
          by_cases hi : i < n
          · simp [μ, hi]
          · simp [hi, hn i (le_of_not_gt hi)]
        exact ⟨μ, hm, hmn, hmf, by rw [eval_split hm, hmn, hmf]⟩
      by_cases hx' : x < digit L s * H n
      · have ha : x / H n < digit L s := (Nat.div_lt_iff_lt_mul (hp n)).2 hx'
        have hb : x % H n < cut L H n 0 := by
          rw [← htop]
          exact Nat.mod_lt _ (hp n)
        obtain ⟨ν, ⟨hn, hf⟩, hv⟩ := (ih hprev 0).surjOn hb
        obtain ⟨μ, hm, hma, hmf, hval⟩ := hassemble _ ν hn
        have hfit : Fits L μ (n + 1) s :=
          Or.inl ⟨hma ▸ ha, fits_filter.mp (hmf ▸ hf)⟩
        refine ⟨μ, ⟨hm, hfit⟩, ?_⟩
        rw [hval, hv, Nat.mul_comm]
        exact Nat.div_add_mod _ _
      · have hb : x - digit L s * H n < cut L H n (s + 1) := by omega
        obtain ⟨ν, ⟨hn, hf⟩, hv⟩ := (ih hprev (s + 1)).surjOn hb
        obtain ⟨μ, hm, hma, hmf, hval⟩ := hassemble _ ν hn
        have hfit : Fits L μ (n + 1) s :=
          Or.inr ⟨hma, fits_filter.mp (hmf ▸ hf)⟩
        refine ⟨μ, ⟨hm, hfit⟩, ?_⟩
        rw [hval, hv]
        omega

private theorem eval_single (H : ℕ → ℕ) (n : ℕ) :
    zeckendorfEval H (Finsupp.single n 1) = H n := by simp [zeckendorfEval]

private theorem supported_of_eval_lt {H : ℕ → ℕ} (hmono : Monotone H) {μ : ℕ →₀ ℕ} {n : ℕ}
    (h : zeckendorfEval H μ < H n) : Supported μ n := by
  classical
  intro i hi
  by_contra hz
  have hterm : μ i * H i ≤ zeckendorfEval H μ := by
    unfold zeckendorfEval Finsupp.sum
    exact Finset.single_le_sum (f := fun j => μ j * H j) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hz)
  have hmul : H i ≤ μ i * H i := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (H i) (Nat.pos_of_ne_zero hz)
  exact (not_lt_of_ge ((hmono hi).trans (hmul.trans hterm))) h

private theorem fundamental_cut {L : List ℕ} (he : 0 < digit L 0) {H : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ n, 0 < H n)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) :
    ∀ n, H n = cut L H n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := eval_range hpos ih 0
    apply le_antisymm
    · by_contra! hn
      obtain ⟨μ, hμ, heq⟩ := hbij.surjOn (Set.mem_univ (cut L H n 0))
      have hs := supported_of_eval_lt hmono.monotone (heq ▸ hn : zeckendorfEval H μ < H n)
      have ht := h.mapsTo ⟨hs, fits_of_mem he hμ hs⟩
      exact (lt_irrefl (cut L H n 0)) (heq ▸ ht)
    · by_contra! hn
      obtain ⟨μ, ⟨hs, hf⟩, heq⟩ := h.surjOn hn
      have hsame := hbij.injOn (mem_of_fits hs hf) (single_mem he n)
        (heq.trans (eval_single H n).symm)
      have hzero := hs n le_rfl
      rw [hsame, Finsupp.single_eq_same] at hzero
      omega

private theorem fundamental_weight {L : List ℕ} (he : 0 < digit L 0) {H : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ n, 0 < H n)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) :
    ∀ n, H n = rankWeight L n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [fundamental_cut he hmono hpos hbij n, rankWeight_eq]
    unfold cut
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [ih i i.isLt]

private theorem subcollectionCount_at_weight {L L' : List ℕ} (he : 0 < digit L 0)
    (he' : 0 < digit L' 0) (hsub : periodicZeckendorfCollection L ⊆ periodicZeckendorfCollection L')
    {H : ℕ → ℕ} (hmono : StrictMono H) (hp : ∀ n, 0 < H n)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L') Set.univ) (n : ℕ) :
    subcollectionCount (periodicZeckendorfCollection L) H (H n : ℝ) = rankWeight L n := by
  classical
  let S : Set (ℕ →₀ ℕ) := {μ | Supported μ n ∧ Fits L μ n 0}
  have heval : Set.BijOn (zeckendorfEval H) S
      {k : ℕ | (k : ℝ) < (H n : ℝ) ∧
        ∃ μ ∈ periodicZeckendorfCollection L, zeckendorfEval H μ = k} := by
    refine ⟨?_, ?_, ?_⟩
    · intro μ hμ
      obtain ⟨hs, hf⟩ := hμ
      have hm := mem_of_fits hs hf
      refine ⟨Nat.cast_lt.mpr ?_, μ, hm, rfl⟩
      rw [fundamental_cut he' hmono hp hbij n]
      exact (eval_range hp (fun i _ => fundamental_cut he' hmono hp hbij i) 0).mapsTo
        ⟨hs, fits_of_mem he' (hsub hm) hs⟩
    · exact hbij.injOn.mono fun _ hμ => hsub (mem_of_fits hμ.1 hμ.2)
    · rintro k ⟨hk, μ, hm, rfl⟩
      have hs := supported_of_eval_lt hmono.monotone (Nat.cast_lt.mp hk)
      exact ⟨μ, ⟨hs, fits_of_mem he hm hs⟩, rfl⟩
  have hw (i : ℕ) : 0 < rankWeight L i := by rw [rankWeight_eq]; simp [cut]
  rw [subcollectionCount, ← heval.ncard_eq,
    (eval_range hw (fun i _ => rankWeight_eq L i) 0).ncard_eq, ← rankWeight_eq]
  exact Set.ncard_Iio_nat _

-- The discounted value of the maximal infinite continuation from state s.
private noncomputable def mass (L : List ℕ) (r : ℝ) (s : ℕ) : ℝ :=
  ∑' i : ℕ, (digit L (s + i) : ℝ) * r ^ (i + 1)

private theorem digit_le_sum (L : List ℕ) (s : ℕ) : digit L s ≤ L.sum := by
  cases L with
  | nil => simp
  | cons a l =>
    have h : s % (a :: l).length < (a :: l).length := Nat.mod_lt _ (by simp)
    change (a :: l).getD (s % (a :: l).length) 0 ≤ _
    rw [List.getD_eq_getElem _ _ h]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem h)

private theorem mass_summable (L : List ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℕ) :
    Summable (fun i : ℕ => (digit L (s + i) : ℝ) * r ^ (i + 1)) := by
  have hs : Summable (fun i : ℕ => (L.sum : ℝ) * r ^ (i + 1)) := by
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      ((summable_geometric_of_lt_one hr.le hr').mul_left ((L.sum : ℝ) * r))
  exact Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast digit_le_sum L (s + i)) (by positivity))
    hs

private theorem mass_split (L : List ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s n : ℕ) :
    mass L r s = (∑ i ∈ range n, (digit L (s + i) : ℝ) * r ^ (i + 1)) +
      r ^ n * mass L r (s + n) := by
  unfold mass
  rw [← (mass_summable L hr hr' s).sum_add_tsum_nat_add n, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show s + (i + n) = s + n + i by omega,
    show i + n + 1 = n + (i + 1) by omega, pow_add]
  ring

private theorem mass_step (L : List ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℕ) :
    mass L r s = r * ((digit L s : ℝ) + mass L r (s + 1)) := by
  rw [mass_split L hr hr' s 1]
  simp [mul_add, mul_comm]

private theorem mass_nonneg (L : List ℕ) {r : ℝ} (hr : 0 < r) (s : ℕ) :
    0 ≤ mass L r s := tsum_nonneg fun _ => by positivity

private theorem mass_bounds {L : List ℕ} (hL : 2 ≤ L.length) (he : 0 < digit L 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ low high : ℝ, 0 < low ∧ 0 < high ∧ ∀ s, low ≤ mass L r s ∧ mass L r s ≤ high := by
  refine ⟨r ^ (L.length + 1), (L.sum : ℝ) * (1 - r)⁻¹ + 1, by positivity, ?_, ?_⟩
  · positivity
  intro s
  have hs := mass_summable L hr hr' s
  have hn : 0 < L.length := by omega
  let i := L.length - s % L.length
  have hi : i ≤ L.length := Nat.sub_le _ _
  have hm : (s + i) % L.length = 0 := by
    rw [Nat.add_mod]
    by_cases hi' : i = L.length
    · have hz : s % L.length = 0 := by dsimp [i] at hi'; omega
      simp [hi', hz]
    · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hi hi')]
      have ha : s % L.length + i = L.length := by
        dsimp [i]
        have := Nat.mod_lt s hn
        omega
      rw [ha, Nat.mod_self]
  have hd : 1 ≤ digit L (s + i) := by
    have hh : digit L (s + i) = digit L 0 := by simp [hm]
    omega
  refine ⟨?_, ?_⟩
  · calc
      r ^ (L.length + 1) ≤ r ^ (i + 1) :=
        pow_le_pow_of_le_one hr.le hr'.le (by omega)
      _ ≤ (digit L (s + i) : ℝ) * r ^ (i + 1) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ digit L (s + i) by exact_mod_cast hd)
          (pow_nonneg hr.le (i + 1))
      _ ≤ mass L r s := hs.le_tsum i fun _ _ => by positivity
  · calc
      mass L r s ≤ ∑' i : ℕ, (L.sum : ℝ) * r ^ i := by
        refine hs.tsum_le_tsum (fun i => ?_) ((summable_geometric_of_lt_one hr.le hr').mul_left _)
        apply mul_le_mul (by exact_mod_cast digit_le_sum L (s + i)) _ (by positivity)
          (by positivity)
        exact pow_le_pow_of_le_one hr.le hr'.le (by omega)
      _ ≤ _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr']; linarith

private theorem exists_mass_root (L : List ℕ) (hL : 2 ≤ L.length) (he : 0 < digit L 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ mass L r 0 = 1 := by
  let f : ℝ → ℝ := fun r => r ^ L.length + ∑ i ∈ range L.length, (digit L i : ℝ) * r ^ (i + 1)
  have hc : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    dsimp [f]
    fun_prop
  have hn : 0 < L.length := by omega
  have h0 : f 0 = 0 := by simp [f, hn.ne']
  have h1 : 1 < f 1 := by
    have hterm : (digit L 0 : ℝ) ≤ ∑ i ∈ range L.length, (digit L i : ℝ) :=
      single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr hn)
    have hpos : (0 : ℝ) < digit L 0 := by exact_mod_cast he
    simp only [f, one_pow, mul_one]
    linarith
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc zero_le_one hc
    (show (1 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by simp [h0], h1.le⟩)
  have hr0 : 0 < r := hr.1.lt_of_ne (by rintro rfl; rw [h0] at heq; norm_num at heq)
  have hr1 : r < 1 := hr.2.lt_of_ne (by rintro rfl; exact h1.ne' heq)
  refine ⟨r, hr0, hr1, ?_⟩
  have hp : mass L r (0 + L.length) = mass L r 0 := by
    unfold mass
    apply tsum_congr
    intro i
    simp
  have hd := mass_split L hr0 hr1 0 L.length
  rw [hp] at hd
  simp only [zero_add] at hd
  have hf : r ^ L.length + (∑ i ∈ range L.length, (digit L i : ℝ) * r ^ (i + 1)) = 1 := by
    simpa [f] using heq
  have hpow := pow_lt_one₀ hr0.le hr1 hn.ne'
  nlinarith

-- After normalizing by rⁿ, the recurrence preserves bounds by multiples of the continuation mass.
private theorem rankWeight_bounds {L : List ℕ} (hL : 2 ≤ L.length) (he : 0 < digit L 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hm : mass L r 0 = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c ≤ r ^ n * rankWeight L n ∧ r ^ n * rankWeight L n ≤ C := by
  obtain ⟨lo, hi, hlo, hhi, hbounds⟩ := mass_bounds hL he hr hr'
  have hs (n s : ℕ) : hi⁻¹ * mass L r s ≤ r ^ n * cut L (rankWeight L) n s ∧
      r ^ n * cut L (rankWeight L) n s ≤ lo⁻¹ * mass L r s := by
    induction n generalizing s with
    | zero =>
      simpa [cut, inv_mul_le_iff₀ hhi, le_inv_mul_iff₀ hlo] using
        And.intro (hbounds s).2 (hbounds s).1
    | succ n ih =>
      have hzero := ih 0
      rw [hm, mul_one, mul_one, ← rankWeight_eq] at hzero
      have htail := ih (s + 1)
      have hw : (r ^ (n + 1) * (cut L (rankWeight L) (n + 1) s : ℝ)) =
          (r * (digit L s : ℝ)) * (r ^ n * rankWeight L n) +
            r * (r ^ n * cut L (rankWeight L) n (s + 1)) := by
        rw [cut_succ, Nat.cast_add, Nat.cast_mul, pow_succ]
        ring
      rw [hw, mass_step L hr hr' s]
      constructor
      · calc
          _ = (r * (digit L s : ℝ)) * hi⁻¹ + r * (hi⁻¹ * mass L r (s + 1)) := by ring
          _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left hzero.1 (by positivity))
            (mul_le_mul_of_nonneg_left htail.1 hr.le)
      · calc
          _ ≤ (r * (digit L s : ℝ)) * lo⁻¹ + r * (lo⁻¹ * mass L r (s + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hzero.2 (by positivity))
              (mul_le_mul_of_nonneg_left htail.2 hr.le)
          _ = _ := by ring
  refine ⟨hi⁻¹, lo⁻¹, inv_pos.mpr hhi, inv_pos.mpr hlo, fun n => ?_⟩
  simpa only [hm, mul_one, ← rankWeight_eq] using hs n 0

private def Scan (L : List ℕ) (w : ℕ → ℕ) (n s : ℕ) : Prop :=
  Fits L (fun i => w (n - 1 - i)) n s

private theorem scan_succ (L : List ℕ) (w : ℕ → ℕ) (n s : ℕ) :
    Scan L w (n + 1) s ↔
      (w 0 < digit L s ∧ Scan L (fun i => w (i + 1)) n 0) ∨
      (w 0 = digit L s ∧ Scan L (fun i => w (i + 1)) n (s + 1)) := by
  unfold Scan
  rw [Fits, show n + 1 - 1 - n = 0 by omega]
  have h (t : ℕ) : Fits L (fun i => w (n + 1 - 1 - i)) n t ↔
      Fits L (fun i => w (n - 1 - i + 1)) n t :=
    fits_congr fun i hi => congrArg w (by omega)
  rw [h, h]

private noncomputable def prefixValue (r : ℝ) (w : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (w i : ℝ) * r ^ (i + 1)

private theorem prefixValue_succ (r : ℝ) (w : ℕ → ℕ) (n : ℕ) :
    prefixValue r w (n + 1) = r * ((w 0 : ℝ) + prefixValue r (fun i => w (i + 1)) n) := by
  unfold prefixValue
  rw [sum_range_succ', mul_add, Finset.mul_sum]
  simp only [zero_add, pow_one, mul_comm r (w 0 : ℝ)]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

private theorem prefixValue_le {L : List ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hm : mass L r 0 = 1) {w n s} (hw : Scan L w n s) :
    prefixValue r w n ≤ mass L r s := by
  induction n generalizing w s with
  | zero => simpa [prefixValue] using mass_nonneg L hr s
  | succ n ih =>
    rw [prefixValue_succ, mass_step L hr hr' s]
    apply mul_le_mul_of_nonneg_left _ hr.le
    rcases (scan_succ L w n s).mp hw with ⟨hd, ht⟩ | ⟨hd, ht⟩
    · have htail := ih ht
      rw [hm] at htail
      have hle : (w 0 : ℝ) + 1 ≤ digit L s := by exact_mod_cast hd
      linarith [mass_nonneg L hr (s + 1)]
    · rw [hd]
      exact add_le_add_right (ih ht) _

-- At the first differing digit, the bound loses the entire remaining maximal continuation.
private theorem prefixValue_gap {L : List ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hm : mass L r 0 = 1) {w n s d} (hd : d < n)
    (he : ∀ i < d, w i = digit L (s + i)) (hne : w d ≠ digit L (s + d))
    (hw : Scan L w n s) :
    prefixValue r w n ≤ mass L r s - r ^ (d + 1) * mass L r (s + d + 1) := by
  induction d generalizing n s w with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h := ((scan_succ L w n s).mp hw).resolve_right (fun h => hne (by simpa using h.1))
      have hh := prefixValue_le hr hr' hm h.2
      rw [hm] at hh
      have hle : (w 0 : ℝ) + 1 ≤ digit L s := by exact_mod_cast h.1
      rw [prefixValue_succ, mass_step L hr hr' s, pow_one, add_zero]
      calc
        _ ≤ r * (digit L s : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hr.le
        _ = _ := by ring
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := ((scan_succ L w n s).mp hw).resolve_left (fun h => h.1.ne (by
        simpa using he 0 (by omega)))
      have hh := ih (s := s + 1) (w := fun i => w (i + 1)) (by omega)
        (fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he (i + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne) h.2
      rw [prefixValue_succ, mass_step L hr hr' s, h.1, pow_succ,
        show s + (d + 1) + 1 = s + 1 + d + 1 by omega]
      calc
        _ ≤ r * ((digit L s : ℝ) +
            (mass L r (s + 1) - r ^ (d + 1) * mass L r (s + 1 + d + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hh _) hr.le
        _ = _ := by ring

private theorem root_lt {L L' : List ℕ} (hL' : 2 ≤ L'.length) (he' : 0 < digit L' 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L')
    {r r' : ℝ} (hr : 0 < r) (hr' : r < 1) (hm : mass L r 0 = 1)
    (hq : 0 < r') (hq' : r' < 1) (hm' : mass L' r' 0 = 1) : r' < r := by
  have hf : ∃ d, digit L d ≠ digit L' d := by
    by_contra! hall
    have heq : ∀ (μ : ℕ → ℕ) n s, Fits L μ n s ↔ Fits L' μ n s := by
      intro μ n
      induction n with
      | zero => intro s; rfl
      | succ n ih => intro s; simp only [Fits, hall s, ih]
    apply (ne_of_lt hsub)
    ext μ
    obtain ⟨b, hb⟩ := μ.support.bddAbove
    have hs : Supported μ (b + 1) := by
      intro i hi
      by_contra h
      have := hb (Finsupp.mem_support_iff.mpr h)
      omega
    exact ⟨fun h => hsub.subset h, fun h => mem_of_fits hs ((heq _ _ _).2 (fits_of_mem he' h hs))⟩
  let d := Nat.find hf
  have hne : digit L d ≠ digit L' d := Nat.find_spec hf
  have hagree (i : ℕ) (hi : i < d) : digit L i = digit L' i := by
    by_contra h
    exact (Nat.find_min hf hi) h
  have hscan (n : ℕ) : Scan L' (digit L) n 0 := by
    have hs : Supported (periodicTheta L n) n := fun i hi => by simp [theta_apply, not_lt.mpr hi]
    have hmem : periodicTheta L n ∈ periodicZeckendorfCollection L := by
      by_cases hn : n = 0
      · subst n
        exact ⟨[], by simp, by simp, by simp [periodicTheta]⟩
      · refine ⟨[(periodicTheta L n, 0, n)], ?_, by simp, by simp⟩
        simpa only [List.mem_singleton, forall_eq] using
          (show IsLBlock L (periodicTheta L n) 0 n from ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩)
    exact (fits_congr (fun i hi => by simp [theta_apply, hi])).2
      (fits_of_mem he' (hsub.subset hmem) hs)
  have hl : mass L r' 0 ≤ 1 - r' ^ (d + 1) * mass L' r' (d + 1) := by
    apply le_of_tendsto (mass_summable L hq hq' 0).hasSum.tendsto_sum_nat
    filter_upwards [Filter.eventually_ge_atTop (d + 1)] with n hn
    simpa only [prefixValue, zero_add, hm'] using
      prefixValue_gap hq hq' hm' (by omega : d < n) (fun i hi => by simpa using hagree i hi)
        (by simpa using hne) (hscan n)
  obtain ⟨lo, _, hlo, _, hb⟩ := mass_bounds hL' he' hq hq'
  have hpos : 0 < r' ^ (d + 1) * mass L' r' (d + 1) :=
    mul_pos (pow_pos hq _) (hlo.trans_le (hb _).1)
  by_contra! hle
  have hh : mass L r 0 ≤ mass L r' 0 := (mass_summable L hr hr' 0).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle _) (by positivity))
    (mass_summable L hq hq' 0)
  linarith

private theorem count_mono (E : Set (ℕ →₀ ℕ)) (H : ℕ → ℕ) :
    Monotone (subcollectionCount E H) := by
  intro x y hxy
  obtain ⟨N, hN⟩ := exists_nat_gt y
  unfold subcollectionCount
  have hf : {n : ℕ | (n : ℝ) < y ∧ ∃ μ ∈ E, zeckendorfEval H μ = n}.Finite :=
    (Set.finite_Iio N).subset fun n hn => Nat.cast_lt.mp (hn.1.trans hN)
  exact Set.ncard_le_ncard (fun n hn => ⟨hn.1.trans_le hxy, hn.2⟩) hf

private theorem growth_bounds {L : List ℕ} (hl : 2 ≤ L.length) (he : 0 < digit L 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hm : mass L r 0 = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n, c * (r⁻¹) ^ n ≤ (rankWeight L n : ℝ) ∧ (rankWeight L n : ℝ) ≤ C * (r⁻¹) ^ n := by
  obtain ⟨c, C, hc, hC, h⟩ := rankWeight_bounds hl he hr hr' hm
  refine ⟨c, C, hc, hC, fun n => ?_⟩
  simpa only [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hr n),
    le_div_iff₀ (pow_pos hr n), mul_comm (r ^ n)] using h n

private theorem exists_weight_interval {H : ℕ → ℕ} (hm : StrictMono H) {x : ℝ}
    (hx : (H 0 : ℝ) ≤ x) : ∃ n, (H n : ℝ) ≤ x ∧ x ≤ (H (n + 1) : ℝ) := by
  have hN (n : ℕ) : n ≤ H n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h := hm (Nat.lt_succ_self n)
      exact Nat.lt_iff_add_one_le.mp (ih.trans_lt h)
  have hex : ∃ n, x < (H n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.trans_le (by exact_mod_cast hN n)⟩
  have hs := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero => rw [hn] at hs; exact (hs.not_ge hx).elim
  | succ n =>
    have h := Nat.find_min hex (show n < Nat.find hex by rw [hn]; omega)
    exact ⟨n, le_of_not_gt h, hn ▸ hs.le⟩

private theorem rpow_growth {A B : ℝ} (hB : 0 < B) {γ : ℝ} (hAB : B ^ γ = A)
    {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    (K * B ^ n) ^ γ = K ^ γ * A ^ n := by
  rw [Real.mul_rpow hK (pow_nonneg hB.le n), ← Real.rpow_natCast B n,
    ← Real.rpow_mul hB.le, mul_comm (n : ℝ), Real.rpow_mul hB.le,
    Real.rpow_natCast, hAB]

end Helpers

/-- **Power-law bounds for the subcollection count.** Let $L$ and $\tilde L$ be lists of natural
numbers of length at least $2$ with nonzero first entries, and let $E$ and $\tilde E$ be the
periodic Zeckendorf collections they determine, with $E$ a proper subset of $\tilde E$. Let
$\tilde H$ be a strictly increasing sequence of positive integers such that
$\mu \mapsto \sum_k \mu_k \tilde H_k$ is a bijection from $\tilde E$ onto $\mathbb N$, and let
$z(x)$ be the number of natural numbers $n < x$ of the form $\sum_k \mu_k \tilde H_k$ with
$\mu \in E$. Then there are reals $\gamma$, $a$ and $b$ with $0 < \gamma < 1$, $a > 0$ and $b > 0$
such that $a < z(x) / x^\gamma < b$ for all sufficiently large real $x$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 1 (`integers-2025-A25-thm-1`; arXiv:2308.12872v1, Section 1, with the standing
assumption of Section 3 that `E` is a proper subcollection). -/
public theorem exists_rpow_bounds_subcollectionCount (L L' : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H' : ℕ → ℕ}
    (hmono : StrictMono H') (hpos : ∀ k, 0 < H' k)
    (hbij : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ γ a b : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < a ∧ 0 < b ∧ ∀ᶠ x in Filter.atTop,
      a < (subcollectionCount (periodicZeckendorfCollection L) H' x : ℝ) / x ^ γ ∧
        (subcollectionCount (periodicZeckendorfCollection L) H' x : ℝ) / x ^ γ < b
 := by
  classical
  have hd : 0 < digit L 0 := by simpa using Nat.pos_of_ne_zero he
  have hd' : 0 < digit L' 0 := by simpa using Nat.pos_of_ne_zero he'
  obtain ⟨r, hr, hr1, hmass⟩ := exists_mass_root L hL hd
  obtain ⟨q, hq, hq1, hmass'⟩ := exists_mass_root L' hL' hd'
  have hqr := root_lt hL' hd' hsub hr hr1 hmass hq hq1 hmass'
  let A := r⁻¹
  let B := q⁻¹
  have hA : 1 < A := (one_lt_inv₀ hr).2 hr1
  have hAB : A < B := inv_lt_inv₀ hr hq |>.2 hqr
  have hB : 1 < B := hA.trans hAB
  have hAp : 0 < A := zero_lt_one.trans hA
  have hBp : 0 < B := zero_lt_one.trans hB
  let γ := Real.logb B A
  have hγ : 0 < γ := Real.logb_pos hB hA
  have hγ1 : γ < 1 := by
    dsimp [γ]
    rw [Real.logb_lt_iff_lt_rpow hB hAp, Real.rpow_one]
    exact hAB
  have hpow : B ^ γ = A := Real.rpow_logb hBp hB.ne' hAp
  obtain ⟨c, C, hc, hC, hsmall⟩ := growth_bounds hL hd hr hr1 hmass
  obtain ⟨d, D, hd0, hD, hlarge⟩ := growth_bounds hL' hd' hq hq1 hmass'
  have hH (n : ℕ) : d * B ^ n ≤ (H' n : ℝ) ∧ (H' n : ℝ) ≤ D * B ^ n := by
    rw [fundamental_weight hd' hmono hpos hbij n]
    exact hlarge n
  let z := subcollectionCount (periodicZeckendorfCollection L) H'
  have hz (n : ℕ) : z (H' n : ℝ) = rankWeight L n :=
    subcollectionCount_at_weight hd hd' hsub.subset hmono hpos hbij n
  let a₀ := c / (D ^ γ * A)
  let b₀ := C * A / d ^ γ
  have ha₀ : 0 < a₀ := div_pos hc (mul_pos (Real.rpow_pos_of_pos hD _) hAp)
  have hb₀ : 0 < b₀ := div_pos (mul_pos hC hAp) (Real.rpow_pos_of_pos hd0 _)
  refine ⟨γ, a₀ / 2, b₀ * 2, hγ, hγ1, by positivity, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (H' 0 : ℝ)] with x hx
  obtain ⟨n, hnx, hxn⟩ := exists_weight_interval hmono hx
  have hxp : 0 < x := (by exact_mod_cast hpos 0 : (0 : ℝ) < H' 0).trans_le hx
  have hlow : c * A ^ n ≤ (z x : ℝ) := by
    have hh := count_mono (periodicZeckendorfCollection L) H' hnx
    change z (H' n : ℝ) ≤ z x at hh
    rw [hz] at hh
    exact (hsmall n).1.trans (by exact_mod_cast hh)
  have hhigh : (z x : ℝ) ≤ C * A ^ (n + 1) := by
    have hh := count_mono (periodicZeckendorfCollection L) H' hxn
    change z x ≤ z (H' (n + 1) : ℝ) at hh
    rw [hz] at hh
    exact (by exact_mod_cast hh : (z x : ℝ) ≤ (rankWeight L (n + 1) : ℝ)).trans (hsmall _).2
  have hlowx : d ^ γ * A ^ n ≤ x ^ γ := by
    rw [← rpow_growth hBp hpow hd0.le]
    exact Real.rpow_le_rpow (by positivity) ((hH n).1.trans hnx) hγ.le
  have hhighx : x ^ γ ≤ D ^ γ * A ^ (n + 1) := by
    rw [← rpow_growth hBp hpow hD.le]
    exact Real.rpow_le_rpow hxp.le (hxn.trans (hH _).2) hγ.le
  have ha : a₀ ≤ (z x : ℝ) / x ^ γ := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hxp _)).2
    calc
      a₀ * x ^ γ ≤ a₀ * (D ^ γ * A ^ (n + 1)) := mul_le_mul_of_nonneg_left hhighx ha₀.le
      _ = c * A ^ n := by
        dsimp [a₀]
        rw [pow_succ]
        field_simp
      _ ≤ _ := hlow
  have hb : (z x : ℝ) / x ^ γ ≤ b₀ := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hxp _)).2
    calc
      (z x : ℝ) ≤ C * A ^ (n + 1) := hhigh
      _ = b₀ * (d ^ γ * A ^ n) := by
        dsimp [b₀]
        rw [pow_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlowx hb₀.le
  exact ⟨(by linarith : a₀ / 2 < a₀).trans_le ha, hb.trans_lt (by linarith)⟩

end

end MetaMathlibExt
