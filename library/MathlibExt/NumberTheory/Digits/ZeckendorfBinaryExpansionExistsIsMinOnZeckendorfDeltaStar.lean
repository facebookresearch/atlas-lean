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
public
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal
public import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion
public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar

import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A minimum of the Zeckendorf ratio

`MetaMathlibExt.exists_isMinOn_zeckendorfDeltaStar` gives a minimizing expansion with
bounded support for a periodic Zeckendorf pair and its fundamental sequences. When the
generic exponent is at most two, the first weight of the larger collection attains
the minimum value one on $(0, 1)$.
-/

namespace MetaMathlibExt

open subcollectionLT_eval_eq_eval_bar

variable {L L' : List ℕ} {x y : ℕ → ℕ} {Q Q' : ℕ → ℝ} {n i : ℕ}

-- Reading a digit smaller than the current limit starts a new block at the next index.
-- Equality keeps the block open, so this condition also permits an infinite maximal tail.
private def limitDigit (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  maxLStarBlock L (blockStartAfter L x i) i

private def Legal (L : List ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i, x i ≤ limitDigit L x i

private lemma limit_congr (h : ∀ j < i, x j = y j) :
    limitDigit L x i = limitDigit L y i := by
  unfold limitDigit
  rw [blockStartAfter_congr i h]

private lemma start_spec (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) :
    let s := blockStartAfter L x i
    s ≤ i ∧ (∀ j, s ≤ j → j < i →
      blockStartAfter L x j = s ∧ x j = maxLStarBlock L s j) ∧
      (∀ j, s = j + 1 → x j ≠ limitDigit L x j) := by
  induction i with
  | zero => simp [blockStartAfter]
  | succ i ih =>
    rw [blockStartAfter]
    split
    · rename_i h
      refine ⟨ih.1.trans (Nat.le_succ _), fun j hj hj' => ?_, ih.2.2⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hji | rfl
      · exact ih.2.1 j hj hji
      · exact ⟨rfl, h⟩
    · rename_i h
      exact ⟨le_rfl, fun j h₁ h₂ => (h₂.not_ge h₁).elim,
        fun j hj => Nat.succ.inj hj ▸ h⟩

-- The endpoints where the digit is strictly smaller close the successive proper blocks.
private lemma mem_of_legal (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hx : Legal L x)
    (hx0 : x 0 ≠ 0) (hn : ∀ j ≥ n, x j = 0) : x ∈ lStarCollection L := by
  let I : Set (ℕ × ℕ) := {p | p.1 = blockStartAfter L x p.2 ∧ x p.2 < limitDigit L x p.2}
  have inside (p : ℕ × ℕ) (hp : p ∈ I) (i : ℕ) (hi : i ∈ Set.Icc p.1 p.2) :
      blockStartAfter L x i = p.1 := by
    rcases hi.2.eq_or_lt with h | h
    · rw [h, hp.1]
    · rw [hp.1]
      exact ((start_spec L x p.2).2.1 i (hp.1 ▸ hi.1) h).1
  have stop (p q : ℕ × ℕ) (hp : p ∈ I) (hq : q ∈ I) (hs : p.1 = q.1) : q.2 ≤ p.2 := by
    by_contra! h
    have e := (start_spec L x p.2).1
    have eq := (start_spec L x q.2).2.1 p.2 (by rwa [← hq.1, ← hs, hp.1]) h
    exact hp.2.ne (eq.2.trans (by unfold limitDigit; rw [eq.1]))
  refine ⟨fun h => hx0 (congrFun h 0), I, fun p hp => hp.1.le.trans (start_spec L x p.2).1,
    ?_, ?_, ?_⟩
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro i hi hi'
    have hs := (inside p hp i hi).symm.trans (inside q hq i hi')
    exact hne (Prod.ext hs (le_antisymm (stop q p hq hp hs.symm) (stop p q hp hq hs)))
  · intro p hp
    rw [hp.1]
    exact ⟨fun j hj hj' => ((start_spec L x _).2.1 j hj hj').2, hp.2⟩
  · intro i hout
    have cont (j : ℕ) (hj : i ≤ j) : blockStartAfter L x j ≤ i := by
      induction j, hj using Nat.le_induction with
      | base => exact (start_spec L x i).1
      | succ j hj ih =>
        rw [blockStartAfter, ite_eq_left]
        · exact ih
        · exact (hx j).eq_or_lt.resolve_right fun h =>
            hout (blockStartAfter L x j, j) ⟨rfl, h⟩ ⟨ih, hj⟩
    let s := blockStartAfter L x i
    let j := s + (n + i + 1) * L.length
    have hbig : n + i + 1 ≤ (n + i + 1) * L.length := Nat.le_mul_of_pos_right _ (by omega)
    have hj : i < j := by unfold j; omega
    have h := (start_spec L x (j + 1)).2.1
    have hs := (h i (cont _ (by omega)) (by omega)).1
    have h' := (h j ((cont _ (by omega)).trans hj.le) (by omega)).2
    rw [← hs, hn j (by unfold j; omega), maxLStarBlock_of_le (show s ≤ j by
      unfold j; omega)] at h'
    exact (he (by simpa [j, s] using h'.symm)).elim

private abbrev Tile := (ℕ →₀ ℕ) × ℕ × ℕ

-- At a cut that closes a block, the reversed prefix is a sum of integer blocks.
-- Only the last block of the entire string is allowed to be maximal.
private lemma rev_mem (hx : Legal L x) (n : ℕ) :
    zeckendorfRev n x ∈ periodicZeckendorfCollection L := by
  classical
  let f := zeckendorfRev n x
  have aux (k : ℕ) (hk : k ≤ n) (hc : k = n ∨ blockStartAfter L x k = k) :
      ∃ bs : List Tile, (∀ t ∈ bs, IsLBlock L t.1 t.2.1 t.2.2 ∧ n - k ≤ t.2.1) ∧
        bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
        f.filter (n - k ≤ ·) = (bs.map Prod.fst).sum := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨[], by simp, by simp, ?_⟩
        ext j
        simp [f, Finsupp.filter_apply, zeckendorfRev_apply]
        omega
      | succ k =>
        let s := blockStartAfter L x k
        have hs : s ≤ k := (start_spec L x k).1
        have hss : blockStartAfter L x s = s := by
          rcases hs.eq_or_lt with e | e
          · exact congrArg (blockStartAfter L x) e
          · exact ((start_spec L x k).2.1 s le_rfl e).1
        obtain ⟨bs, hb, hd, heq⟩ := ih s (by omega) (by omega) (Or.inr hss)
        let a := n - (k + 1)
        let b := n - s
        have hab : a < b := by unfold a b; omega
        let z := f.filter (fun j => a ≤ j ∧ j < b)
        have val (j : ℕ) (hj : a ≤ j) (hj' : j < b) :
            z j = x (n - 1 - j) ∧ periodicTheta L b j = maxLStarBlock L s (n - 1 - j) := by
          have h : j < n := by unfold b at hj'; omega
          simp only [z, f, Finsupp.filter_apply, ite_eq_left (And.intro hj hj'),
            zeckendorfRev_apply, ite_eq_left h, periodicTheta_apply, ite_eq_left hj',
            maxLStarBlock_of_le (show s ≤ n - 1 - j by unfold b at hj'; omega),
            show n - 1 - j - s = b - 1 - j by unfold b; omega, and_self]
        have above (j : ℕ) (hj : a < j) : z j = periodicTheta L b j := by
          by_cases hj' : j < b
          · rw [(val j hj.le hj').1, (val j hj.le hj').2]
            exact ((start_spec L x k).2.1 _ (show s ≤ n - 1 - j by unfold b at hj'; omega)
              (by unfold a at hj; omega)).2
          · simp [z, periodicTheta_apply, hj']
        have hz : IsLBlock L z a b := by
          refine ⟨by omega, hab, ?_⟩
          obtain ⟨ha, ha'⟩ := val a le_rfl hab
          rw [show n - 1 - a = k by unfold a; omega] at ha ha'
          rcases (hx k).eq_or_lt with h | h
          · have ha0 : a = 0 := by
              rcases hc with hc | hc
              · simp [a, hc]
              · unfold limitDigit at h
                rw [blockStartAfter, ite_eq_left h] at hc
                change s = k + 1 at hc
                omega
            refine Or.inl ⟨ha0, ?_⟩
            ext j
            rcases (show a ≤ j by omega).eq_or_lt with e | e
            · rw [← e, ha, ha']
              exact h
            · exact above j e
          · refine Or.inr ⟨?_, by rw [ha, ha']; exact h, ?_⟩
            · ext j
              simp only [Finsupp.filter_apply]
              split
              · exact above j ‹_›
              · rfl
            · ext j
              simp only [z, Finsupp.filter_apply, Finsupp.zero_apply]
              split_ifs <;> first | rfl | omega
        refine ⟨(z, a, b) :: bs, ?_, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨hz, le_rfl⟩
          · exact ⟨(hb t ht).1, hab.le.trans (hb t ht).2⟩
        · exact fun t ht => Or.inl (hb t ht).2
        · rw [List.map_cons, List.sum_cons, ← heq]
          ext j
          change (f.filter (a ≤ ·)) j = (z + f.filter (b ≤ ·)) j
          simp only [z, Finsupp.filter_apply, Finsupp.add_apply]
          split_ifs <;> omega
  obtain ⟨bs, hb, hd, heq⟩ := aux n le_rfl (Or.inl rfl)
  exact ⟨bs, fun t ht => (hb t ht).1, hd, by
    rw [← heq]
    ext j
    simp [f]⟩

private def Covers (t : Tile) (j : ℕ) := j ∈ Set.Ico t.2.1 t.2.2

private lemma tile_digits {bs : List Tile}
    (hb : ∀ t ∈ bs, IsLBlock L t.1 t.2.1 t.2.2)
    (hd : bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1)) (j : ℕ) :
    let v := (bs.map Prod.fst).sum j
    (∀ t ∈ bs, Covers t j → v = t.1 j) ∧
      ((∀ t ∈ bs, ¬ Covers t j) → v = 0) ∧
      (∀ t ∈ bs, Covers t j → ∀ u ∈ bs, Covers u j → t = u) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨hs, hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨hv, hz, hu⟩ := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht)) hd
    have sep (ha : Covers a j) (t : Tile) (ht : t ∈ bs) : ¬ Covers t j := by
      have h := hs t ht
      simp only [Covers, Set.mem_Ico] at ha ⊢
      omega
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, List.mem_cons]
    by_cases ha : Covers a j
    · rw [hz (sep ha), add_zero]
      grind
    · rw [(hb a (by simp)).digit_zero ha, zero_add]
      grind

-- Reading the integer blocks from high to low recovers the same digit limits.
-- The state records the reflected upper endpoint of the block covering the current digit.
private lemma legal_of_rev (he : L.getD 0 0 ≠ 0)
    (hr : zeckendorfRev n x ∈ periodicZeckendorfCollection L) :
    ∀ i < n, x i ≤ limitDigit L x i := by
  obtain ⟨bs, hb, hd, hs⟩ := hr
  have digit (j : ℕ) (t : Tile) (ht : t ∈ bs) (hj : Covers t j) :
      zeckendorfRev n x j = t.1 j := by rw [hs]; exact (tile_digits hb hd j).1 t ht hj
  have high (t : Tile) (ht : t ∈ bs) (j : ℕ) (hj : t.2.1 < j) :
      t.1 j = periodicTheta L t.2.2 j := by
    rcases (hb t ht).2.2 with ⟨_, eq⟩ | ⟨eq, _⟩
    · rw [eq]
    · simpa [Finsupp.filter_apply, hj] using DFunLike.congr_fun eq j
  have top (t : Tile) (ht : t ∈ bs) (j : ℕ) (hj : Covers t j) (hjn : j < n) : t.2.2 ≤ n := by
    by_contra! h
    let k := t.2.2 - 1
    have hk : n ≤ k := by unfold k; omega
    have hk' : k < t.2.2 := by unfold k; omega
    have hlo : t.2.1 < k := by have := hj.1; omega
    have e := digit k t ht ⟨hlo.le, hk'⟩
    rw [zeckendorfRev_apply, ite_eq_right hk.not_gt, high t ht k hlo,
      periodicTheta_apply, ite_eq_left hk'] at e
    exact he (by simpa [k] using e.symm)
  let State (i : ℕ) :=
    (∀ t ∈ bs, Covers t (n - 1 - i) → blockStartAfter L x i = n - t.2.2) ∧
    ((∀ t ∈ bs, ¬ Covers t (n - 1 - i)) → blockStartAfter L x i = i)
  have step (i : ℕ) (hi : i < n) (h : State i) :
      x i ≤ limitDigit L x i ∧ (i + 1 < n → State (i + 1)) := by
    let j := n - 1 - i
    have hj : j < n := by unfold j; omega
    have ex : zeckendorfRev n x j = x i := by
      rw [zeckendorfRev_apply, ite_eq_left hj, show n - 1 - j = i by unfold j; omega]
    have reset (hne : i + 1 < n) (hlt : x i ≠ limitDigit L x i)
        (hc : ∀ t ∈ bs, Covers t j → t.2.1 = j) : State (i + 1) := by
      unfold State
      unfold limitDigit at hlt
      rw [blockStartAfter, ite_eq_right hlt]
      refine ⟨fun t ht hcov => ?_, fun _ => rfl⟩
      have h₁ := hcov.1
      have h₂ := hcov.2
      unfold j at *
      by_contra hne'
      have := hc t ht ⟨by omega, by omega⟩
      omega
    by_cases ho : ∃ t ∈ bs, Covers t j
    · obtain ⟨t, ht, hc⟩ := ho
      have hu := top t ht j hc hj
      have hstart := h.1 t ht hc
      have hv := ex.symm.trans (digit j t ht hc)
      have hlim : limitDigit L x i = periodicTheta L t.2.2 j := by
        have hlt : j < t.2.2 := hc.2
        unfold limitDigit
        rw [hstart, periodicTheta_apply, ite_eq_left hlt,
          maxLStarBlock_of_le (by unfold j at hlt; omega),
          show i - (n - t.2.2) = t.2.2 - 1 - j by unfold j; omega]
      rcases hc.1.eq_or_lt with heq | hlt
      · have aux : x i ≤ limitDigit L x i ∧ (0 < j → x i ≠ limitDigit L x i) := by
          rw [hv, hlim, ← heq]
          rcases (hb t ht).2.2 with ⟨h0, eq⟩ | ⟨_, hl, _⟩
          · rw [eq]
            exact ⟨le_rfl, by omega⟩
          · exact ⟨hl.le, fun _ => hl.ne⟩
        refine ⟨aux.1, fun hn => reset hn (aux.2 (by unfold j; omega)) ?_⟩
        intro u hu hc'
        rw [(tile_digits hb hd j).2.2 u hu hc' t ht hc, heq]
      · have eq := hv.trans ((high t ht j hlt).trans hlim.symm)
        refine ⟨eq.le, fun hn => ?_⟩
        have hn' : Covers t (n - 1 - (i + 1)) := by
          have := hc.2
          unfold j at *
          exact ⟨by omega, by omega⟩
        refine ⟨fun u hu hc' => ?_, fun h => (h t ht hn').elim⟩
        rw [(tile_digits hb hd _).2.2 u hu hc' t ht hn']
        unfold limitDigit at eq
        rw [blockStartAfter, ite_eq_left eq, hstart]
    · push Not at ho
      rw [hs, (tile_digits hb hd j).2.1 ho] at ex
      refine ⟨by rw [← ex]; exact Nat.zero_le _, fun hn =>
        reset hn ?_ (fun t ht hc => (ho t ht hc).elim)⟩
      unfold limitDigit
      rw [h.2 ho, ← ex]
      simpa [maxLStarBlock] using he.symm
  have state (i : ℕ) (hi : i < n) : State i := by
    induction i with
    | zero =>
      refine ⟨fun t _ hc => ?_, fun _ => rfl⟩
      have := hc.2
      rw [blockStartAfter]
      omega
    | succ i ih => exact (step i (by omega) (ih (by omega))).2 hi
  exact fun i hi => (step i hi (state i hi)).1

private lemma Legal.transfer (hx : Legal L x) (hp : IsPeriodicZeckendorfPair L L') :
    Legal L' x :=
  fun i => legal_of_rev hp.head_ne_zero' (hp.subset (rev_mem hx (i + 1))) i (Nat.lt_succ_self i)

private lemma bar_eq_of_least {w : ℕ →₀ ℕ} (hx : x 0 ≠ 0) (hn : 0 < n)
    (hw : w ∈ periodicZeckendorfCollection L)
    (hle : toColex (zeckendorfRev n x) ≤ toColex w)
    (hmin : ∀ z ∈ periodicZeckendorfCollection L,
      toColex (zeckendorfRev n x) ≤ toColex z → toColex w ≤ toColex z) :
    zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x) = w := by
  let S := {z ∈ periodicZeckendorfCollection L | AscLexLT z (zeckendorfRev n x)}
  have hfin : S.Finite := by
    apply (Set.finite_Iic (zeckendorfRev n fun _ => L.sum)).subset
    rintro z ⟨hz, k, hk, heq⟩ j
    rw [zeckendorfRev_apply]
    split
    · exact periodicZeckendorfCollection_digit_le_sum hz j
    · rw [zeckendorfRev_apply] at hk
      split at hk
      · rw [heq j (by omega), zeckendorfRev_apply, ite_eq_right (by omega)]
      · omega
  have h0 : (0 : ℕ →₀ ℕ) ∈ S := by
    refine ⟨⟨[], by simp⟩, n - 1, ?_, fun j hj => ?_⟩
    · simpa [zeckendorfRev_apply, Nat.sub_lt hn Nat.one_pos] using Nat.pos_of_ne_zero hx
    · rw [zeckendorfRev_apply, ite_eq_right (by omega), Finsupp.zero_apply]
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image S toColex hfin ⟨_, h0⟩
  have hpre : IsImmediatePredecessor (periodicZeckendorfCollection L) (zeckendorfRev n x) p :=
    ⟨hp.1, hp.2, fun z hz hlt =>
      (hmax z ⟨hz, hlt⟩).eq_or_lt.imp (fun e => toColex.injective e) asc_iff.mpr⟩
  have hsuc : IsImmediateSuccessor (periodicZeckendorfCollection L) p w := by
    refine ⟨hw, asc_iff.mpr ((asc_iff.mp hp.2).trans_le hle), fun z hz hlt => ?_⟩
    have h := not_lt.mp (mt (below_pred hpre hz).mp (asc_iff.mp hlt).not_ge)
    exact (hmin z hz h).eq_or_lt.imp (fun e => (toColex.injective e).symm) asc_iff.mpr
  obtain ⟨q, hq, hb⟩ := zeckendorfBar_spec ⟨w, p, hpre, hsuc⟩
  apply toColex.injective
  apply le_antisymm
  · rcases hb.2.2 w hw (asc_iff.mpr ((asc_iff.mp hq.2.1).trans_le hle)) with e | e
    · exact (congrArg toColex e.symm).le
    · exact (asc_iff.mp e).le
  · exact hmin _ hb.1 (not_lt.mp (mt (below_pred hq hb.1).mp (asc_iff.mp hb.2.1).not_ge))

private lemma rounded_of_eventually (hd : DescLexLT x (maxLStarBlock L 0))
    (hv : ∀ᶠ n in Filter.atTop, zeckendorfBar (periodicZeckendorfCollection L)
      (zeckendorfRev n x) = zeckendorfRev n y) :
    zeckendorfRevBar L x = y := by
  rw [zeckendorfRevBar, ite_eq_left hd]
  funext i
  have h : ∀ᶠ n in Filter.atTop, zeckendorfRev n
      (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x)) i = y i := by
    filter_upwards [hv, Filter.eventually_gt_atTop i] with n hn hi
    rw [hn, zeckendorfRev_apply, ite_eq_left hi, zeckendorfRev_apply, ite_eq_left (by omega),
      show n - 1 - (n - 1 - i) = i by omega]
  split
  · rename_i he
    obtain ⟨_, h₁, h₂⟩ := (he.choose_spec.and h).exists
    exact h₁.symm.trans h₂
  · rename_i hn
    exact (hn ⟨y i, h⟩).elim

private lemma head_match (h : ∀ j < i, x j = maxLStarBlock L 0 j) :
    blockStartAfter L x i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blockStartAfter, ih (fun j hj => h j (by omega)), ite_eq_left (h i (Nat.lt_succ_self i))]

private lemma fixed_of_legal (hx : Legal L x) (hx0 : x 0 ≠ 0) : zeckendorfRevBar L x = x := by
  by_cases hd : DescLexLT x (maxLStarBlock L 0)
  · apply rounded_of_eventually hd
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact bar_eq_of_least hx0 hn (rev_mem hx n) le_rfl (fun _ _ h => h)
  rw [zeckendorfRevBar_of_not_descLexLT L hd]
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h := hx i
    have hpre := fun j hj => (ih j hj).symm
    unfold limitDigit at h
    rw [head_match hpre] at h
    exact (h.eq_or_lt.resolve_right fun hlt => hd ⟨i, hlt, hpre⟩).symm

private def bump (x : ℕ → ℕ) (d j : ℕ) : ℕ :=
  if j < d then x j else if j = d then x j + 1 else 0

private lemma rev_bump_lt {d : ℕ} (hd : d < n) :
    toColex (zeckendorfRev n x) < toColex (zeckendorfRev n (bump x d)) := by
  apply asc_iff.mp
  refine ⟨n - 1 - d, ?_, fun j hj => ?_⟩
  · simp [zeckendorfRev_apply, show n - 1 - d < n by omega,
      show n - 1 - (n - 1 - d) = d by omega, bump]
  · simp only [zeckendorfRev_apply, bump]
    split_ifs <;> first | rfl | omega

-- No legal word lies between a word with an excessive digit and its carry.
private lemma carry_least (he : L.getD 0 0 ≠ 0) {d : ℕ}
    (hs : blockStartAfter L x i = d + 1) (hi : limitDigit L x i < x i) (hn : i < n)
    (z : ℕ →₀ ℕ) (hz : z ∈ periodicZeckendorfCollection L)
    (hle : toColex (zeckendorfRev n x) ≤ toColex z) :
    toColex (zeckendorfRev n (bump x d)) ≤ toColex z := by
  by_contra! hlt
  obtain ⟨k, hk, heq⟩ := asc_iff.mpr hlt
  rw [zeckendorfRev_apply] at hk
  split at hk
  · rename_i hkn
    have hbound (r : ℕ) (he : ∀ j > r, z j = zeckendorfRev n x j) :
        zeckendorfRev n x r ≤ z r := by
      by_contra! h
      exact hle.not_gt (asc_iff.mp ⟨r, h, he⟩)
    have hkd : n - 1 - k ≤ d := by
      by_contra! h
      simp [bump, not_lt.mpr h.le, h.ne'] at hk
    have hpre (j : ℕ) (hj : k < j) : z j = zeckendorfRev n x j := by
      rw [heq j hj]
      simp only [zeckendorfRev_apply, bump]
      split_ifs <;> first | rfl | omega
    have hlow := hbound k hpre
    rw [zeckendorfRev_apply, ite_eq_left hkn] at hlow
    have hekd : n - 1 - k = d := by
      exact hkd.eq_or_lt.resolve_right fun h => hlow.not_gt (by simpa [bump, h] using hk)
    have heqk : z k = x d := by
      rw [hekd] at hlow hk
      simp only [bump, lt_self_iff_false, ite_false, ite_true] at hk
      omega
    let y : ℕ → ℕ := zeckendorfRev n z
    have hy : zeckendorfRev n y = z := by
      ext j
      by_cases hj : j < n
      · simp [y, zeckendorfRev_apply, hj, show n - 1 - j < n by omega,
          show n - 1 - (n - 1 - j) = j by omega]
      · rw [hpre j (by omega), zeckendorfRev_apply, zeckendorfRev_apply,
          ite_eq_right hj, ite_eq_right hj]
    have hl := legal_of_rev he (show zeckendorfRev n y ∈ periodicZeckendorfCollection L by
      rwa [hy])
    have hsame (r : ℕ) (hr : r ≤ i) : y r = x r := by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        have hb := fun t ht => ih t ht (by omega)
        have upper := hl r (by omega)
        rw [limit_congr hb] at upper
        have lower : x r ≤ y r := by
          have h := hbound (n - 1 - r) (by
            intro j hj
            rw [← hy]
            simp only [zeckendorfRev_apply]
            split
            · exact hb _ (by omega)
            · rfl)
          rw [zeckendorfRev_apply, ite_eq_left (by omega),
            show n - 1 - (n - 1 - r) = r by omega] at h
          simpa only [y, zeckendorfRev_apply, ite_eq_left (show r < n by omega)] using h
        rcases lt_trichotomy r d with h | rfl | h
        · simp [y, zeckendorfRev_apply, show r < n by omega,
            hpre (n - 1 - r) (by omega), show n - 1 - r < n by omega,
            show n - 1 - (n - 1 - r) = r by omega]
        · simp [y, zeckendorfRev_apply, show r < n by omega,
            show n - 1 - r = k by omega, heqk]
        · rcases hr.eq_or_lt with e | e
          · subst r
            exact (hi.not_ge (lower.trans upper)).elim
          · obtain ⟨ha, hb⟩ := (start_spec L x i).2.1 r (by omega) e
            unfold limitDigit at upper
            rw [ha, ← hb] at upper
            exact le_antisymm upper lower
    have h := hl i hn
    rw [limit_congr (fun j hj => hsame j hj.le), hsame i le_rfl] at h
    exact hi.not_ge h
  · omega

private lemma round_up (he : L.getD 0 0 ≠ 0) (hx : x 0 ≠ 0)
    (hd : DescLexLT x (maxLStarBlock L 0)) :
    ∃ y, Legal L y ∧ y 0 ≠ 0 ∧ zeckendorfRevBar L x = y ∧
      (x = y ∨ (DescLexLT x y ∧ ∃ n, ∀ i ≥ n, y i = 0)) := by
  classical
  by_cases h : Legal L x
  · exact ⟨x, h, hx, fixed_of_legal h hx, Or.inl rfl⟩
  unfold Legal at h
  push Not at h
  let i := Nat.find h
  have hi : limitDigit L x i < x i := Nat.find_spec h
  have good (j : ℕ) (hj : j < i) : x j ≤ limitDigit L x j :=
    not_lt.mp (Nat.find_min h hj)
  obtain ⟨hle, hpre, hneq⟩ := start_spec L x i
  cases hs : blockStartAfter L x i with
  | zero =>
    obtain ⟨k, hk, hb⟩ := hd
    rcases lt_or_ge k i with hki | hki
    · obtain ⟨_, ha⟩ := hpre k (by omega) hki
      rw [hs] at ha
      exact (hk.ne ha).elim
    · unfold limitDigit at hi
      rw [hs] at hi
      rcases hki.eq_or_lt with rfl | hki
      · omega
      · exact (hi.ne' (hb _ hki)).elim
  | succ d =>
    have hleg : Legal L (bump x d) := by
      intro j
      by_cases hj : j ≤ d
      · rw [limit_congr (y := x) (fun k hk => by simp [bump, show k < d by omega])]
        have hu := good j (by omega)
        rcases hj.eq_or_lt with rfl | hj
        · simpa [bump] using Nat.succ_le_of_lt (hu.lt_of_ne (hneq _ hs))
        · simpa [bump, hj] using hu
      · simp [bump, not_lt.mpr (not_le.mp hj).le, (not_le.mp hj).ne']
    refine ⟨bump x d, hleg, ?_, rounded_of_eventually hd ?_, Or.inr ⟨?_, d + 1, ?_⟩⟩
    · cases d <;> simp [bump, hx]
    · filter_upwards [Filter.eventually_gt_atTop i] with n hn
      exact bar_eq_of_least hx (by omega) (rev_mem hleg n) (rev_bump_lt (by omega)).le
        (carry_least he hs hi hn)
    · exact ⟨d, by simp [bump], fun j hj => by simp [bump, hj]⟩
    · intro j hj
      simp [bump, show ¬j < d by omega, show j ≠ d by omega]

private lemma geom (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) :
    (∀ k, Q k = Q 0 ^ (k + 1)) ∧ zeckendorfRealEval Q (maxLStarBlock L 0) = 1 := by
  obtain ⟨h, h'⟩ := geometric_of_bijOn_lStarCollection hl he hQ.strictAnti hQ.mem_Ioo hQ.bijOn
  exact ⟨h, (h' 0).trans (pow_zero _)⟩

private lemma Legal.bound (hx : Legal L x) (i : ℕ) : x i ≤ L.sum := by
  simpa [zeckendorfRev_apply] using
    periodicZeckendorfCollection_digit_le_sum (rev_mem hx (i + 1)) 0

private lemma series (hx : Legal L x) (ha : Q 0 ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ i, Q i = Q 0 ^ (i + 1)) :
    Summable fun i => (x i : ℝ) * Q i := by
  have h := (summable_geometric_of_lt_one ha.1.le ha.2).mul_right (Q 0)
  refine Summable.of_nonneg_of_le ?_ ?_ (h.mul_left (L.sum : ℝ))
  · intro i
    rw [hg]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_pos ha.1 _).le
  · intro i
    simp only [hg i, pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx.bound i)
      (mul_nonneg (pow_pos ha.1 _).le ha.1.le)

private def cut (x : ℕ → ℕ) (n j : ℕ) := if j < n then x j else 0

private lemma legal_cut (hx : Legal L x) (n : ℕ) : Legal L (cut x n) := by
  intro i
  by_cases hi : i < n
  · rw [limit_congr (y := x) (fun j hj => by simp [cut, hj.trans hi])]
    simpa [cut, hi] using hx i
  · simp [cut, hi]

private lemma eval_cut (Q : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) :
    zeckendorfRealEval Q (cut x n) = ∑ i ∈ Finset.range n, (x i : ℝ) * Q i := by
  unfold zeckendorfRealEval
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun i hi => by simp [cut, Finset.mem_range.mp hi]
  · intro i hi
    simp [cut, mt Finset.mem_range.mpr hi]

private lemma first_le (hQ : IsLStarFundamentalSequence L Q) (hx : Legal L x)
    (hx0 : x 0 ≠ 0) (hg : ∀ i, Q i = Q 0 ^ (i + 1)) :
    Q 0 ≤ zeckendorfRealEval Q x := by
  have h : (1 : ℝ) ≤ x 0 := by exact_mod_cast Nat.pos_of_ne_zero hx0
  exact (le_mul_of_one_le_left (hQ.mem_Ioo 0).1.le h).trans
    ((series hx (hQ.mem_Ioo 0) hg).le_tsum 0 fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (hQ.mem_Ioo i).1.le)

-- The maximal word for L has Q-value one. Its finite prefixes are legal for L',
-- so its Q'-value is at most one. A larger first weight would increase the sum strictly.
private lemma weight_le (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 ≤ Q 0 := by
  let u := maxLStarBlock L 0
  have hu : Legal L u := by
    intro i
    unfold limitDigit
    rw [head_match (fun _ _ => rfl : ∀ j < i, u j = maxLStarBlock L 0 j)]
  have hu0 : u 0 ≠ 0 := by simpa [u, maxLStarBlock] using hp.head_ne_zero
  obtain ⟨hg, he⟩ := geom hp.two_le_length hp.head_ne_zero hQ
  have hg' := (geom hp.two_le_length' hp.head_ne_zero' hQ').1
  have hs := series hu (hQ.mem_Ioo 0) hg
  have hs' := series (hu.transfer hp) (hQ'.mem_Ioo 0) hg'
  have hle : zeckendorfRealEval Q' u ≤ 1 := by
    refine le_of_tendsto hs'.hasSum.tendsto_sum_nat ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [← eval_cut]
    exact (hQ'.bijOn.mapsTo (mem_of_legal hp.two_le_length' hp.head_ne_zero'
      (legal_cut (hu.transfer hp) n) (by simp [cut, hn, hu0])
      (n := n) (fun j hj => by simp [cut, hj.not_gt]))).2.le
  by_contra! hlt
  have h : zeckendorfRealEval Q u < zeckendorfRealEval Q' u := by
    refine hs.tsum_lt_tsum (i := 0) ?_ ?_ hs'
    · intro i
      change (u i : ℝ) * Q i ≤ u i * Q' i
      rw [hg i, hg' i]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hQ.mem_Ioo 0).1.le hlt.le _)
        (Nat.cast_nonneg _)
    · exact mul_lt_mul_of_pos_left hlt (by exact_mod_cast Nat.pos_of_ne_zero hu0)
  exact h.not_ge (hle.trans he.ge)

private lemma tail_weights {a b g : ℝ} (hb : 0 < b) (hba : b < a) (hg : 0 < g)
    (hc : sInf {p : ℕ | 0 < p ∧ g * b ^ (p - 1) < a ^ p} ≤ i + 1) :
    g / b * b ^ (i + 1) ≤ a ^ (i + 1) := by
  have ha := hb.trans hba
  have haux (j : ℕ) : g * b ^ j < a ^ (j + 1) ↔ (b / a) ^ j < a / g := by
    rw [div_pow, lt_div_iff₀ hg, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos ha _),
      mul_comm (b ^ j) g, pow_succ, mul_comm a]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ha hg) ((div_lt_one ha).mpr hba)
  let S := {p : ℕ | 0 < p ∧ g * b ^ (p - 1) < a ^ p}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨j + 1, Nat.succ_pos _, (haux j).mpr hj⟩
  have hpos : 0 < sInf S := hm.1
  have ht := (haux (sInf S - 1)).mp (by rw [Nat.sub_add_cancel hpos]; exact hm.2)
  have hle : sInf S - 1 ≤ i := Nat.sub_le_iff_le_add.mpr hc
  have hlt := (haux i).mpr ((pow_le_pow_of_le_one (div_pos hb ha).le
    ((div_lt_one ha).mpr hba).le hle).trans_lt ht)
  rw [pow_succ b, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne']
  exact hlt.le

private lemma tail_estimate (hx : Legal L x)
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hg : ∀ i, Q i = Q 0 ^ (i + 1)) (hg' : ∀ i, Q' i = Q' 0 ^ (i + 1))
    (hba : Q' 0 < Q 0) (hn : zeckendorfGenericExponent Q Q' ≤ n + 1) :
    Real.logb (Q' 0) (Q 0) / Q' 0 * (zeckendorfRealEval Q' x - zeckendorfRealEval Q' (cut x n))
      ≤ zeckendorfRealEval Q x - zeckendorfRealEval Q (cut x n) := by
  have hs := series hx (hQ.mem_Ioo 0) hg
  have hs' := series hx (hQ'.mem_Ioo 0) hg'
  have ht := series (legal_cut hx n) (hQ.mem_Ioo 0) hg
  have ht' := series (legal_cut hx n) (hQ'.mem_Ioo 0) hg'
  have hp := Real.logb_pos_of_base_lt_one (hQ'.mem_Ioo 0).1 (hQ'.mem_Ioo 0).2
    (hQ.mem_Ioo 0).1 (hQ.mem_Ioo 0).2
  unfold zeckendorfRealEval
  rw [← hs.tsum_sub ht, ← hs'.tsum_sub ht', ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((hs'.sub ht').mul_left _) (hs.sub ht)
  intro i
  by_cases hi : i < n
  · simp [cut, hi]
  · simp only [cut, ite_eq_right hi, Nat.cast_zero, zero_mul, sub_zero]
    rw [hg i, hg' i, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tail_weights (hQ'.mem_Ioo 0).1 hba hp
      (hn.trans (Nat.succ_le_succ (le_of_not_gt hi)))) (Nat.cast_nonneg _)

-- For a prefix with values A and a, compare its ratio to that of the full word
-- with values B and b. Concavity bounds the growth of the denominator by the tail
-- estimate, using the lower bound r on a.
private lemma extend_bound {a b A B m g r : ℝ} (hr : 0 < r) (hra : r ≤ a)
    (hab : a ≤ b) (hg : 0 < g) (hg' : g ≤ 1) (hm : 0 ≤ m)
    (hA : A ≤ 1) (hmin : m * a ^ g ≤ A) (ht : g / r * (b - a) ≤ B - A) :
    m * b ^ g ≤ B := by
  have ha := hr.trans_le hra
  have hs : 0 ≤ (b - a) / a := div_nonneg (sub_nonneg.mpr hab) ha.le
  have he : b = a * (1 + (b - a) / a) := by field_simp; ring
  calc
    m * b ^ g = m * a ^ g * (1 + (b - a) / a) ^ g := by
      conv => lhs; rw [he, Real.mul_rpow ha.le (by positivity), ← mul_assoc]
    _ ≤ m * a ^ g * (1 + g * ((b - a) / a)) :=
      mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self (by linarith) hg.le hg')
        (by positivity)
    _ ≤ A * (1 + g * ((b - a) / a)) := mul_le_mul_of_nonneg_right hmin (by positivity)
    _ ≤ A + g * ((b - a) / a) := by
      rw [mul_add, mul_one]
      exact add_le_add_right (mul_le_of_le_one_left (by positivity) hA) _
    _ ≤ A + g * ((b - a) / r) := by
      gcongr
    _ ≤ B := by rw [mul_div_left_comm, mul_comm (b - a)]; linarith

private def candidates (L : List ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {x | Legal L x ∧ x 0 ≠ 0 ∧ ∀ i ≥ n, x i = 0}

private lemma candidates_finite (L : List ℕ) (n : ℕ) : (candidates L n).Finite := by
  have h : (Set.Iic (zeckendorfRev n fun _ => L.sum)).Finite := Set.finite_Iic _
  apply Set.Finite.of_injOn (f := zeckendorfRev n) _ _ h
  · intro x hx j
    simp only [zeckendorfRev_apply]
    split
    · exact hx.1.bound _
    · exact le_rfl
  · intro x hx y hy he
    funext i
    by_cases hi : i < n
    · simpa [zeckendorfRev_apply, show n - 1 - i < n by omega,
        show n - 1 - (n - 1 - i) = i by omega] using DFunLike.congr_fun he (n - 1 - i)
    · rw [hx.2.2 i (not_lt.mp hi), hy.2.2 i (not_lt.mp hi)]

private def unitWord (i : ℕ) : ℕ := if i = 0 then 1 else 0

private lemma unit_candidate (he : L.getD 0 0 ≠ 0) (hn : 0 < n) :
    unitWord ∈ candidates L n := by
  refine ⟨?_, by simp [unitWord], fun i hi => by simp [unitWord, ne_of_gt (hn.trans_le hi)]⟩
  rintro (_ | j)
  · simpa [unitWord, limitDigit, blockStartAfter, maxLStarBlock] using
      (show 1 ≤ L.getD 0 0 from Nat.pos_of_ne_zero he)
  · simp [unitWord]

private lemma unit_value (Q : ℕ → ℝ) : zeckendorfRealEval Q unitWord = Q 0 := by
  simp [zeckendorfRealEval, unitWord]

private noncomputable def ratio (Q Q' : ℕ → ℝ) (x : ℕ → ℕ) : ℝ :=
  zeckendorfRealEval Q x / zeckendorfRealEval Q' x ^ Real.logb (Q' 0) (Q 0)

private lemma ratio_unit (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') : ratio Q Q' unitWord = 1 := by
  rw [ratio, unit_value, unit_value, Real.rpow_logb (hQ'.mem_Ioo 0).1 (hQ'.mem_Ioo 0).2.ne
    (hQ.mem_Ioo 0).1, div_self (hQ.mem_Ioo 0).1.ne']

private lemma logb_le_one {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hw : b ≤ a) :
    Real.logb b a ≤ 1 := by
  by_contra! h
  have hlt := Real.rpow_lt_rpow_of_exponent_gt hb.1 hb.2 h
  rw [Real.rpow_logb hb.1 hb.2.ne (hb.1.trans_le hw), Real.rpow_one] at hlt
  exact hw.not_gt hlt

private lemma ratio_first (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') (hw : Q' 0 ≤ Q 0)
    (hx : x ∈ candidates L 1) : 1 ≤ ratio Q Q' x := by
  have hpow := Real.rpow_logb (hQ'.mem_Ioo 0).1 (hQ'.mem_Ioo 0).2.ne (hQ.mem_Ioo 0).1
  have hg := logb_le_one (hQ'.mem_Ioo 0) hw
  have hc (R : ℕ → ℝ) : zeckendorfRealEval R x = (x 0 : ℝ) * R 0 := by
    exact tsum_eq_single 0 fun j hj => by rw [hx.2.2 j (by omega), Nat.cast_zero, zero_mul]
  have hx1 : 1 ≤ (x 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx.2.1
  rw [ratio, hc, hc, Real.mul_rpow (Nat.cast_nonneg _) (hQ'.mem_Ioo 0).1.le, hpow]
  have ha := Real.rpow_le_rpow_of_exponent_le hx1 hg
  rw [Real.rpow_one] at ha
  have hpos := (hQ.mem_Ioo 0).1
  have hxpos : 0 < (x 0 : ℝ) := zero_lt_one.trans_le hx1
  exact (one_le_div (by positivity)).mpr (mul_le_mul_of_nonneg_right ha hpos.le)

private lemma bound_legal (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hn : 0 < n) (hc : zeckendorfGenericExponent Q Q' ≤ n + 1)
    {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmin : ∀ y ∈ candidates L n, m ≤ ratio Q Q' y)
    (hx : Legal L x) (hx0 : x 0 ≠ 0) :
    m * zeckendorfRealEval Q' x ^ Real.logb (Q' 0) (Q 0) ≤ zeckendorfRealEval Q x := by
  have h := (geom hp.two_le_length hp.head_ne_zero hQ).1
  have h' := (geom hp.two_le_length' hp.head_ne_zero' hQ').1
  have hx' : cut x n ∈ candidates L n :=
    ⟨legal_cut hx n, by simp [cut, hn, hx0], fun i hi => by simp [cut, hi.not_gt]⟩
  have ha := first_le hQ' (hx'.1.transfer hp) hx'.2.1 h'
  have hb := (hQ'.mem_Ioo 0).1
  have hpos := hb.trans_le ha
  rcases (weight_le hp hQ hQ').eq_or_lt with he | hlt
  · have heq : Q = Q' := by
      funext i
      rw [h i, h' i, he]
    subst Q
    rw [Real.logb, div_self (Real.log_neg hb (hQ'.mem_Ioo 0).2).ne, Real.rpow_one]
    exact mul_le_of_le_one_left (hb.trans_le (first_le hQ' (hx.transfer hp) hx0 h')).le hm1
  have hg := Real.logb_pos_of_base_lt_one hb (hQ'.mem_Ioo 0).2 (hQ.mem_Ioo 0).1
    (hQ.mem_Ioo 0).2
  have hg' := logb_le_one (hQ'.mem_Ioo 0) hlt.le
  have hc' := mem_of_legal hp.two_le_length hp.head_ne_zero hx'.1 hx'.2.1 hx'.2.2
  refine extend_bound hb ha ?_ hg hg' hm (hQ.bijOn.mapsTo hc').2.le
    ((le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mp (hmin _ hx'))
    (tail_estimate hx hQ hQ' h h' hlt hc)
  rw [eval_cut]
  exact (series hx (hQ'.mem_Ioo 0) h').sum_le_tsum _
    fun i _ => mul_nonneg (Nat.cast_nonneg _) (hQ'.mem_Ioo i).1.le

private lemma delta_one_eval (L : List ℕ) (Q : ℕ → ℝ)
    (hQ' : IsLStarFundamentalSequence L' Q') (hx : x ∈ lStarCollection L') :
    zeckendorfDeltaStarOne L L' Q Q' (zeckendorfRealEval Q' x) =
      zeckendorfRealEval Q (zeckendorfRevBar L x) /
        zeckendorfRealEval Q' x ^ Real.logb (Q' 0) (Q 0) := by
  have h : ∃ y ∈ lStarCollection L', zeckendorfRealEval Q' y = zeckendorfRealEval Q' x :=
    ⟨x, hx, rfl⟩
  rw [zeckendorfDeltaStarOne, dite_eq_left h,
    hQ'.bijOn.injOn h.choose_spec.1 hx h.choose_spec.2]

private lemma delta_candidate (hp : IsPeriodicZeckendorfPair L L')
    (Q : ℕ → ℝ) (hQ' : IsLStarFundamentalSequence L' Q')
    (hx : x ∈ candidates L n) :
    zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' x) = ratio Q Q' x := by
  have hx' := mem_of_legal hp.two_le_length' hp.head_ne_zero' (hx.1.transfer hp) hx.2.1 hx.2.2
  have ha := first_le hQ' (hx.1.transfer hp) hx.2.1
    (geom hp.two_le_length' hp.head_ne_zero' hQ').1
  have hb := hQ'.mem_Ioo 0
  have h : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ zeckendorfRealEval Q' x ∧
      zeckendorfRealEval Q' x < Q' 0 ^ m :=
    ⟨0, by simpa using ha, by simpa using (hQ'.bijOn.mapsTo hx').2⟩
  have hz : h.choose = 0 := by
    by_contra hn
    have hu := pow_le_pow_of_le_one hb.1.le hb.2.le (show 1 ≤ h.choose from Nat.pos_of_ne_zero hn)
    rw [pow_one] at hu
    exact h.choose_spec.2.not_ge (hu.trans ha)
  rw [zeckendorfDeltaStar, dite_eq_left h, hz, pow_zero, div_one,
    delta_one_eval L Q hQ' hx', fixed_of_legal hx.1 hx.2.1]
  rfl

private lemma reduce_delta (L : List ℕ) (Q : ℕ → ℝ)
    (hQ' : IsLStarFundamentalSequence L' Q') {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ lStarCollection L', Q' 0 ≤ zeckendorfRealEval Q' x ∧
      zeckendorfDeltaStar L L' Q Q' y =
        zeckendorfDeltaStarOne L L' Q Q' (zeckendorfRealEval Q' x) := by
  have hb := hQ'.mem_Ioo 0
  have h : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ y ∧ y < Q' 0 ^ m := by
    obtain ⟨m, hm, hle⟩ := exists_nat_pow_near_of_lt_one hy.1 hy.2.le hb.1 hb.2
    rcases hle.eq_or_lt with he | hlt
    · cases m with
      | zero => rw [pow_zero] at he; exact (hy.2.ne he).elim
      | succ m =>
        refine ⟨m, he.ge, ?_⟩
        rw [he, pow_succ]
        exact mul_lt_of_lt_one_right (pow_pos hb.1 _) hb.2
    · exact ⟨m, hm.le, hlt⟩
  have hp := pow_pos hb.1 h.choose
  have hz : y / Q' 0 ^ h.choose ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hy.1 hp, (div_lt_one hp).mpr h.choose_spec.2⟩
  obtain ⟨x, hx, he⟩ := hQ'.bijOn.surjOn hz
  refine ⟨x, hx, ?_, ?_⟩
  · rw [he, le_div_iff₀ hp, mul_comm, ← pow_succ]
    exact h.choose_spec.1
  · rw [zeckendorfDeltaStar, dite_eq_left h, he]

-- On the first geometric interval, rounding increases the Q'-value while preserving
-- the numerator. Above the maximal word the numerator is already one.
private lemma global_bound (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hn : 0 < n) (hc : zeckendorfGenericExponent Q Q' ≤ n + 1)
    {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmin : ∀ y ∈ candidates L n, m ≤ ratio Q Q' y)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : m ≤ zeckendorfDeltaStar L L' Q Q' t := by
  obtain ⟨x, hx, hfirst, he⟩ := reduce_delta L Q hQ' ht
  have hval := hQ'.bijOn.mapsTo hx
  have hg := Real.logb_pos_of_base_lt_one (hQ'.mem_Ioo 0).1 (hQ'.mem_Ioo 0).2
    (hQ.mem_Ioo 0).1 (hQ.mem_Ioo 0).2
  have cmp (y : ℕ → ℕ) (hy : y ∈ lStarCollection L') (hlt : DescLexLT x y) :
      zeckendorfRealEval Q' x < zeckendorfRealEval Q' y :=
    ((existsUnique_lStar_fundamentalSequence L' hp.two_le_length' hp.head_ne_zero').2
      Q' hQ'.strictAnti hQ'.mem_Ioo hQ'.bijOn |>.1 x hx y hy).mp hlt
  have hx0 : x 0 ≠ 0 := by
    intro h
    have hu := unit_candidate hp.head_ne_zero' (Nat.zero_lt_succ 0)
    have hu' := mem_of_legal hp.two_le_length' hp.head_ne_zero' hu.1 hu.2.1 hu.2.2
    have hlt := cmp unitWord hu' ⟨0, by simp [unitWord, h], by simp⟩
    rw [unit_value] at hlt
    exact hlt.not_ge hfirst
  rw [he, delta_one_eval L Q hQ' hx, le_div_iff₀ (Real.rpow_pos_of_pos hval.1 _)]
  by_cases hd : DescLexLT x (maxLStarBlock L 0)
  · obtain ⟨y, hy, hy0, hr, hrel⟩ := round_up hp.head_ne_zero hx0 hd
    have hxy : zeckendorfRealEval Q' x ≤ zeckendorfRealEval Q' y := by
      rcases hrel with rfl | ⟨hlt, k, hk⟩
      · exact le_rfl
      · exact (cmp y (mem_of_legal hp.two_le_length' hp.head_ne_zero' (hy.transfer hp)
          hy0 hk) hlt).le
    rw [hr]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hval.1.le hxy hg.le) hm).trans
      (bound_legal hp hQ hQ' hn hc hm hm1 hmin hy hy0)
  · rw [zeckendorfRevBar_of_not_descLexLT L hd, (geom hp.two_le_length hp.head_ne_zero hQ).2]
    exact (mul_le_of_le_one_right hm (Real.rpow_le_one hval.1.le hval.2.le hg.le)).trans hm1

/-- **Where $\delta^*$ attains its minimum.** Let $L$ and $\tilde L$ be lists of natural numbers
of length at least $2$ with nonzero first entries whose periodic Zeckendorf collections satisfy
$E \subsetneq \tilde E$. Let $Q$ and $\tilde Q$ be fundamental sequences of the $L^*$-collections
$E^*$ of $L$ and $\tilde E^*$ of $\tilde L$, let $\delta^*$ be the function on $(0, 1)$ built from
$L$, $\tilde L$, $Q$ and $\tilde Q$, and let $p$ be the generic exponent of $Q$ and $\tilde Q$.
Indices start at $0$. Then there is $\varepsilon \in E^*$ with $\varepsilon_i = 0$ for every
$i \ge \max(2, p) - 1$ such that $\delta^*(\sum_k \varepsilon_k \tilde Q_k) \le \delta^*(y)$ for
all $y \in (0, 1)$. Moreover, if $p \le 2$, then $\delta^*(\tilde Q_0) \le \delta^*(y)$ for all
$y \in (0, 1)$ and $\delta^*(\tilde Q_0) = 1$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 14 (`integers-2025-A25-thm-14`). -/
public theorem exists_isMinOn_zeckendorfDeltaStar {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') :
    (∃ ε ∈ lStarCollection L, (∀ i, max 2 (zeckendorfGenericExponent Q Q') - 1 ≤ i → ε i = 0) ∧
      IsMinOn (zeckendorfDeltaStar L L' Q Q') (Set.Ioo 0 1) (zeckendorfRealEval Q' ε)) ∧
    (zeckendorfGenericExponent Q Q' ≤ 2 →
      IsMinOn (zeckendorfDeltaStar L L' Q Q') (Set.Ioo 0 1) (Q' 0) ∧
        zeckendorfDeltaStar L L' Q Q' (Q' 0) = 1)
    := by
  constructor
  · let n := max 2 (zeckendorfGenericExponent Q Q') - 1
    have hn : 0 < n := by unfold n; omega
    have hu := unit_candidate hp.head_ne_zero hn
    obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _ (ratio Q Q') (candidates_finite L n)
      ⟨unitWord, hu⟩
    have hm1 := (hmin unitWord hu).trans (ratio_unit hQ hQ').le
    have hxL := mem_of_legal hp.two_le_length hp.head_ne_zero hx.1 hx.2.1 hx.2.2
    have hxL' := mem_of_legal hp.two_le_length' hp.head_ne_zero' (hx.1.transfer hp)
      hx.2.1 hx.2.2
    have hm : 0 ≤ ratio Q Q' x := div_nonneg (hQ.bijOn.mapsTo hxL).1.le
      (Real.rpow_pos_of_pos (hQ'.bijOn.mapsTo hxL').1 _).le
    refine ⟨x, hxL, hx.2.2, isMinOn_iff.mpr fun t ht => ?_⟩
    rw [delta_candidate hp Q hQ' hx]
    exact global_bound hp hQ hQ' hn (by unfold n; omega) hm hm1 hmin ht
  · intro hc
    have hu := unit_candidate hp.head_ne_zero (Nat.zero_lt_succ 0)
    have he := delta_candidate hp Q hQ' hu
    rw [unit_value, ratio_unit hQ hQ'] at he
    refine ⟨isMinOn_iff.mpr fun t ht => ?_, he⟩
    rw [he]
    exact global_bound hp hQ hQ' (Nat.zero_lt_succ 0) hc zero_le_one le_rfl
      (fun _ hx => ratio_first hQ hQ' (weight_le hp hQ hQ') hx) ht

end MetaMathlibExt
