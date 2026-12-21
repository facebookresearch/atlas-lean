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

import Mathlib.Data.Finsupp.WellFounded

/-!
# Prescribing the predecessors of Zeckendorf basis digits

`MetaMathlibExt.existsUnique_zeckendorfCollection` constructs the collection by descending
from the basis digits in colexicographic order.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private abbrev WordDigits := ℕ →₀ ℕ

private theorem ascOrder {x y : WordDigits} : AscLexLT x y ↔ toColex x < toColex y := by
  simp only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]

private theorem descent : WellFounded (fun x y : WordDigits => toColex x < toColex y) :=
  InvImage.wf toColex wellFounded_lt

private noncomputable abbrev unitDigit (m : ℕ) : WordDigits := Finsupp.single m 1


private def ValidTails (θ : ℕ → WordDigits) : Prop :=
  ∀ m, 1 ≤ m → θ m (m - 1) ≠ 0 ∧ ∀ j, m ≤ j → θ m j = 0

-- Decrease the least nonzero digit and fill the vacated positions below it.
private noncomputable def prevDigit (θ : ℕ → WordDigits) (x : WordDigits) : WordDigits :=
  if h : x.support.Nonempty then
    let m := x.support.min' h
    (x - unitDigit m) + (θ m).filter (· < m)
  else 0

private theorem prevSpec {x : WordDigits} (hx : x ≠ 0) (θ : ℕ → WordDigits) :
    ∃ m, (∀ j, j < m → x j = 0) ∧
      (∀ j, j < m → prevDigit θ x j = θ m j) ∧
      prevDigit θ x m + 1 = x m ∧ ∀ j, m < j → prevDigit θ x j = x j := by
  have h := Finsupp.support_nonempty_iff.mpr hx
  let m := x.support.min' h
  have low (j : ℕ) (hj : j < m) : x j = 0 := by
    by_contra hn
    exact hj.not_ge (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hn))
  have hm : x m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ h)
  unfold prevDigit
  rw [dite_eq_left h]
  refine ⟨m, low, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · simp [← show m = x.support.min' h from rfl, unitDigit, hj, low j hj]
  · simp [← show m = x.support.min' h from rfl, unitDigit]
    omega
  · simp [← show m = x.support.min' h from rfl, unitDigit, hj.ne,
      Nat.not_lt.mpr hj.le]

private theorem prevLt {x : WordDigits} (hx : x ≠ 0) (θ : ℕ → WordDigits) :
    toColex (prevDigit θ x) < toColex x := by
  obtain ⟨m, _, _, hm, hi⟩ := prevSpec hx θ
  exact ascOrder.mp ⟨m, by omega, hi⟩

private theorem prevUnit {θ : ℕ → WordDigits} (ht : ValidTails θ) {m : ℕ} (hm : 1 ≤ m) :
    prevDigit θ (unitDigit m) = θ m := by
  have h : (unitDigit m).support.Nonempty := ⟨m, by simp [unitDigit]⟩
  have he : (unitDigit m).support.min' h = m := by
    simp [unitDigit]
  unfold prevDigit
  rw [dite_eq_left h]
  dsimp only
  rw [he]
  ext j
  by_cases hj : j < m
  · simp [hj]
  · simp [hj, (ht m hm).2 j (by omega)]

private theorem aboveUnit {x : WordDigits} {i : ℕ} :
    toColex (unitDigit i) ≤ toColex x ↔ ∃ j, i ≤ j ∧ x j ≠ 0 := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_gt
    refine ascOrder.mp ⟨i, by simp [unitDigit, hn i le_rfl], fun j hj => ?_⟩
    simp [unitDigit, hn j hj.le, hj.ne]
  · rintro ⟨j, hj, hn⟩
    apply le_of_not_gt
    intro h
    obtain ⟨k, hk, hi⟩ := ascOrder.mpr h
    by_cases he : i = k
    · subst k
      rcases hj.eq_or_lt with rfl | hj
      · exact hn (by simpa [unitDigit] using hk)
      · exact hn (by simpa [unitDigit, hj.ne] using hi j hj)
    · simp [unitDigit, he] at hk

private theorem unitBound {θ : ℕ → WordDigits} (ht : ValidTails θ) {x : WordDigits} {i : ℕ}
    (h : toColex (unitDigit i) < toColex x) :
    toColex (unitDigit i) ≤ toColex (prevDigit θ x) := by
  obtain ⟨j, hj, hjx⟩ := aboveUnit.mp h.le
  have hx : x ≠ 0 := fun e => hjx (by simp [e])
  obtain ⟨m, low, tail, hm, hi⟩ := prevSpec hx θ
  apply aboveUnit.mpr
  by_cases him : i < m
  · exact ⟨m - 1, by omega, by rw [tail _ (by omega)]; exact (ht m (by omega)).1⟩
  by_contra! hz
  apply h.ne
  apply congrArg toColex
  have hmi : m = i := by
    by_contra he
    rw [← hi j (by omega)] at hjx
    exact hjx (hz j hj)
  subst m
  ext k
  rcases lt_trichotomy k i with hk | rfl | hk
  · simp [unitDigit, hk.ne', low k hk]
  · rw [hz _ le_rfl] at hm
    simpa [unitDigit] using hm
  · simp [unitDigit, hk.ne, ← hi k hk, hz k hk.le]

private noncomputable def chain (θ : ℕ → WordDigits) (x : WordDigits) : Set WordDigits :=
  Set.range fun n : ℕ => (prevDigit θ)^[n] x

private theorem chainSelf (θ : ℕ → WordDigits) (x : WordDigits) : x ∈ chain θ x :=
  ⟨0, rfl⟩

private theorem chainStep {θ : ℕ → WordDigits} {x y : WordDigits}
    (h : y ∈ chain θ (prevDigit θ x)) :
    y ∈ chain θ x := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, Function.iterate_succ_apply _ _ _⟩

private theorem chainUnit {θ : ℕ → WordDigits} (ht : ValidTails θ) (i : ℕ) (x : WordDigits)
    (h : toColex (unitDigit i) ≤ toColex x) : unitDigit i ∈ chain θ x := by
  induction x using descent.induction with
  | h x ih =>
    rcases h.eq_or_lt with he | hl
    · rw [← toColex.injective he]
      exact chainSelf _ _
    obtain ⟨j, _, hj⟩ := aboveUnit.mp h
    exact chainStep (ih _ (prevLt (fun e => hj (by simp [e])) θ) (unitBound ht hl))

private theorem chainFacts (θ : ℕ → WordDigits) (x : WordDigits) :
    (chain θ x).Finite ∧ ∀ y ∈ chain θ x, toColex y ≤ toColex x := by
  induction x using descent.induction with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      have hz : prevDigit θ 0 = 0 := by simp [prevDigit]
      have he : chain θ 0 ⊆ {0} := by
        rintro _ ⟨n, rfl⟩
        exact Function.iterate_fixed hz n
      exact ⟨(Set.finite_singleton _).subset he, fun y hy => le_of_eq (congrArg toColex (he hy))⟩
    have hl := prevLt hx θ
    obtain ⟨hf, hb⟩ := ih _ hl
    have hs : chain θ x ⊆ insert x (chain θ (prevDigit θ x)) := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, (Function.iterate_succ_apply _ _ _).symm⟩
    refine ⟨(hf.insert x).subset hs, fun y hy => ?_⟩
    rcases hs hy with rfl | hy'
    · exact le_rfl
    · exact (hb y hy').trans hl.le

private theorem chainCompare {θ : ℕ → WordDigits} {x y z : WordDigits}
    (hx : x ∈ chain θ z) (hy : y ∈ chain θ z) (hl : toColex y < toColex x) :
    y ∈ chain θ (prevDigit θ x) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rcases lt_or_ge a b with hab | hab
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    refine ⟨k, ?_⟩
    dsimp only
    rw [hk, Nat.add_comm (a + 1), Function.iterate_add_apply, Function.iterate_succ_apply']
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    apply False.elim (hl.not_ge ((chainFacts θ _).2 _ ⟨k, ?_⟩))
    dsimp only
    rw [hk, Nat.add_comm b, Function.iterate_add_apply]

-- Membership stabilizes along the chains starting at successively higher basis digits.
private noncomputable def stableDigits (θ : ℕ → WordDigits) : Set WordDigits :=
  {x | ∃ n, ∀ i, n ≤ i → x ∈ chain θ (unitDigit i)}

private theorem stableUnit {θ : ℕ → WordDigits} (ht : ValidTails θ) (m : ℕ) :
    unitDigit m ∈ stableDigits θ :=
  ⟨m, fun i hi => chainUnit ht m _ (aboveUnit.mpr ⟨i, hi, by simp [unitDigit]⟩)⟩

private theorem stablePrev {θ : ℕ → WordDigits} {x : WordDigits} (hx : x ∈ stableDigits θ) :
    prevDigit θ x ∈ stableDigits θ := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := hn i hi
  exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩

private theorem stableBelow {θ : ℕ → WordDigits} {x y : WordDigits}
    (hx : x ∈ stableDigits θ) (hy : y ∈ stableDigits θ) (hl : AscLexLT y x) :
    y ∈ chain θ (prevDigit θ x) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact chainCompare (hn (max n m) (le_max_left ..)) (hm _ (le_max_right ..)) (ascOrder.mp hl)

private theorem stablePred {θ : ℕ → WordDigits} {x : WordDigits}
    (hx : x ∈ stableDigits θ) (hn : x ≠ 0) :
    IsImmediatePredecessor (stableDigits θ) x (prevDigit θ x) := by
  refine ⟨stablePrev hx, ascOrder.mpr (prevLt hn θ), fun y hy hl => ?_⟩
  exact ((chainFacts θ _).2 y (stableBelow hx hy hl)).eq_or_lt.imp
    (fun h => toColex.injective h) ascOrder.mpr

private theorem prescribed {θ : ℕ → WordDigits} (ht : ValidTails θ) (m : ℕ) (hm : 1 ≤ m) :
    IsImmediatePredecessor (stableDigits θ) (unitDigit m) (θ m) := by
  rw [← prevUnit ht hm]
  exact stablePred (stableUnit ht m) (by simp [unitDigit])

private theorem stableCollection {θ : ℕ → WordDigits} (ht : ValidTails θ) :
    IsZeckendorfCollection (stableDigits θ) := by
  refine ⟨?_, stableUnit ht, fun x hx => ?_, fun x hx y hy hne => ?_⟩
  · have h := stablePrev (stableUnit ht 0)
    have he : prevDigit θ (unitDigit 0) = 0 := by
      ext j
      simp [prevDigit, unitDigit]
    exact he ▸ h
  · exact (chainFacts θ (prevDigit θ x)).1.subset fun y hy => stableBelow hx hy.1 hy.2
  · have yn : y ≠ 0 := by
      obtain ⟨k, hk, _⟩ := hy.2.1
      rintro rfl
      simp at hk
    have hp := stablePred hy.1 yn
    have he : x = prevDigit θ y := by
      rcases hp.2.2 x hx hy.2.1 with he | hl
      · exact he
      rcases hy.2.2 _ hp.1 hl with he | hg
      · exact (ascOrder.mp hp.2.1).ne he |>.elim
      · exact (lt_asymm (ascOrder.mp hp.2.1) (ascOrder.mp hg)).elim
    subst x
    obtain ⟨m, low, tail, hm, hi⟩ := prevSpec yn θ
    have carry : y = Finsupp.single m 1 + (prevDigit θ y).filter (m ≤ ·) := by
      ext j
      rcases lt_trichotomy j m with hj | rfl | hj
      · simp [low j hj, hj.ne', hj.not_ge]
      · simpa [Nat.add_comm] using hm.symm
      · simp [hi j hj, hj.ne, hj.le]
    have pos : 1 ≤ m := by
      by_contra! h
      obtain rfl : m = 0 := by omega
      apply hne
      refine carry.trans ?_
      ext j
      simp
    refine ⟨m, pos, ?_, carry⟩
    have hf : (prevDigit θ y).filter (· < m) = θ m := by
      ext j
      by_cases hj : j < m
      · simp [hj, tail j hj]
      · simp [hj, (ht m pos).2 j (by omega)]
    rw [hf]
    exact prescribed ht m pos

end Helpers

/-- **Zeckendorf collections are determined by their immediate predecessors.** Index
coefficient functions from $0$, and for $m \in \mathbb N$ let $\beta^{(m)}$ be the coefficient
function with entry $1$ at index $m$ and $0$ elsewhere. Suppose that for each $m \ge 1$ a finitely
supported coefficient function $\theta^{(m)}$ is given whose entry at index $m - 1$ is nonzero and
whose entries at all indices $j \ge m$ are $0$. Then there is a unique Zeckendorf collection $E$
such that, for every $m \ge 1$, $\theta^{(m)}$ is the immediate predecessor of $\beta^{(m)}$ in
$E$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 3 (`integers-2025-A25-thm-3`; arXiv:2308.12872v1, Section 2.2, quoting Chang 2021). -/
public theorem existsUnique_zeckendorfCollection (θ : ℕ → ℕ →₀ ℕ)
    (hθ : ∀ m, 1 ≤ m → θ m (m - 1) ≠ 0 ∧ ∀ j, m ≤ j → θ m j = 0) :
    ∃! E : Set (ℕ →₀ ℕ), IsZeckendorfCollection E ∧
      ∀ m, 1 ≤ m → IsImmediatePredecessor E (Finsupp.single m 1) (θ m)
    := by
  have hE := stableCollection (θ := θ) hθ
  have hp := prescribed (θ := θ) hθ
  refine ⟨stableDigits θ, ⟨hE, hp⟩, ?_⟩
  rintro F ⟨hF, hf⟩
  exact Set.Subset.antisymm
    ((zeckendorfCollection_subset_iff hE hF θ hf).mpr fun m hm => (hp m hm).1)
    ((zeckendorfCollection_subset_iff hF hE θ hp).mpr fun m hm => (hf m hm).1)

end

end MetaMathlibExt
