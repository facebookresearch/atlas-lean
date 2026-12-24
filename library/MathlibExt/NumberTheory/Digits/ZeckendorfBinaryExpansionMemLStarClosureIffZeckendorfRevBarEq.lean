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
import Mathlib.Data.Finsupp.WellFounded

/-!
# Fixed points of barred reversal

`MetaMathlibExt.mem_lStarClosure_iff_zeckendorfRevBar_eq` characterizes the closure by
fixed points of barred reversal. The proof tracks the start of the current periodic block
and computes the two adjacent finite expansions at a carry.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {L : List ℕ} {x y : ℕ → ℕ} {n i d : ℕ}

private def start (L : List ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if x i = maxLStarBlock L (start L x i) i then start L x i else i + 1

private abbrev cap (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  maxLStarBlock L (start L x i) i

private def Valid (L : List ℕ) (x : ℕ → ℕ) (n : ℕ) :=
  ∀ i, i < n → x i ≤ cap L x i

private theorem run (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) :
    start L x i ≤ i ∧ (∀ j, start L x i ≤ j → j < i →
      start L x j = start L x i ∧ x j = maxLStarBlock L (start L x i) j) ∧
    (∀ d, start L x i = d + 1 → x d ≠ cap L x d) := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [start]
    split
    · rename_i h
      refine ⟨ih.1.trans (Nat.le_succ _), fun j hj hj' => ?_, ih.2.2⟩
      obtain rfl | hlt := (Nat.le_of_lt_succ hj').eq_or_lt
      · exact ⟨rfl, h⟩
      exact ih.2.1 j hj hlt
    · simp_all [cap]

private theorem start_congr (L : List ℕ) (h : ∀ j, j < i → x j = y j) :
    start L x i = start L y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [start, start, ih (fun j hj => h j (by omega)), h i (by omega)]

private theorem follows {b : ℕ} (hs : start L x b = b)
    (h : ∀ j, b ≤ j → j < i → x j = maxLStarBlock L b j) (hi : b ≤ i) :
    start L x i = b := by
  induction i, hi using Nat.le_induction with
  | base => exact hs
  | succ i hi ih =>
    rw [start, ih (fun j hj hj' => h j hj (by omega)), ite_eq_left (h i hi (by omega))]

-- A strict digit ends a proper block. If the ends are bounded, a maximal tail remains.
private theorem valid_closure (hx : x ≠ 0) (hv : ∀ i, x i ≤ cap L x i) :
    x ∈ lStarClosure L := by
  classical
  let I : Set (ℕ × ℕ) := {p | p.1 = start L x p.2 ∧ x p.2 < cap L x p.2}
  have ord : ∀ p ∈ I, p.1 ≤ p.2 := fun p hp => hp.1 ▸ (run L x p.2).1
  have inside (p : ℕ × ℕ) (hp : p ∈ I) (j : ℕ) (hj : j ∈ Set.Icc p.1 p.2) :
      start L x j = p.1 := by
    rw [hp.1]
    rcases hj.2.eq_or_lt with rfl | hlt
    · rfl
    exact ((run L x p.2).2.1 j (hp.1 ▸ hj.1) hlt).1
  have sep (p q : ℕ × ℕ) (hp : p ∈ I) (hq : q ∈ I) (hlt : p.2 < q.2) : p.2 < q.1 := by
    by_contra! h
    have e := (run L x q.2).2.1 p.2 (hq.1 ▸ h) hlt
    exact hp.2.ne (by unfold cap; rw [e.1, e.2])
  have dis : I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) := by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    rintro j ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact (sep p q hp hq h).not_ge (h₃.trans h₂)
    · exact hne (Prod.ext ((inside p hp j ⟨h₁, h₂⟩).symm.trans (inside q hq j ⟨h₃, h₄⟩)) h)
    · exact (sep q p hq hp h).not_ge (h₁.trans h₄)
  have cover (i : ℕ) (h : ∃ k, i ≤ k ∧ x k < cap L x k) :
      ∃ p ∈ I, i ∈ Set.Icc p.1 p.2 := by
    let k := Nat.find h
    have hk : i ≤ k ∧ x k < cap L x k := Nat.find_spec h
    refine ⟨(start L x k, k), ⟨rfl, hk.2⟩, ?_, hk.1⟩
    change start L x k ≤ i
    by_contra! he
    have := (run L x k).1
    exact Nat.find_min h (show start L x k - 1 < k by omega)
      ⟨by omega, (hv _).lt_of_ne ((run L x k).2.2 _ (by omega))⟩
  have digits (p : ℕ × ℕ) (hp : p ∈ I) :
      (∀ j, p.1 ≤ j → j < p.2 → x j = maxLStarBlock L p.1 j) ∧
        x p.2 < maxLStarBlock L p.1 p.2 := by
    rw [hp.1]
    exact ⟨fun j hj hj' => ((run L x p.2).2.1 j hj hj').2, hp.2⟩
  by_cases hc : ∀ i, ∃ k, i ≤ k ∧ x k < cap L x k
  · refine Or.inl ⟨hx, I, ord, dis, digits, fun i hi => ?_⟩
    obtain ⟨p, hp, hj⟩ := cover i (hc i)
    exact (hi p hp hj).elim
  push Not at hc
  obtain ⟨a, ha⟩ := hc
  let b := start L x a
  have tail (j : ℕ) (hj : b ≤ j) : x j = maxLStarBlock L b j := by
    by_cases h : j < a
    · exact ((run L x a).2.1 j hj h).2
    have hs : start L x j = b := by
      induction j, le_of_not_gt h using Nat.le_induction with
      | base => rfl
      | succ j hj' ih =>
        rw [start, ite_eq_left ((hv j).antisymm (ha j hj'))]
        have := (run L x a).1
        exact ih (by omega) (by omega)
    exact ((hv j).antisymm (ha j (by omega))).trans (by rw [cap, hs])
  have bound (p : ℕ × ℕ) (hp : p ∈ I) : p.2 < b := by
    have h := lt_of_not_ge fun h => hp.2.not_ge (ha p.2 h)
    by_contra! he
    have e := (run L x a).2.1 p.2 he h
    exact hp.2.ne (by rw [cap, e.1, e.2])
  refine Or.inr ⟨b, I, ⟨ord, dis, ?_, ?_⟩, bound, tail⟩
  · intro p hp
    have hb := bound p hp
    exact ⟨fun j hj hj' => (ite_eq_left (hj'.trans hb)).trans ((digits p hp).1 j hj hj'),
      by dsimp only; rw [ite_eq_left hb]; exact (digits p hp).2⟩
  · intro i hi
    dsimp only
    split
    · rename_i h
      have := (run L x a).1
      obtain ⟨p, hp, hj⟩ := cover i ⟨b - 1, by omega,
        (hv _).lt_of_ne ((run L x a).2.2 _ (show b = b - 1 + 1 by omega))⟩
      exact (hi p hp hj).elim
    · rfl

private theorem boundary {L : List ℕ} (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    {x : ℕ → ℕ} (dis : I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2))
    (dig : ∀ p ∈ I, (∀ j, p.1 ≤ j → j < p.2 → x j = maxLStarBlock L p.1 j) ∧
      (p.2 < n → x p.2 < maxLStarBlock L p.1 p.2))
    (zero : ∀ j, j < n → (∀ p ∈ I, j ∉ Set.Icc p.1 p.2) → x j = 0) (i : ℕ) (hi : i ≤ n) :
    (∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → start L x i = p.1) ∧
      ((∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → start L x i = i) := by
  induction i with
  | zero => exact ⟨fun p _ hi => Nat.eq_zero_of_le_zero hi.1 |>.symm, fun _ => rfl⟩
  | succ i ih =>
    specialize ih (by omega)
    have reset (hstop : ∀ q ∈ I, i ∈ Set.Icc q.1 q.2 → q.2 = i) :
        start L x (i+1) = i+1 := by
      rw [start, ite_eq_right]
      by_cases occ : ∃ q ∈ I, i ∈ Set.Icc q.1 q.2
      · obtain ⟨q,hq,hi⟩ := occ
        have eq := hstop q hq hi
        rw [ih.1 q hq hi, ← eq]
        exact ((dig q hq).2 (by omega)).ne
      · push Not at occ
        rw [ih.2 occ, zero i (by omega) occ, maxLStarBlock_of_le le_rfl]
        simpa using he.symm
    constructor
    · intro p hp hi
      by_cases hs : p.1 ≤ i
      · have hi' : i ∈ Set.Icc p.1 p.2 := ⟨hs,by have := hi.2; omega⟩
        rw [start, ih.1 p hp hi', ite_eq_left ((dig p hp).1 i hs hi.2)]
      · have eq : p.1 = i+1 := by have := hi.1; omega
        rw [eq]
        apply reset
        intro q hq hqi
        by_contra! hn
        have hqp : q ≠ p := by rintro rfl; exact hs hqi.1
        have hnext : i+1 ∈ Set.Icc q.1 q.2 := ⟨hqi.1.trans (Nat.le_succ _), by
          have := hqi.2; omega⟩
        exact Set.disjoint_left.mp (dis hq hp hqp) hnext hi
    · intro hnone
      apply reset
      intro q hq hqi
      by_contra! hn
      exact hnone q hq ⟨hqi.1.trans (Nat.le_succ _), by have := hqi.2; omega⟩


private theorem sum_valid (he : L.getD 0 0 ≠ 0) {I : Set (ℕ × ℕ)}
    (h : IsLStarBlockSum L I x) (i : ℕ) :
    x i ≤ cap L x i ∧ ((∀ p ∈ I, p.2 < i) → start L x i = i) := by
  have hb := boundary (n := i) he h.2.1
    (fun p hp => ⟨(h.2.2.1 p hp).1, fun _ => (h.2.2.1 p hp).2⟩)
    (fun j _ => h.2.2.2 j) i le_rfl
  refine ⟨?_, fun hi => hb.2 fun p hp hj => (hi p hp).not_ge hj.2⟩
  by_cases ho : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hj⟩ := ho
    rw [cap, hb.1 p hp hj]
    rcases hj.2.eq_or_lt with e | e
    · rw [e]
      exact (h.2.2.1 p hp).2.le
    exact ((h.2.2.1 p hp).1 i hj.1 e).le
  push Not at ho
  rw [h.2.2.2 i ho]
  exact Nat.zero_le _

private theorem closure_valid (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarClosure L) (i : ℕ) :
    x i ≤ cap L x i := by
  rcases hx with ⟨_, I, h⟩ | ⟨b, I, h, hb, ht⟩
  · exact (sum_valid he h i).1
  have eq (k : ℕ) (hk : k ≤ b) :
      start L x k = start L (fun j => if j < b then x j else 0) k :=
    start_congr L fun j hj => (ite_eq_left (hj.trans_le hk)).symm
  rcases lt_or_ge i b with hi | hi
  · rw [cap, eq i hi.le]
    simpa only [ite_eq_left hi, cap] using (sum_valid he h i).1
  have hs := (eq b le_rfl).trans ((sum_valid he h b).2 hb)
  rw [cap, follows hs (fun j hj _ => ht j hj) hi, ht i hi]

private theorem rev_apply (x : ℕ → ℕ) (n j : ℕ) :
    zeckendorfRev n x j = if j < n then x (n - 1 - j) else 0 := by
  simp [zeckendorfRev, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem rev_at (x : ℕ → ℕ) (hi : i < n) :
    zeckendorfRev n x (n - 1 - i) = x i := by
  rw [rev_apply, ite_eq_left (by omega), show n - 1 - (n - 1 - i) = i by omega]

private abbrev IntegerBlock := (ℕ →₀ ℕ) × ℕ × ℕ

private theorem IsLBlock.digit_eq_aux {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u j : ℕ}
    (h : IsLBlock L δ lo u) (hj : lo < j) : δ j = periodicTheta L u j := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨hfilter, _, _⟩
  · rfl
  · simpa only [Finsupp.filter_apply, ite_eq_left hj] using DFunLike.congr_fun hfilter j

private theorem IsLBlock.first_digit_le_aux {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u : ℕ}
    (h : IsLBlock L δ lo u) : δ lo ≤ periodicTheta L u lo := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨_, hlt, _⟩
  · exact le_rfl
  · exact hlt.le

private theorem IsLBlock.first_digit_lt_aux {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u : ℕ}
    (h : IsLBlock L δ lo u) (hlo : 0 < lo) : δ lo < periodicTheta L u lo := by
  rcases h.2.2 with ⟨rfl, _⟩ | ⟨_, hlt, _⟩
  · omega
  · exact hlt

private theorem exists_finset_integerBlocks {L : List ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) :
    ∃ S : Finset IntegerBlock,
      (∀ t ∈ S, IsLBlock L t.1 t.2.1 t.2.2) ∧
      (S : Set IntegerBlock).PairwiseDisjoint (fun t => Set.Ico t.2.1 t.2.2) ∧
      ∀ j, μ j = ∑ t ∈ S, t.1 j := by
  classical
  obtain ⟨blocks, hblock, hpair, hsum⟩ := hμ
  have hnodup : blocks.Nodup := hpair.imp_of_mem (fun {a b} ha _ hsep heq => by
    subst b
    exact (not_le_of_gt (hblock a ha).2.1) (hsep.elim id id))
  let : Std.Symm (fun a b : IntegerBlock => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) :=
    ⟨fun _ _ h => h.symm⟩
  refine ⟨blocks.toFinset, fun t ht => hblock t (List.mem_toFinset.mp ht), ?_, ?_⟩
  · intro a ha b hb hab
    have hs := hpair.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    exact Set.disjoint_left.mpr fun j hj hj' => hs.elim
      (fun h => hj.2.not_ge (h.trans hj'.1)) (fun h => hj'.2.not_ge (h.trans hj.1))
  · intro j
    rw [hsum, ← List.sum_toFinset Prod.fst hnodup, Finsupp.finsetSum_apply]

-- Reflect disjoint integer blocks back to intervals in the prefix. Only the final
-- interval may attain its bound at the right endpoint.
private theorem rev_valid (he : L.getD 0 0 ≠ 0) (h : zeckendorfRev n x ∈
    periodicZeckendorfCollection L) : Valid L x n := by
  classical
  obtain ⟨S, hS, hdisj, hsum⟩ := exists_finset_integerBlocks h
  have digit (t : IntegerBlock) (ht : t ∈ S) {j : ℕ} (hj : j ∈ Set.Ico t.2.1 t.2.2) :
      zeckendorfRev n x j = t.1 j := by
    rw [hsum]
    exact Finset.sum_eq_single_of_mem t ht fun u hu hut =>
      (hS u hu).digit_zero fun hju => Set.disjoint_left.mp (hdisj hu ht hut) hju hj
  have bound (t : IntegerBlock) (ht : t ∈ S) (hlo : t.2.1 < n) : t.2.2 ≤ n := by
    by_contra! hu
    have hlt : t.2.1 < t.2.2 - 1 := by omega
    have e := digit t ht (j := t.2.2 - 1) ⟨hlt.le, by omega⟩
    rw [rev_apply, ite_eq_right (by omega), (hS t ht).digit_eq_aux hlt, periodicTheta_apply,
      ite_eq_left (by omega), Nat.sub_self, Nat.zero_mod] at e
    exact he e.symm
  let r (t : IntegerBlock) := (n - t.2.2, n - 1 - t.2.1)
  let I := r '' {t ∈ (S : Set IntegerBlock) | t.2.1 < n}
  have reflI (t : IntegerBlock) (ht : t ∈ S) (hl : t.2.1 < n) (j : ℕ) :
      j ∈ Set.Icc (r t).1 (r t).2 ↔ j < n ∧ n - 1 - j ∈ Set.Ico t.2.1 t.2.2 := by
    have := bound t ht hl
    simp only [r, Set.mem_Icc, Set.mem_Ico]
    omega
  have dis : I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) := by
    rintro _ ⟨t, ⟨ht, hl⟩, rfl⟩ _ ⟨u, ⟨hu, hu'⟩, rfl⟩ hne
    exact Set.disjoint_left.mpr fun j hj hj' =>
      Set.disjoint_left.mp (hdisj ht hu (ne_of_apply_ne r hne))
        ((reflI t ht hl j).mp hj).2 ((reflI u hu hu' j).mp hj').2
  have dig (p : ℕ × ℕ) (hp : p ∈ I) :
      (∀ j, p.1 ≤ j → j < p.2 → x j = maxLStarBlock L p.1 j) ∧
      x p.2 ≤ maxLStarBlock L p.1 p.2 ∧ (p.2 < n - 1 → x p.2 < maxLStarBlock L p.1 p.2) := by
    obtain ⟨t, ⟨ht, hl⟩, rfl⟩ := hp
    have hu := bound t ht hl
    have hlt := (hS t ht).2.1
    have eq (j : ℕ) (hj : n - t.2.2 ≤ j) (hj' : j ≤ n - 1 - t.2.1) :
        x j = t.1 (n - 1 - j) ∧
        maxLStarBlock L (n - t.2.2) j = periodicTheta L t.2.2 (n - 1 - j) := by
      refine ⟨(rev_at x (show j < n by omega)).symm.trans
        (digit t ht ((reflI t ht hl j).mp ⟨hj, hj'⟩).2), ?_⟩
      rw [periodicTheta_apply, ite_eq_left (by omega), maxLStarBlock_of_le hj,
        show t.2.2 - 1 - (n - 1 - j) = j - (n - t.2.2) by omega]
    dsimp only [r]
    constructor
    · intro j hj hj'
      rw [(eq j hj hj'.le).1, (eq j hj hj'.le).2, (hS t ht).digit_eq_aux (by omega)]
    have e := eq (n - 1 - t.2.1) (by omega) le_rfl
    rw [e.1, e.2, show n - 1 - (n - 1 - t.2.1) = t.2.1 by omega]
    exact ⟨(hS t ht).first_digit_le_aux, fun _ => (hS t ht).first_digit_lt_aux (by omega)⟩
  have zero (j : ℕ) (hj : j < n) (ho : ∀ p ∈ I, j ∉ Set.Icc p.1 p.2) : x j = 0 := by
    rw [← rev_at x hj, hsum]
    refine Finset.sum_eq_zero fun t ht => (hS t ht).digit_zero fun hmem => ?_
    have hl : t.2.1 < n := by have := hmem.1; omega
    exact ho _ ⟨t, ⟨ht, hl⟩, rfl⟩ ((reflI t ht hl j).mpr ⟨hj, hmem⟩)
  intro i hi
  have hb := boundary (n := n - 1) he dis (fun p hp => ⟨(dig p hp).1, (dig p hp).2.2⟩)
    (fun j hj => zero j (by omega)) i (by omega)
  by_cases ho : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hj⟩ := ho
    rw [cap, hb.1 p hp hj]
    rcases hj.2.eq_or_lt with e | e
    · rw [e]
      exact (dig p hp).2.1
    exact ((dig p hp).1 i hj.1 e).le
  push Not at ho
  rw [zero i hi ho]
  exact Nat.zero_le _

private theorem valid_rev (hv : Valid L x n) :
    zeckendorfRev n x ∈ periodicZeckendorfCollection L := by
  classical
  let z := zeckendorfRev n x
  have build (k : ℕ) (hk : k ≤ n) (hb : k = n ∨ start L x k = k) :
      ∃ bs : List IntegerBlock, (∀ t ∈ bs, IsLBlock L t.1 t.2.1 t.2.2 ∧ n - k ≤ t.2.1) ∧
        bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
        (bs.map Prod.fst).sum = z.filter (n - k ≤ ·) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨[], by simp, by simp, ?_⟩
        ext j
        simp only [List.map_nil, List.sum_nil, Finsupp.zero_apply, Finsupp.filter_apply, z,
          rev_apply, Nat.sub_zero]
        split_ifs <;> omega
      | succ k =>
        let s := start L x k
        have hs : s ≤ k := (run L x k).1
        have hss : start L x s = s := by
          rcases hs.eq_or_lt with e | e
          · rw [e]; exact e
          exact ((run L x k).2.1 s le_rfl e).1
        obtain ⟨bs, hbs, hpair, hsum⟩ := ih s (by omega) (by omega) (Or.inr hss)
        let l := n - (k + 1)
        let m := n - s
        have hl : l < m := by dsimp [l, m]; omega
        let w := z.filter (fun j => l ≤ j ∧ j < m)
        have above (j : ℕ) (hj : l < j) : w j = periodicTheta L m j := by
          simp only [w, Finsupp.filter_apply, periodicTheta_apply, z, rev_apply]
          by_cases h : j < m
          · rw [ite_eq_left ⟨hj.le, h⟩, ite_eq_left (by omega), ite_eq_left h,
              ((run L x k).2.1 (n - 1 - j) (by omega) (by omega)).2,
              maxLStarBlock_of_le (by omega),
              show n - 1 - j - start L x k = m - 1 - j by omega]
          simp [h]
        have wl : w l = x k := by
          rw [show w l = z l by simp [w, hl]]
          exact (show l = n - 1 - k by omega) ▸ rev_at x (show k < n by omega)
        have tl : periodicTheta L m l = cap L x k := by
          rw [periodicTheta_apply, ite_eq_left hl, cap, maxLStarBlock_of_le hs,
            show m - 1 - l = k - s by omega]
        have block : IsLBlock L w l m := by
          refine ⟨by omega, hl, ?_⟩
          rcases (hv k hk).eq_or_lt with e | e
          · have hzero : l = 0 := by
              rcases hb with h | h
              · omega
              rw [start, ite_eq_left e] at h
              omega
            left
            refine ⟨hzero, ?_⟩
            ext j
            rcases (show l ≤ j by omega).eq_or_lt with rfl | hj
            · exact wl.trans (e.trans tl.symm)
            exact above j hj
          right
          refine ⟨?_, by rw [wl, tl]; exact e, ?_⟩
          · ext j
            simp only [Finsupp.filter_apply]
            split
            · exact above j ‹_›
            rfl
          · ext j
            simp only [w, Finsupp.filter_apply, Finsupp.zero_apply]
            split_ifs <;> first | rfl | omega
        refine ⟨(w, l, m) :: bs, ?_, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨block, le_rfl⟩
          exact ⟨(hbs t ht).1, hl.le.trans (hbs t ht).2⟩
        · exact fun t ht => Or.inl (hbs t ht).2
        simp only [List.map_cons, List.sum_cons, hsum]
        ext j
        change (w + z.filter (m ≤ ·)) j = z.filter (l ≤ ·) j
        simp only [w, Finsupp.add_apply, Finsupp.filter_apply]
        split_ifs <;> omega
  obtain ⟨bs, hbs, hp, hz⟩ := build n le_rfl (Or.inl rfl)
  refine ⟨bs, fun t ht => (hbs t ht).1, hp, ?_⟩
  rw [hz]
  ext j
  simp [z]

private theorem asc {u v : ℕ →₀ ℕ} : AscLexLT u v ↔ toColex u < toColex v := by
  simp only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]

private theorem compare_rev (hi : i < n) (lt : x i < y i) (eq : ∀ j, j < i → x j = y j) :
    toColex (zeckendorfRev n x) < toColex (zeckendorfRev n y) := by
  apply asc.mp
  refine ⟨n - 1 - i, by rw [rev_at x hi, rev_at y hi]; exact lt, ?_⟩
  intro j hj
  rw [rev_apply, rev_apply]
  split
  · exact eq _ (by omega)
  rfl

private theorem bar_interval {E : Set (ℕ →₀ ℕ)} {a b u : ℕ →₀ ℕ}
    (ha : a ∈ E) (hb : b ∈ E) (hau : toColex a < toColex u) (hub : toColex u ≤ toColex b)
    (gap : ∀ z ∈ E, toColex a < toColex z → toColex z < toColex b → False) :
    zeckendorfBar E u = b := by
  have hp : IsImmediatePredecessor E u a := by
    refine ⟨ha, asc.mpr hau, fun z hz h => ?_⟩
    have le := le_of_not_gt (fun h' => gap z hz h' ((asc.mp h).trans_le hub))
    exact le.eq_or_lt.imp (fun e => toColex.injective e) asc.mpr
  have hs : IsImmediateSuccessor E a b := by
    refine ⟨hb, asc.mpr (hau.trans_le hub), fun z hz h => ?_⟩
    have le := le_of_not_gt (gap z hz (asc.mp h))
    exact le.eq_or_lt.imp (fun e => toColex.injective e.symm) asc.mpr
  unfold zeckendorfBar
  split
  · rename_i h
    obtain ⟨p, h₁, h₂⟩ := h.choose_spec
    have eq : p = a := by
      rcases hp.2.2 p h₁.1 h₁.2.1 with e | lt
      · exact e
      rcases h₁.2.2 a ha hp.2.1 with e | lt'
      · exact e.symm
      exact ((asc.mp lt).not_gt (asc.mp lt')).elim
    subst p
    rcases hs.2.2 _ h₂.1 h₂.2.1 with e | lt
    · exact e
    rcases h₂.2.2 b hb hs.2.1 with e | lt'
    · exact e.symm
    exact ((asc.mp lt).not_gt (asc.mp lt')).elim
  · rename_i h
    exact (h ⟨b, a, hp, hs⟩).elim

-- The lower endpoint fills the remaining places with a maximal block.
private def lower (L : List ℕ) (x : ℕ → ℕ) (d a j : ℕ) :=
  if j < d then x j else if j = d then a else maxLStarBlock L (d + 1) j

private def upper (x : ℕ → ℕ) (d a j : ℕ) :=
  if j < d then x j else if j = d then a + 1 else 0

private theorem lower_start {a : ℕ} (ha : a < cap L x d) (hi : d < i) :
    start L (lower L x d a) i = d + 1 := by
  apply follows _ _ hi
  · have e : start L (lower L x d a) d = start L x d :=
      start_congr L fun j hj => by simp [lower, hj]
    rw [start, e, ite_eq_right]
    simpa [lower, cap] using ha.ne
  · intro j hj _
    simp [lower, show ¬j < d by omega, show j ≠ d by omega]

private theorem endpoints {a : ℕ} (hv : Valid L x d) (ha : a < cap L x d) (n : ℕ) :
    zeckendorfRev n (lower L x d a) ∈ periodicZeckendorfCollection L ∧
    zeckendorfRev n (upper x d a) ∈ periodicZeckendorfCollection L := by
  have pre (y : ℕ → ℕ) (h : ∀ j, j < d → y j = x j) (hd : y d ≤ cap L x d)
      (j : ℕ) (hj : j ≤ d) : y j ≤ cap L y j := by
    rw [cap, start_congr (y := x) L (fun k hk => h k (hk.trans_le hj))]
    rcases hj.eq_or_lt with rfl | lt
    · exact hd
    rw [h j lt]
    exact hv j lt
  constructor
  · apply valid_rev
    intro j _
    rcases le_or_gt j d with hj | hj
    · exact pre _ (fun k hk => by simp [lower, hk]) (by simpa [lower] using ha.le) j hj
    rw [cap, lower_start ha hj]
    simp [lower, hj.ne', hj.not_gt]
  · apply valid_rev
    intro j _
    rcases le_or_gt j d with hj | hj
    · exact pre _ (fun k hk => by simp [upper, hk]) (by simpa [upper] using ha) j hj
    simp [upper, hj.ne', hj.not_gt]

-- A digit between the endpoints would have to exceed the maximal tail.
private theorem no_between (he : L.getD 0 0 ≠ 0) {a : ℕ} (ha : a < cap L x d)
    (hd : d < n) (z : ℕ →₀ ℕ) (hz : z ∈ periodicZeckendorfCollection L)
    (h₁ : toColex (zeckendorfRev n (lower L x d a)) < toColex z)
    (h₂ : toColex z < toColex (zeckendorfRev n (upper x d a))) : False := by
  let p := lower L x d a
  let q := upper x d a
  let t := n - 1 - d
  obtain ⟨j, hj, ej⟩ := asc.mpr h₁
  obtain ⟨k, hk, ek⟩ := asc.mpr h₂
  have above (l : ℕ) (hl : t < l) : zeckendorfRev n p l = zeckendorfRev n q l := by
    rw [rev_apply, rev_apply]
    split
    · simp [p, q, lower, upper, show n - 1 - l < d by omega]
    rfl
  have kt : t ≤ k := by
    by_contra! h
    rw [rev_apply, ite_eq_left (by omega), upper, ite_eq_right (by omega),
      ite_eq_right (by omega)] at hk
    omega
  have ke : k = t := by
    by_contra h
    rcases lt_trichotomy j k with h' | h' | h'
    · exact hk.ne ((ej k h').symm.trans (above k (by omega)))
    · subst j
      exact (hj.trans hk).ne (above k (by omega))
    · exact hj.ne ((above j (by omega)).trans (ek j h').symm)
  subst k
  have jt : j < t := by
    rcases lt_trichotomy j t with lt | e | gt
    · exact lt
    · subst j
      unfold t at hj hk
      rw [rev_at _ hd, lower, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hj
      rw [rev_at _ hd, upper, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hk
      omega
    exact (hj.ne ((above j gt).trans (ek j gt).symm)).elim
  let y : ℕ → ℕ := fun l => z (n - 1 - l)
  have hy : zeckendorfRev n y = z := by
    ext l
    rw [rev_apply]
    split
    · simp only [y, show n - 1 - (n - 1 - l) = l by omega]
    rw [ek l (by omega), rev_apply, ite_eq_right (by omega)]
  let i := n - 1 - j
  have hi : i < n := by omega
  have eq : start L y i = start L p i := by
    apply start_congr
    intro l hl
    exact (ej (n - 1 - l) (by omega)).symm.trans (rev_at p (show l < n by omega))
  have le := rev_valid he (hy.symm ▸ hz : zeckendorfRev n y ∈ periodicZeckendorfCollection L) i hi
  rw [cap, eq, lower_start ha (show d < i by omega)] at le
  rw [rev_apply, ite_eq_left (by omega), lower, ite_eq_right (by omega),
    ite_eq_right (by omega)] at hj
  exact hj.not_ge (by simpa only [y, i, show n - 1 - (n - 1 - j) = j by omega] using le)

private theorem bar_valid (he : L.getD 0 0 ≠ 0) (hv : Valid L x n)
    (hn : ∃ k, k < n ∧ x k ≠ 0) :
    zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x) = zeckendorfRev n x := by
  let S := (Finset.range n).filter (fun k => x k ≠ 0)
  obtain ⟨k, hk, hx⟩ := hn
  have hs : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hx⟩⟩
  let d := S.max' hs
  obtain ⟨hd, hp⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  have hdn : d < n := Finset.mem_range.mp hd
  change x d ≠ 0 at hp
  have ha : x d - 1 < cap L x d := lt_of_lt_of_le (by omega : x d - 1 < x d) (hv d hdn)
  have eq : zeckendorfRev n (upper x d (x d - 1)) = zeckendorfRev n x := by
    ext j
    rw [rev_apply, rev_apply]
    split
    · have hz (l : ℕ) (hl : d < l) (hl' : l < n) : x l = 0 := by
        by_contra h
        exact hl.not_ge (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl', h⟩))
      unfold upper
      split
      · rfl
      split
      · rename_i h; rw [h]; omega
      exact (hz _ (by omega) (by omega)).symm
    rfl
  have hm := endpoints (fun j hj => hv j (hj.trans hdn)) ha n
  refine bar_interval hm.1 (valid_rev hv) ?_ le_rfl ?_
  · exact compare_rev hdn (by simp [lower]; omega) (fun j hj => by simp [lower, hj])
  · intro z hz h₁ h₂
    exact no_between he ha hdn z hz h₁ (by rw [eq]; exact h₂)

private theorem bar_invalid (he : L.getD 0 0 ≠ 0) (hv : Valid L x i)
    (hi : cap L x i < x i) (hs : start L x i = d + 1) (hn : i < n) :
    zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x) =
      zeckendorfRev n (upper x d (x d)) := by
  have hd : d < i := by have := (run L x i).1; omega
  have ha := (hv d hd).lt_of_ne ((run L x i).2.2 d hs)
  have hm := endpoints (fun j hj => hv j (hj.trans hd)) ha n
  refine bar_interval hm.1 hm.2 ?_ ?_ (no_between he ha (hd.trans hn))
  · apply compare_rev hn
    · rw [cap, hs] at hi
      simpa [lower, hd.ne', hd.not_gt] using hi
    intro j hj
    rcases lt_trichotomy j d with lt | rfl | gt
    · simp [lower, lt]
    · simp [lower]
    have e := ((run L x i).2.1 j (by omega) hj).2
    rw [hs] at e
    simp [lower, gt.ne', gt.not_gt, e]
  · exact (compare_rev (hd.trans hn) (by simp [upper]) (fun j hj => by simp [upper, hj])).le

private theorem eventual_digit (hlt : DescLexLT x (maxLStarBlock L 0)) {v : ℕ}
    (h : ∀ᶠ n in Filter.atTop, zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L)
      (zeckendorfRev n x)) i = v) : zeckendorfRevBar L x i = v := by
  classical
  rw [zeckendorfRevBar, ite_eq_left hlt]
  split
  · rename_i hex
    obtain ⟨n, h₁, h₂⟩ := (hex.choose_spec.and h).exists
    exact h₁.symm.trans h₂
  · rename_i hn
    exact (hn ⟨v, h⟩).elim

private theorem fixed_valid (he : L.getD 0 0 ≠ 0) (hlt : DescLexLT x (maxLStarBlock L 0))
    (hf : zeckendorfRevBar L x = x) : ∀ i, x i ≤ cap L x i := by
  classical
  by_contra! h
  let i := Nat.find h
  have hi : cap L x i < x i := Nat.find_spec h
  have hv : Valid L x i := fun j hj => le_of_not_gt (Nat.find_min h hj)
  obtain ⟨d, hs⟩ : ∃ d, start L x i = d + 1 := by
    cases e : start L x i with
    | succ d => exact ⟨d, rfl⟩
    | zero =>
      obtain ⟨k, hk, hp⟩ := hlt
      rw [cap, e] at hi
      rcases lt_trichotomy k i with lt | rfl | gt
      · have eq := ((run L x i).2.1 k (by omega) lt).2
        rw [e] at eq
        exact (hk.ne eq).elim
      · exact (hk.not_gt hi).elim
      exact (hi.ne (hp i gt).symm).elim
  have hd : d < i := by have := (run L x i).1; omega
  have zero : zeckendorfRevBar L x i = 0 := by
    apply eventual_digit hlt
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    rw [bar_invalid he hv hi hs hn, rev_apply, ite_eq_left hn, rev_at _ hn]
    simp [upper, hd.ne', hd.not_gt]
  rw [hf] at zero
  exact hi.not_ge (by omega)

private theorem valid_le_max (hv : ∀ i, x i ≤ cap L x i)
    (h : ¬ DescLexLT x (maxLStarBlock L 0)) : maxLStarBlock L 0 = x := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hs : start L x i = 0 :=
      follows (b := 0) rfl (fun j _ hj => (ih j hj).symm) (Nat.zero_le _)
    have le := hv i
    rw [cap, hs] at le
    exact le.antisymm' (le_of_not_gt fun lt => h ⟨i, lt, fun j hj => (ih j hj).symm⟩)

end Helpers

/-- **Fixed points of $\overline{\mathrm{rev}}$ in $\tilde E^*$.** Let $L$ and $\tilde L$ be
lists of natural numbers of length at least $2$ with nonzero first entries, such that the
periodic Zeckendorf collection $E$ of $L$ is a proper subset of the periodic Zeckendorf
collection $\tilde E$ of $\tilde L$. Let $\tilde E^*$ be the collection $E^*$ determined by
$\tilde L$, and let $\bar E^*$ and $\overline{\mathrm{rev}}$ be taken with respect to $L$. Then
for every $\varepsilon \in \tilde E^*$, $\varepsilon \in \bar E^*$ if and only if
$\overline{\mathrm{rev}}(\varepsilon) = \varepsilon$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 11 (`integers-2025-A25-lem-11`). -/
public theorem mem_lStarClosure_iff_zeckendorfRevBar_eq {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L') :
    ε ∈ lStarClosure L ↔ zeckendorfRevBar L ε = ε
    := by
  classical
  have he := hp.head_ne_zero
  have hx : ε ≠ 0 := hε.1
  by_cases hlt : DescLexLT ε (maxLStarBlock L 0)
  · constructor
    · intro h
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      funext i
      apply eventual_digit hlt
      filter_upwards [Filter.eventually_gt_atTop i, Filter.eventually_gt_atTop k] with n hi hn
      rw [bar_valid he (fun j _ => closure_valid he h j) ⟨k, hn, hk⟩, rev_apply,
        ite_eq_left hi, rev_at _ hi]
    · exact fun hf => valid_closure hx (fixed_valid he hlt hf)
  rw [zeckendorfRevBar, ite_eq_right hlt]
  refine ⟨fun h => valid_le_max (closure_valid he h) hlt, ?_⟩
  rintro rfl
  exact Or.inr ⟨0, ∅, by simp [IsLStarBlockSum], by simp, fun _ _ => rfl⟩

end

end MetaMathlibExt
